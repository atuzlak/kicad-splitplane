#!/usr/bin/env python3
"""
kicad-splitplane - split a KiCad power layer into one continuous zone per net.

Every via / through-hole pad of the selected power nets is a seed. The tool
partitions the layer so that

  * every net gets exactly ONE continuous copper region (connected mode), and
  * each region contains all of its net's vias and none of the other nets',
  * borders lie as far as possible from foreign copper.

It reads a .kicad_pcb file (KiCad 7-10 format), writes the zones into a copy
of the board and renders a preview image. No KiCad installation is needed.
The same code also runs as a KiCad 9+ plugin (see plugin/).

CLI
---
  pip install "shapely>=2.0" numpy scipy matplotlib
  python kicad_splitplane.py board.kicad_pcb --layer In2.Cu --nets 5V 3.3V VBUS
  python kicad_splitplane.py board.kicad_pcb --nets 5V 3.3V --json   # for scripts / agents

Library
-------
  import kicad_splitplane as sp
  result = sp.process(open("board.kicad_pcb").read(), "In2.Cu", ["5V", "3.3V"])
  result.board_text   # modified board
  result.log          # list of messages / warnings
  sp.render_png(result, "preview.png")
  sp.summary(result)  # dict: ok, zones per net, warnings

AI agents
---------
  kicad_splitplane_mcp.py is an MCP server around this library
  (pip install "kicad-splitplane[mcp]"; kicad-splitplane-mcp).

Author: Aleksandar Tuzlak - MIT License
"""
from __future__ import annotations

import argparse
import itertools
import math
import re
import sys
import uuid
from collections import defaultdict
from dataclasses import dataclass, field, replace

import numpy as np
from scipy import ndimage
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import dijkstra
from shapely import STRtree, contains_xy
from shapely.affinity import rotate, translate
from shapely.errors import GEOSException
from shapely.geometry import LineString, MultiPoint, Point, Polygon, box
from shapely.ops import nearest_points, polygonize, unary_union, voronoi_diagram

__version__ = "0.12.0"


# =============================================================================
# 1. Minimal S-expression parser (.kicad_pcb is one big S-expression)
# =============================================================================
_TOKEN = re.compile(r'\(|\)|"(?:\\.|[^"\\])*"|[^\s()"]+')


def parse_sexpr(text: str):
    stack, cur = [], []
    for m in _TOKEN.finditer(text):
        t = m.group(0)
        if t == "(":
            stack.append(cur)
            cur = []
        elif t == ")":
            done, cur = cur, stack.pop()
            cur.append(done)
        else:
            cur.append(t[1:-1] if t.startswith('"') else t)
    return cur[0]


def children(node, name):
    return [c for c in node if isinstance(c, list) and c and c[0] == name]


def child(node, name):
    c = children(node, name)
    return c[0] if c else None


# =============================================================================
# 2. Board data
# =============================================================================
def net_table(board) -> dict:
    """Top-level (net <num> "<name>") entries (KiCad <= 9). Empty in KiCad 10."""
    return {n[1]: n[2] for n in children(board, "net") if len(n) >= 3}


def net_name(net_node, table):
    """Handles (net 3 "+5V"), (net 3) + lookup table, and KiCad 10's (net "+5V")."""
    if net_node is None or len(net_node) < 2:
        return None
    if len(net_node) >= 3:
        return net_node[2]
    return table.get(net_node[1], net_node[1])


def _pad_abs(fp_at, pad_at):
    """Absolute pad position. KiCad: y down, positive angle = CCW on screen."""
    fx, fy = float(fp_at[1]), float(fp_at[2])
    rot = math.radians(float(fp_at[3])) if len(fp_at) > 3 else 0.0
    px, py = float(pad_at[1]), float(pad_at[2])
    return (fx + px * math.cos(rot) + py * math.sin(rot),
            fy - px * math.sin(rot) + py * math.cos(rot))


def copper_layers(board) -> list[str]:
    lay = child(board, "layers")
    return [l[1] for l in lay[1:] if isinstance(l, list) and l[1].endswith(".Cu")] if lay else []


def collect_seeds(board, layer, nets, include_smd=False):
    """(x, y, net) for every via / THT pad of `nets` that reaches `layer`.
    include_smd=True also uses SMD pads as stand-ins for vias not yet placed."""
    table, seeds = net_table(board), []
    for v in children(board, "via"):
        if "micro" in v:
            continue
        name = net_name(child(v, "net"), table)
        lay = child(v, "layers")
        through = "blind" not in v
        if name in nets and (through or (lay and (layer in lay or "*.Cu" in lay))):
            at = child(v, "at")
            seeds.append((float(at[1]), float(at[2]), name))
    for fp in children(board, "footprint"):
        fp_at = child(fp, "at")
        if fp_at is None:                                # no position in the file: cannot place its pads
            continue
        for pad in children(fp, "pad"):
            if len(pad) < 3 or pad[2] not in ("thru_hole", "smd"):
                continue
            if pad[2] == "smd" and not include_smd:
                continue
            name = net_name(child(pad, "net"), table)
            if name in nets:
                seeds.append((*_pad_abs(fp_at, child(pad, "at")), name))
    return seeds


@dataclass
class Hole:
    """Copper of a via / THT pad (or an NPTH hole, net None) that pierces the layer."""
    x: float
    y: float
    shape: object
    net: str | None
    core: object = None        # copper that is there for certain, if `shape` is only a bounding box
    more: float = 0.0          # clearance its net class asks for beyond what the zones keep (see _at_clearance)

    @property
    def r(self) -> float:
        """Circumscribed radius around (x, y)."""
        return Point(self.x, self.y).hausdorff_distance(self.shape.exterior)


def _pad_shape(pad, x, y):
    """Copper outline of a pad (rect, roundrect and others as their bounding box)."""
    size = child(pad, "size")
    w, h = float(size[1]), float(size[2] if len(size) > 2 else size[1])
    kind = pad[3] if len(pad) > 3 else "circle"
    if kind == "circle":
        s = Point(0, 0).buffer(w / 2)
    elif kind == "oval" and w != h:
        d, half = min(w, h), abs(w - h) / 2
        s = LineString([(-half, 0), (half, 0)] if w > h else [(0, -half), (0, half)]).buffer(d / 2)
    else:
        s = box(-w / 2, -h / 2, w / 2, h / 2)
    at = child(pad, "at")
    # Pad angles are absolute in KiCad 6+; y points down, so negate.
    return translate(rotate(s, -float(at[3]) if len(at) > 3 else 0.0, origin=(0, 0)), x, y)


def _pad_core(pad, x, y):
    """Copper (or drill hole) that is there for certain, for a pad whose
    _pad_shape is larger than its copper; None if the shape is exact. The
    true outline of a rounded rectangle, the drill hole of anything else
    (custom, trapezoid, chamfered, or copper offset from the hole). Only the
    proof of impossibility uses it: there the obstacles must not be drawn
    larger than they are."""
    kind = pad[3] if len(pad) > 3 else "circle"
    drill = child(pad, "drill") or []
    offset = any(isinstance(d, list) and d and d[0] == "offset" for d in drill)
    if kind in ("circle", "oval", "rect") and not offset:
        return None
    if kind == "roundrect" and not offset and child(pad, "chamfer") is None:
        size, ratio, at = child(pad, "size"), child(pad, "roundrect_rratio"), child(pad, "at")
        w, h = float(size[1]), float(size[2] if len(size) > 2 else size[1])
        r = min(float(ratio[1]) if ratio else 0.5, 0.5) * min(w, h)
        s = box(-w / 2 + r, -h / 2 + r, w / 2 - r, h / 2 - r).buffer(r) if r > 0 else box(-w / 2, -h / 2, w / 2, h / 2)
        return translate(rotate(s, -float(at[3]) if len(at) > 3 else 0.0, origin=(0, 0)), x, y)
    across = []
    for d in drill[1:]:
        try:
            across.append(float(d))
        except (TypeError, ValueError):
            pass
    return Point(x, y).buffer(max(min(across, default=0.0), 0.1) / 2)


def collect_holes(board, layer) -> list[Hole]:
    """Every via, THT pad and NPTH hole on `layer`, of any net: the copper a zone
    has to keep clear of (or, for its own net, connect to)."""
    table, holes = net_table(board), []
    for v in children(board, "via"):
        lay = child(v, "layers")
        if ("micro" in v or "blind" in v) and not (lay and (layer in lay or "*.Cu" in lay)):
            continue
        at, size = child(v, "at"), child(v, "size")
        x, y = float(at[1]), float(at[2])
        holes.append(Hole(x, y, Point(x, y).buffer(float(size[1]) / 2),
                          net_name(child(v, "net"), table)))
    for fp in children(board, "footprint"):
        fp_at = child(fp, "at")
        if fp_at is None:
            continue
        for pad in children(fp, "pad"):
            if len(pad) < 4 or pad[2] not in ("thru_hole", "np_thru_hole") or child(pad, "size") is None:
                continue
            lay = child(pad, "layers")
            if pad[2] == "thru_hole" and lay and not ("*.Cu" in lay or layer in lay):
                continue
            x, y = _pad_abs(fp_at, child(pad, "at"))
            net = net_name(child(pad, "net"), table) if pad[2] == "thru_hole" else None
            holes.append(Hole(x, y, _pad_shape(pad, x, y), net, _pad_core(pad, x, y)))
    return holes


def seed_radii(seeds, holes, default=0.3) -> list[float]:
    """Copper radius of each seed (SMD stand-ins get the size of a small via)."""
    at = {(round(h.x, 3), round(h.y, 3), h.net): h.r for h in holes}
    return [at.get((round(x, 3), round(y, 3), n), default) for x, y, n in seeds]


def list_power_candidates(text: str) -> list[tuple[str, int, int]]:
    """Nets that look like supplies: (name, #vias/THT pads, #SMD pads), sorted."""
    pat = re.compile(r"(^[+-]?\d+(\.\d+)?V\d*$)|(^[+-]?\d+V\d+$)|VCC|VDD|VBUS|VBAT|VIN|PWR|^V[A-Z]*$", re.I)
    return [t for t in list_nets(text) if pat.search(t[0])]


def list_nets(text: str) -> list[tuple[str, int, int]]:
    """All named nets with pads/vias: (name, #vias/THT pads, #SMD pads), sorted."""
    board = parse_sexpr(text)
    table = net_table(board)
    tht, smd = defaultdict(int), defaultdict(int)
    for v in children(board, "via"):
        tht[net_name(child(v, "net"), table)] += 1
    for fp in children(board, "footprint"):
        for pad in children(fp, "pad"):
            if len(pad) < 3:
                continue
            n = net_name(child(pad, "net"), table)
            if pad[2] == "thru_hole":
                tht[n] += 1
            elif pad[2] == "smd":
                smd[n] += 1
    names = {n for n in set(tht) | set(smd)
             if n and not n.lower().startswith(("net-", "unconnected"))}
    return sorted(((n, tht[n], smd[n]) for n in names), key=lambda t: -(t[1] + t[2]))


def board_outline(board):
    """Polygon of the board from Edge.Cuts. Outlines the simple reader cannot
    close (see _outline_thorough) go to the thorough one. Drawings the simple
    reader leaves out are looked at as well (see _cutouts): closed ones inside
    the outline are cut out of it, and if one encloses the outline, that was
    a cut-out itself and the thorough reader is asked. A board without such
    drawings gets exactly the outline it always got."""
    try:
        outline = _outline_simple(board)
    except (ValueError, TypeError):
        outline = None
    if outline is not None:
        holes = _cutouts(board, outline)
        if holes is not None:
            if holes:
                outline = max(_parts(outline.difference(unary_union(holes))), key=lambda q: q.area)
            return outline
    outline = _outline_thorough(board)
    if outline is None:
        raise ValueError("Could not build a closed board outline from Edge.Cuts.")
    return outline


def _board_copper(board):
    """Positions of all vias and pads, as an (n, 2) array."""
    copper = [(float(at[1]), float(at[2])) for at in (child(v, "at") for v in children(board, "via")) if at]
    for name in ("footprint", "module"):
        for fp in children(board, name):
            fp_at = child(fp, "at")
            if fp_at is not None:
                copper += [_pad_abs(fp_at, at) for at in (child(q, "at") for q in children(fp, "pad")) if at]
    return np.array(copper).reshape(-1, 2)


def _cutouts(board, outline):
    """Cut-outs that the simple reader missed: closed shapes on Edge.Cuts
    (circles; rectangles and polygons after the first; anything drawn inside
    a footprint, also from lines) that lie inside the outline and hold no pad
    or via. None if a shape encloses the outline: then the simple reader took
    a cut-out for the board, because it returns the first rectangle or
    polygon it finds."""
    shapes = _edge_shapes(board, 1)
    rings = [Polygon(pts).buffer(0) for closed, pts in shapes if closed and len(pts) >= 3]
    paths = [LineString(pts) for closed, pts in shapes if not closed and len(pts) >= 2]
    if paths:
        rings += [Polygon(q.exterior) for q in polygonize(unary_union(paths))]
    rings = [q for q in rings if not q.is_empty and q.area > 1e-6]
    inside = outline.representative_point()
    if any(q.area > 1.01 * outline.area and q.contains(inside) for q in rings):
        return None
    copper = _board_copper(board)
    holes = []
    for q in rings:
        if q.area < outline.area and outline.contains(q) and q.distance(outline.exterior) > 1e-6:
            if len(copper) and contains_xy(q, copper[:, 0], copper[:, 1]).any():
                continue                                 # pads inside: not a hole in the board
            holes.append(q)
    return holes


def _outline_simple(board):
    """Polygon from Edge.Cuts (lines, rects, polys, arcs approximated by 2 chords)."""
    def xy(n):
        return float(n[1]), float(n[2])
    segs = []
    for kind in ("gr_rect", "gr_poly", "gr_line", "gr_arc"):
        for g in children(board, kind):
            if (child(g, "layer") or [None, None])[1] != "Edge.Cuts":
                continue
            if kind == "gr_rect":
                (x0, y0), (x1, y1) = xy(child(g, "start")), xy(child(g, "end"))
                return box(min(x0, x1), min(y0, y1), max(x0, x1), max(y0, y1))
            if kind == "gr_poly":
                return Polygon([xy(p) for p in children(child(g, "pts"), "xy")])
            if kind == "gr_line":
                segs.append(LineString([xy(child(g, "start")), xy(child(g, "end"))]))
            else:
                segs.append(LineString([xy(child(g, k)) for k in ("start", "mid", "end")]))
    polys = list(polygonize(unary_union(segs))) if segs else []
    if not polys:
        raise ValueError("Could not build a closed board outline from Edge.Cuts.")
    return max(polys, key=lambda p: p.area)


def _arc_points(start, mid, end, step=math.radians(5)):
    """Points along the arc from start through mid to end."""
    (ax, ay), (bx, by), (cx, cy) = start, mid, end
    d = 2 * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by))
    if abs(d) < 1e-12:                                   # the three points are in line
        return [start, end]
    ux = ((ax * ax + ay * ay) * (by - cy) + (bx * bx + by * by) * (cy - ay) + (cx * cx + cy * cy) * (ay - by)) / d
    uy = ((ax * ax + ay * ay) * (cx - bx) + (bx * bx + by * by) * (ax - cx) + (cx * cx + cy * cy) * (bx - ax)) / d
    r = math.hypot(ax - ux, ay - uy)
    a0, a1, a2 = (math.atan2(y - uy, x - ux) for x, y in (start, mid, end))
    sweep = (a2 - a0) % (2 * math.pi)
    if (a1 - a0) % (2 * math.pi) > sweep:                # mid is on the other way round
        sweep -= 2 * math.pi
    n = max(2, math.ceil(abs(sweep) / step))
    return [start] + [(ux + r * math.cos(a0 + sweep * i / n), uy + r * math.sin(a0 + sweep * i / n))
                      for i in range(1, n)] + [end]


def _edge_shapes(board, sign):
    """Everything drawn on Edge.Cuts, on the board and inside footprints, as
    (closed, points). sign: turning sense of arcs in the KiCad 5 format."""
    def on_edge(g):
        lay = child(g, "layer")
        return lay is not None and len(lay) > 1 and lay[1] == "Edge.Cuts"

    def xy(n):
        return float(n[1]), float(n[2])

    def shape(g, kind):
        if kind == "line":
            return False, [xy(child(g, "start")), xy(child(g, "end"))]
        if kind == "rect":
            (x0, y0), (x1, y1) = xy(child(g, "start")), xy(child(g, "end"))
            return True, [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
        if kind == "poly":
            return True, [xy(q) for q in children(child(g, "pts"), "xy")]
        if kind == "circle":
            (cx, cy), (ex, ey) = xy(child(g, "center")), xy(child(g, "end"))
            r = math.hypot(ex - cx, ey - cy)
            return True, [(cx + r * math.cos(math.radians(a)), cy + r * math.sin(math.radians(a)))
                          for a in range(0, 360, 5)]
        if kind == "curve":                              # cubic Bezier
            p = [xy(q) for q in children(child(g, "pts"), "xy")]
            return False, [tuple(sum(c * q[k] for c, q in zip(((1 - t) ** 3, 3 * t * (1 - t) ** 2,
                                                                3 * t * t * (1 - t), t ** 3), p))
                                 for k in (0, 1)) for t in (i / 16 for i in range(17))]
        if child(g, "mid") is not None:                  # arc through three points (KiCad 6+)
            return False, _arc_points(*(xy(child(g, k)) for k in ("start", "mid", "end")))
        (cx, cy), (px, py) = xy(child(g, "start")), xy(child(g, "end"))   # KiCad 5: centre, start, angle
        total = sign * math.radians(float(child(g, "angle")[1]))
        n = max(2, math.ceil(abs(total) / math.radians(5)))
        return False, [(cx + (px - cx) * math.cos(total * i / n) - (py - cy) * math.sin(total * i / n),
                        cy + (px - cx) * math.sin(total * i / n) + (py - cy) * math.cos(total * i / n))
                       for i in range(n + 1)]

    shapes = []
    for owner, prefix, fp_at in ([(board, "gr_", None)]
                                 + [(fp, "fp_", child(fp, "at")) for name in ("footprint", "module")
                                    for fp in children(board, name)]):
        if prefix == "fp_" and fp_at is None:
            continue
        for kind in ("line", "rect", "poly", "circle", "curve", "arc"):
            for g in children(owner, prefix + kind):
                if not on_edge(g):
                    continue
                try:
                    closed, pts = shape(g, kind)
                except (TypeError, ValueError, IndexError):
                    continue                             # a drawing this reader does not know
                if fp_at is not None:
                    pts = [_pad_abs(fp_at, (None, x, y)) for x, y in pts]
                shapes.append((closed, pts))
    return shapes


def _outline_thorough(board):
    """Board outline for what the simple reader cannot close: line ends that
    miss each other by a little, arcs of the KiCad 5 format, circles, curves
    and outlines drawn inside a footprint. Closed shapes inside the board
    are cut out. An outline is only accepted if at least 95 % of the board's
    pads and vias lie inside it (a wrong outline is worse than none).
    None if there is no such outline."""
    from scipy.spatial import cKDTree
    copper = _board_copper(board)
    for tol in (0.002, 0.02, 0.1):                       # how far line ends may miss each other
        for sign in (1, -1):
            shapes = _edge_shapes(board, sign)
            rings = [Polygon(pts).buffer(0) for closed, pts in shapes if closed and len(pts) >= 3]
            paths = [list(pts) for closed, pts in shapes if not closed and len(pts) >= 2]
            if paths:
                ends = np.array([q for pts in paths for q in (pts[0], pts[-1])])
                group = list(range(len(ends)))

                def root(i):
                    while group[i] != i:
                        group[i] = group[group[i]]
                        i = group[i]
                    return i
                for i, j in cKDTree(ends).query_pairs(tol):
                    group[root(i)] = root(j)
                roots = np.array([root(i) for i in range(len(ends))])
                for k, pts in enumerate(paths):          # ends that belong together meet in one point
                    pts[0] = tuple(ends[roots == roots[2 * k]].mean(axis=0))
                    pts[-1] = tuple(ends[roots == roots[2 * k + 1]].mean(axis=0))
                lines = [LineString(pts) for pts in paths if LineString(pts).length > 0]
                rings += [Polygon(q.exterior) for q in polygonize(unary_union(lines))] if lines else []
            rings = [q for q in rings if not q.is_empty and q.area > 1e-6]
            if not rings:
                continue
            outer = max(_parts(unary_union(rings)), key=lambda q: q.area)
            outer = Polygon(outer.exterior)
            if len(copper) and contains_xy(outer.buffer(0.5), copper[:, 0], copper[:, 1]).mean() < 0.95:
                continue
            holes = [q for q in rings if q.area < outer.area and outer.contains(q)
                     and q.distance(outer.exterior) > 1e-6]
            if holes:
                outer = max(_parts(outer.difference(unary_union(holes))), key=lambda q: q.area)
            return outer
    return None


def _on_layer(node, layer) -> bool:
    """Does an item with (layer ...) or (layers ...) lie on copper `layer`?"""
    lay = child(node, "layer") or child(node, "layers")
    names = lay[1:] if lay else []
    return (layer in names or "*.Cu" in names
            or ("F&B.Cu" in names and layer in ("F.Cu", "B.Cu")))


def keepout_areas(board, layer) -> list:
    """Keepout areas (rule areas) on `layer` that forbid copper pours, as
    polygons: on the board and inside footprints (both are stored in board
    coordinates). Keepouts that only forbid tracks, vias or pads are skipped:
    they do not stop a zone from filling."""
    zones = children(board, "zone") + [z for fp in children(board, "footprint")
                                       for z in children(fp, "zone")]
    areas = []
    for z in zones:
        ko = child(z, "keepout")
        pour = child(ko, "copperpour") if ko else None
        if not pour or pour[1] != "not_allowed" or not _on_layer(z, layer):
            continue
        shape = Polygon()
        for poly in children(z, "polygon"):
            pts = []
            for p in child(poly, "pts")[1:]:
                if p[0] == "xy":
                    pts.append((float(p[1]), float(p[2])))
                elif p[0] == "arc":  # start, mid, end: approximated by 2 chords
                    pts += [(float(child(p, k)[1]), float(child(p, k)[2])) for k in ("start", "mid", "end")]
            if len(pts) < 3:
                continue
            ring = Polygon(pts).buffer(0)
            # KiCad writes holes as further polygons after their outline.
            shape = shape.difference(ring) if shape.contains(ring) else shape.union(ring)
        if not shape.is_empty:
            areas.append(shape)
    return areas


def _parts(geom):
    return [g for g in getattr(geom, "geoms", [geom]) if not g.is_empty]


# =============================================================================
# 3a. Plain Voronoi (fast, may create islands)
# =============================================================================
def voronoi_partition(seeds, outline, gap, edge, log):
    cells = voronoi_diagram(MultiPoint([(x, y) for x, y, _ in seeds]),
                            envelope=outline.buffer(50))
    by_net = defaultdict(list)
    for cell in cells.geoms:
        for x, y, net in seeds:
            if cell.contains(Point(x, y)):
                by_net[net].append(cell)
                break
    usable = outline.buffer(-edge)
    return {n: unary_union(cs).intersection(usable).buffer(-gap / 2, join_style=2)
            for n, cs in by_net.items()}


# =============================================================================
# 3b. Connected partition: exactly ONE continuous region per net
# =============================================================================
# Step 1 "spines": per net, join all its vias by a tree of 45-degree grid paths
#   (Prim + Dijkstra). Paths keep out of other nets' vias and of spines routed
#   earlier and prefer the middle of free space (cost ~ 1/distance).
# Step 2: split the board by nearest spine, measured around (not through)
#   other nets' pads and vias. A region grown from a connected spine is itself
#   connected, so every net ends up as exactly one zone.
# Pads and vias are not points: each seed keeps a ring of its own copper, and
# every other via / pad / hole on the layer is an obstacle. Spines do not pass
# where less than min_copper of copper would fit (e.g. between header pins) and
# avoid passages narrower than min_neck.
# All routing orders of the nets are tried; the best (fewest trapped vias,
# then shortest spines) wins. If the finished split has warnings, a few of the
# other orders are tried as well and judged by their zones (see MORE_ORDERS).
# A trapped via is topologically enclosed by other nets and has to be moved; a
# target position is suggested.
MORE_ORDERS = 3      # other routing orders tried when a split still has warnings after the usual attempts
NEGOTIATE = 6        # rounds in which the nets settle their paths among themselves, as the very last attempt (0: off)
DEAD_ENDS = True     # a split with necks is also tried without the copper that hangs on a neck and holds no via


def connected_partition(seeds, outline, gap, edge, log, res=0.5, keepout=0.35,
                        max_orders=24, progress=None, holes=(), min_neck=1.0,
                        min_copper=0.25, ring=0.5, pretty=True, trace=None, retry=True, clear=None,
                        info=None):
    """trace (optional): called as trace(stage, data) with the intermediate
    steps, for illustrations (web/make_gif.py); it does not change the result.
    retry: if the split has warnings, grow the zones a second time, width
    first (see grow() below), and keep that split if it is better. A split
    without warnings is never touched.
    clear: what the fill keeps from other nets' pads and vias (half the gap
    if not given).
    info (a dict, optional): gets "left_out", {net: mm2} of copper left out of
    the zones (see _without_dead_ends)."""
    usable = outline.buffer(-edge)
    x0, y0, x1, y1 = outline.bounds
    W, H = int(math.ceil((x1 - x0) / res)), int(math.ceil((y1 - y0) / res))
    cx = x0 + (np.arange(W) + 0.5) * res
    cy = y0 + (np.arange(H) + 0.5) * res
    XX, YY = np.meshgrid(cx, cy)
    inside = contains_xy(usable, XX, YY)

    def cell(x, y):
        return (min(H - 1, max(0, int((y - y0) / res))),
                min(W - 1, max(0, int((x - x0) / res))))

    def discs(items, extra):
        """Cells within r + extra of any (x, y, r)."""
        m = np.zeros((H, W), bool)
        for x, y, r in items:
            R = r + extra
            c0, c1 = np.searchsorted(cx, x - R), np.searchsorted(cx, x + R, "right")
            r0, r1 = np.searchsorted(cy, y - R), np.searchsorted(cy, y + R, "right")
            m[r0:r1, c0:c1] |= (XX[r0:r1, c0:c1] - x) ** 2 + (YY[r0:r1, c0:c1] - y) ** 2 <= R * R
        return m

    nets = sorted({n for *_, n in seeds})
    shrink = gap / 2                                      # a zone is pulled back from its border by this
    clear = shrink if clear is None else clear            # what the fill keeps from other nets' pads and vias
    radii = seed_radii(seeds, holes)
    pads = {n: [(x, y, r) for (x, y, m), r in zip(seeds, radii) if m == n] for n in nets}
    seed_cells = {n: sorted({cell(x, y) for x, y, _ in pads[n]}) for n in nets}
    other = [(h.x, h.y, h.r + h.more) for h in holes if h.net not in nets]
    core = discs(other, clear)                            # no zone copper at all
    hard_other = discs(other, clear + min_copper)         # too narrow for copper
    narrow_other = discs(other, clear + min_neck / 2)     # copper, but a neck
    own = {n: discs(pads[n], 0) for n in nets}
    hard_seed = {n: discs([p for m in nets if m != n for p in pads[m]], gap + keepout) for n in nets}
    narrow_seed = {n: discs([p for m in nets if m != n for p in pads[m]], gap + min_neck / 2)
                   for n in nets}
    block_r = (gap + keepout) / res
    narrow_r = (gap + min_neck) / res
    idx = np.arange(H * W).reshape(H, W)
    steps = [(0, 1, 1.0), (1, 0, 1.0), (1, 1, math.sqrt(2)), (1, -1, math.sqrt(2))]

    def grid_graph(free, cost):
        rows, cols, w = [], [], []
        for dr, dc, L in steps:
            a = idx[max(0, -dr):H - max(0, dr), max(0, -dc):W - max(0, dc)].ravel()
            b = idx[max(0, dr):, max(0, dc):][:H - abs(dr), :W - abs(dc)].ravel()
            ok = free.flat[a] & free.flat[b]
            a, b = a[ok], b[ok]
            rows.append(a)
            cols.append(b)
            w.append(L * (cost.flat[a] + cost.flat[b]) / 2)
        return coo_matrix((np.concatenate(w), (np.concatenate(rows), np.concatenate(cols))),
                          shape=(H * W, H * W)).tocsr()

    def route_net(net, blocked, cost, rec=None):
        free = inside & ~blocked | own[net]
        for r, c in seed_cells[net]:
            free[r, c] = True
        g = grid_graph(free, cost)
        targets = [r * W + c for r, c in seed_cells[net]]
        tree, todo, failed, total = {targets[0]}, set(targets[1:]), [], 0.0
        spine = np.zeros((H, W), bool)
        spine.flat[targets[0]] = True
        while todo:
            dist, pred, _ = dijkstra(g, directed=False, indices=list(tree),
                                     min_only=True, return_predecessors=True)
            reach = [t for t in todo if np.isfinite(dist[t])]
            if not reach:
                failed += list(todo)
                break
            t = min(reach, key=lambda k: dist[k])
            total += dist[t]
            if rec is not None:
                rec.append({"dist": dist.reshape(H, W).astype(np.float32), "target": t, "path": []})
            while t >= 0 and t not in tree:
                tree.add(t)
                spine.flat[t] = True
                if rec is not None:
                    rec[-1]["path"].append(t)
                t = pred[t]
            todo -= tree
        return spine, failed, total

    corridor = (min_neck + gap) / 2 + res / 2             # half-width grow(width_first) keeps for a net
    across = int((min_neck + gap) / res + 1e-9) + 1       # cells a passage needs for more than min_neck of copper
    patch = np.ones((across, across), bool)
    if across >= 4:                                       # rounded, so diagonal passages count too
        patch[0, 0] = patch[0, -1] = patch[-1, 0] = patch[-1, -1] = False
    theirs = {}

    def attempt(order, rec=None, wide=False, plan=None):
        """wide: paths also prefer passages that are wide enough for a zone of
        min_neck: more cells across than min_neck plus the gap, between
        whatever limits them (the board edge, other nets' ground around their
        pads, the corridors of paths routed earlier, other copper). This is
        the thickness condition of the problem (docs/split-plane-problem.md),
        as a preference like `narrow`, not a ban.
        plan: paths the nets settled on among themselves (negotiate() below).
        A net then leaves room where a net that comes later in the order
        wants to go."""
        spines, failed, total = {}, [], 0.0
        for net in order:
            foreign = np.zeros((H, W), bool)
            for m in nets:
                if m != net:
                    for r, c in seed_cells[m]:
                        foreign[r, c] = True
            for sp in spines.values():
                foreign |= sp
            d = ndimage.distance_transform_edt(~foreign)
            blocked = (d <= block_r) | hard_seed[net] | hard_other
            narrow = (d <= narrow_r) | narrow_seed[net] | narrow_other
            tight = 0.0
            if wide:
                if net not in theirs:
                    theirs[net] = discs([p for m in nets if m != net for p in pads[m]], gap + 0.71 * res)
                taken = ~inside | core | theirs[net]
                if spines:
                    earlier = np.zeros((H, W), bool)
                    for sp in spines.values():
                        earlier |= sp
                    taken |= ndimage.distance_transform_edt(~earlier) * res <= corridor
                # A passage is wide enough if a patch of `across` cells fits in
                # it (opening), and the path should not hug its side, or the
                # corridor around it is cut off there. A plane fills the layer
                # whatever the path's length, so a long way round at full width
                # beats a short squeeze: a high price.
                tight = 50.0 * (~ndimage.binary_opening(~taken, structure=patch)
                                | (ndimage.distance_transform_edt(~taken) * res < corridor))
            steps_ = [] if rec is not None else None
            cost = 1.0 + 4.0 / np.maximum(d, 0.5) + 8.0 * narrow + tight
            if plan is not None:
                later = np.zeros((H, W), bool)
                for m in order[order.index(net) + 1:]:
                    later |= plan[m]
                if later.any():
                    cost = cost + 30.0 * np.clip((reach - ndimage.distance_transform_edt(~later)) / span, 0, 1)
            sp, f, t = route_net(net, blocked, cost, steps_)
            if rec is not None:
                rec[net] = {"blocked": blocked, "steps": steps_, "start": seed_cells[net][0]}
            spines[net] = sp
            total += t
            failed += [(net, divmod(k, W)) for k in f]
        return spines, failed, total

    reach = (min_neck + gap) / res + 1                    # cells two paths are apart when both zones are wide enough
    span = max(reach - block_r, 0.5)                      # cells over which the price of coming closer rises

    def negotiate(rounds):
        """Paths for all nets at once, with no net going first (after McMurchie
        and Ebeling, PathFinder, 1995, where the signals of an FPGA settle who
        gets which wire): every net is first routed as if it were alone. Then,
        round after round, each net that is too close to another is routed
        again and pays for every cell within reach of another net's path. The
        price doubles each round and stays higher where nets have met before,
        so a net that has another way takes it and a net that has none stays.
        Returns the paths, which may still cross, and the vias no path reaches."""
        fixed, plan, lost = {}, {}, []
        for net in nets:
            foreign = np.zeros((H, W), bool)
            for m in nets:
                if m != net:
                    for r, c in seed_cells[m]:
                        foreign[r, c] = True
            d = ndimage.distance_transform_edt(~foreign)
            if net not in theirs:
                theirs[net] = discs([p for m in nets if m != net for p in pads[m]], gap + 0.71 * res)
            taken = ~inside | core | theirs[net]
            tight = 50.0 * (~ndimage.binary_opening(~taken, structure=patch)
                            | (ndimage.distance_transform_edt(~taken) * res < corridor))
            fixed[net] = ((d <= block_r) | hard_seed[net] | hard_other,
                          1.0 + 4.0 / np.maximum(d, 0.5)
                          + 8.0 * ((d <= narrow_r) | narrow_seed[net] | narrow_other) + tight)
            plan[net], f, _ = route_net(net, *fixed[net])
            lost += [(net, divmod(k, W)) for k in f]
        near = {n: ndimage.distance_transform_edt(~plan[n]) for n in nets}
        met, price = np.zeros((H, W)), 4.0
        for _ in range(rounds):
            close = sum((near[n] <= reach / 2).astype(int) for n in nets) >= 2
            if not close.any():
                break
            met += close
            moved = False
            for net in nets:
                others = np.minimum.reduce([near[m] for m in nets if m != net])
                if not (plan[net] & (others <= reach)).any():
                    continue                             # this net is in nobody's way
                cost = fixed[net][1] + price * np.clip((reach - others) / span, 0, 1) + 2.0 * met
                new = route_net(net, fixed[net][0], cost)[0]
                if (new != plan[net]).any():
                    plan[net], near[net], moved = new, ndimage.distance_transform_edt(~new), True
            if not moved and price > 1000:
                break
            price *= 2
        return plan, lost

    orders = list(itertools.permutations(nets))
    if len(orders) > max_orders:
        import random
        random.Random(0).shuffle(orders)
        orders = orders[:max_orders]
    def route(wide=False, seen=None):
        """The order of the nets with the fewest trapped vias, then the cheapest paths.
        seen (a list) collects every order that was routed, as (key, order, result)."""
        best = None
        for i, order in enumerate(orders):
            if progress:
                progress(i, len(orders))
            r = attempt(order, wide=wide)
            key = (len(r[1]), r[2])
            if seen is not None:
                seen.append((key, order, r))
            if best is None or key < best[0]:
                best = (key, order, r)
            if key[0] == 0 and len(nets) > 4:
                break
        return best[1], best[2][0], best[2][1]

    routed = []
    order, spines, failed = route(seen=routed)
    log.append(f"routing order: {' -> '.join(order)}")
    if trace:
        rec = {}
        attempt(order, rec)  # the winning order once more, recording each search
        trace("routing", {"grid": (x0, y0, res, H, W), "inside": inside, "order": order,
                          "nets": rec, "spines": spines})

    keep = {n: [Point(x, y).buffer(r + shrink) for x, y, r in pads[n]] for n in nets}

    def grow(width_first, spines, failed):
        """Zones from the spines. Usual way: every cell goes to the nearest
        spine or pad ring, so a border lies halfway between two nets.
        width_first (after Liang et al., IEEE TCAD 2026: the skeleton stays
        with its net, and space goes first to the net that needs it): each net
        first keeps a corridor around its spines that is wide enough for
        min_neck once the gap is pulled back, and only the rest is shared
        halfway. The ground another net needs around its own pads stays off
        limits. Smoothing may then not cut a zone into more pieces."""
        srcs = np.zeros((H, W), bool)
        owner = np.full((H, W), -1)
        for i, n in enumerate(nets):
            srcs |= spines[n]
            owner[spines[n]] = i
        for n, (r, c) in failed:
            srcs[r, c] = True
            owner[r, c] = nets.index(n)
        if width_first:
            half = corridor                              # (min_neck + gap) / 2, and half a cell for the grid
            dist = np.stack([ndimage.distance_transform_edt(~spines[n]) * res for n in nets])
            two = np.sort(dist, axis=0)[:2]
            mine = dist.argmin(axis=0)
            free = inside & ~core & ~srcs & (two[1] - two[0] > 1e-9)   # not where two spines are equally near
            for i, n in enumerate(nets):
                theirs = discs([q for m in nets if m != n for q in pads[m]], gap + 0.71 * res)
                want = (dist[i] <= half) & (mine == i) & free & ~theirs
                # only what hangs on the spine (not a patch behind another net's pad)
                parts, _ = ndimage.label(want | spines[n], structure=np.ones((3, 3)))
                want &= np.isin(parts, np.unique(parts[spines[n]]))
                srcs |= want
                owner[want] = i
        # Every pad / via keeps a ring of its own net (where two rings overlap the
        # pads are too close for either; leave those cells to the split below).
        rings = np.zeros((H, W), int)
        ring_owner = np.full((H, W), -1)
        for i, n in enumerate(nets):
            m = discs(pads[n], shrink + ring) & ~srcs
            rings += m
            ring_owner[m] = i
        m = rings == 1
        srcs |= m
        owner[m] = ring_owner[m]

        # Nearest source measured around the other nets' pads and vias, so a region
        # does not reach across a row of them through gaps copper cannot fill.
        _, (ir, ic) = ndimage.distance_transform_edt(~srcs, return_indices=True)
        label = owner[ir, ic]
        g = grid_graph((inside & ~core) | srcs, np.ones((H, W)))
        gdist, _, nearest = dijkstra(g, directed=False, indices=np.flatnonzero(srcs),
                                     min_only=True, return_predecessors=True)
        reached = nearest >= 0
        label.flat[reached] = owner.flat[nearest[reached]]
        if trace and not width_first:
            trace("split", {"nets": nets, "srcs": srcs, "label": label.copy(),
                            "dist": gdist.reshape(H, W), "inside": inside})

        cells = {}
        for i, n in enumerate(nets):
            m = label == i
            boxes = []
            for r in range(H):
                run = np.flatnonzero(np.diff(np.r_[0, m[r].astype(np.int8), 0]))
                for a, b in zip(run[::2], run[1::2]):
                    boxes.append(box(x0 + a * res, y0 + r * res, x0 + b * res, y0 + (r + 1) * res))
            cells[n] = unary_union(boxes)
        zones = tidy(cells, usable, gap, keep, holes, min_neck,
                     [16 * res, 12 * res, 8 * res, 4 * res, 2 * res] if pretty else [], whole=width_first,
                     clear=clear)
        if trace and not width_first:
            trace("tidy", {"raw": {n: c.intersection(usable) for n, c in cells.items()}, "regions": zones})
        return zones

    def worst(zones, lines):
        return _worst(zones, lines, nets, seeds, holes, clear)

    def judge(zones):
        """(zones, warnings, score, copper left out) of a split. If it has
        necks, it is also looked at without the copper that hangs on a neck
        and holds no via of its net (_without_dead_ends), and the better of
        the two counts."""
        lines = []
        check(zones, seeds, min_neck, lines, holes, gap, clear=clear)
        score = worst(zones, lines)
        cut = _without_dead_ends(zones, seeds, holes, clear, min_neck) if score[2] and DEAD_ENDS else None
        if cut:
            lines2 = []
            check(cut[0], seeds, min_neck, lines2, holes, gap, clear=clear)
            if worst(cut[0], lines2) < score:
                return cut[0], lines2, worst(cut[0], lines2), cut[1]
        return zones, lines, score, None

    regions = grow(False, spines, failed)
    first = []
    if retry and not check(regions, seeds, min_neck, first, holes, gap, clear=clear):
        # Two more attempts, each kept only if it checks out better than what
        # there is: the same paths with the zones grown width first, then the
        # paths routed again with a wider berth and grown width first. Routing
        # again takes as long as the first time, so on a large board (orders x
        # vias x grid cells; roughly half a minute of routing) only the order
        # found the first time is routed again. A size, not a time, so that a
        # board gives the same result on every machine.
        try:
            start = best_so_far = worst(regions, first)
        except Exception:                                # cannot compare: the usual split stands
            start = None
        note = left = None
        looked = [(regions, failed, None, start)]        # every split looked at: zones, trapped vias, what it is, score
        for wide in ((False, True) if start is not None else ()):
            try:
                if not wide:
                    sp2, failed2 = spines, failed
                elif len(orders) * len(seeds) * H * W <= 60e6:
                    sp2, failed2 = route(wide=True)[1:]
                else:
                    sp2, failed2 = attempt(order, wide=True)[:2]
                again, lines = grow(True, sp2, failed2), []
                check(again, seeds, min_neck, lines, holes, gap, clear=clear)
                score = worst(again, lines)
            except Exception:                            # what there is stands
                continue
            if trace:
                trace("retry", {"wide": wide, "spines": sp2, "regions": again, "warnings": lines})
            text = ("paths routed again with a wider berth, zones grown width first" if wide
                    else "zones grown width first")
            looked.append((again, failed2, text, score))
            if score < best_so_far:
                regions, failed, best_so_far, note = again, failed2, score, text
            if best_so_far == (0, 0, 0):
                break
        # Still not clean: other routing orders of the nets. route() chose its
        # order by the paths alone (fewest trapped vias, then the shortest
        # paths), but which order gives the best zones only shows once the
        # zones exist: another order passes the nets through the contested
        # places the other way round. Up to MORE_ORDERS orders whose paths
        # differ from what was tried, the best-looking first, each with the
        # zones grown width first; kept only if better, like the attempts above.
        if start is not None and best_so_far != (0, 0, 0) and len(orders) > 1 and len(seeds) * H * W <= 20e6:
            def same(sp):
                return b"".join(np.packbits(sp[n]).tobytes() for n in nets)
            known = {same(spines)}
            later = [(o, r) for _, o, r in sorted(routed, key=lambda t: t[0]) if o != order]
            later += [(o, None) for o in orders if o != order and all(o != q for q, _ in later)]
            tried = 0
            for o, r in later:
                if tried == MORE_ORDERS or best_so_far == (0, 0, 0):
                    break
                try:
                    sp2, failed2 = (r or attempt(o))[:2]
                    if same(sp2) in known:
                        continue
                    known.add(same(sp2))
                    tried += 1
                    for wide in (False, True):
                        if wide:
                            sp2, failed2 = attempt(o, wide=True)[:2]
                            if same(sp2) in known:
                                continue
                            known.add(same(sp2))
                        again, lines = grow(True, sp2, failed2), []
                        check(again, seeds, min_neck, lines, holes, gap, clear=clear)
                        score = worst(again, lines)
                        if trace:
                            trace("retry", {"wide": wide, "order": o, "spines": sp2, "regions": again,
                                            "warnings": lines})
                        text = (f"paths routed in another order of the nets ({' -> '.join(o)})"
                                + (" with a wider berth" if wide else "") + ", zones grown width first")
                        looked.append((again, failed2, text, score))
                        if score < best_so_far:
                            regions, failed, best_so_far, note = again, failed2, score, text
                        if best_so_far == (0, 0, 0):
                            break
                except Exception:                        # what there is stands
                    continue
        # What follows was added after 0.9.0 and comes last, so that a board
        # the attempts above solve comes out exactly as before.
        # Still not clean: a neck often leads only to a pocket of copper that
        # holds no via of its net (behind a row of foreign pins, say). Every
        # split looked at so far is tried without such dead ends
        # (_without_dead_ends); kept only if better.
        if start is not None and best_so_far != (0, 0, 0) and DEAD_ENDS and min_neck:
            for zones, failed2, text, score in looked:
                if not score[2] or best_so_far == (0, 0, 0):
                    continue
                try:
                    cut = _without_dead_ends(zones, seeds, holes, clear, min_neck)
                    if cut:
                        lines = []
                        check(cut[0], seeds, min_neck, lines, holes, gap, clear=clear)
                        if worst(cut[0], lines) < best_so_far:
                            regions, failed, best_so_far, note, left = cut[0], failed2, worst(cut[0], lines), text, cut[1]
                except Exception:                        # what there is stands
                    continue
        # Still not clean: every attempt so far routed the nets one after the
        # other, and whichever net goes first takes its way without regard for
        # the ones that follow. Last, the nets settle their paths among
        # themselves (negotiate() above); the paths are then routed for good in
        # the order found at the start, each net leaving room where a later
        # one settled. Kept only if better, like the attempts above.
        if (start is not None and best_so_far != (0, 0, 0) and NEGOTIATE and len(nets) > 1
                and len(seeds) * H * W <= 20e6):
            try:
                plan = negotiate(NEGOTIATE)[0]
                for o in (order, order[::-1]):
                    sp2, failed2 = attempt(o, wide=True, plan=plan)[:2]
                    again, lines, score, cut = judge(grow(True, sp2, failed2))
                    if trace:
                        trace("retry", {"wide": True, "order": o, "plan": plan, "spines": sp2, "regions": again,
                                        "warnings": lines})
                    if score < best_so_far:
                        regions, failed, best_so_far, left = again, failed2, score, cut
                        note = "paths settled among the nets, zones grown width first"
                    if best_so_far == (0, 0, 0):
                        break
            except Exception:                            # what there is stands
                pass
        if note:
            log.append(f"{note} ({sum(start[1:])} warning(s) with the usual halfway borders)")
        if left:
            log.append(_left_out_line(left) + ("" if note else f" ({sum(start[1:])} warning(s) with it)"))
            if info is not None:
                info["left_out"] = left

    for n, (r, c) in failed:
        p = Point(cx[c], cy[r])
        parts = _parts(regions[n])                       # none if all of the net's room is keepout
        main = max(parts, key=lambda q: q.area).buffer(-0.6) if parts else None
        msg = f"! {n}: via at ({p.x:.2f}, {p.y:.2f}) is trapped by other nets"
        if main is not None and not main.is_empty:
            q = nearest_points(main, p)[0]
            msg += f" -> move it to ~({q.x:.2f}, {q.y:.2f}) ({p.distance(q):.1f} mm fanout)"
        log.append(msg)
    return regions


def _worst(zones, lines, nets, seeds, holes, clear):
    """How bad a split is: (vias and pads not on the main piece of their
    net's copper, warnings that break a zone, thin necks). Smaller is better."""
    loose = 0
    for n in nets:
        pieces = simulate_fill(zones[n], n, holes, clear, seeds=seeds) if holes else _parts(zones[n])
        on = defaultdict(int)
        for x, y, m in seeds:
            if m == n and pieces:
                p = Point(x, y)
                i = min(range(len(pieces)), key=lambda i: pieces[i].distance(p))
                if pieces[i].distance(p) <= _seed_reach(x, y, n, holes, 0.5):
                    on[i] += 1
        loose += sum(m == n for *_, m in seeds) - max(on.values(), default=0)
    bad = [l for l in lines if l.startswith("!")]
    return loose, sum("neck" not in l for l in bad), sum("neck" in l for l in bad)


# =============================================================================
# 3c. Clean outlines: smooth borders with 0 / 45 / 90 degree edges
# =============================================================================
# The grid gives staircase borders. Neighbouring regions share their borders
# (a polygon coverage), so they are simplified together (shapely's
# coverage_simplify keeps shared borders identical) and every segment is then
# bent into a straight + 45-degree pair, like a hand-drawn plane. Each
# simplification level is only used if it keeps every pad ring, the gap
# between zones and the connectivity at least as good as the raw grid.
def _octilinear_ring(coords):
    out = [coords[0]]
    for a, b in zip(coords[:-1], coords[1:]):
        dx, dy = abs(b[0] - a[0]), abs(b[1] - a[1])
        if dx > 1e-6 and dy > 1e-6 and abs(dx - dy) > 1e-6:
            # Bend from the lexicographically smaller end, so both zones that
            # share this segment get the same corner.
            p, q = (a, b) if a < b else (b, a)
            d = min(dx, dy)
            out.append((p[0] + math.copysign(d, q[0] - p[0]), p[1] + math.copysign(d, q[1] - p[1])))
        out.append(b)
    return out


def _polygons(geom):
    return unary_union([g for g in getattr(geom, "geoms", [geom]) if g.geom_type in ("Polygon", "MultiPolygon")])


def _octilinear(geom):
    from shapely import make_valid
    return _polygons(make_valid(unary_union([
        Polygon(_octilinear_ring(list(p.exterior.coords)),
                [_octilinear_ring(list(i.coords)) for i in p.interiors]) for p in _parts(geom)])))


def _defects(regions, keep, holes, gap, min_neck, clear=None):
    """Count what makes a split worse: islands, pad rings not covered, zones over
    another net's pad, zones closer than the gap, thin necks."""
    n = 0
    clear = gap / 2 if clear is None else clear
    for net, r in regions.items():
        parts = _parts(r)
        n += len(parts) - 1
        n += sum(not r.contains(k) for k in keep.get(net, []))
        n += sum(1 for h in holes if h.net in regions and h.net != net
                 and r.intersects(h.shape.buffer(gap / 2)))
        if min_neck:
            copper = unary_union(simulate_fill(r, net, holes, clear)) if holes else r
            n += len(_parts(copper.buffer(-min_neck / 2).buffer(min_neck / 2))) > len(_parts(copper))
    nets = sorted(regions)
    n += sum(regions[a].distance(regions[b]) < gap * 0.9
             for i, a in enumerate(nets) for b in nets[i + 1:])
    return n


def _octagon(p, r):
    """Octagon around p with 0 / 45 / 90 degree edges, enclosing the circle of radius r."""
    R = r / math.cos(math.pi / 8)
    return Polygon([(p.x + R * math.cos(a), p.y + R * math.sin(a))
                    for a in (math.pi / 8 + k * math.pi / 4 for k in range(8))])


def _bad_spots(regions, keep, holes, gap):
    """Pads whose ring a zone border cuts, and other nets' pads a zone covers."""
    spots = [k.centroid for net, rings in keep.items() for k in rings if not regions[net].contains(k)]
    spots += [Point(h.x, h.y) for net, r in regions.items() for h in holes
              if h.net in regions and h.net != net and r.intersects(h.shape.buffer(gap / 2))]
    return spots


def _clean_cover(cover, keep, zone=None, thin=0.4):
    """Hand pieces of a partition that hold none of their net's pads, and (within
    `zone`) spikes thinner than 2*thin, to the neighbour they share the longest
    border with. Such slivers appear where smooth and exact borders meet."""
    out, loose = {}, []
    for n, g in cover.items():
        rings = keep.get(n, [])
        if zone is not None and not zone.is_empty:
            body = g.buffer(-thin, join_style=2).buffer(thin, join_style=2)
            spikes = g.intersection(zone).difference(body)
            g = _polygons(g.difference(spikes))
            loose += [(p, n) for p in _parts(_polygons(spikes)) if p.area > 1e-6]
        good = [p for p in _parts(g) if any(p.intersects(k) for k in rings)]
        loose += [(p, None) for p in _parts(g) if not any(p.intersects(k) for k in rings)]
        out[n] = unary_union(good) if good else Polygon()
    for q, was in sorted(loose, key=lambda t: t[0].area):
        edge = q.exterior.buffer(1e-3)
        touch = {n: edge.intersection(out[n]).area for n in out if n != was}
        best = max(touch, key=touch.get, default=None)
        if best is not None and touch[best] > 0:
            out[best] = _polygons(out[best].union(q.buffer(1e-6, join_style=2)))
        elif was is not None:
            out[was] = _polygons(out[was].union(q.buffer(1e-6, join_style=2)))
    # Close zero-width slits where two borders met (they would open up when
    # the zone is shrunk by half the gap).
    return {n: _polygons(g.buffer(0.01, join_style=2).buffer(-0.01, join_style=2)) for n, g in out.items()}


def tidy(cells, usable, gap, keep, holes=(), min_neck=1.0, tolerances=(), patch=3.0, whole=False,
         clear=None):
    """Zones from grid regions: smoothed and octilinear where that does no harm.
    Around pads where the smooth border would be worse, the exact grid border
    is kept (within `patch` mm); both are partitions, so the gap stays intact.
    whole=True: a smoothed outline is also refused if it has more pieces than
    the exact one."""
    def shrink(polys):
        return {n: _polygons(g.intersection(usable).buffer(-gap / 2, join_style=2))
                for n, g in polys.items()}

    nets = list(cells)
    exact = {n: cells[n].simplify(0.01) for n in nets}
    raw = shrink(exact)
    if not tolerances:
        return raw
    try:
        from shapely import coverage_simplify
    except ImportError:  # shapely < 2.1
        return raw
    limit = _defects(raw, keep, holes, gap, min_neck, clear)
    pieces = sum(len(_parts(g)) for g in raw.values())
    for tol in tolerances:
        try:
            # A net that got no room at all has an empty cell of no polygon
            # type, which coverage_simplify refuses: pass it as an empty polygon.
            simple = coverage_simplify([cells[n] if not cells[n].is_empty else Polygon() for n in nets],
                                       tolerance=tol, simplify_boundary=False)
            cover = {n: _octilinear(g) for n, g in zip(nets, simple)}
            area = Polygon()
            for _ in range(3):
                cover = _clean_cover(cover, keep)
                cand = shrink(cover)
                spots = [p for p in _bad_spots(cand, keep, holes, gap) if not area.contains(p)]
                if not spots:
                    break
                area = area.union(unary_union([_octagon(p, patch) for p in spots]))
                cover = {n: _polygons(cover[n].difference(area).union(exact[n].intersection(area)))
                         for n in nets}
            cand = shrink(_clean_cover(cover, keep, area.buffer(1.0)))
            if _defects(cand, keep, holes, gap, min_neck, clear) <= limit and (
                    not whole or sum(len(_parts(g)) for g in cand.values()) <= pieces):
                return cand
        except GEOSException:
            # A smoothed outline can come out degenerate (typically around a
            # trapped via) and fail inside GEOS. Then this level is not used;
            # the exact grid outline below is always available.
            continue
    return raw


# =============================================================================
# 4. Checks and output
# =============================================================================
_FOREIGN = {}        # (net, clearance) -> (the holes, their union): what _foreign() worked out last


def _foreign(holes, net, clear):
    """What a zone of `net` keeps clear of: every other net's via, pad and
    hole, grown by its clearance, as one shape. It is the same for every
    split of a board that is looked at, and working it out is most of the
    time of a check on a board with many pads, so the last few are kept.
    The holes themselves are kept with it and compared one by one, so a
    shape is only ever used again for the very same holes."""
    key = (net, clear)
    hit = _FOREIGN.get(key)
    if hit is not None and len(hit[0]) == len(holes) and all(a is b for a, b in zip(hit[0], holes)):
        return hit[1]
    shape = unary_union([h.shape.buffer(clear + h.more) for h in holes if h.net != net])
    _FOREIGN.pop(key, None)
    while len(_FOREIGN) >= 16:
        _FOREIGN.pop(next(iter(_FOREIGN)))
    _FOREIGN[key] = (tuple(holes), shape)
    return shape


def simulate_fill(region, net, holes, clear, thermal_gap=0.5, seeds=()):
    """Roughly what KiCad fills: the zone minus clearance around every other
    net's via / pad / hole, without islands that touch none of the net's pads.
    Seeds without a hole (SMD stand-ins for vias still to be placed) count as pads."""
    foreign = _foreign(holes, net, clear)
    fill = region.difference(foreign) if not foreign.is_empty else region
    pads = [h.shape.buffer(thermal_gap + 0.1) for h in holes if h.net == net]
    pads += [Point(x, y).buffer(0.3 + thermal_gap + 0.1) for x, y, n in seeds if n == net]
    return [p for p in _parts(fill) if any(p.intersects(q) for q in pads)] if pads else _parts(fill)


def check(regions, seeds, min_neck, log, holes=(), gap=0.5, thermal_gap=0.5, clear=None):
    """clear: what the fill keeps from other nets' pads and vias (half the gap
    if not given). Whether a zone runs over another net's pad is a matter of
    its outline, which keeps half the gap whatever the fill does."""
    ok = True
    clear = gap / 2 if clear is None else clear
    for net, r in sorted(regions.items()):
        parts = _parts(r)
        if not parts and any(n == net for *_, n in seeds):
            # Nothing to measure (the distance to empty copper is not a
            # number), so say it: typically the vias lie outside the outline
            # read from Edge.Cuts, or in a keepout.
            ok = False
            log.append(f"! {net}: got no zone at all; are its pads/vias inside the board outline (Edge.Cuts)?")
            continue
        if len(parts) > 1:
            ok = False
            log.append(f"! {net}: split into {len(parts)} islands on this layer")
        copper = r
        if holes:
            for h in holes:
                if h.net in regions and h.net != net and r.intersects(h.shape.buffer(gap / 2)):
                    ok = False
                    log.append(f"! {net}: zone runs over a {h.net} pad/via at ({h.x:.2f}, {h.y:.2f})")
            filled = simulate_fill(r, net, holes, clear, thermal_gap, seeds)
            copper = unary_union(filled)
            if len(filled) > len(parts):
                ok = False
                log.append(f"! {net}: other nets' pads/vias cut the copper into {len(filled)} pieces"
                           " (e.g. no room between header pins)")
            for x, y, n in seeds:
                if n == net and copper.distance(Point(x, y)) > _seed_reach(x, y, net, holes, thermal_gap):
                    ok = False
                    log.append(f"! {net}: pad/via at ({x:.2f}, {y:.2f}) is not connected to its zone")
        if min_neck and not copper.is_empty:
            opened = copper.buffer(-min_neck / 2).buffer(min_neck / 2)
            if len(_parts(opened)) > len(_parts(copper)):
                ok = False
                log.append(f"! {net}: has a neck narrower than {min_neck} mm")
    if ok:
        log.append("OK: one connected zone per net, no thin necks")
    return ok


def _harmless_necks(regions, seeds, min_neck, lines, holes, gap, clear=None, thermal_gap=0.5):
    """The lines of check(), where a neck that separates none of its net's
    pads and vias is a note instead of a warning.

    check() reports a neck wherever a zone gets thinner than min_neck. Often
    the copper behind it is only a pocket without a via of the net, between
    the pins of a connector for example, and _without_dead_ends() cannot cut
    it out, because zones are written without holes. If all pads and vias of
    the net hang on one piece of copper that is min_neck wide everywhere
    (_joined_at_width, the measure prove_impossible and check_currents use),
    no current has to pass the neck.

    Only the report changes. The attempts that look for a better split are
    judged by check() as before, so the zones do not depend on this."""
    clear, out, spared = gap / 2 if clear is None else clear, [], False
    for line in lines:
        net = line[2:].rsplit(": has a neck narrower than", 1)
        if line.startswith("! ") and len(net) == 2 and net[0] in regions:
            net = net[0]
            copper = unary_union(simulate_fill(regions[net], net, holes, clear, thermal_gap, seeds))
            pads = [(Point(x, y), _seed_reach(x, y, net, holes, thermal_gap)) for x, y, n in seeds if n == net]
            if _joined_at_width(copper, pads, min_neck):
                line = (f"{net}: narrower than {min_neck} mm in places, but only towards copper without a via "
                        f"or pad of {net}; all of them are joined at {min_neck} mm")
                spared = True
        out.append(line)
    if spared and not any(l.startswith("!") for l in out):
        out.append(f"OK: one connected zone per net, every via and pad joined at {min_neck} mm")
    return out


def _left_out_line(left):
    return ("copper that hangs on a neck and holds no via of its net is left out: "
            + ", ".join(f"{n} {a:.1f} mm2" for n, a in sorted(left.items())))


def _without_dead_ends(regions, seeds, holes, clear, min_neck, thermal_gap=0.5):
    """The zones without copper that hangs on a neck and holds no pad or via
    of its net: a pocket behind a row of foreign pins, say. Such copper
    carries no current, and the neck that leads to it is no bottleneck. It is
    cut out of the zone and the area stays empty. Returns (zones, {net: mm2
    left out}), or None if there is nothing of the kind. A pocket in the
    middle of a zone stays, because a zone is written without holes."""
    out, gone = dict(regions), {}
    for net, r in regions.items():
        if r.is_empty:
            continue
        copper = unary_union(simulate_fill(r, net, holes, clear, thermal_gap, seeds)) if holes else r
        wide = [p for p in _parts(copper.buffer(-min_neck / 2).buffer(min_neck / 2)) if p.area > 1e-6]
        if len(wide) < 2:
            continue
        pads = [(Point(x, y), _seed_reach(x, y, net, holes, thermal_gap)) for x, y, n in seeds if n == net]
        holds = [any(p.distance(q) <= reach + 1.0 for q, reach in pads) for p in wide]
        dead = [p for p, h in zip(wide, holds) if not h]
        if not dead or len(dead) == len(wide):
            continue
        live = [p for p, h in zip(wide, holds) if h]
        tree, spare = STRtree(live), {}
        thin = [t for t in _parts(copper.difference(unary_union(wide).buffer(1e-3))) if t.area > 1e-6]

        def leads_nowhere(i):
            """Does thin piece i touch at most one live piece, and no pad? Asked
            once per piece, and only of the live pieces next to it."""
            if i not in spare:
                grown = thin[i].buffer(0.01)
                beside = unary_union([live[j] for j in sorted(tree.query(grown))])
                spare[i] = (len(_parts(beside.intersection(grown))) <= 1
                            and not any(thin[i].distance(q) <= reach for q, reach in pads))
            return spare[i]

        for pocket in sorted(dead, key=lambda p: p.area):
            near = pocket.buffer(0.01)
            # with it go the thin pieces that lead to it and to nothing else
            neck = [t for i, t in enumerate(thin) if t.intersects(near) and leads_nowhere(i)]
            new = _polygons(out[net].difference(unary_union([pocket] + neck).buffer(0.02)))
            if sum(len(p.interiors) for p in _parts(new)) > sum(len(p.interiors) for p in _parts(out[net])):
                continue                                 # would need a hole in the zone
            gone[net] = gone.get(net, 0.0) + pocket.area
            out[net] = new
    return (out, gone) if gone else None


def _seed_reach(x, y, net, holes, thermal_gap):
    """How far zone copper may be from a seed centre and still connect via spokes."""
    p = Point(x, y)
    pad = next((h for h in holes if h.net == net and h.shape.contains(p)), None)
    return (pad.r if pad else 0.3) + thermal_gap + 0.05


# =============================================================================
# 4b. Current capacity (optional): is each zone wide enough for its current?
# =============================================================================
# Only a check: it does not change the zones. For every net with a current,
# the width a trace needs for it comes from IPC-2221, and the zone is tested
# for it: all of the net's vias and pads have to hang on one piece of copper
# that is at least that wide. Thinner copper counts as the last millimetre to
# a via, never as the connection between two wide pieces. A plane spreads heat
# better than the single trace IPC-2221 describes, so the width is on the safe
# side.
def width_for_current(amps, copper_um=35.0, temp_rise=10.0, inner=True):
    """Trace width [mm] for `amps` at `temp_rise` [K] over ambient, after
    IPC-2221: I = k * dT^0.44 * A^0.725 with the cross-section A in mil^2,
    k = 0.024 on inner layers and 0.048 on outer ones."""
    area = (amps / ((0.024 if inner else 0.048) * temp_rise ** 0.44)) ** (1 / 0.725)   # mil^2
    return area / (copper_um / 25.4) * 0.0254


def copper_thickness(board, layer):
    """Copper thickness of `layer` [um] from the board's stackup; None if the
    file does not give one."""
    stackup = child(child(board, "setup") or [], "stackup") or []
    for entry in children(stackup, "layer"):
        if len(entry) > 1 and entry[1] == layer and child(entry, "thickness"):
            return float(child(entry, "thickness")[1]) * 1000
    return None


def parse_currents(items) -> dict:
    """{net: amps} from "NET=AMPS" strings (or one string with commas / blanks
    between them). Raises ValueError with a message for the user."""
    if isinstance(items, str):
        items = items.replace(",", " ").split()
    out = {}
    for item in items or []:
        net, sep, amps = item.rpartition("=")
        try:
            out[net.strip()] = float(amps)
        except ValueError:
            sep = ""
        if not sep or not net.strip() or not out.get(net.strip(), 0) > 0:
            raise ValueError(f"Current '{item}': write NET=AMPS with a current above 0, e.g. +5V=2.5")
    return out


def _joined_at_width(copper, pads, w, stub=1.0):
    """Do all pads [(point, reach)] hang on one piece of `copper` that is at
    least w wide? A pad may sit on thinner copper if a wide piece begins
    within `stub` mm of it. (With a fixed stub the answer can only turn from
    yes to no as w grows, which the search in check_currents relies on.)"""
    core = [c for c in _parts(copper.buffer(-w / 2).buffer(w / 2)) if c.area > 1e-6]
    common = None
    for p, reach in pads:
        on = {i for i, c in enumerate(core) if c.distance(p) <= reach + stub}
        common = on if common is None else common & on
        if not common:
            return False
    return True


def check_currents(regions, seeds, currents, log, holes=(), gap=0.5, thermal_gap=0.5,
                   copper_um=35.0, temp_rise=10.0, inner=True, clear=None) -> dict:
    """{net: {amps, needs_mm, narrowest_mm, ok}} for the nets in `currents`,
    with one log line each ("! ..." where the zone is too narrow).
    narrowest_mm is None where the zone is wide enough."""
    basis = f"IPC-2221: {'inner' if inner else 'outer'} layer, {copper_um:g} um copper, {temp_rise:g} K rise"
    out = {}
    clear = gap / 2 if clear is None else clear
    for net, amps in currents.items():
        need = width_for_current(amps, copper_um, temp_rise, inner)
        r = regions[net]
        copper = unary_union(simulate_fill(r, net, holes, clear, thermal_gap, seeds)) if holes else r
        pads = [(Point(x, y), _seed_reach(x, y, net, holes, thermal_gap)) for x, y, n in seeds if n == net]
        narrow = None
        if not _joined_at_width(copper, pads, need):
            lo, hi = 0.0, need                           # widest width that still joins all pads
            for _ in range(8):
                mid = (lo + hi) / 2
                lo, hi = (mid, hi) if _joined_at_width(copper, pads, mid) else (lo, mid)
            narrow = round(lo, 2)
        out[net] = {"amps": amps, "needs_mm": round(need, 2), "narrowest_mm": narrow, "ok": narrow is None}
        if narrow is None:
            log.append(f"{net}: {amps:g} A needs {need:.2f} mm ({basis}); the zone is at least that wide "
                       "between its vias")
        elif narrow > 0:
            log.append(f"! {net}: {amps:g} A needs {need:.2f} mm ({basis}), but between its vias the zone "
                       f"narrows to about {narrow:.2f} mm")
        else:
            log.append(f"! {net}: {amps:g} A needs {need:.2f} mm ({basis}), but its vias are not on one "
                       "piece of copper")
    return out


# =============================================================================
# 4c. What no split can do
# =============================================================================
# Whether a split exists is NP-hard to decide (proof/), so in general the tool
# cannot tell whether a failure is its own or the board's. One case is easy,
# and common: a net that cannot be joined at the minimum width even with the
# whole layer to itself, because other nets' pads and vias, keepout areas or
# the board edge leave too little room on the way to one of its vias. Then no
# split can do it either, and the tool says so. Only a message: the zones do
# not change.
_THIN = 0.001                 # mm by which a clearance outline may be cut short when thinned out


def _room(net, outline, holes, gap, edge, keepouts=(), clear=None):
    """Where copper of `net` can be at all: the board without the edge
    clearance and the keepout areas, minus the clearance around every pad,
    via and hole of another net. Generous on purpose (no gap to other zones,
    no clearance to keepouts; a zone the tool draws is smaller), so that what
    does not fit here fits in no split. A pad that the tool otherwise treats
    as its bounding box counts with the copper that is there for certain
    (Hole.core). The clearance outlines are thinned out to a few corners
    each, which keeps them inside the true ones (they are convex) and the
    test fast on boards with a thousand vias."""
    room = outline.buffer(-edge) if edge else outline
    if keepouts:
        room = room.difference(unary_union(list(keepouts)))
    foreign = [(h.shape if h.core is None else h.core).buffer((gap / 2 if clear is None else clear) + h.more)
               .simplify(_THIN)
               for h in holes if h.net != net]
    if foreign:
        room = room.difference(unary_union(foreign))
    return _polygons(room)


def _joined_alone(room, pads, w, stub=1.0, exact=False):
    """(pads not joined, centre areas) for the piece of `room` at least w wide
    that joins the most of the pads [(point, reach)]. The piece is given by
    where the centre of a disc of diameter w can be: one or more areas, None
    if nothing is that wide. As in _joined_at_width a pad may sit on thinner
    copper if the wide piece begins within `stub` mm of it; here that thinner
    copper also has to exist. w = 0 asks whether copper of any width connects
    the pads.
    exact=False measures width as check() does (what is left after opening
    by a disc of diameter w, in one piece): centre areas less than w apart
    count as one piece. exact=True is stricter: a disc of diameter w has to
    get through, so every centre area is a piece of its own."""
    from shapely import STRtree
    points = [p for p, _ in pads]
    whole = _parts(room)
    if not whole:
        return points, None
    wtree = STRtree(whole)
    near_piece = [set() for _ in pads]                   # parts of the room within reach of each pad
    for j, i in zip(*wtree.query(points, predicate="dwithin", distance=[r for _, r in pads])):
        near_piece[j].add(i)
    if w <= 0:
        hits = defaultdict(int)
        for part in near_piece:
            for i in part:
                hits[i] += 1
        if not hits:
            return points, None
        best = max(sorted(hits), key=hits.get)
        return [p for p, part in zip(points, near_piece) if best not in part], [whole[best]]
    centres = [e for e in _parts(room.buffer(-w / 2, quad_segs=8)) if e.area > 0]
    if not centres:
        return points, None
    ctree = STRtree(centres)
    group = list(range(len(centres)))
    if not exact:
        def root(i):
            while group[i] != i:
                group[i] = group[group[i]]
                i = group[i]
            return i
        for i, k in zip(*ctree.query(centres, predicate="dwithin", distance=w)):
            group[root(i)] = root(k)
        group = [root(i) for i in range(len(centres))]
    inner = [e.representative_point() for e in centres]
    piece_of = {}
    for i, k in zip(*wtree.query(inner, predicate="within")):
        piece_of[i] = k
    hits = defaultdict(set)
    for j, i in zip(*ctree.query(points, predicate="dwithin", distance=[r + stub + w / 2 + 0.01 for _, r in pads])):
        if piece_of.get(i) in near_piece[j]:
            hits[group[i]].add(j)
    if not hits:
        return points, None
    best = max(sorted(hits), key=lambda g: len(hits[g]))
    return ([p for j, p in enumerate(points) if j not in hits[best]],
            [e for e, g in zip(centres, group) if g == best])


def prove_impossible(nets, seeds, outline, holes, gap=0.5, edge=0.5, min_neck=1.0, keepouts=(),
                     thermal_gap=0.5, tol=0.02, clear=None):
    """For each of `nets` that cannot be joined at min_neck even with all
    other zones gone: {net, widest_mm, vias, near}. vias are the ones cut off
    at min_neck, widest_mm is the widest copper that still reaches all of the
    net's pads and vias (0: some via cannot be reached by copper at all), and
    near is where it gets too narrow for more (None if unknown).

    A proof within the tool's model of the board: the outline, the edge
    clearance, and `clear` (half the gap if not given) around other nets'
    pads, vias and holes.
    It errs on the side of "possible": the room for the net is taken too
    large rather than too small, width is measured as leniently as check()
    does, the last millimetre to a via may be thinner (as in the current
    check), and the width is tested `tol` below min_neck, so a board at the
    limit is left undecided. Tracks and other zones on the layer are not
    looked at. widest_mm is the width of the passage itself: the widest disc
    that gets through to every pad."""
    out = []
    for net in nets:
        pads = [(Point(x, y), _seed_reach(x, y, net, holes, thermal_gap)) for x, y, n in seeds if n == net]
        if len(pads) < 2:
            continue
        room = _room(net, outline, holes, gap, edge, keepouts, clear)
        off = _joined_alone(room, pads, min_neck - tol)[0]
        if not off:
            continue
        near, lo = None, 0.0
        if not _joined_alone(room, pads, 0)[0]:
            hi = min_neck - tol
            for _ in range(7):                            # all pads join at lo, not at hi
                mid = (lo + hi) / 2
                lo, hi = (lo, mid) if _joined_alone(room, pads, mid, 0.0, True)[0] else (mid, hi)
            cut, centre = _joined_alone(room, pads, hi, 0.0, True)
            if centre and cut:
                # the piece that just came off: the narrow spot is where it was attached
                rest = [e for e in _parts(room.buffer(-hi / 2, quad_segs=8)) if e.area > 0 and not e.equals(centre[0])]
                other = min(rest, key=lambda e: e.distance(cut[0]), default=None)
                if other is not None and other.distance(centre[0]) < 2 * min_neck:
                    a, b = nearest_points(centre[0], other)
                    near = (round((a.x + b.x) / 2, 2), round((a.y + b.y) / 2, 2))
        out.append({"net": net, "widest_mm": round(lo, 2),
                    "vias": [(round(p.x, 2), round(p.y, 2)) for p in off], "near": near})
    return out


def _impossible_lines(found, min_neck, gap, clear=None, asked=None, more=False):
    """asked: the clearance the design rules ask for, if known. more: some
    pads are kept clear by more, because their net class asks for it."""
    lines = []
    clear = gap / 2 if clear is None else clear
    most = ", more where a net class asks for it" if more else ""
    if asked and clear <= asked + 1e-9:
        less = ""                                        # the rules allow no less
    elif asked:
        less = f", or use less clearance (the design rules allow {asked:g} mm)"
    else:
        less = None
    for f in found:
        (x, y), more = f["vias"][0], len(f["vias"]) - 1
        which = f"the via/pad at ({x:.2f}, {y:.2f})" + (f" (and {more} more)" if more else "")
        if f["widest_mm"] <= 0:
            lines.append(f"{f['net']}: no split can connect {which} on this layer: with {clear:g} mm of clearance "
                         f"to other nets' pads and vias{most}, no copper gets to it. "
                         + ("Move it, or use a smaller gap if the design rules allow." if less is None
                            else f"Move it{less}."))
        else:
            where = f", narrowest near ({f['near'][0]:.2f}, {f['near'][1]:.2f})" if f["near"] else ""
            lines.append(f"{f['net']}: no split can join {which} to the rest of {f['net']} with copper "
                         f"{min_neck:g} mm wide: past other nets' pads and vias (with {clear:g} mm of clearance{most}), "
                         f"keepouts and the board edge only {f['widest_mm']:.2f} mm fits{where}. "
                         + ("Move it, accept a neck there, or use a smaller gap if the design rules allow."
                            if less is None else f"Move it or accept a neck there{less}."))
    return lines


def strip_old_zones(text, layer, nets):
    """Remove existing zones of `nets` on `layer` (returns new text, count)."""
    out, i, removed = [], 0, 0
    for m in re.finditer(r"\(zone\b", text):
        if m.start() < i:
            continue
        depth, j = 0, m.start()
        while True:
            ch = text[j]
            if ch == '"':
                j = text.index('"', j + 1)
            elif ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    break
            j += 1
        z = parse_sexpr(text[m.start():j + 1])
        lay = child(z, "layer")
        if lay and lay[1] == layer and net_name(child(z, "net"), {}) in nets:
            out.append(text[i:m.start()])
            i = j + 1
            removed += 1
    out.append(text[i:])
    return "".join(out), removed


def _zone_sexpr(poly, net, layer, table, gap, prio, clear=None):
    num = next((k for k, v in table.items() if v == net), None)
    net_tok = f'(net {num}) (net_name "{net}")' if num is not None else f'(net "{net}")'
    pts = " ".join(f"(xy {x:.4f} {y:.4f})" for x, y in list(poly.exterior.coords)[:-1])
    return (f'\t(zone {net_tok} (layer "{layer}") (uuid "{uuid.uuid4()}")\n'
            f'\t\t(name "splitplane_{net}") (priority {prio}) (hatch edge 0.5)\n'
            f'\t\t(connect_pads yes (clearance {gap / 2 if clear is None else clear:.3f}))\n'
            f'\t\t(min_thickness 0.25) (filled_areas_thickness no)\n'
            f'\t\t(fill (thermal_gap 0.5) (thermal_bridge_width 0.5))\n'
            f'\t\t(polygon (pts {pts}))\n\t)\n')


def zone_parts(regions):
    """[(polygon, net, priority)] to write as zones. Holes are not written;
    smaller zones get higher priority so that an island enclosed by a bigger
    zone always wins the fill."""
    parts = [(p, n) for n, r in regions.items() for p in _parts(r) if p.area > 0.01]
    parts.sort(key=lambda t: t[0].area, reverse=True)
    return [(p.simplify(0.05), n, k) for k, (p, n) in enumerate(parts)]


def insert_zones(text, regions, layer, table, gap, clear=None):
    zones = "".join(_zone_sexpr(p, n, layer, table, gap, k, clear) for p, n, k in zone_parts(regions))
    end = text.rstrip().rfind(")")
    return text[:end] + zones + ")\n"


FINER = (0.4, 0.3)    # grids of the last attempt, if a split on the given one has warnings (see compute)
SUGGEST_HINT = "which net to take off this layer for a split without warnings? The suggest option finds out (--suggest; takes longer)"


@dataclass
class Result:
    board_text: str
    regions: dict
    seeds: list
    outline: object
    layer: str
    ok: bool
    log: list = field(default_factory=list)
    holes: list = field(default_factory=list)
    params: dict = field(default_factory=dict)  # gap, edge, ... as used
    keepouts: list | None = None                 # None: keepouts not used
    currents: dict | None = None                 # None: no currents given (see check_currents)
    impossible: list = field(default_factory=list)   # what no split can do (see prove_impossible)
    left_out: dict = field(default_factory=dict)     # {net: mm2} of copper left out (see _without_dead_ends)
    without: list | None = None                  # nets to take off the layer for a split without warnings; None: not asked


def compute(text, layer, nets, gap=0.5, edge=0.5, min_neck=1.0, res=0.5,
            include_smd=False, plain=False, progress=None, smooth=True, keepouts=False,
            currents=None, copper_um=None, temp_rise=10.0, retry=True, clear=None, rules=None,
            suggest=False, finer=True) -> Result:
    """Partition only; result.board_text is None. Raises ValueError on unusable input.
    retry=False: never grow the zones a second time (see connected_partition).
    keepouts=True leaves the layer's copper-pour keepout areas free: they are
    cut out of the board outline before partitioning.
    currents={net: amps} also checks that each of those zones is wide enough
    for its current (see check_currents); the zones themselves do not change.
    copper_um: copper thickness of the layer, by default from the board's
    stackup, else 35.
    clear: the clearance the zones ask for to other nets' pads and vias (half
    the gap if not given); the zones are written with it.
    rules: the board's design rules as design_rules() returns them. KiCad
    fills a zone with the larger of the zone's clearance and the net classes'
    clearance, so with the rules known the check does the same: never less
    than the nets' own clearance, and more around pads of a class that asks
    for more. And if the split has warnings although the rules allow less
    clearance than the zones ask for, the same zones are checked with the
    clearance of the rules and written with it if that is better (not with
    retry=False).
    suggest=True: if the split has warnings and three or more nets share the
    layer, it is computed again without each of them in turn, and the nets
    whose removal leaves no warning are named (Result.without, and the log).
    The zones do not change; it takes one more split per net, on the given
    grid and without the finer one below.
    finer=True: if the split still has warnings after all other attempts, the
    whole split is made again on a finer grid (FINER, 0.4 then 0.3 mm) and
    kept if it is better; a split without warnings is never touched. Off with
    retry=False and plain=True, and when res is that fine already."""
    log = []
    nets = list(dict.fromkeys(nets))
    given = dict(gap=gap, edge=edge, min_neck=min_neck, res=res, include_smd=include_smd, plain=plain, smooth=smooth,
                 keepouts=keepouts, copper_um=copper_um, temp_rise=temp_rise, retry=retry, clear=clear, rules=rules)
    if len(nets) < 2:
        raise ValueError("Select at least two nets.")
    currents = dict(currents or {})
    unknown = [n for n in currents if n not in nets]
    if unknown:
        raise ValueError(f"A current is given for {', '.join(unknown)}, which is not among the nets to split.")
    if any(not a > 0 for a in currents.values()) or not temp_rise > 0 or (copper_um is not None and not copper_um > 0):
        raise ValueError("Currents, copper thickness and temperature rise have to be above 0.")
    board = parse_sexpr(text)
    if layer not in copper_layers(board):
        raise ValueError(f"Layer {layer} not in board ({', '.join(copper_layers(board))}).")
    seeds = collect_seeds(board, layer, set(nets), include_smd)
    counts = {n: sum(s[2] == n for s in seeds) for n in nets}
    log.append(f"{len(seeds)} seeds on {layer}: " + ", ".join(f"{n}={c}" for n, c in counts.items()))
    missing = [n for n, c in counts.items() if c == 0]
    if missing:
        hint = "" if include_smd else " (no vias yet? try 'use SMD pads as stand-in vias')"
        raise ValueError(f"No vias/THT pads found for: {', '.join(missing)}{hint}")
    outline = board_outline(board)
    holes = collect_holes(board, layer)
    asked = (rules or {}).get("gap")                     # the clearance the rules ask around the nets' copper
    if asked and asked > (gap / 2 if clear is None else clear) + 1e-9:
        log.append(f"design rules: the nets' clearance is {asked:g} mm, more than the "
                   f"{gap / 2 if clear is None else clear:g} mm the zones would ask for; KiCad fills with "
                   f"{asked:g} mm, so the zones ask for that")
        clear = asked
    if asked:
        holes = _at_clearance(holes, rules, gap / 2 if clear is None else clear)
        wider = sorted({h.more for h in holes if h.more})
        if wider:
            log.append(f"design rules: {sum(1 for h in holes if h.more)} pad(s)/via(s) of net classes that ask "
                       f"for more clearance are kept clear by up to {wider[-1] + (gap / 2 if clear is None else clear):g} mm")
    area, areas, info = outline, None, {}
    if keepouts:
        areas = [a for a in keepout_areas(board, layer) if a.intersects(outline)]
        if areas:
            area = _polygons(outline.difference(unary_union(areas)))
        log.append(f"{len(areas)} keepout area(s) on {layer} left free")
        blocked = unary_union(areas) if areas else Polygon()
        for x, y, n in seeds:
            if blocked.contains(Point(x, y)):
                log.append(f"! {n}: via/pad at ({x:.2f}, {y:.2f}) lies in a keepout area")
    if plain:
        regions = voronoi_partition(seeds, area, gap, edge, log)
    else:
        regions = connected_partition(seeds, area, gap, edge, log, res=res, progress=progress,
                                      holes=holes, min_neck=min_neck, pretty=smooth, retry=retry, clear=clear,
                                      info=info)
    lines = []
    clean = check(regions, seeds, min_neck, lines, holes, gap, clear=clear)
    used = gap / 2 if clear is None else clear
    if not clean and retry and asked and asked < used - 1e-9:
        # The zones ask for more clearance to other nets' pads and vias than
        # the design rules do (0.25 mm with the default gap; a rule is often
        # 0.2 mm or less). With the clearance of the rules the same zones fill
        # more of the space between foreign pads. Kept only if that is better.
        try:
            holes2, before = _at_clearance(holes, rules, asked), sum(l.startswith("!") for l in lines)
            best, kept = _worst(regions, lines, nets, seeds, holes, used), None
            cut = _without_dead_ends(regions, seeds, holes2, asked, min_neck) if min_neck and DEAD_ENDS else None
            for zones, left in [(regions, None)] + ([cut] if cut else []):
                lines2 = []
                clean2 = check(zones, seeds, min_neck, lines2, holes2, gap, clear=asked)
                score = _worst(zones, lines2, nets, seeds, holes2, asked)
                if score < best:
                    best, kept = score, (zones, lines2, clean2, left)
            if kept:
                log.append(f"clearance to other nets' pads and vias as in the design rules: {asked:g} mm instead "
                           f"of {used:g} mm ({before} warning(s) with {used:g} mm)")
                regions, lines, clean, left = kept
                if left:
                    log.append(_left_out_line(left))
                    info["left_out"] = {n: info.get("left_out", {}).get(n, 0) + left.get(n, 0)
                                        for n in {*info.get("left_out", {}), *left}}
                holes, clear, used = holes2, asked, asked
        except Exception:                                # what there is stands
            pass
    if not clean and min_neck:
        lines = _harmless_necks(regions, seeds, min_neck, lines, holes, gap, clear)
        clean = not any(l.startswith("!") for l in lines)
    log += lines
    if any("got no zone at all" in l for l in lines):    # the outline may be misread: show it
        x0, y0, x1, y1 = outline.bounds
        log.append(f"board outline as read from Edge.Cuts: {x1 - x0:.1f} x {y1 - y0:.1f} mm, "
                   f"from ({x0:.1f}, {y0:.1f}) to ({x1:.1f}, {y1:.1f})")
    ok = clean and not any(l.startswith("!") and "keepout" in l for l in log)
    impossible = []
    if not clean and min_neck:
        # Is it the board? For the nets with a warning: can the net be joined
        # at all at this width, with the whole layer to itself?
        warned = [n for n in nets if any(l.startswith(f"! {n}:") for l in log)]
        try:
            arcs = any((child(g, "layer") or [None, None])[1] == "Edge.Cuts" for g in children(board, "gr_arc"))
            impossible = prove_impossible(warned, seeds, outline, holes, gap, 0.0 if arcs else edge,
                                          min_neck, areas or (), clear=clear)
        except Exception:                                # a proof that fails is no proof; the split stands
            impossible = []
        log += _impossible_lines(impossible, min_neck, gap, used, asked, any(h.more for h in holes))
        if warned and not impossible:
            log.append(f"each net alone can be joined at {min_neck:g} mm, so a split without these warnings "
                       "may exist; the tool did not find one and cannot tell")
    params = {"gap": gap, "edge": edge, "min_neck": min_neck, "res": res,
              "include_smd": include_smd, "plain": plain, "smooth": smooth, "clear": used}
    checked = None
    if currents:
        um = copper_um or copper_thickness(board, layer) or 35.0
        checked = check_currents(regions, seeds, currents, log, holes, gap, copper_um=um,
                                 temp_rise=temp_rise, inner=layer not in ("F.Cu", "B.Cu"), clear=clear)
        ok = ok and all(c["ok"] for c in checked.values())
        params.update(copper_um=um, temp_rise=temp_rise)
    if finer and not ok and retry and not plain and res > FINER[-1] + 1e-9:
        # The last attempt: the whole split again on a finer grid. Paths fit
        # through passages the coarse grid closes, and borders run closer to
        # the pads. Kept only if it is better; a split without warnings never
        # gets here.
        mine = (True, _worst(regions, [l for l in log if l.startswith("!")], nets, seeds, holes, used))
        for fine in (f for f in FINER if f < res - 1e-9):
            try:
                f = compute(text, layer, nets, **{**given, "res": fine}, currents=currents or None, finer=False)
            except Exception:                            # what there is stands
                continue
            theirs = (not f.ok, _worst(f.regions, [l for l in f.log if l.startswith("!")], nets, f.seeds, f.holes,
                                       f.params["clear"]))
            if theirs < mine:
                mine = theirs
                regions, ok, holes, params, areas, checked, impossible = (
                    f.regions, f.ok, f.holes, f.params, f.keepouts, f.currents, f.impossible)
                info = {"left_out": dict(f.left_out)}
                log = f.log + [f"on a finer grid ({fine:g} mm instead of {res:g} mm) the "
                                f"split is better{' and has no warnings' if f.ok else ''}"]
                if f.ok:
                    break
    without = None
    if suggest and not ok and len(nets) > 2:
        without = []
        # A net that no split can join stays impossible whatever else leaves the
        # layer (the others' pads and vias stay where they are), unless the
        # clearance of the rules may still be tried.
        stuck = {f["net"] for f in impossible} if not (asked and asked < used - 1e-9) else set()
        for i, n in enumerate(sorted(nets, key=lambda n: counts[n])):
            if progress:
                progress(i, len(nets))
            if stuck - {n}:
                continue
            rest = [m for m in nets if m != n]
            if compute(text, layer, rest, currents={m: a for m, a in currents.items() if m != n} or None,
                       finer=False, **given).ok:
                without.append(n)
                log.append(f"without {n} on {layer} ({counts[n]} vias/pads) the split of the other nets has no "
                           f"warnings: give {n} another layer, or tracks")
        if not without:
            log.append("taking a single net off the layer does not give a split without warnings")
    elif not ok and len(nets) > 2:
        log.append(SUGGEST_HINT)
    return Result(None, regions, seeds, outline, layer, ok, log, holes, params, areas, checked, impossible,
                  {n: round(a, 2) for n, a in info.get("left_out", {}).items()}, without)


def process(text, layer, nets, gap=0.5, edge=0.5, min_neck=1.0, res=0.5,
            include_smd=False, plain=False, keep_old=False, progress=None, smooth=True,
            keepouts=False, currents=None, copper_um=None, temp_rise=10.0, retry=True, clear=None,
            rules=None, suggest=False) -> Result:
    """Full pipeline on board text: compute() + write the zones into the text."""
    r = compute(text, layer, nets, gap, edge, min_neck, res, include_smd, plain, progress, smooth,
                keepouts, currents, copper_um, temp_rise, retry, clear, rules, suggest)
    if not keep_old:
        text, n_old = strip_old_zones(text, layer, set(nets))
        if n_old:
            r.log.append(f"removed {n_old} existing zone(s) of these nets on {layer}")
    r.board_text = insert_zones(text, r.regions, layer, net_table(parse_sexpr(text)), gap, r.params["clear"])
    return r


def summary(result: Result) -> dict:
    """Machine-readable result (for scripts and AI agents):
    ok, layer, nets, zones {net: {parts, area_mm2, seeds}}, warnings, log.
    warnings are the log lines that start with "!" (without the "! ")."""
    return {
        "ok": bool(result.ok),
        "layer": result.layer,
        "nets": sorted(result.regions),
        "zones": {n: {"parts": len(_parts(r)),
                      "area_mm2": round(r.area, 2),
                      "seeds": sum(s[2] == n for s in result.seeds)}
                  for n, r in sorted(result.regions.items())},
        "warnings": [line[1:].strip() for line in result.log if line.startswith("!")],
        "log": list(result.log),
        # only when asked for, so the default output stays as before
        **({"clearance": result.params["clear"]} if result.params.get("clear") is not None
           and abs(result.params["clear"] - result.params["gap"] / 2) > 1e-9 else {}),
        **({"keepouts": len(result.keepouts)} if result.keepouts is not None else {}),
        **({"currents": result.currents} if result.currents is not None else {}),
        **({"impossible": result.impossible} if result.impossible else {}),
        **({"left_out_mm2": result.left_out} if result.left_out else {}),
        **({"clean_without": result.without} if result.without is not None else {}),
    }


PALETTE = ["#2a6fdb", "#e8833a", "#3aa856", "#d64545", "#8a5cc7", "#c2a12b", "#2ab3b3", "#c25599"]


def render_png(result: Result, path_or_buffer, title=None):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    fig, ax = plt.subplots(figsize=(8, 6))
    draw(result, ax, title)
    fig.tight_layout()
    fig.savefig(path_or_buffer, dpi=130, format="png")
    plt.close(fig)


def net_colors(nets) -> dict:
    """{net: '#rrggbb'}, the same colours as the preview."""
    return {n: PALETTE[i % len(PALETTE)] for i, n in enumerate(sorted(nets))}


def write_project(board_path, out_path, nets, colors=True) -> list[str]:
    """Copy the board's .kicad_pro / .kicad_prl next to `out_path`, so the new
    board keeps the project's design rules. With `colors`, every net gets its
    preview colour and KiCad shows net colours on zones (not only ratsnest).
    KiCad reads these files when it opens the board, so the board must not be
    open in KiCad at the same time."""
    import json
    import os
    src, dst = (re.sub(r"\.kicad_pcb$", "", p) for p in (board_path, out_path))
    written = []
    for ext in (".kicad_pro", ".kicad_prl"):
        data = json.load(open(src + ext, encoding="utf-8")) if os.path.exists(src + ext) else {}
        if not data and not colors:
            continue
        if ext == ".kicad_pro":
            data.setdefault("meta", {})["filename"] = os.path.basename(dst + ext)
            if colors:
                ns = data.setdefault("net_settings", {})
                ns["net_colors"] = dict(ns.get("net_colors") or {})
                for n, c in net_colors(nets).items():
                    ns["net_colors"][n] = "rgb({}, {}, {})".format(*(int(c[k:k + 2], 16) for k in (1, 3, 5)))
        elif colors:
            data.setdefault("board", {})["net_color_mode"] = 0  # 0 = all, 1 = ratsnest only
        with open(dst + ext, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
            f.write("\n")
        written.append(dst + ext)
    return written


def _pattern_match(pattern, name) -> bool:
    """KiCad net class patterns: wildcards (* and ?) or a regular expression,
    matched against the whole net name, ignoring case."""
    wild = "".join(".*" if c == "*" else "." if c == "?" else re.escape(c) for c in pattern)
    if re.fullmatch(wild, name, re.I):
        return True
    try:
        return re.fullmatch(pattern, name, re.I) is not None
    except re.error:
        return False


def _net_classes(ns, net):
    """Names of the net classes of `net` in a project's net_settings."""
    if not net:
        return ["Default"]
    names = (ns.get("netclass_assignments") or {}).get(net) or []
    names = [names] if isinstance(names, str) else list(names)
    names += [p.get("netclass") for p in ns.get("netclass_patterns") or []
              if p.get("pattern") and _pattern_match(p["pattern"], net)]
    names += [c.get("name") for c in ns.get("classes") or [] if net in (c.get("nets") or [])]  # KiCad 6
    return list(dict.fromkeys(c for c in names if c)) or ["Default"]


def _class_clearance(ns, name):
    classes = {c.get("name"): c for c in ns.get("classes") or []}
    value = (classes.get(name) or {}).get("clearance")
    return (classes.get("Default") or {}).get("clearance") if value is None else value


def design_rules(board_path, nets) -> dict | None:
    """Clearances from the board's project file (<board>.kicad_pro), or None if
    there is none. Returns {"file", "gap", "edge", "classes": {net: [class]},
    "notes": [...]} and what rule_clearance() needs to find the clearance of
    any other net:

      gap   the largest clearance that applies between copper of two of `nets`:
            their net classes' clearances and the board's minimum clearance
            (KiCad uses the larger clearance of the two items).
      edge  the board's copper-to-edge clearance (None if not set).

    Custom rules (.kicad_dru) are not evaluated; a note says so if there are any."""
    import json
    import os
    stem = re.sub(r"\.kicad_pcb$", "", board_path)
    if not os.path.exists(stem + ".kicad_pro"):
        return None
    data = json.load(open(stem + ".kicad_pro", encoding="utf-8"))
    ns = data.get("net_settings") or {}
    of = {n: _net_classes(ns, n) for n in nets}
    rules = ((data.get("board") or {}).get("design_settings") or {}).get("rules") or {}
    values = [_class_clearance(ns, c) for cs in of.values() for c in cs] + [rules.get("min_clearance")]
    values = [float(v) for v in values if v is not None and float(v) > 0]  # 0 = not set
    edge = rules.get("min_copper_edge_clearance")
    notes = []
    if os.path.exists(stem + ".kicad_dru"):
        notes.append(f"custom rules in {os.path.basename(stem)}.kicad_dru are not read; "
                     "check the gap against them")
    return {"file": stem + ".kicad_pro", "gap": round(max(values), 4) if values else None,
            "edge": None if edge is None else float(edge), "classes": of, "notes": notes,
            "net_settings": ns, "min_clearance": rules.get("min_clearance")}


def rule_clearance(rules, net) -> float:
    """The clearance the design rules ask for around copper of `net` (None:
    copper without a net): the largest of its net classes' clearances and the
    board's minimum clearance, 0 if none is set. `rules` is what
    design_rules() returned."""
    ns = rules.get("net_settings") or {}
    values = [_class_clearance(ns, c) for c in _net_classes(ns, net)] + [rules.get("min_clearance")]
    return max([float(v) for v in values if v is not None and float(v) > 0], default=0.0)


def _at_clearance(holes, rules, clear):
    """`holes` as a zone fill sees them that asks for `clear` to other nets.
    KiCad keeps the larger of that and the clearance of the other item's net
    class, so a pad or via whose class asks for more is kept clear by more
    (Hole.more)."""
    if not rules:
        return holes
    more = {}
    for h in holes:
        if h.net not in more:
            more[h.net] = max(0.0, round(rule_clearance(rules, h.net) - clear, 6))
    return [replace(h, more=more[h.net]) if more[h.net] != h.more else h for h in holes]


def apply_rules(rules, gap=None, edge=None, default_gap=0.5, default_edge=0.5):
    """(gap, edge, log lines) from design_rules() output. An explicit gap/edge
    is kept as a minimum; without rules the defaults are used."""
    def pick(rule, given, default):
        values = [v for v in (rule, given) if v is not None]
        return max(values) if values else default

    if rules is None:
        return (pick(None, gap, default_gap), pick(None, edge, default_edge),
                ["note: no project file (.kicad_pro) next to the board, design rules not read"])
    r_gap, r_edge = rules["gap"], rules["edge"]
    new_gap, new_edge = pick(r_gap, gap, default_gap), pick(r_edge, edge, default_edge)
    classes = ", ".join(f"{n}={'/'.join(c)}" for n, c in rules["classes"].items())
    def mm(v):
        return "not set" if v is None else f"{v:g} mm"
    log = [f"design rules: gap {new_gap:g} mm (clearance {mm(r_gap)}; net classes {classes}), "
           f"edge {new_edge:g} mm (copper-to-edge {mm(r_edge)})"]
    log += [f"  note: {n}" for n in rules["notes"]]
    return new_gap, new_edge, log


def report_html(result: Result, board_path=None, files=None, extra_log=()) -> str:
    """A one-page HTML report (preview inlined, so it is a single file):
    settings, status, zones per net, warnings, log and the written files.
    Print it from the browser to get a PDF."""
    import base64
    import datetime
    import html
    import io
    buf = io.BytesIO()
    render_png(result, buf)
    png = base64.b64encode(buf.getvalue()).decode()
    s = summary(result)
    e = html.escape
    colors = net_colors(result.regions)
    p = result.params or {}
    settings = [("Board", board_path or "-"), ("Layer", result.layer),
                ("Nets", ", ".join(s["nets"])),
                ("Gap between zones", f"{p.get('gap', '-')} mm"),
                ("Clearance to other nets' pads", f"{p.get('clear', '-'):g} mm"
                 if isinstance(p.get("clear"), float) else "-"),
                ("Clearance to edge", f"{p.get('edge', '-')} mm"),
                ("Warn below width", f"{p.get('min_neck', '-')} mm"),
                ("Grid resolution", f"{p.get('res', '-')} mm"),
                ("Mode", "plain Voronoi" if p.get("plain") else "connected"),
                ("SMD pads as stand-in vias", "yes (preview only)" if p.get("include_smd") else "no"),
                ("Keepout areas", "not used" if result.keepouts is None
                 else f"{len(result.keepouts)} left free")]
    rows = "".join(
        f'<tr><td><span class="sw" style="background:{colors[n]}"></span>{e(n)}</td>'
        f'<td>{z["parts"]}</td><td>{z["area_mm2"]:.1f}</td><td>{z["seeds"]}</td></tr>'
        for n, z in s["zones"].items())
    warn = ("".join(f"<li>{e(w)}</li>" for w in s["warnings"])
            or "<li class=ok>none</li>")
    log = e("\n".join(s["log"] + list(extra_log)))
    out = ""
    if files:
        paths = [files.get("board"), files.get("preview"), *files.get("project", [])]
        out = "<h2>Files</h2><ul>" + "".join(f"<li><code>{e(f)}</code></li>" for f in paths if f) + "</ul>"
    status = ('<p class="status ok">OK: one connected zone per net</p>' if s["ok"] else
              f'<p class="status bad">{len(s["warnings"])} warning(s), see below</p>')
    when = datetime.datetime.now().strftime("%Y-%m-%d %H:%M")
    return f"""<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<title>kicad-splitplane report: {e(result.layer)}</title>
<style>
body {{ font: 15px/1.45 system-ui, sans-serif; max-width: 900px; margin: 2em auto; padding: 0 1em; color: #222; }}
h1 {{ font-size: 1.5em; margin-bottom: .2em; }} h2 {{ font-size: 1.15em; margin-top: 1.6em; }}
.meta {{ color: #666; margin-top: 0; }}
table {{ border-collapse: collapse; }} td, th {{ border-bottom: 1px solid #ddd; padding: .3em .9em .3em 0; text-align: left; }}
th {{ font-weight: 600; }} .num td:not(:first-child), .num th:not(:first-child) {{ text-align: right; }}
.sw {{ display: inline-block; width: .9em; height: .9em; border-radius: 2px; margin-right: .5em; vertical-align: -.1em; }}
.status {{ font-weight: 600; padding: .5em .8em; border-radius: 4px; display: inline-block; }}
.ok {{ color: #1f7a3a; }} .status.ok {{ background: #e5f4ea; }} .status.bad {{ background: #fdeaea; color: #a52a2a; }}
img {{ max-width: 100%; border: 1px solid #ddd; }}
pre {{ background: #f6f6f6; padding: .8em; overflow-x: auto; font-size: 13px; white-space: pre-wrap; }}
@media print {{ body {{ margin: 0; max-width: none; }} pre {{ white-space: pre-wrap; }} }}
</style></head><body>
<h1>Split plane report: {e(result.layer)}</h1>
<p class="meta">kicad-splitplane {__version__} &middot; {when}</p>
{status}
<p><img src="data:image/png;base64,{png}" alt="preview of the zones"></p>
<h2>Zones</h2>
<table class="num"><tr><th>Net</th><th>Zones</th><th>Area [mm&sup2;]</th><th>Vias/pads</th></tr>{rows}</table>
<h2>Warnings</h2><ul>{warn}</ul>
<h2>Settings</h2>
<table>{"".join(f"<tr><th>{e(k)}</th><td>{e(str(v))}</td></tr>" for k, v in settings)}</table>
{out}
<h2>Log</h2><pre>{log}</pre>
<p class="meta">Next: open the board in KiCad, fill all zones (B) and run DRC.</p>
</body></html>
"""


def write_report(path, result: Result, board_path=None, files=None, extra_log=()) -> str:
    with open(path, "w", encoding="utf-8") as f:
        f.write(report_html(result, board_path, files, extra_log))
    return path


def write_outputs(board_path, out_path, result: Result, colors=True, report=False) -> dict:
    """Write the board, the preview PNG and the project files next to
    `out_path`, as the CLI does. Returns {"board", "preview", "project": [...]}
    and, with report=True (or a path), "report": an HTML report."""
    with open(out_path, "w", encoding="utf-8") as f:
        f.write(result.board_text)
    png = re.sub(r"\.kicad_pcb$", "", out_path) + ".png"
    render_png(result, png)
    files = {"board": out_path, "preview": png,
             "project": write_project(board_path, out_path, result.regions, colors=colors)}
    if report:
        path = report if isinstance(report, str) else re.sub(r"\.kicad_pcb$", "", out_path) + "_report.html"
        files["report"] = write_report(path, result, board_path, files)
    return files


def draw(result: Result, ax, title=None):
    """Plot zones and seeds onto a matplotlib Axes."""
    ax.plot(*result.outline.exterior.xy, color="#222", lw=1.5)
    for k, a in enumerate(result.keepouts or []):
        for p in _parts(a):
            ax.fill(*p.exterior.xy, facecolor="none", edgecolor="#777", hatch="///", lw=0.8,
                    zorder=2, label="keepout" if k == 0 else None)
    for h in result.holes:
        if h.net not in result.regions:
            ax.fill(*h.shape.exterior.xy, color="#999", lw=0, zorder=3)
    for i, (net, r) in enumerate(sorted(result.regions.items())):
        c = PALETTE[i % len(PALETTE)]
        for k, p in enumerate(_parts(r)):
            ax.fill(*p.exterior.xy, color=c, alpha=0.45, lw=0, label=net if k == 0 else None)
            for hole in p.interiors:
                ax.fill(*hole.xy, color="white")
        pts = [(x, y) for x, y, n in result.seeds if n == net]
        ax.plot(*zip(*pts), "o", color=c, mec="#222", ms=4.5)
    ax.legend(loc="upper right", framealpha=0.9)
    ax.set_aspect("equal")
    ax.invert_yaxis()
    ax.set_title(title or f"{result.layer}: one zone per net")
    ax.set_xlabel("x [mm]")
    ax.set_ylabel("y [mm]")


# =============================================================================
# 5. CLI
# =============================================================================
class _Parser(argparse.ArgumentParser):
    """With --json, usage errors are reported as JSON on stdout too (same exit code 2)."""
    json_errors = False

    def error(self, message):
        if self.json_errors:
            _print_json({"ok": False, "error": message})
            sys.exit(2)
        super().error(message)


def _print_json(obj):
    import json
    print(json.dumps(obj, indent=2, ensure_ascii=False))


def main(argv=None):
    ap = _Parser(
        prog="kicad_splitplane",
        description="Split a KiCad power layer into one continuous zone per net.")
    ap.json_errors = "--json" in (sys.argv[1:] if argv is None else argv)
    ap.add_argument("board", help=".kicad_pcb file")
    ap.add_argument("--layer", default="In2.Cu", help="target copper layer (default In2.Cu)")
    ap.add_argument("--nets", nargs="+", help="power nets to place on the layer")
    ap.add_argument("--list-nets", action="store_true", help="show supply-like nets and exit")
    ap.add_argument("--gap", type=float, help="gap between zones [mm] (default 0.5)")
    ap.add_argument("--edge", type=float, help="clearance to board edge [mm] (default 0.5)")
    ap.add_argument("--min-neck", type=float, default=1.0, help="warn below this copper width [mm]")
    ap.add_argument("--res", type=float, default=0.5, help="grid resolution [mm]; if the split has warnings, 0.4 and 0.3 are tried as well")
    ap.add_argument("--include-smd", action="store_true", help="use SMD pads as stand-in vias (preview before fanout)")
    ap.add_argument("--plain", action="store_true", help="skip connecting the vias (faster, may create islands)")
    ap.add_argument("--no-smooth", action="store_true", help="keep the raw grid outlines instead of smooth 45-degree ones")
    ap.add_argument("--no-retry", action="store_true",
                    help="if the split has warnings, do not try again (zones grown width first, other orders, a finer grid, ...)")
    ap.add_argument("--suggest", action="store_true",
                    help="if the split has warnings, also find out which single net to take off the layer "
                         "for a split without any (one more split per net)")
    ap.add_argument("--keep-old", action="store_true", help="keep existing zones of these nets on the layer")
    ap.add_argument("--no-colors", action="store_true", help="don't give the nets their preview colours in the project file")
    ap.add_argument("--rules", action="store_true",
                    help="take gap and edge clearance from the board's design rules (.kicad_pro); "
                         "--gap/--edge then act as minimums")
    ap.add_argument("--no-rules", action="store_true",
                    help="do not read the board's design rules at all (by default the clearance to other "
                         "nets' pads and vias follows them: see the README)")
    ap.add_argument("--keepouts", action="store_true",
                    help="leave the layer's keepout areas (no copper pour) free")
    ap.add_argument("--current", nargs="+", metavar="NET=AMPS",
                    help="also check that these zones are wide enough for their current, e.g. +5V=3 "
                         "(IPC-2221; the zones do not change)")
    ap.add_argument("--copper-um", type=float, metavar="UM",
                    help="with --current: copper thickness of the layer [um] (default: the board's stackup, else 35)")
    ap.add_argument("--temp-rise", type=float, default=10.0, metavar="K",
                    help="with --current: allowed temperature rise [K] (default 10)")
    ap.add_argument("--report", nargs="?", const=True, metavar="HTML",
                    help="also write an HTML report (default: <out>_report.html)")
    ap.add_argument("--out", help="output board (default: <board>_splitplane.kicad_pcb)")
    ap.add_argument("--json", action="store_true",
                    help="print one JSON object instead of text (same files and exit codes)")
    ap.add_argument("--version", action="version", version=__version__)
    a = ap.parse_args(argv)
    if a.rules and a.no_rules:
        ap.error("--rules and --no-rules exclude each other")
    if a.json:
        return _main_json(ap, a)

    text = open(a.board, encoding="utf-8").read()
    if a.list_nets:
        print(f"{'net':<20} {'vias/THT':>9} {'SMD':>5}")
        for n, t, s in list_power_candidates(text):
            print(f"{n:<20} {t:>9} {s:>5}")
        return 0
    if not a.nets:
        ap.error("--nets is required (use --list-nets to see candidates)")
    gap, edge, notes, rules = _gap_edge(a)
    try:
        r = process(text, a.layer, a.nets, gap, edge, a.min_neck, a.res,
                    a.include_smd, a.plain, a.keep_old, smooth=not a.no_smooth, keepouts=a.keepouts,
                    currents=parse_currents(a.current), copper_um=a.copper_um, temp_rise=a.temp_rise,
                    retry=not a.no_retry, rules=rules, suggest=a.suggest,
                    progress=lambda i, n: print(f"  routing order {i + 1}/{n}", end="\r", file=sys.stderr))
    except ValueError as e:
        sys.exit(f"error: {e}")
    r.log[:0] = notes
    print(" " * 40, end="\r", file=sys.stderr)
    for line in r.log:
        print(("  " if line.startswith("!") else "") + line)
    out = a.out or re.sub(r"\.kicad_pcb$", "", a.board) + "_splitplane.kicad_pcb"
    files = write_outputs(a.board, out, r, colors=not a.no_colors, report=a.report or False)
    print(f"wrote {files['board']}\nwrote {files['preview']}")
    for path in files["project"]:
        print(f"wrote {path}" + ("" if a.no_colors else " (net colours as in the preview)"))
    if "report" in files:
        print(f"wrote {files['report']}")
    return 0 if r.ok else 1


def read_rules(board_path, nets):
    """design_rules(), or None if the project file cannot be read."""
    try:
        return design_rules(board_path, nets)
    except (OSError, ValueError, AttributeError, TypeError):
        return None


def _gap_edge(a):
    """gap, edge, log lines and the design rules for the CLI. The rules are
    read unless --no-rules is given; gap and edge come from them only with
    --rules (an explicit --gap/--edge is then a minimum)."""
    rules = None if a.no_rules else read_rules(a.board, a.nets)
    if not a.rules:
        return (0.5 if a.gap is None else a.gap), (0.5 if a.edge is None else a.edge), [], rules
    return (*apply_rules(rules, a.gap, a.edge), rules)


def _main_json(ap, a):
    """main() with --json: the same work, files and exit codes; stdout is one
    JSON object. Errors give {"ok": false, "error": ...}."""
    try:
        text = open(a.board, encoding="utf-8").read()
    except OSError as e:
        _print_json({"ok": False, "error": str(e)})
        return 1
    if a.list_nets:
        _print_json({"ok": True, "nets": [{"name": n, "vias_tht": t, "smd": s}
                                          for n, t, s in list_power_candidates(text)]})
        return 0
    if not a.nets:
        ap.error("--nets is required (use --list-nets to see candidates)")
    gap, edge, notes, rules = _gap_edge(a)
    try:
        r = process(text, a.layer, a.nets, gap, edge, a.min_neck, a.res,
                    a.include_smd, a.plain, a.keep_old, smooth=not a.no_smooth, keepouts=a.keepouts,
                    currents=parse_currents(a.current), copper_um=a.copper_um, temp_rise=a.temp_rise,
                    retry=not a.no_retry, rules=rules, suggest=a.suggest)
    except ValueError as e:
        _print_json({"ok": False, "error": str(e)})
        return 1
    r.log[:0] = notes
    out = a.out or re.sub(r"\.kicad_pcb$", "", a.board) + "_splitplane.kicad_pcb"
    extra = {"gap": gap, "edge": edge} if a.rules else {}
    _print_json({**summary(r), **extra,
                 "files": write_outputs(a.board, out, r, colors=not a.no_colors, report=a.report or False)})
    return 0 if r.ok else 1


if __name__ == "__main__":
    sys.exit(main())
