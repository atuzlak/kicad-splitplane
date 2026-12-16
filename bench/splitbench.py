#!/usr/bin/env python3
"""Benchmark for kicad-splitplane: how often does the split succeed?

It does not change the algorithm; it only generates boards, runs
kicad_splitplane.compute() on them with the default settings and counts.

Five families of synthetic boards (all one rectangular outline, vias of k
supply nets, optionally vias of other nets as obstacles):

  planted    A valid split is built FIRST (a partition of a coarse grid into k
             connected sets of cells), then the vias are dropped into it. The
             planted split is verified with the tool's own check(), so a
             solution is known to exist and every failure is the algorithm's.
               pitch    cell size in mm (smaller = tighter corridors); the
                        board is always 12 x 8 cells, so only the scale changes
               style    blob (compact regions) | maze (long winding corridors)
               density  share of cells that hold a via of their net
  walled     Like planted, and along a share (`walls`) of the borders between
             two nets' cells there is a row of GND vias no copper can pass.
             The gaps left in these walls are shortcuts through another net's
             territory: taking one can cut that net off.
  streets    The boards of the NP-hardness proof (proof/): a grid of streets
             between square keepout areas, each street with room for one net
             and not for two, vias at some of the crossings. The crossings
             are first given to the nets so that each net's crossings are
             connected along the streets, and the vias go on their own net's
             crossings, so a split exists (verified with check() as above).
             Finding it means choosing which net gets which free crossing,
             the part of the problem that is NP-hard. Run with keepouts=True.
               nx, ny   crossings per row and column
               style    blob | maze: as above, for the shape of a net's set
                        of crossings. mixed (two nets): the vias are placed
                        FIRST, each with a random net, and only boards are
                        kept for which a search through all ways of sharing
                        out the free crossings finds a split. These are the
                        boards where the choice matters.
               density  share of crossings that hold a via
  uniform    Vias uniformly at random, random nets. Solvability unknown.
  clustered  Each net has one or two centres its vias gather around (as around
             regulators / ICs), plus a few strays. Solvability unknown.

    python bench/splitbench.py run --n 30 --out bench/results.jsonl
    python bench/splitbench.py retry bench/results.jsonl   # failures again, stronger settings
    python bench/splitbench.py table bench/results.jsonl
    python bench/splitbench.py rerun old.jsonl new.jsonl    # the boards not solved in old.jsonl, with the current code
"""
from __future__ import annotations

import argparse
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter, defaultdict

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

LAYER = "In2.Cu"
GAP, EDGE, MIN_NECK = 0.5, 0.5, 1.0     # the tool's defaults
VIA = 0.6                                # via diameter, mm


# ----------------------------------------------------------------------------
# Boards
# ----------------------------------------------------------------------------
def board_text(w, h, vias, keepouts=()):
    """vias: [(x, y, net)]; keepouts: [(x0, y0, x1, y1)], no copper pour on LAYER there"""
    parts = ['(kicad_pcb (version 20240108) (generator "splitbench")\n',
             '(layers (0 "F.Cu" signal) (1 "In1.Cu" power) (2 "In2.Cu" power) '
             '(31 "B.Cu" signal) (44 "Edge.Cuts" user))\n',
             f'(gr_rect (start 0 0) (end {w} {h}) (layer "Edge.Cuts"))\n']
    parts += [f'(via (at {x:.3f} {y:.3f}) (size {VIA}) (drill 0.3) (layers "F.Cu" "B.Cu") (net "{n}"))\n'
              for x, y, n in vias]
    parts += [f'(zone (net 0) (net_name "") (layer "{LAYER}") (name "block") (hatch edge 0.5)\n'
              '\t(keepout (tracks allowed) (vias allowed) (pads allowed) (copperpour not_allowed)'
              ' (footprints allowed))\n'
              f'\t(polygon (pts (xy {x0:.3f} {y0:.3f}) (xy {x1:.3f} {y0:.3f}) (xy {x1:.3f} {y1:.3f})'
              f' (xy {x0:.3f} {y1:.3f}))))\n' for x0, y0, x1, y1 in keepouts]
    parts.append(")\n")
    return "".join(parts)


def _spaced(rng, w, h, count, taken, dmin, sample, tries=4000):
    pts = []
    for _ in range(tries):
        if len(pts) == count:
            break
        x, y = sample()
        if not (1.5 <= x <= w - 1.5 and 1.5 <= y <= h - 1.5):
            continue
        if all((x - a) ** 2 + (y - b) ** 2 >= dmin * dmin for a, b in taken + pts):
            pts.append((x, y))
    return pts


def gen_random(rng, k, m, n_obs, clustered, w=60.0, h=40.0, dmin=1.6):
    nets = [f"V{i + 1}" for i in range(k)]
    taken, vias = [], []
    for net in nets:
        if clustered:
            centres = [(rng.uniform(6, w - 6), rng.uniform(6, h - 6)) for _ in range(rng.choice([1, 2]))]

            def sample():
                if rng.random() < 0.15:                      # a stray via somewhere else
                    return rng.uniform(0, w), rng.uniform(0, h)
                cx, cy = rng.choice(centres)
                return rng.gauss(cx, 5.0), rng.gauss(cy, 5.0)
        else:
            def sample():
                return rng.uniform(0, w), rng.uniform(0, h)
        pts = _spaced(rng, w, h, m, taken, dmin, sample)
        taken += pts
        vias += [(x, y, net) for x, y in pts]
    obs = _spaced(rng, w, h, n_obs, taken, dmin, lambda: (rng.uniform(0, w), rng.uniform(0, h)))
    vias += [(x, y, "GND") for x, y in obs]
    return {"text": board_text(w, h, vias), "nets": nets, "planted": None}


def _spanning_tree(rng, nx, ny, style):
    """Random spanning tree of the nx*ny grid as a set of edges (a, b)."""
    def nb(c):
        x, y = c
        return [(x + dx, y + dy) for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))
                if 0 <= x + dx < nx and 0 <= y + dy < ny]
    start = (rng.randrange(nx), rng.randrange(ny))
    seen, edges = {start}, []
    if style == "maze":                                  # depth-first: long corridors
        stack = [start]
        while stack:
            c = stack[-1]
            free = [n for n in nb(c) if n not in seen]
            if not free:
                stack.pop()
                continue
            n = rng.choice(free)
            seen.add(n)
            edges.append((c, n))
            stack.append(n)
    else:                                                # random Prim: compact, bushy
        frontier = [(start, n) for n in nb(start)]
        while frontier:
            c, n = frontier.pop(rng.randrange(len(frontier)))
            if n in seen:
                continue
            seen.add(n)
            edges.append((c, n))
            frontier += [(n, q) for q in nb(n) if q not in seen]
    return edges


def _components(cells, edges):
    adj = defaultdict(list)
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    left, comps = set(cells), []
    while left:
        todo, comp = [left.pop()], []
        while todo:
            c = todo.pop()
            comp.append(c)
            for n in adj[c]:
                if n in left:
                    left.remove(n)
                    todo.append(n)
        comps.append(comp)
    return comps


def gen_planted(rng, k, pitch, style, density, walls=0.0, obs_density=0.25, nx=12, ny=8):
    """A board with a known valid split. Returns None if the planted split does
    not pass the tool's own check (then the instance is not used)."""
    import kicad_splitplane as sp
    from shapely.geometry import box
    from shapely.ops import unary_union

    w, h = nx * pitch, ny * pitch
    cells = [(x, y) for x in range(nx) for y in range(ny)]
    smin = max(3, len(cells) // (4 * k))
    for _ in range(300):
        edges = _spanning_tree(rng, nx, ny, style)
        cut = set(rng.sample(range(len(edges)), k - 1))
        comps = _components(cells, [e for i, e in enumerate(edges) if i not in cut])
        if len(comps) == k and min(map(len, comps)) >= smin:
            break
    else:
        return None
    nets = [f"V{i + 1}" for i in range(k)]
    jitter = max(0.0, min(0.8, pitch / 2 - 1.3))         # keeps the pad ring inside its cell
    vias, used = [], set()
    for net, comp in zip(nets, comps):
        count = max(2, round(density * len(comp)))
        for cx, cy in rng.sample(comp, min(count, len(comp))):
            used.add((cx, cy))
            vias.append(((cx + 0.5) * pitch + rng.uniform(-jitter, jitter),
                         (cy + 0.5) * pitch + rng.uniform(-jitter, jitter), net))
    if walls:                                            # rows of GND vias on borders between nets
        owner = {c: i for i, comp in enumerate(comps) for c in comp}
        steps = [(j + 0.5) * pitch / round(pitch) for j in range(round(pitch))]   # ~1 mm apart
        for (cx, cy), i in sorted(owner.items()):
            if owner.get((cx + 1, cy), i) != i and rng.random() < walls:
                vias += [((cx + 1) * pitch, cy * pitch + t, "GND") for t in steps]
            if owner.get((cx, cy + 1), i) != i and rng.random() < walls:
                vias += [(cx * pitch + t, (cy + 1) * pitch, "GND") for t in steps]
    elif pitch >= 4:                                     # room for copper to pass an obstacle
        rest = [c for c in cells if c not in used]
        for cx, cy in rng.sample(rest, int(obs_density * len(rest))):
            vias.append(((cx + 0.5) * pitch + rng.uniform(-0.3, 0.3),
                         (cy + 0.5) * pitch + rng.uniform(-0.3, 0.3), "GND"))
    text = board_text(w, h, vias)
    usable = box(0, 0, w, h).buffer(-EDGE)
    planted = {net: unary_union([box(cx * pitch, cy * pitch, (cx + 1) * pitch, (cy + 1) * pitch)
                                 for cx, cy in comp]).intersection(usable).buffer(-GAP / 2, join_style=2)
               for net, comp in zip(nets, comps)}
    board = sp.parse_sexpr(text)
    seeds = sp.collect_seeds(board, LAYER, set(nets))
    holes = sp.collect_holes(board, LAYER)
    if not sp.check(planted, seeds, MIN_NECK, [], holes, GAP):
        return None
    return {"text": text, "nets": nets, "planted": planted}


STREET, BLOCK = 2.8, 1.0                 # mm, see gen_streets


def _two_connected_sets(cells, a, b):
    """Two disjoint sets of grid cells, each connected along grid edges, the
    first containing `a` and the second `b`; None if there are none. Exact:
    goes through every set of free cells that could join `a` (so only for
    small grids), smallest first."""
    index = {c: i for i, c in enumerate(cells)}
    nb = [sum(1 << index[q] for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)) if q in index)
          for x, y in cells]

    def reach(start, allowed):
        seen = todo = start
        while todo:
            i = todo.bit_length() - 1
            todo &= ~(1 << i)
            new = nb[i] & allowed & ~seen
            seen |= new
            todo |= new
        return seen

    am, bm = (sum(1 << index[c] for c in s) for s in (a, b))
    free = [i for i in range(len(cells)) if not (am | bm) >> i & 1]
    if len(free) > 20:
        raise ValueError("too many free cells for an exhaustive search")
    first = am & -am
    for size in range(len(free) + 1):
        for extra in itertools.combinations(free, size):
            mine = am | sum(1 << i for i in extra)
            if reach(first, mine) != mine:
                continue
            rest = ~mine & ((1 << len(cells)) - 1)
            theirs = reach(bm & -bm, rest)
            if theirs & bm == bm:
                return ([c for c in cells if mine >> index[c] & 1],
                        [c for c in cells if theirs >> index[c] & 1])
    return None


def gen_streets(rng, k, nx, ny, style, density):
    """A grid of nx * ny crossings joined by streets, with a square keepout
    area in every mesh, and a known valid split. A street is STREET wide: the
    edge clearance and half the gap come off on each side, which leaves 1.3 mm
    of copper, enough for one net at the minimum width of 1 mm and not for
    two with the gap between them. (In the proof the width is more than
    1/sqrt(2) of the street's: 1 / 1.3 = 0.77.) Returns None if the planted
    split does not pass the tool's own check."""
    import kicad_splitplane as sp
    from shapely.geometry import box
    from shapely.ops import unary_union

    pitch = STREET + BLOCK
    w, h = (nx - 1) * pitch + STREET, (ny - 1) * pitch + STREET
    cells = [(x, y) for x in range(nx) for y in range(ny)]
    nets = [f"V{i + 1}" for i in range(k)]
    if style == "mixed":
        if k != 2:
            raise ValueError("style mixed is for two nets")
        for _ in range(300):
            held = rng.sample(cells, max(4, round(density * len(cells))))
            half = rng.randint(2, len(held) - 2)
            comps = _two_connected_sets(cells, held[:half], held[half:])
            if comps:
                break
        else:
            return None
        at = [(c, nets[0]) for c in held[:half]] + [(c, nets[1]) for c in held[half:]]
    else:
        smin = max(2, len(cells) // (4 * k))
        for _ in range(300):
            edges = _spanning_tree(rng, nx, ny, style)
            cut = set(rng.sample(range(len(edges)), k - 1))
            comps = _components(cells, [e for i, e in enumerate(edges) if i not in cut])
            if len(comps) == k and min(map(len, comps)) >= smin:
                break
        else:
            return None
        at = [(c, net) for net, comp in zip(nets, comps)
              for c in rng.sample(comp, min(len(comp), max(2, round(density * len(comp)))))]
    vias = [((cx + 0.5) * pitch - BLOCK / 2, (cy + 0.5) * pitch - BLOCK / 2, net) for (cx, cy), net in at]
    blocks = [(STREET + i * pitch, STREET + j * pitch, (i + 1) * pitch, (j + 1) * pitch)
              for i in range(nx - 1) for j in range(ny - 1)]
    text = board_text(w, h, vias, blocks)
    usable = box(0, 0, w, h).difference(unary_union([box(*b) for b in blocks])).buffer(-EDGE)
    planted = {}
    for net, comp in zip(nets, comps):
        own = set(comp)
        parts = [box(cx * pitch, cy * pitch, cx * pitch + STREET, cy * pitch + STREET) for cx, cy in comp]
        parts += [box(cx * pitch, cy * pitch, cx * pitch + pitch + STREET, cy * pitch + STREET)
                  for cx, cy in comp if (cx + 1, cy) in own]
        parts += [box(cx * pitch, cy * pitch, cx * pitch + STREET, cy * pitch + pitch + STREET)
                  for cx, cy in comp if (cx, cy + 1) in own]
        planted[net] = unary_union(parts).intersection(usable).buffer(-GAP / 2, join_style=2)
    board = sp.parse_sexpr(text)
    seeds = sp.collect_seeds(board, LAYER, set(nets))
    holes = sp.collect_holes(board, LAYER)
    if not sp.check(planted, seeds, MIN_NECK, [], holes, GAP):
        return None
    return {"text": text, "nets": nets, "planted": planted, "kw": {"keepouts": True}}


# ----------------------------------------------------------------------------
# One instance
# ----------------------------------------------------------------------------
def classify(log):
    kinds = set()
    for line in log:
        if not line.startswith("!"):
            continue
        for key, name in (("trapped", "trapped"), ("islands", "islands"), ("cut the copper", "cut"),
                          ("not connected", "unconnected"), ("neck", "neck"), ("runs over", "overlap"),
                          ("no zone at all", "empty")):
            if key in line:
                kinds.add(name)
    return sorted(kinds)


def solve(inst, **kw):
    import kicad_splitplane as sp
    t = time.time()
    try:
        r = sp.compute(inst["text"], LAYER, inst["nets"], **{**inst.get("kw", {}), **kw})
        out = {"ok": bool(r.ok), "kinds": classify(r.log), "t": round(time.time() - t, 2)}
        if any("width first" in line for line in r.log):  # a later attempt was the better one
            out["width_first"] = True
        if any("another order" in line for line in r.log):
            out["other_order"] = True
        if r.impossible:                                 # nets that no split can join at the minimum width
            out["impossible"] = len(r.impossible)
        if any("settled among the nets" in line for line in r.log):
            out["settled"] = True
        if r.left_out:                                   # copper behind a neck that holds no via, left out
            out["left_out"] = True
        return out
    except Exception as e:                               # a crash is a failure too
        return {"ok": False, "kinds": ["crash:" + type(e).__name__], "t": round(time.time() - t, 2)}


def solve_with(inst, **inner):
    """Same algorithm with other values for arguments of connected_partition()
    that compute() does not pass on (max_orders, keepout, ring, ...)."""
    import kicad_splitplane as sp
    orig = sp.connected_partition
    sp.connected_partition = lambda *a, **kw: orig(*a, **{**kw, **inner})
    try:
        return solve(inst)
    finally:
        sp.connected_partition = orig


def solve_all_orders(inst):
    """Every routing order of the nets is tried (the default tries 24). Shows
    how much of the failure is the order search."""
    return solve_with(inst, max_orders=10 ** 6)


def solve_any_order(inst, limit=24):
    """Is there a routing order of the nets whose finished zones pass the
    check? The tool itself picks the order with the fewest trapped vias and
    the shortest paths, before the zones exist; this asks what choosing by the
    final check would give. Up to `limit` orders, each a full run."""
    import kicad_splitplane as sp

    class One:                                           # stands in for itertools in the module
        def __init__(self, order):
            self.order = order

        def permutations(self, nets):
            return [self.order]

    orders = list(itertools.permutations(sorted(inst["nets"])))
    if len(orders) > limit:
        random.Random(0).shuffle(orders)
        orders = orders[:limit]
    real = sp.itertools
    try:
        for order in orders:
            sp.itertools = One(order)
            if solve(inst)["ok"]:
                return True
        return False
    finally:
        sp.itertools = real


def make(family, params, seed):
    rng = random.Random(seed)
    if family in ("planted", "walled", "streets"):
        for _ in range(20):
            inst = (gen_streets if family == "streets" else gen_planted)(rng, **params)
            if inst:
                return inst
        return None
    return gen_random(rng, clustered=family == "clustered", **params)


def run_one(job):
    family, params, seed = job
    inst = make(family, params, seed)
    if inst is None:
        return {"family": family, **params, "seed": seed, "skipped": True}
    return {"family": family, **params, "seed": seed, "vias": inst["text"].count("(via "), **solve(inst)}


PARAMS = {"planted": ("k", "pitch", "style", "density"),
          "walled": ("k", "pitch", "style", "density", "walls"),
          "streets": ("k", "nx", "ny", "style", "density"), "uniform": ("k", "m", "n_obs"),
          "clustered": ("k", "m", "n_obs")}


def rerun_one(row):
    """A board that was not solved, with the code as it is now."""
    inst = make(row["family"], {p: row[p] for p in PARAMS[row["family"]]}, row["seed"])
    keep = {k: row[k] for k in ("family", "seed", "vias") + PARAMS[row["family"]] if k in row}
    return {**keep, "was": row["kinds"], **solve(inst)}


def retry_one(row):
    """A failed instance again: on a grid twice as fine, without the border
    smoothing, and (5+ nets) with every routing order. Tells how much of the
    failure is grid, smoothing and order."""
    inst = make(row["family"], {p: row[p] for p in PARAMS[row["family"]]}, row["seed"])
    row = dict(row)
    row["raw"] = solve(inst, smooth=False)["ok"]
    row["fine"] = solve(inst, res=0.25)["ok"]
    row["anyorder"] = solve_any_order(inst)
    # Paths keep further away from other nets' vias and paths (default 0.35 mm
    # on top of the gap): with 1.0 mm two paths are at least width + gap apart.
    row["far"] = solve_with(inst, keepout=0.75)["ok"] or solve_with(inst, keepout=1.0)["ok"]
    if row["k"] >= 5:
        row["orders"] = solve_all_orders(inst)["ok"]
    return row


def jobs(n):
    out = []
    for k, pitch, style, density in itertools.product((2, 3, 4, 5, 6), (5.0, 3.0, 2.5, 2.0), ("blob", "maze"),
                                                      (0.2, 0.5, 0.9)):
        p = {"k": k, "pitch": pitch, "style": style, "density": density}
        out += [("planted", p, s) for s in range(n)]
    for k, pitch, style, density, walls in itertools.product((2, 3, 4, 5, 6), (5.0, 3.0), ("blob", "maze"),
                                                             (0.2, 0.5), (0.5, 0.8)):
        p = {"k": k, "pitch": pitch, "style": style, "density": density, "walls": walls}
        out += [("walled", p, s) for s in range(n)]
    for k, (nx, ny), style, density in itertools.product((2, 3, 4, 6), ((5, 4), (7, 5), (9, 7)), ("blob", "maze"),
                                                         (0.15, 0.4)):
        p = {"k": k, "nx": nx, "ny": ny, "style": style, "density": density}
        out += [("streets", p, s) for s in range(n)]
    for (nx, ny), density in itertools.product(((5, 4), (6, 4)), (0.3, 0.5)):
        p = {"k": 2, "nx": nx, "ny": ny, "style": "mixed", "density": density}
        out += [("streets", p, s) for s in range(n)]
    for family, k, m, n_obs in itertools.product(("uniform", "clustered"), (2, 3, 4, 5, 6), (3, 6, 10),
                                                 (0, 30)):
        p = {"k": k, "m": m, "n_obs": n_obs}
        out += [(family, p, s) for s in range(n)]
    return out


# ----------------------------------------------------------------------------
# Tables
# ----------------------------------------------------------------------------
def wilson(ok, n, z=1.96):
    """95 % confidence interval of a success rate."""
    if n == 0:
        return 0.0, 1.0
    p = ok / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    half = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return max(0.0, c - half), min(1.0, c + half)


def table(rows, keys, title):
    print(f"\n{title}")
    groups = defaultdict(list)
    for r in rows:
        groups[tuple(r[k] for k in keys)].append(r)
    print("  " + "  ".join(f"{k:>8}" for k in keys) + "      n   solved        95% CI  tried   raw  fine  orders  anyord   far  either  failures")
    for g in sorted(groups):
        rs = groups[g]
        n, ok = len(rs), sum(r["ok"] for r in rs)
        lo, hi = wilson(ok, n)
        fails = [r for r in rs if not r["ok"]]
        tried = sum(1 for r in fails if "fine" in r)
        raw = sum(1 for r in fails if r.get("raw"))
        fine = sum(1 for r in fails if r.get("fine"))
        orders = sum(1 for r in fails if r.get("orders"))
        anyord = sum(1 for r in fails if r.get("anyorder"))
        far = sum(1 for r in fails if r.get("far"))
        either = sum(1 for r in fails if any(r.get(c) for c in ("raw", "fine", "orders", "anyorder", "far")))
        kinds = Counter(k for r in fails for k in r["kinds"])
        print("  " + "  ".join(f"{str(v):>8}" for v in g) +
              f"  {n:5d}  {100 * ok / n:6.1f}%  {100 * lo:5.1f}-{100 * hi:5.1f}%  {tried:5d}  {raw:4d} {fine:5d}  {orders:6d}  {anyord:6d}  {far:4d}  {either:6d}  "
              + ", ".join(f"{k} {c}" for k, c in kinds.most_common()))


def report(path):
    rows = [json.loads(l) for l in open(path)]
    skipped = sum(1 for r in rows if r.get("skipped"))
    rows = [r for r in rows if not r.get("skipped")]
    print(f"{len(rows)} instances ({skipped} planted instances not generated), "
          f"median time {sorted(r['t'] for r in rows)[len(rows) // 2]} s")
    pl = [r for r in rows if r["family"] == "planted"]
    if pl:
        table(pl, ["k"], "PLANTED (a solution exists) by number of nets")
        table(pl, ["pitch", "style"], "PLANTED by corridor width and shape")
        table(pl, ["density"], "PLANTED by via density")
        table(pl, ["pitch", "style", "density"], "PLANTED by all three")
        table(pl, ["k", "pitch", "style"], "PLANTED by nets, corridor width and shape")
    wl = [r for r in rows if r["family"] == "walled"]
    if wl:
        table(wl, ["k"], "WALLED (a solution exists) by number of nets")
        table(wl, ["walls", "style"], "WALLED by share of walled borders and shape")
        table(wl, ["pitch", "density"], "WALLED by corridor width and via density")
        table(wl, ["k", "walls", "style"], "WALLED by nets, walls and shape")
    st = [r for r in rows if r["family"] == "streets"]
    if st:
        table(st, ["k"], "STREETS (a solution exists) by number of nets")
        table(st, ["nx", "density"], "STREETS by size and share of crossings with a via")
        table(st, ["k", "style", "density"], "STREETS by nets, shape and share of crossings with a via")
    for fam in ("clustered", "uniform"):
        rs = [r for r in rows if r["family"] == fam]
        if rs:
            table(rs, ["k"], f"{fam.upper()} (solvability unknown) by number of nets")
            table(rs, ["m", "n_obs"], f"{fam.upper()} by vias per net and number of obstacle vias")
            table(rs, ["k", "m"], f"{fam.upper()} by nets and vias per net")


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--n", type=int, default=30, help="instances per configuration")
    r.add_argument("--out", default="bench/results.jsonl")
    r.add_argument("--jobs", type=int, default=os.cpu_count())
    r.add_argument("--only", choices=["planted", "walled", "streets", "uniform", "clustered"], nargs="+")
    rr = sub.add_parser("rerun")
    rr.add_argument("path")
    rr.add_argument("out")
    rr.add_argument("--jobs", type=int, default=os.cpu_count())
    for name in ("retry", "table"):
        t = sub.add_parser(name)
        t.add_argument("path")
        t.add_argument("--jobs", type=int, default=os.cpu_count())
        t.add_argument("--sample", type=int, default=160, help="retry at most this many failures")
    a = ap.parse_args()
    if a.cmd == "table":
        return report(a.path)
    from multiprocessing import Pool
    t0 = time.time()
    if a.cmd == "rerun":
        rows = [json.loads(l) for l in open(a.path)]
        cols = ("family", "seed", "vias", "ok", "kinds", "t")
        done = [{k: r[k] for k in cols + PARAMS[r["family"]] if k in r} for r in rows
                if not r.get("skipped") and r["ok"]]              # solved before: the same now
        todo = [r for r in rows if not r.get("skipped") and not r["ok"]]
        with Pool(a.jobs) as pool, open(a.out, "w") as f:
            f.writelines(json.dumps(r) + "\n" for r in done)
            for i, res in enumerate(pool.imap_unordered(rerun_one, todo), 1):
                f.write(json.dumps(res) + "\n")
                f.flush()
                if i % 100 == 0:
                    print(f"{i}/{len(todo)}  {time.time() - t0:.0f} s", flush=True)
        return report(a.out)
    if a.cmd == "retry":
        rows = [json.loads(l) for l in open(a.path)]
        todo = [r for r in rows if not r.get("skipped") and not r["ok"] and "fine" not in r]
        if len(todo) > a.sample:                         # a random sample is enough for the rates
            todo = random.Random(0).sample(todo, a.sample)
        keep = [r for r in rows if r not in todo]
        with Pool(a.jobs) as pool:
            for i, res in enumerate(pool.imap_unordered(retry_one, todo), 1):
                keep.append(res)
                print(f"retry {i}/{len(todo)}  {time.time() - t0:.0f} s", flush=True)
        with open(a.path, "w") as f:
            f.writelines(json.dumps(r) + "\n" for r in keep)
        return report(a.path)
    todo = [j for j in jobs(a.n) if not a.only or j[0] in a.only]
    random.Random(0).shuffle(todo)                       # slow configurations spread out
    with Pool(a.jobs) as pool, open(a.out, "w") as f:
        for i, res in enumerate(pool.imap_unordered(run_one, todo), 1):
            f.write(json.dumps(res) + "\n")
            f.flush()
            if i % 100 == 0:
                print(f"{i}/{len(todo)}  {time.time() - t0:.0f} s", flush=True)
    report(a.out)


if __name__ == "__main__":
    main()
