#!/usr/bin/env python3
"""The figure of the note.

(a) The board: a grid of free streets between square blocks (hatched), with a
    split. In the theorem the blocks are holes of the region; in the corollary
    they are filled with round obstacles.
(b) One crossing: the points where a skeleton of width 0.8 can be, because the
    open disc of radius 0.4 around them lies in the streets.

Needs numpy, matplotlib and shapely 2.   python make_figure.py
"""
import itertools

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Circle, PathPatch, Rectangle
from matplotlib.path import Path
from shapely.geometry import LineString, Point, box
from shapely.ops import unary_union

PITCH, W = 2.0, 1.0
RED, BLUE, GREY, DARK = "#D55E00", "#0072B2", "#D9D9D9", "#404040"


def grid(m, n):
    verts = [(i, j) for i in range(m) for j in range(n)]
    edges = [((i, j), (i + 1, j)) for i in range(m - 1) for j in range(n)] + \
            [((i, j), (i, j + 1)) for i in range(m) for j in range(n - 1)]
    return verts, edges


def board(edges):
    """Union of the rectangles that reach W/2 to every side of an edge."""
    rects = []
    for (a, b) in edges:
        x0, x1 = sorted((PITCH * a[0], PITCH * b[0]))
        y0, y1 = sorted((PITCH * a[1], PITCH * b[1]))
        rects.append(box(x0 - W / 2, y0 - W / 2, x1 + W / 2, y1 + W / 2))
    return unary_union(rects)


def connected(sub, edges):
    sub = set(sub)
    if not sub:
        return False
    start = next(iter(sub))
    seen, todo = {start}, [start]
    while todo:
        a = todo.pop()
        for u, v in edges:
            for p, q in ((u, v), (v, u)):
                if p == a and q in sub and q not in seen:
                    seen.add(q)
                    todo.append(q)
    return seen == sub


def two_subgraphs(verts, edges, A, B):
    """Two disjoint connected vertex sets through A and B with as few vertices
    as possible, by brute force; None if there are none."""
    free = [v for v in verts if v not in A and v not in B]
    best = None
    for ka in range(len(free) + 1):
        for extra_a in itertools.combinations(free, ka):
            a_set = set(A) | set(extra_a)
            if not connected(a_set, edges):
                continue
            rest = [v for v in free if v not in a_set]
            for kb in range(len(rest) + 1):
                if best and len(a_set) + len(B) + kb >= best[0]:
                    break
                hit = None
                for extra_b in itertools.combinations(rest, kb):
                    b_set = set(B) | set(extra_b)
                    if connected(b_set, edges):
                        hit = b_set
                        break
                if hit:
                    best = (len(a_set) + len(hit), a_set, hit)
                    break
    return None if best is None else (best[1], best[2])


def spanning_tree(sub, edges):
    sub = set(sub)
    start = min(sub)
    seen, todo, tree = {start}, [start], []
    while todo:
        a = todo.pop(0)
        for u, v in edges:
            for p, q in ((u, v), (v, u)):
                if p == a and q in sub and q not in seen:
                    seen.add(q)
                    todo.append(q)
                    tree.append((p, q))
    return tree


def draw_polygon(ax, poly, **kw):
    polys = getattr(poly, "geoms", [poly])
    for pg in polys:
        verts, codes = [], []
        for ring in [pg.exterior] + list(pg.interiors):
            xy = list(ring.coords)
            verts += xy
            codes += [Path.MOVETO] + [Path.LINETO] * (len(xy) - 2) + [Path.CLOSEPOLY]
        ax.add_patch(PathPatch(Path(verts, codes), **kw))


def rectangle(m, n):
    return box(-W / 2, -W / 2, PITCH * (m - 1) + W / 2, PITCH * (n - 1) + W / 2)


WIDTH = 0.8          # the width of the nets in panel (b)
ROOM = 0.125 ** 0.5
HATCH = "#8C8C8C"
GREEN, GREEN_EDGE = "#7FBF7F", "#2E7D32"

plt.rcParams["hatch.linewidth"] = 0.5


def hatched(ax, cx, cy, lw=0.5):
    ax.add_patch(Rectangle((cx - 0.5, cy - 0.5), 1, 1, facecolor=GREY, edgecolor=HATCH,
                           hatch="//////", linewidth=0, zorder=2))
    ax.add_patch(Rectangle((cx - 0.5, cy - 0.5), 1, 1, fill=False, edgecolor=DARK,
                           linewidth=lw, zorder=3))


def panel_board(ax, m, n, A, B):
    draw_polygon(ax, rectangle(m, n), facecolor="white", edgecolor=DARK, linewidth=0.9)
    for i in range(m - 1):
        for j in range(n - 1):
            hatched(ax, PITCH * i + 1, PITCH * j + 1)
    verts, edges = grid(m, n)
    sol = two_subgraphs(verts, edges, A, B)
    assert sol is not None
    for sub, colour in zip(sol, (RED, BLUE)):
        tree = spanning_tree(sub, edges)
        lines = [LineString([(PITCH * p[0], PITCH * p[1]), (PITCH * q[0], PITCH * q[1])])
                 for p, q in tree]
        draw_polygon(ax, unary_union(lines).buffer(W / 2, quad_segs=32), facecolor=colour,
                     edgecolor="none", alpha=0.35)
        for p, q in tree:
            ax.plot([PITCH * p[0], PITCH * q[0]], [PITCH * p[1], PITCH * q[1]],
                    color=colour, linewidth=1.6, solid_capstyle="round")
    for term, colour in ((A, RED), (B, BLUE)):
        for v in term:
            ax.add_patch(Circle((PITCH * v[0], PITCH * v[1]), W / 4, facecolor=colour,
                                edgecolor="black", linewidth=0.6, zorder=5))
    ax.set_title("(a) the board, and a split", fontsize=9)
    ax.set_xlim(-0.56, PITCH * (m - 1) + 0.56)
    ax.set_ylim(-0.56, PITCH * (n - 1) + 0.56)
    ax.set_aspect("equal")
    ax.axis("off")


def panel_crossing(ax):
    """A vertex with four neighbours; the streets alone, and the width 0.8."""
    edges = [((0, 0), (1, 0)), ((0, 0), (-1, 0)), ((0, 0), (0, 1)), ((0, 0), (0, -1)),
             ((1, 0), (1, 1)), ((1, 0), (1, -1)), ((-1, 0), (-1, 1)), ((-1, 0), (-1, -1)),
             ((0, 1), (1, 1)), ((0, 1), (-1, 1)), ((0, -1), (1, -1)), ((0, -1), (-1, -1))]
    streets = board(edges)
    lim = 1.62
    ax.add_patch(Rectangle((-lim, -lim), 2 * lim, 2 * lim, facecolor="white", edgecolor="none"))
    w1 = WIDTH
    allowed = streets.buffer(-w1 / 2, quad_segs=64)      # round joins: the true distance
    draw_polygon(ax, allowed, facecolor=GREEN, edgecolor=GREEN_EDGE, linewidth=0.7, zorder=2)
    for sx in (1, -1):
        for sy in (1, -1):
            hatched(ax, sx, sy)
    ax.add_patch(Circle((0, 0), ROOM, facecolor="none", edgecolor="black", linewidth=0.9,
                        linestyle="--", zorder=7))
    ax.set_title("(b) one crossing", fontsize=9)
    ax.set_xlim(-lim, lim)
    ax.set_ylim(-lim, lim)
    ax.set_aspect("equal")
    ax.axis("off")
    far = 0.0
    for t in np.arange(0.0, 0.5, 0.0002):
        if allowed.contains(Point(t, t)):
            far = max(far, 2 ** 0.5 * t)
    print("crossing: on the diagonals the green region ends %.4f from the vertex (room %.4f)"
          % (far, ROOM))
    assert far < ROOM
    print("crossing: the green band reaches %.4f to each side of a centre line"
          % ((W - w1) / 2))


def main():
    fig, axes = plt.subplots(1, 2, figsize=(5.6, 2.9),
                             gridspec_kw=dict(width_ratios=[9.12 / 7.12, 1.0]))
    panel_board(axes[0], 5, 4, A=[(0, 0), (0, 3), (3, 2)], B=[(4, 0), (4, 3), (1, 1)])
    panel_crossing(axes[1])
    fig.tight_layout(pad=0.3, w_pad=1.2)
    fig.savefig("blocks.pdf", bbox_inches="tight", pad_inches=0.03)
    fig.savefig("blocks.png", dpi=220, bbox_inches="tight", pad_inches=0.03)


if __name__ == "__main__":
    main()
