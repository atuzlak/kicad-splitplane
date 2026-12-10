"""What no split can do: a net that cannot be joined at the minimum width even
with the whole layer to itself (prove_impossible)."""
import math
import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import kicad_splitplane as sp

DEMO = os.path.join(os.path.dirname(__file__), "..", "examples", "demo_board.kicad_pcb")

HEAD = ('(kicad_pcb (version 20240108) (generator "test")\n'
        '(layers (0 "F.Cu" signal) (1 "In1.Cu" power) (2 "In2.Cu" power) (31 "B.Cu" signal) (44 "Edge.Cuts" user))\n'
        '(gr_rect (start 0 0) (end 30 20) (layer "Edge.Cuts"))\n')


def _via(x, y, net):
    return f'(via (at {x:.4f} {y:.4f}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net "{net}"))\n'


def _board(fence, radius=2.0):
    """+5V at (5, 5) and (20, 10), +3V3 at the top; around the +5V via at
    (20, 10) a ring of `fence` GND vias."""
    vias = [(5, 5, "+5V"), (20, 10, "+5V"), (5, 15, "+3V3"), (25, 15, "+3V3")]
    vias += [(20 + radius * math.cos(2 * math.pi * i / fence), 10 + radius * math.sin(2 * math.pi * i / fence), "GND")
             for i in range(fence)]
    return HEAD + "".join(_via(*v) for v in vias) + ")\n"


def test_fenced_in_via_cannot_be_reached_at_all():
    # 16 vias on a circle of radius 2: 0.78 mm apart, their clearances (0.55 mm each) overlap
    r = sp.compute(_board(16), "In2.Cu", ["+5V", "+3V3"])
    assert not r.ok
    (f,) = r.impossible
    assert f["net"] == "+5V" and f["widest_mm"] == 0 and len(f["vias"]) == 1
    assert any(line.startswith("+5V: no split can connect") for line in r.log)
    assert sp.summary(r)["impossible"] == r.impossible


def test_narrow_gaps_give_the_widest_copper_that_fits():
    # 8 vias on the circle: 1.53 mm apart, minus 2 x 0.55 mm clearance leaves 0.43 mm
    r = sp.compute(_board(8), "In2.Cu", ["+5V", "+3V3"])
    assert not r.ok
    (f,) = r.impossible
    assert f["net"] == "+5V" and 0.41 <= f["widest_mm"] <= 0.44
    assert f["near"] is not None and abs(math.hypot(f["near"][0] - 20, f["near"][1] - 10) - 2.0) < 0.4
    assert any("no split can join" in line and "only 0.4" in line for line in r.log)


def test_wide_gaps_are_not_called_impossible():
    # 4 vias on the circle: 2.83 mm apart, 1.73 mm of room between them
    text = _board(4)
    board = sp.parse_sexpr(text)
    seeds = sp.collect_seeds(board, "In2.Cu", {"+5V", "+3V3"})
    found = sp.prove_impossible(["+5V", "+3V3"], seeds, sp.board_outline(board), sp.collect_holes(board, "In2.Cu"))
    assert found == []
    r = sp.compute(text, "In2.Cu", ["+5V", "+3V3"])
    assert r.impossible == [] and "impossible" not in sp.summary(r)


def test_a_split_without_warnings_says_nothing():
    r = sp.compute(open(DEMO, encoding="utf-8").read(), "In2.Cu", ["+5V", "+3V3", "+1V8"])
    assert r.ok
    assert r.impossible == [] and not any("no split can" in line or "each net alone" in line for line in r.log)


def _pads(*pads):
    """Through-hole pads of GND in one footprint at (10, 10), on the test board."""
    body = "".join(f'(pad "{i}" thru_hole {p} (layers "*.Cu" "*.Mask") (net "GND"))\n' for i, p in enumerate(pads, 1))
    board = sp.parse_sexpr(HEAD + f'(footprint "x" (layer "F.Cu") (at 10 10)\n{body})\n)\n')
    return sp.collect_holes(board, "In2.Cu")


def test_a_pad_drawn_as_its_bounding_box_counts_with_its_true_copper():
    # The split treats a rounded rectangle as its bounding box. For the proof
    # that would be an obstacle drawn too large: there it is the true outline.
    exact = _pads("circle (at 0 0) (size 2 2) (drill 1)", "oval (at 4 0) (size 3 1.5) (drill 1)",
                  "rect (at 8 0) (size 2 2) (drill 1)")
    assert [h.core for h in exact] == [None, None, None]
    (rounded,) = _pads("roundrect (at 0 0 45) (size 2 2) (drill 1) (roundrect_rratio 0.25)")
    assert rounded.shape.contains(rounded.core)
    assert abs(rounded.core.area - (4 - (4 - math.pi) * 0.25)) < 0.01           # corners of radius 0.5
    # anything else: only the drill hole is certain
    for pad in ("custom (at 0 0) (size 1.5 1.5) (drill 0.8) (options (clearance outline) (anchor circle))",
                "rect (at 0 0) (size 2 2) (drill 0.8 (offset 0.6 0))",
                "roundrect (at 0 0) (size 2 2) (drill 0.8) (roundrect_rratio 0.25) (chamfer_ratio 0.2) (chamfer top_left)"):
        (hole,) = _pads(pad)
        assert abs(hole.core.area - math.pi * 0.4 ** 2) < 0.01 and hole.core.centroid.distance(sp.Point(10, 10)) < 1e-6
    outline = sp.box(0, 0, 30, 20)
    assert sp._room("+5V", outline, [rounded], 0.5, 0.5).area > outline.buffer(-0.5).difference(rounded.shape.buffer(0.25)).area

