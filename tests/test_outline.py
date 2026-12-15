"""Board outlines the simple reader cannot close go to the thorough reader;
outlines the simple reader handles stay exactly as they were."""
import math, os, sys
sys.path[:0] = [os.path.join(os.path.dirname(__file__), "..")]
import pytest
import kicad_splitplane as sp
from shapely.geometry import Point, Polygon

HEAD = ('(kicad_pcb (version 20240108) (generator "test")\n'
        '(layers (0 "F.Cu" signal) (2 "In2.Cu" power) (31 "B.Cu" signal) (44 "Edge.Cuts" user))\n')
VIAS = "".join(f'(via (at {x} {y}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net "{n}"))\n'
               for x, y, n in [(5, 5, "A"), (35, 5, "A"), (5, 25, "B"), (35, 25, "B"), (20, 15, "GND")])


def board(edge):
    return sp.parse_sexpr(HEAD + edge + VIAS + ")\n")


def line(x0, y0, x1, y1):
    return f'(gr_line (start {x0} {y0}) (end {x1} {y1}) (layer "Edge.Cuts"))\n'


def test_simple_outlines_are_unchanged():
    for edge in ['(gr_rect (start 0 0) (end 40 30) (layer "Edge.Cuts"))\n',
                 line(0, 0, 40, 0) + line(40, 0, 40, 30) + line(40, 30, 0, 30) + line(0, 30, 0, 0)]:
        b = board(edge)
        assert sp.board_outline(b).equals(sp._outline_simple(b))
        assert abs(sp.board_outline(b).area - 1200) < 1e-9


def test_line_ends_that_miss_each_other():
    edge = line(0, 0, 40, 0) + line(40.004, 0, 40, 30) + line(40, 30.003, 0, 30) + line(0, 30, 0.002, 0)
    b = board(edge)
    with pytest.raises(ValueError):
        sp._outline_simple(b)
    assert abs(sp.board_outline(b).area - 1200) < 0.5


def test_arcs_of_the_kicad_5_format():
    # 40 x 30 with corners rounded by 5: (start = centre) (end = where the arc begins) (angle)
    edge = (line(5, 0, 35, 0) + line(40, 5, 40, 25) + line(35, 30, 5, 30) + line(0, 25, 0, 5)
            + "(gr_arc (start 35 5) (end 35 0) (angle 90) (layer Edge.Cuts))\n"
            + "(gr_arc (start 35 25) (end 40 25) (angle 90) (layer Edge.Cuts))\n"
            + "(gr_arc (start 5 25) (end 5 30) (angle 90) (layer Edge.Cuts))\n"
            + "(gr_arc (start 5 5) (end 0 5) (angle 90) (layer Edge.Cuts))\n")
    area = sp.board_outline(board(edge)).area
    assert abs(area - (1200 - (4 - math.pi) * 25)) < 0.5


def test_round_board_and_cutout():
    b = board('(gr_circle (center 20 15) (end 50 15) (layer "Edge.Cuts"))\n'
              '(gr_rect (start 10 10) (end 14 14) (layer "Edge.Cuts"))\n')
    # the simple reader takes the first rectangle it finds; the circle around it says that is a cut-out
    for out in (sp._outline_thorough(b), sp.board_outline(b)):
        assert abs(out.area - (math.pi * 900 - 16)) < 15 and len(out.interiors) == 1


FRAME = line(0, 0, 40, 0) + line(40, 0, 40, 30) + line(40, 30, 0, 30) + line(0, 30, 0, 0)


@pytest.mark.parametrize("cut, area", [
    ('(gr_circle (center 20 10) (end 22 10) (layer "Edge.Cuts"))\n', math.pi * 4),
    ('(gr_rect (start 15 8) (end 19 12) (layer "Edge.Cuts"))\n', 16),
    ('(gr_poly (pts (xy 15 8) (xy 19 8) (xy 19 12) (xy 15 12)) (layer "Edge.Cuts"))\n', 16),
    ('(footprint "Slot" (layer "F.Cu") (at 20 10)\n'
     '(fp_rect (start -2 -1) (end 2 1) (layer "Edge.Cuts")))\n', 8)])
def test_cutouts_inside_the_outline(cut, area):
    """Cut-outs the simple reader does not read are cut out of its outline;
    the outer outline stays exactly as it was."""
    out = sp.board_outline(board(FRAME + cut))
    assert len(out.interiors) == 1 and abs(out.area - (1200 - area)) < 0.2
    assert Polygon(out.exterior).equals(sp._outline_simple(board(FRAME)))


def test_a_closed_shape_around_pads_is_no_cutout():
    # a circle on Edge.Cuts around the GND via at (20, 15): not a hole in the board
    out = sp.board_outline(board(FRAME + '(gr_circle (center 20 15) (end 22 15) (layer "Edge.Cuts"))\n'))
    assert len(out.interiors) == 0 and abs(out.area - 1200) < 1e-9


def test_split_keeps_clear_of_a_round_cutout():
    cut = '(gr_circle (center 20 15) (end 23 15) (layer "Edge.Cuts"))\n'
    vias = "".join(f'(via (at {x} {y}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net "{n}"))\n'
                   for x, y, n in [(5, 5, "A"), (35, 5, "A"), (5, 25, "B"), (35, 25, "B")])
    r = sp.compute(HEAD + FRAME + cut + vias + ")\n", "In2.Cu", ["A", "B"])
    hole = Point(20, 15).buffer(3)
    assert all(z.intersection(hole).area < 0.01 for z in r.regions.values())


def test_outline_inside_a_footprint():
    fp = ('(footprint "Outline" (layer "F.Cu") (at 100 50 90)\n'
          '(fp_line (start -20 -15) (end 20 -15) (layer "Edge.Cuts"))\n'
          '(fp_line (start 20 -15) (end 20 15) (layer "Edge.Cuts"))\n'
          '(fp_line (start 20 15) (end -20 15) (layer "Edge.Cuts"))\n'
          '(fp_line (start -20 15) (end -20 -15) (layer "Edge.Cuts")))\n')
    vias = "".join(f'(via (at {x} {y}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net "A"))\n'
                   for x, y in [(95, 40), (105, 60)])
    out = sp.board_outline(sp.parse_sexpr(HEAD + fp + vias + ")\n"))
    x0, y0, x1, y1 = out.bounds
    assert (round(x0), round(y0), round(x1), round(y1)) == (85, 30, 115, 70)    # turned by 90 degrees


def test_an_outline_that_misses_the_pads_is_refused():
    # the only closed shape is a small circle away from all vias
    b = board('(gr_circle (center 100 100) (end 102 100) (layer "Edge.Cuts"))\n' + line(0, 0, 40, 0))
    assert sp._outline_thorough(b) is None
    with pytest.raises(ValueError, match="closed board outline"):
        sp.board_outline(b)


def test_split_on_a_board_with_a_gappy_outline():
    edge = line(0, 0, 40, 0) + line(40.004, 0, 40, 30) + line(40, 30.003, 0, 30) + line(0, 30, 0.002, 0)
    r = sp.compute(HEAD + edge + VIAS + ")\n", "In2.Cu", ["A", "B"])
    assert r.ok, r.log
