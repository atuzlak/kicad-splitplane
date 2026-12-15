"""What is reported about a finished split: necks that separate no vias are a
note, and (with suggest) the net to take off the layer. The zones never change."""
import math, os, sys
HERE = os.path.dirname(__file__)
ROOT = os.path.join(HERE, "..")
sys.path[:0] = [ROOT, HERE]
import kicad_splitplane as sp
import kicad_splitplane_mcp as mcp

LAYER = "In2.Cu"


def board(vias, w=40, h=30):
    names = list(dict.fromkeys(n for *_, n in vias))
    num = {n: i + 1 for i, n in enumerate(names)}
    return ('(kicad_pcb (version 20221018) (generator pcbnew)\n (layers (0 "F.Cu" signal) (1 "In1.Cu" signal) '
            '(2 "In2.Cu" signal) (31 "B.Cu" signal) (44 "Edge.Cuts" user))\n (net 0 "")\n'
            + "".join(f' (net {i} "{n}")\n' for n, i in num.items())
            + f' (gr_rect (start 0 0) (end {w} {h}) (layer "Edge.Cuts"))\n'
            + "".join(f' (via (at {x:.3f} {y:.3f}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net {num[n]}))\n'
                      for x, y, n in vias) + ")\n")


def ring(x, y, r=2.6, n=10):
    """GND vias around an empty spot: copper gets in between them, but not 1 mm wide."""
    return [(x + r * math.cos(2 * math.pi * i / n), y + r * math.sin(2 * math.pi * i / n), "GND") for i in range(n)]


def pocket():
    """+5V on the left around an empty ring of GND vias, +3V3 on the right."""
    return board([(3, 3, "+5V"), (3, 27, "+5V"), (17, 3, "+5V"), (17, 27, "+5V"),
                  (24, 3, "+3V3"), (37, 15, "+3V3"), (24, 27, "+3V3")] + ring(10, 15))


def test_a_neck_into_an_empty_pocket_is_a_note():
    r = sp.compute(pocket(), LAYER, ["+5V", "+3V3"])
    strict = []
    assert not sp.check(r.regions, r.seeds, 1.0, strict, r.holes, 0.5)       # the zone does get thin ...
    assert [l for l in strict if l.startswith("!")] == ["! +5V: has a neck narrower than 1.0 mm"]
    assert r.ok and sp.summary(r)["warnings"] == []                          # ... where no via of +5V is
    assert any(l.startswith("+5V: narrower than 1.0 mm in places, but only towards copper without a via") for l in r.log)
    assert r.log[-1] == "OK: one connected zone per net, every via and pad joined at 1.0 mm"


def test_a_neck_that_separates_vias_stays_a_warning():
    # the same ring with a via of +5V inside: now the neck carries its current
    r = sp.compute(pocket().replace(' (via (at 3.000 3.000)', ' (via (at 10.000 15.000)', 1), LAYER, ["+5V", "+3V3"])
    assert not r.ok and "+5V: has a neck narrower than 1.0 mm" in sp.summary(r)["warnings"]
    assert r.impossible and r.impossible[0]["net"] == "+5V"                  # and no split can do better


def test_the_zones_do_not_depend_on_the_report(monkeypatch):
    a = sp.compute(pocket(), LAYER, ["+5V", "+3V3"])
    monkeypatch.setattr(sp, "_harmless_necks", lambda regions, seeds, min_neck, lines, *rest: lines)
    b = sp.compute(pocket(), LAYER, ["+5V", "+3V3"])
    assert a.ok and not b.ok and a.params == b.params
    assert all(a.regions[n].equals_exact(b.regions[n], 0) for n in a.regions)


def three(inside):
    """Three nets; a via of `inside` sits in a ring of GND vias that no 1 mm copper passes."""
    return board([(3, 3, "+5V"), (3, 27, "+5V"), (20, 3, "+3V3"), (20, 27, "+3V3"), (37, 3, "+1V8"), (37, 27, "+1V8"),
                  (10, 15, inside)] + ring(10, 15))


NETS = ["+5V", "+3V3", "+1V8"]


def test_suggest_names_the_net_to_take_off():
    text = three("+5V")
    plain, r = sp.compute(text, LAYER, NETS), sp.compute(text, LAYER, NETS, suggest=True)
    assert not plain.ok and plain.without is None and "clean_without" not in sp.summary(plain)
    assert sp.SUGGEST_HINT in plain.log
    assert r.without == ["+5V"] and sp.summary(r)["clean_without"] == ["+5V"] and not r.ok
    assert any(l.startswith("without +5V on In2.Cu (3 vias/pads) the split of the other nets has no warnings") for l in r.log)
    assert all(plain.regions[n].equals_exact(r.regions[n], 0) for n in NETS)
    assert sp.compute(text, LAYER, ["+3V3", "+1V8"]).ok                      # and it is true


def test_suggest_when_no_single_net_helps_or_nothing_is_wrong():
    two = three("+5V")
    stuck = board([(3, 3, "+5V"), (3, 27, "+5V"), (10, 15, "+5V"), (20, 3, "+3V3"), (20, 27, "+3V3"), (28, 15, "+3V3"),
                   (37, 3, "+1V8"), (37, 27, "+1V8")] + ring(10, 15) + ring(28, 15))
    r = sp.compute(stuck, LAYER, NETS, suggest=True)
    assert r.without == [] and "taking a single net off the layer does not give a split without warnings" in r.log
    clean = sp.compute(two, LAYER, ["+3V3", "+1V8"], suggest=True)           # two nets: nothing to suggest
    assert clean.ok and clean.without is None and sp.SUGGEST_HINT not in clean.log


def test_suggest_on_the_command_line_and_over_mcp(tmp_path, capsys):
    path = tmp_path / "b.kicad_pcb"
    path.write_text(three("+5V"), encoding="utf-8")
    assert sp.main([str(path), "--nets", *NETS, "--suggest"]) == 1
    assert "without +5V on In2.Cu" in capsys.readouterr().out
    out = mcp.split_plane(str(path), NETS, suggest=True, out_path=str(tmp_path / "c.kicad_pcb"))
    assert out["clean_without"] == ["+5V"] and not out["ok"]
