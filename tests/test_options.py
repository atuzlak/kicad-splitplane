"""Opt-in options: --rules (design rules), --keepouts, --report.
Without them the output must not change (see also test_agents.py)."""
import json, os, shutil, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import pytest
from shapely.geometry import Point, box
import kicad_splitplane as sp

ROOT = os.path.join(os.path.dirname(__file__), "..")
DEMO = os.path.join(ROOT, "examples", "demo_board.kicad_pcb")
NETS = ["+5V", "+3V3", "+1V8"]


def _keepout(layers, pts, pour="not_allowed", name="ko"):
    xy = " ".join(f"(xy {x} {y})" for x, y in pts)
    return (f'\t(zone (net 0) (net_name "") {layers} (uuid "00000000-0000-0000-0000-000000000001")'
            f' (name "{name}") (hatch edge 0.5)\n'
            f'\t\t(keepout (tracks allowed) (vias allowed) (pads allowed) (copperpour {pour})'
            f' (footprints allowed))\n'
            f'\t\t(polygon (pts {xy}))\n\t)\n')


def _with(text, extra):
    end = text.rstrip().rfind(")")
    return text[:end] + extra + ")\n"


STRIP = [(100, 88), (123, 88), (123, 91), (100, 91)]   # cuts the +5V zone of the demo


@pytest.fixture
def demo_text():
    return open(DEMO, encoding="utf-8").read()


def _cli(*args):
    p = subprocess.run([sys.executable, os.path.join(ROOT, "kicad_splitplane.py"), *args],
                       capture_output=True, text=True)
    return p.returncode, p.stdout, p.stderr


# --- keepouts ------------------------------------------------------------------

def test_keepout_areas_filter_layer_and_kind(demo_text):
    text = _with(demo_text,
                 _keepout('(layer "In2.Cu")', [(163, 60), (180, 60), (180, 82), (163, 82)])
                 + _keepout('(layers "F.Cu" "In1.Cu" "In2.Cu" "B.Cu")', [(100, 103), (112, 103), (112, 115), (100, 115)])
                 + _keepout('(layers "*.Cu")', [(140, 60), (142, 60), (142, 62)])
                 + _keepout('(layer "In1.Cu")', [(126, 88), (146, 88), (146, 98)])           # other layer
                 + _keepout('(layer "In2.Cu")', [(126, 88), (146, 88), (146, 98)], "allowed"))  # pours allowed
    areas = sp.keepout_areas(sp.parse_sexpr(text), "In2.Cu")
    assert len(areas) == 3
    assert sp.keepout_areas(sp.parse_sexpr(text), "F.Cu") and len(sp.keepout_areas(sp.parse_sexpr(text), "In1.Cu")) == 3


def test_keepout_hole_and_footprint_zone():
    board = sp.parse_sexpr("""(kicad_pcb
      (zone (net 0) (layer "In2.Cu") (keepout (copperpour not_allowed))
        (polygon (pts (xy 0 0) (xy 10 0) (xy 10 10) (xy 0 10)))
        (polygon (pts (xy 4 4) (xy 6 4) (xy 6 6) (xy 4 6))))
      (footprint "x" (at 50 50)
        (zone (net 0) (layers "F&B.Cu") (keepout (copperpour not_allowed))
          (polygon (pts (xy 48 48) (xy 52 48) (xy 52 52) (xy 48 52))))))""")
    (a,) = sp.keepout_areas(board, "In2.Cu")
    assert a.area == pytest.approx(96) and not a.contains(Point(5, 5))
    (b,) = sp.keepout_areas(board, "B.Cu")
    assert b.contains(Point(50, 50))          # footprint zones are in board coordinates


def test_net_entirely_in_a_keepout_is_reported_not_a_crash(demo_text):
    # All of +1V8's vias inside a keepout: the net has no room left, and its
    # trapped vias have no zone to move towards (crashed up to 0.11.0).
    seeds = sp.collect_seeds(sp.parse_sexpr(demo_text), "In2.Cu", set(NETS))
    v = [(x, y) for x, y, n in seeds if n == "+1V8"]
    x0, y0 = min(x for x, _ in v) - 1.5, min(y for _, y in v) - 1.5
    x1, y1 = max(x for x, _ in v) + 1.5, max(y for _, y in v) + 1.5
    text = _with(demo_text, _keepout('(layer "In2.Cu")', [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]))
    r = sp.compute(text, "In2.Cu", NETS, keepouts=True)
    assert not r.ok
    assert any(l.startswith("! +1V8:") and "keepout" in l for l in r.log)


def test_net_outside_the_outline_is_a_warning_not_ok():
    # B's vias all lie outside the outline read from Edge.Cuts: B gets no zone
    # at all. That was "OK" in 0.12.0 before this check (a distance to empty
    # copper is not a number) and a crash in tidy() when smoothing.
    head = ('(kicad_pcb (version 20240108) (generator "t")\n(layers (0 "F.Cu" signal) (2 "In2.Cu" power) '
            '(31 "B.Cu" signal) (44 "Edge.Cuts" user))\n(gr_rect (start 0 0) (end 30 20) (layer "Edge.Cuts"))\n')
    vias = "".join(f'(via (at {x} {y}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net "{n}"))\n'
                   for x, y, n in [(5, 5, "A"), (25, 5, "A"), (15, 15, "A"), (55, 5, "B"), (75, 15, "B")])
    r = sp.compute(head + vias + ")\n", "In2.Cu", ["A", "B"])
    assert not r.ok
    assert any(l.startswith("! B: got no zone at all") for l in r.log)
    assert not any(l.startswith("! A:") for l in r.log)
    assert "board outline as read from Edge.Cuts: 30.0 x 20.0 mm, from (0.0, 0.0) to (30.0, 20.0)" in r.log


def test_keepouts_off_by_default_changes_nothing(demo_text):
    text = _with(demo_text, _keepout('(layer "In2.Cu")', STRIP))
    plain = sp.compute(text, "In2.Cu", NETS)
    ref = sp.compute(demo_text, "In2.Cu", NETS)
    assert plain.keepouts is None and "keepouts" not in sp.summary(plain)
    assert {n: r.area for n, r in plain.regions.items()} == {n: r.area for n, r in ref.regions.items()}


def test_keepouts_are_left_free_and_zones_stay_connected(demo_text):
    text = _with(demo_text, _keepout('(layer "In2.Cu")', STRIP))
    r = sp.compute(text, "In2.Cu", NETS, keepouts=True)
    strip = box(100, 88, 123, 91)
    assert r.ok and len(r.keepouts) == 1 and sp.summary(r)["keepouts"] == 1
    assert all(reg.intersection(strip).area == 0 for reg in r.regions.values())
    assert all(len(sp._parts(reg)) == 1 for reg in r.regions.values())
    assert any("keepout area(s) on In2.Cu left free" in l for l in r.log)


def test_via_inside_keepout_is_a_warning(demo_text):
    # +5V via at (104, 70)
    text = _with(demo_text, _keepout('(layer "In2.Cu")', [(102, 68), (106, 68), (106, 72), (102, 72)]))
    r = sp.compute(text, "In2.Cu", NETS, keepouts=True)
    assert not r.ok
    assert any("lies in a keepout area" in w for w in sp.summary(r)["warnings"])


# --- design rules ----------------------------------------------------------------

def _project(tmp_path, data, dru=False):
    board = tmp_path / "b.kicad_pcb"
    shutil.copy(DEMO, board)
    (tmp_path / "b.kicad_pro").write_text(json.dumps(data))
    if dru:
        (tmp_path / "b.kicad_dru").write_text("(version 1)")
    return str(board)


def test_rules_patterns_assignments_and_minimum(tmp_path):
    board = _project(tmp_path, {
        "board": {"design_settings": {"rules": {"min_clearance": 0.25, "min_copper_edge_clearance": 0.3}}},
        "net_settings": {
            "classes": [{"name": "Default", "clearance": 0.2}, {"name": "Power", "clearance": 0.4},
                        {"name": "HV", "clearance": 0.9}, {"name": "Inherit", "clearance": None}],
            "netclass_assignments": {"+1V8": ["Inherit"]},
            "netclass_patterns": [{"netclass": "Power", "pattern": "+5?"}]}})
    r = sp.design_rules(board, ["+5V", "+3V3", "+1V8"])
    assert r["classes"] == {"+5V": ["Power"], "+3V3": ["Default"], "+1V8": ["Inherit"]}
    assert r["gap"] == 0.4 and r["edge"] == 0.3 and r["notes"] == []
    # min_clearance wins when it is the largest
    assert sp.design_rules(board, ["+3V3", "+1V8"])["gap"] == 0.25


def test_rules_kicad6_lists_regex_and_dru_note(tmp_path):
    board = _project(tmp_path, {"net_settings": {
        "classes": [{"name": "Default", "clearance": 0.2}, {"name": "HV", "clearance": 0.9, "nets": ["+5V"]},
                    {"name": "Low", "clearance": 0.3}],
        "netclass_patterns": [{"netclass": "Low", "pattern": r"\+[0-9]V[0-9]"}]}}, dru=True)
    r = sp.design_rules(board, ["+5V", "+3V3"])
    assert r["classes"] == {"+5V": ["HV"], "+3V3": ["Low"]} and r["gap"] == 0.9
    assert r["edge"] is None and "kicad_dru" in r["notes"][0]


def test_rules_zero_means_not_set_and_missing_file(tmp_path):
    board = _project(tmp_path, {"board": {"design_settings": {"rules": {"min_clearance": 0.0}}},
                                "net_settings": {"classes": [{"name": "Default", "clearance": 0.0}]}})
    assert sp.design_rules(board, NETS)["gap"] is None
    assert sp.apply_rules(sp.design_rules(board, NETS))[0] == 0.5        # default, not 0
    assert sp.design_rules(str(tmp_path / "none.kicad_pcb"), NETS) is None
    gap, edge, log = sp.apply_rules(None, gap=0.7)
    assert (gap, edge) == (0.7, 0.5) and "no project file" in log[0]


def test_apply_rules_explicit_values_are_minimums():
    rules = {"gap": 0.4, "edge": 0.3, "classes": {"+5V": ["Power"]}, "notes": []}
    assert sp.apply_rules(rules)[:2] == (0.4, 0.3)
    assert sp.apply_rules(rules, gap=0.6, edge=0.1)[:2] == (0.6, 0.3)


def test_cli_rules_json(tmp_path):
    board = _project(tmp_path, {"net_settings": {"classes": [{"name": "Default", "clearance": 0.8}]},
                                "board": {"design_settings": {"rules": {"min_copper_edge_clearance": 0.3}}}})
    code, out, _ = _cli(board, "--nets", *NETS, "--rules", "--json")
    d = json.loads(out)
    assert code == 0 and d["gap"] == 0.8 and d["edge"] == 0.3
    assert d["log"][0].startswith("design rules: gap 0.8 mm")
    zones = [z for z in sp.children(sp.parse_sexpr(open(d["files"]["board"]).read()), "zone")]
    # KiCad fills with the larger of the zone's and the net class's clearance: the zones ask for the 0.8 mm
    assert all(sp.child(sp.child(z, "connect_pads"), "clearance")[1] == "0.800" for z in zones)


# --- the clearance to other nets' pads follows the design rules ---------------------

def _wall():
    """+5V left and right of a column of GND vias that is closed (1.2 mm
    apart) but for one opening of 1.8 mm: there 1.2 mm is free, so 0.7 mm of
    copper with 0.25 mm of clearance and 1.0 mm with 0.1 mm."""
    vias = [(5, 10.25, "+5V"), (25, 10.25, "+5V"), (5, 3, "+3V3"), (10, 3, "+3V3")]
    vias += [(15, round(y, 2), "GND") for i in range(8) for y in (9.35 - 1.2 * i, 11.15 + 1.2 * i) if 0.8 < y < 19.6]
    return ('(kicad_pcb (version 20240108) (generator "test")\n'
            '(layers (0 "F.Cu" signal) (1 "In1.Cu" power) (2 "In2.Cu" power) (31 "B.Cu" signal) (44 "Edge.Cuts" user))\n'
            '(gr_rect (start 0 0) (end 30 20) (layer "Edge.Cuts"))\n'
            + "".join(f'(via (at {x} {y}) (size 0.6) (drill 0.3) (layers "F.Cu" "B.Cu") (net "{n}"))\n'
                      for x, y, n in vias) + ")\n")


def _rules(default, **classes):
    ns = {"classes": [{"name": "Default", "clearance": default}]
          + [{"name": k, "clearance": v, "nets": [k]} for k, v in classes.items()]}
    return {"gap": default, "edge": None, "classes": {}, "notes": [], "net_settings": ns, "min_clearance": None}


def test_rule_clearance_of_any_net():
    rules = _rules(0.2, GND=0.6)
    assert sp.rule_clearance(rules, "GND") == 0.6 and sp.rule_clearance(rules, "+5V") == 0.2
    assert sp.rule_clearance(rules, None) == 0.2                      # copper without a net: the default class
    assert sp.rule_clearance({**rules, "min_clearance": 0.3}, "+5V") == 0.3


def test_without_rules_the_zones_ask_for_half_the_gap():
    r = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"])
    assert not r.ok and r.params["clear"] == 0.25 and "clearance" not in sp.summary(r)
    assert any(line.startswith("! +5V: has a neck") for line in r.log)
    assert any("no split can join" in line and "use a smaller gap if the design rules allow" in line for line in r.log)


def test_clearance_of_the_rules_if_that_is_better():
    # the rules allow 0.1 mm: the same zones, filled with it, have no neck
    r = sp.process(_wall(), "In2.Cu", ["+5V", "+3V3"], rules=_rules(0.1))
    assert r.ok and r.params["clear"] == 0.1 and sp.summary(r)["clearance"] == 0.1
    assert sum("as in the design rules: 0.1 mm instead of 0.25 mm (1 warning(s) with 0.25 mm)" in line
               for line in r.log) == 1
    zones = [z for z in sp.children(sp.parse_sexpr(r.board_text), "zone")]
    assert zones and all(sp.child(sp.child(z, "connect_pads"), "clearance")[1] == "0.100" for z in zones)
    # the zones are those of the split without the rules, but for a pocket of copper between the
    # last via of the column and the board edge, which hangs on a neck and holds no via
    plain = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"])
    assert r.regions["+3V3"].equals(plain.regions["+3V3"])
    assert r.regions["+5V"].difference(plain.regions["+5V"]).area < 1e-6
    assert list(r.left_out) == ["+5V"] and 0.5 < r.left_out["+5V"] < 3 and sp.summary(r)["left_out_mm2"] == r.left_out
    assert r.left_out["+5V"] <= plain.regions["+5V"].area - r.regions["+5V"].area < 6     # the pocket and its neck
    assert any(line.startswith("copper that hangs on a neck and holds no via of its net is left out: +5V")
               for line in r.log)
    # not with retry=False; the message then names what the rules allow
    off = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"], rules=_rules(0.1), retry=False)
    assert not off.ok and off.params["clear"] == 0.25
    assert any("or use less clearance (the design rules allow 0.1 mm)" in line for line in off.log)


def test_a_split_without_warnings_is_not_touched_by_the_rules():
    text = open(DEMO, encoding="utf-8").read()
    a, b = sp.compute(text, "In2.Cu", NETS), sp.compute(text, "In2.Cu", NETS, rules=_rules(0.1))
    assert a.ok and a.log == b.log and a.params == b.params and not b.left_out
    assert all(a.regions[n].equals(b.regions[n]) for n in a.regions)


def test_dead_ends_are_left_out_only_if_that_is_better(monkeypatch):
    # a real neck stays a warning: both sides of the opening hold a via of +5V
    r = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"])
    assert not r.ok and not r.left_out and "left_out_mm2" not in sp.summary(r)
    # with the switch off, the pocket stays and so does its neck (on the given
    # grid: a finer one, the last attempt, finds a split as well)
    monkeypatch.setattr(sp, "DEAD_ENDS", False)
    r = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"], rules=_rules(0.1), finer=False)
    assert not r.ok and not r.left_out and r.params["clear"] == 0.25


def test_never_less_clearance_than_kicad_fills_with():
    # the nets' own class asks for more than half the gap: the zones ask for it too
    r = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"], rules=_rules(0.4))
    assert r.params["clear"] == 0.4 and r.log[1].startswith("design rules: the nets' clearance is 0.4 mm")
    # the class of the other net asks for more: its vias are kept clear by that much
    r = sp.compute(_wall(), "In2.Cu", ["+5V", "+3V3"], rules=_rules(0.2, GND=0.6))
    assert not r.ok
    clear = r.params["clear"]                             # 0.25, or the 0.2 of the rules if that was better
    assert {round(h.more + clear, 6) for h in r.holes if h.net == "GND"} == {0.6}
    assert all(h.more == 0 for h in r.holes if h.net != "GND")
    assert any("16 pad(s)/via(s) of net classes that ask for more clearance are kept clear by up to 0.6 mm" in line
               for line in r.log)
    far = sp.simulate_fill(r.regions["+5V"], "+5V", r.holes, clear)
    assert far and all(piece.distance(Point(15, 9.35)) >= 0.3 + 0.6 - 1e-6 for piece in far)


def test_cli_reads_the_rules_by_default(tmp_path):
    board = tmp_path / "b.kicad_pcb"
    board.write_text(_wall())
    (tmp_path / "b.kicad_pro").write_text(json.dumps({"net_settings": {"classes": [{"name": "Default", "clearance": 0.1}]}}))
    code, out, _ = _cli(str(board), "--nets", "+5V", "+3V3", "--json")
    d = json.loads(out)
    assert code == 0 and d["ok"] and d["clearance"] == 0.1 and "gap" not in d
    code, out, _ = _cli(str(board), "--nets", "+5V", "+3V3", "--json", "--no-rules")
    d = json.loads(out)
    assert code == 1 and not d["ok"] and "clearance" not in d
    # rules that cannot be read are no reason to stop
    (tmp_path / "b.kicad_pro").write_text(json.dumps({"net_settings": {"classes": "x"}}))
    code, out, _ = _cli(str(board), "--nets", "+5V", "+3V3", "--json")
    assert code == 1 and "clearance" not in json.loads(out)


# --- report ----------------------------------------------------------------------

def test_report_html(tmp_path, demo_text):
    board = tmp_path / "b.kicad_pcb"
    board.write_text(_with(demo_text, _keepout('(layer "In2.Cu")', STRIP)))
    code, out, _ = _cli(str(board), "--nets", *NETS, "--keepouts", "--report", "--json")
    d = json.loads(out)
    path = d["files"]["report"]
    assert code == 0 and path.endswith("b_splitplane_report.html")
    html = open(path, encoding="utf-8").read()
    assert html.startswith("<!DOCTYPE html>") and "data:image/png;base64," in html
    assert all(n in html for n in NETS) and "1 left free" in html and "OK: one connected zone" in html


def test_report_custom_path_and_text_mode(tmp_path):
    board = tmp_path / "b.kicad_pcb"
    shutil.copy(DEMO, board)
    target = tmp_path / "my report.html"
    code, out, _ = _cli(str(board), "--nets", *NETS, "--report", str(target))
    assert code == 0 and target.is_file() and f"wrote {target}" in out


def test_no_new_keys_without_options(tmp_path):
    board = tmp_path / "b.kicad_pcb"
    shutil.copy(DEMO, board)
    d = json.loads(_cli(str(board), "--nets", *NETS, "--json")[1])
    assert set(d) == {"ok", "layer", "nets", "zones", "warnings", "log", "files"}
    assert set(d["files"]) == {"board", "preview", "project"}


# --- MCP server and plugin ---------------------------------------------------------

import kicad_splitplane_mcp as smcp
needs_mcp = pytest.mark.skipif(smcp._Server is None, reason="MCP Python SDK not installed")


@needs_mcp
def test_mcp_options(tmp_path, demo_text):
    board = tmp_path / "b.kicad_pcb"
    board.write_text(_with(demo_text, _keepout('(layer "In2.Cu")', STRIP)))
    (tmp_path / "b.kicad_pro").write_text(json.dumps(
        {"net_settings": {"classes": [{"name": "Default", "clearance": 0.6}]}}))
    d = smcp.split_plane(str(board), NETS, use_rules=True, keepouts=True, report=True)
    assert d["ok"] and d["gap"] == 0.6 and d["keepouts"] == 1
    assert os.path.isfile(d["files"]["report"])
    plain = smcp.split_plane(str(board), NETS, out_path=str(tmp_path / "p.kicad_pcb"))
    assert "gap" not in plain and "keepouts" not in plain and "report" not in plain["files"]


@needs_mcp
def test_mcp_describes_options():
    import asyncio
    tools = {t.name: t for t in asyncio.run(smcp.build_server().list_tools())}
    desc = tools["split_plane"].description
    assert "use_rules" in desc and "keepouts" in desc and "report" in desc


def test_plugin_board_file():
    pytest.importorskip("kipy")
    sys.path.insert(0, os.path.join(ROOT, "plugin"))
    import splitplane_action as act
    from types import SimpleNamespace as NS
    board = NS(document=NS(project=NS(path="/proj"), board_filename="x.kicad_pcb"))
    assert act.board_file(board) == os.path.join("/proj", "x.kicad_pcb")
    assert act.board_file(NS()) is None
    assert act.report_path("/proj/x.kicad_pcb") == "/proj/x_splitplane_report.html"
