"""The last attempt: if a split still has warnings, the whole split again on a
finer grid (0.4, then 0.3 mm), kept only if it is better. A split without
warnings never gets there, and neither does --no-retry, --plain or a grid that
is already that fine."""
import os, sys
HERE = os.path.dirname(__file__)
ROOT = os.path.join(HERE, "..")
sys.path[:0] = [ROOT, HERE, os.path.join(ROOT, "bench")]
import kicad_splitplane as sp
import splitbench

DEMO = open(os.path.join(ROOT, "examples", "demo_board.kicad_pcb"), encoding="utf-8").read()
LAYER = "In2.Cu"


def planted(seed, density=0.2, k=3):
    """A benchmark board with a valid split and cells of 2 mm (bench/splitbench.py)."""
    return splitbench.make("planted", {"k": k, "pitch": 2.0, "style": "maze", "density": density}, seed)


def same(a, b):
    return a.ok == b.ok and a.log == b.log and all(a.regions[n].equals(b.regions[n]) for n in a.regions)


def test_a_finer_grid_solves_what_the_coarse_one_does_not():
    board = planted(19)
    coarse = sp.compute(board["text"], LAYER, board["nets"], finer=False)
    fine = sp.compute(board["text"], LAYER, board["nets"])
    assert not coarse.ok
    assert fine.ok, fine.log
    assert fine.params["res"] in sp.FINER
    assert "on a finer grid" in fine.log[-1] and "has no warnings" in fine.log[-1]
    assert sp.check(board["planted"], fine.seeds, 1.0, [], fine.holes, 0.5)    # the planted split is valid too


def test_a_split_without_warnings_is_not_touched():
    on, off = sp.compute(DEMO, LAYER, ["+5V", "+3V3", "+1V8"]), sp.compute(DEMO, LAYER, ["+5V", "+3V3", "+1V8"], finer=False)
    assert on.ok and same(on, off)
    assert on.params["res"] == 0.5


def test_not_with_no_retry_plain_or_a_fine_grid(monkeypatch):
    board = planted(19)
    grids = []
    compute = sp.compute

    def spy(*a, **k):
        grids.append(k.get("res", 0.5))
        return compute(*a, **k)
    monkeypatch.setattr(sp, "compute", spy)
    for kw in ({"retry": False}, {"plain": True}, {"res": 0.3}):
        grids.clear()
        r = sp.compute(board["text"], LAYER, board["nets"], **kw)
        assert len(grids) == 1 and not any("finer grid" in line for line in r.log), kw


def test_the_coarse_split_stays_if_the_fine_one_is_no_better():
    # Necks between a net's own vias: no grid helps, and the split of the
    # first grid is kept as it was.
    board = planted(14, density=0.5)
    coarse = sp.compute(board["text"], LAYER, board["nets"], finer=False)
    r = sp.compute(board["text"], LAYER, board["nets"])
    assert not coarse.ok and not r.ok
    if r.params["res"] == 0.5:
        assert same(r, coarse)


def test_suggest_stays_on_the_given_grid(monkeypatch):
    board = planted(14, density=0.5)
    calls = []
    compute = sp.compute

    def spy(text, layer, nets, **k):
        calls.append((len(nets), k.get("res", 0.5), k.get("finer", True)))
        return compute(text, layer, nets, **k)
    monkeypatch.setattr(sp, "compute", spy)
    r = sp.compute(board["text"], LAYER, board["nets"], suggest=True, finer=False)
    assert r.without is not None
    fewer = [c for c in calls if c[0] < len(board["nets"])]
    assert fewer and all(not finer and res == 0.5 for _, res, finer in fewer)
