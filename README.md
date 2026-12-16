# kicad-splitplane

Split a KiCad power layer into **exactly one continuous copper zone per voltage**, computed from where your vias are.

**[Documentation →](https://people.ee.ethz.ch/~atuzlak/kicad-splitplane)**

**Available in [KiCad](https://www.kicad.org)'s official Plugin and Content Manager**: search for *kicad-splitplane* and press Install ([listing](https://gitlab.com/kicad/addons/metadata/-/tree/main/packages/ch.ethz.atuzlak.splitplane)).

![Animation of the algorithm: each net's vias are connected by Dijkstra searches, the layer is split by nearest route, the borders are cleaned up: one continuous zone per supply](web/img/demo.gif)

On a 4-layer board the inner power layer is often shared by several supplies (5V, 3.3V, 1.8V…). Each supply needs its own zone, and each zone has to

- contain every via and through-hole pad of its net,
- contain nothing of the other nets,
- be **one continuous surface**.

Drawing those outlines by hand is trial and error. kicad-splitplane does it for you and writes the zones straight into a copy of your `.kicad_pcb`.

## Quick start

```bash
git clone https://github.com/atuzlak/kicad-splitplane
cd kicad-splitplane
pip install -r requirements.txt        # shapely>=2.0, numpy, scipy, matplotlib

python kicad_splitplane.py examples/demo_board.kicad_pcb --nets +5V +3V3 +1V8
```

On your own board:

```bash
python kicad_splitplane.py board.kicad_pcb --list-nets                      # find the supply nets
python kicad_splitplane.py board.kicad_pcb --layer In2.Cu --nets 5V 3.3V VBUS
```

This writes `board_splitplane.kicad_pcb` (your board plus the zones; the original is untouched), `board_splitplane.png` (preview) and a copy of the project files (`board_splitplane.kicad_pro`/`.kicad_prl`) that keeps your design rules and shows every zone in its preview colour. Open the new board in KiCad, press **B** to fill the zones and run DRC.

Or install it as a command from PyPI:

```bash
pip install kicad-splitplane
kicad-splitplane board.kicad_pcb --nets 5V 3.3V VBUS
```

(The latest development version: `pip install git+https://github.com/atuzlak/kicad-splitplane`.)

## KiCad plugin

The same tool also runs inside the PCB editor (KiCad 9 or newer). It works on the open board, shows a preview and writes the zones directly into the board as **one undo step**, so Ctrl+Z removes them again.

1. In KiCad: **Preferences → Plugins → Enable KiCad API**.
2. Open the **Plugin and Content Manager**, search for **kicad-splitplane** under *Plugins* and press **Install**, then **Apply Pending Changes**. It is listed in [KiCad's official plugin repository](https://gitlab.com/kicad/addons/metadata/-/tree/main/packages/ch.ethz.atuzlak.splitplane), so KiCad offers new versions as updates there.
   Offline, or to try a version before it is listed: download `kicad-splitplane-<version>-pcm.zip` from the [releases](https://github.com/atuzlak/kicad-splitplane/releases) and use **Install from File…** (uninstall a zip-installed copy before installing from the list, so updates work).
   KiCad installs the Python dependencies on first use, which takes a minute.
3. In the PCB editor, click the **Split power plane** toolbar button, pick the layer and nets, press **Preview**, then **Apply**.

The dialog has the same options as the command line, including *Gap and edge from design rules* (read from the saved project file), *Leave keepout areas free* and *Save HTML report next to the board*. It uses the wxPython that ships with KiCad, so nothing else needs to be installed.

For development, link the folder into KiCad's plugin directory instead of installing the zip (e.g. `~/.local/share/kicad/10.0/plugins/`, or `~/.var/app/org.kicad.KiCad/data/kicad/10.0/plugins/` for the Flatpak; a Flatpak cannot follow a symlink, so copy the folder together with `kicad_splitplane.py` there), or run `python plugin/splitplane_action.py` while KiCad has a board open.

## Options

| Option | Default | Meaning |
|---|---|---|
| `--layer` | `In2.Cu` | Copper layer to split |
| `--nets` | | Supply nets that share the layer |
| `--list-nets` | | Print supply-like nets with their via / SMD pad counts |
| `--gap` | 0.5 mm | Copper gap between neighbouring zones |
| `--edge` | 0.5 mm | Clearance to the board edge |
| `--min-neck` | 1.0 mm | Warn where a zone gets narrower than this between its vias |
| `--res` | 0.5 mm | Routing grid. If the split has warnings, 0.4 and 0.3 mm are tried as well (step 5) |
| `--include-smd` | off | Treat SMD pads as vias: preview **before** you place the power vias |
| `--no-smooth` | off | Keep the raw grid outlines instead of smooth 0°/45°/90° edges |
| `--no-retry` | off | If the split has warnings, do not try again (by default the zones are grown a second time, width first, the paths routed again with a wider berth, up to three other routing orders of the nets tried, dead-end copper left out, the paths settled among the nets, the clearance of the design rules used, and last the whole split on a finer grid; each attempt is kept only if it checks out better) |
| `--suggest` | off | If the split has warnings and three or more nets share the layer: also find out which single net to take off it, so that the others split without warnings. The zones stay as they are; it takes one more split per net |
| `--plain` | off | Skip connecting the vias (faster, may create islands) |
| `--keep-old` | off | Keep existing zones of these nets on the layer (default: replaced) |
| `--rules` | off | Take the gap and the edge clearance from the board's design rules in `<board>.kicad_pro`: the largest clearance of the chosen nets' net classes (and the board minimum), and the copper-to-edge clearance. `--gap`/`--edge` then act as minimums. Custom rules (`.kicad_dru`) are not read; the log says so |
| `--no-rules` | off | Do not read the design rules at all. By default the project file is read for one thing: the clearance to other nets' pads and vias (see [Design rules](#design-rules)) |
| `--keepouts` | off | Leave the layer's keepout areas free (rule areas that forbid copper pours, on the board or in footprints): zones are planned around them. Without it, KiCad cuts the zones there when filling, which can disconnect part of a net |
| `--report [FILE]` | off | Also write an HTML report: preview, zones per net, warnings, settings and log on one page (default `<out>_report.html`; print it from the browser for a PDF) |
| `--current NET=AMPS ...` | off | Also check that these zones are wide enough for their current, e.g. `--current +5V=3 +3V3=1.5`. The width a current needs comes from IPC-2221; all vias of the net have to hang on one piece of copper at least that wide. One line per net in the log, a warning where the zone is too narrow, with the width found. The zones themselves do not change |
| `--copper-um UM` | stackup, else 35 | With `--current`: copper thickness of the layer in µm. Inner layers are often 17.5 µm, which doubles the width needed |
| `--temp-rise K` | 10 | With `--current`: allowed temperature rise |
| `--no-colors` | off | Don't colour the nets in the copied project file |
| `--out` | `<board>_splitplane.kicad_pcb` | Output file |
| `--json` | off | Print one JSON object instead of text: `ok`, zones per net (`parts`, `area_mm2`, `seeds`), `warnings`, `log` and the written `files`. Same files and exit codes; errors give `{"ok": false, "error": ...}`. With `--list-nets`: the nets as JSON |

Exit code is `0` when every net got one clean zone, `1` when there are warnings.

`--rules`, `--keepouts`, `--report` and `--current` are opt-in. For a board with a project file and keepouts, a typical call is

```bash
kicad-splitplane board.kicad_pcb --nets +5V +3V3 +1V8 --rules --keepouts --report
```

### Design rules

KiCad fills a zone with the larger of two clearances: the one the zone asks for, and the one of the net classes involved. The tool writes its zones with half the gap as clearance (0.25 mm by default) and checks the split with the same value. If the board has a project file (`<board>.kicad_pro`), it is read, and three things follow:

- **Never less than KiCad keeps.** If the net class of the chosen nets asks for more than half the gap, the zones ask for that too. Pads and vias of a class with a larger clearance are kept clear by that much. Without this the check would count copper that KiCad does not fill.
- **Less, if that helps.** Most boards allow less than 0.25 mm. If the split has warnings, the same zones are checked with the clearance of the rules and written with it if that is better; the log then says `clearance to other nets' pads and vias as in the design rules: 0.2 mm instead of 0.25 mm`. A split without warnings is not touched.
- **Gap and edge only on request.** `--rules` also takes the gap between the zones and the edge clearance from the rules. That changes every zone, so it is not the default.

`--no-rules` ignores the project file, and `--no-retry` keeps the clearance at half the gap. Custom rules (`.kicad_dru`) are not read. Until version 0.9.0 the project file was read only with `--rules`, and the check then used half of the rule's clearance, which is less than KiCad keeps.

## Use with AI agents (MCP)

kicad-splitplane includes an [MCP](https://modelcontextprotocol.io) server, so AI agents (Claude Code, Claude Desktop, Cursor, VS Code, …) can split power planes for you: "split In2.Cu between +5V, +3V3 and +1V8 on board.kicad_pcb".

Add it to your client as a stdio server (needs [uv](https://docs.astral.sh/uv/)):

```json
{
  "mcpServers": {
    "kicad-splitplane": { "command": "uvx", "args": ["kicad-splitplane-mcp"] }
  }
}
```

Claude Code: `claude mcp add kicad-splitplane -- uvx kicad-splitplane-mcp`. Without uv: `pip install "kicad-splitplane[mcp]"` and use the command `kicad-splitplane-mcp`.

It has two tools:

- `list_power_nets(board_path, all_nets=False)`: the supply-like nets with their via/THT and SMD pad counts, and the copper layers.
- `split_plane(board_path, nets, layer="In2.Cu", gap, edge, min_neck, res, include_smd, plain, keep_old, out_path, use_rules, keepouts, report, suggest)`: the same as the command line; returns the result as with `--json`. It always writes a new board (`<board>_splitplane.kicad_pcb` by default) and never overwrites the input.

The agent cannot fill zones or run DRC; open the new board in KiCad, press **B** and run DRC afterwards. Agents that read skills can use [skills/kicad-splitplane/SKILL.md](skills/kicad-splitplane/SKILL.md), which describes the whole workflow and what to do about each warning; [llms.txt](llms.txt) is a short overview for language models. Scripts can use `--json` or `sp.summary(result)` instead.

Each release is published to the [MCP Registry](https://registry.modelcontextprotocol.io) as `io.github.atuzlak/kicad-splitplane` and to PyPI as `kicad-splitplane` and `kicad-splitplane-mcp`.

## How it works

1. **Seeds.** Read the board (a small S-expression parser, no KiCad needed) and collect every via and through-hole pad of the chosen nets that reaches the layer, plus the outline from Edge.Cuts. All other vias, pads and holes on the layer (signals, GND, mounting holes) are read with their real size as obstacles.
2. **Spines.** For each net, join all its vias with a tree of 45° paths on a grid (Prim's algorithm with Dijkstra). Paths keep clear of other nets' vias and pads and of spines routed before, never squeeze through gaps too narrow for copper (e.g. between header pins), avoid passages narrower than `--min-neck` and prefer the middle of free space. All routing orders of the nets are tried; the one with the fewest trapped vias and the shortest spines wins.
3. **Split.** Every pad and via keeps a ring of its own net around it. Every other grid cell goes to the nearest spine, measured around obstacles rather than through them, i.e. a Voronoi diagram of the spines instead of the vias. A region grown from one connected spine is connected. The borders are then simplified together (so neighbours keep a shared border) and bent into 0°/45°/90° segments, keeping the exact grid border only around pads where the smooth one would cut a pad ring. The regions are clipped to the outline, shrunk by half the gap and written as KiCad zones.
4. **Check.** The tool estimates what KiCad will actually fill (zone minus clearance around other nets' copper, see [Design rules](#design-rules)) and warns about zones running over another supply's pad, pads/vias cut off from their zone, copper split by rows of pads, and necks narrower than `--min-neck`. A neck counts only if it separates vias of its net. Often the copper behind it is just a pocket without a via, between the pins of a connector for example; if all vias of the net hang on one piece of copper that is `--min-neck` wide everywhere, the log says so in a note, and it is not a warning.
5. **Try again, only if there are warnings.** The zones are grown a second time, *width first*: every net first keeps a corridor around its spines that is wide enough for `--min-neck`, and only the rest is shared halfway. If warnings remain, the spines are routed again, strongly preferring passages that are wide enough for a full zone (measured against other nets' pads, earlier spines, the board edge and other copper), and the zones grown width first again. An attempt is kept only if it leaves fewer vias cut off or fewer warnings than what there was; a split without warnings is never touched. If warnings still remain, up to three other routing orders of the nets are tried in the same way: the order is first chosen by the spines alone, but which order gives the best zones only shows once the zones exist. The idea of keeping the skeleton and giving space to the net that needs it is from Liang et al., IEEE TCAD 2026. Three more attempts come last, so that a board the earlier ones solve comes out as before. *Dead ends:* a neck often leads only to a pocket of copper that holds no via of its net, behind a row of foreign pins for example. Such copper carries no current, so it is cut out of the zone and the area stays empty; the log gives the area per net. *Negotiation:* so far the nets were routed one after the other, and whichever goes first takes its way without regard for the rest. Now every net is first routed as if it were alone; then, round after round, each net pays for every cell near another net's path, a price that doubles each round and stays higher where nets met before, so a net that has another way takes it. The paths are then routed for good, each net leaving room where a later one settled. The idea is from the PathFinder router for FPGAs (McMurchie and Ebeling, 1995). *Finer grid:* if warnings still remain, the whole split is made again on a grid of 0.4 mm and then 0.3 mm. On the coarse grid a path through a passage with just enough room can come out a fraction of a millimetre too thin; a finer grid puts the borders closer to where they belong, but takes longer, so it comes last. `--no-retry` switches all of this off.
6. **Is it the board? Only if warnings remain.** For every net with a warning the tool tests whether that net could be joined at `--min-neck` at all if it had the whole layer to itself: the board without the edge clearance, minus the clearance around every pad and via of another net (the one the zones are written with). If it could not, no split can do it, and the log says so, with the width that does fit and where it gets too narrow. The test errs on the side of "possible", so what it reports is certain for the clearance in use; the message says whether the design rules allow less. If every net passes, the log says that a split without these warnings may exist. With `--suggest` the tool then also tries the split without each of the nets in turn and names the ones whose removal leaves no warning.

If the tool finds no way to reach a via, it reports it and suggests where to move it. In general it cannot tell whether a split exists that it did not find: that question is NP-hard (see [Open problem](#open-problem)). Step 6 answers it in the one case that is easy, a net that does not fit even on its own.

```
! 5V: via at (87.59, 56.06) is trapped by other nets -> move it to ~(92.60, 65.46) (10.6 mm fanout)
+5V: no split can join the via/pad at (20.00, 10.00) to the rest of +5V with copper 1 mm wide: past other nets' pads and vias (with 0.25 mm of clearance), keepouts and the board edge only 0.43 mm fits, narrowest near (19.29, 8.29). Move it, accept a neck there, or use a smaller gap if the design rules allow.
clearance to other nets' pads and vias as in the design rules: 0.2 mm instead of 0.25 mm (3 warning(s) with 0.25 mm)
copper that hangs on a neck and holds no via of its net is left out: +3V3 4.2 mm2
+3V3: narrower than 1.0 mm in places, but only towards copper without a via or pad of +3V3; all of them are joined at 1.0 mm
without +1V8 on In2.Cu (7 vias/pads) the split of the other nets has no warnings: give +1V8 another layer, or tracks
```

## Library use

```python
import kicad_splitplane as sp

text = open("board.kicad_pcb", encoding="utf-8").read()
r = sp.process(text, "In2.Cu", ["5V", "3.3V", "VBUS"], gap=0.5)

print("\n".join(r.log))
open("board_split.kicad_pcb", "w").write(r.board_text)
sp.render_png(r, "preview.png")
sp.summary(r)        # {"ok": ..., "zones": {...}, "warnings": [...], "log": [...]}

# the design rules of the project file: the clearance to other nets' pads follows them (as on the command line)
rules = sp.read_rules("board.kicad_pcb", ["5V", "3.3V", "VBUS"])       # None without a project file
r = sp.process(text, "In2.Cu", ["5V", "3.3V", "VBUS"], rules=rules)
r.params["clear"], r.left_out     # clearance the zones are written with; {net: mm2} of dead-end copper left out

# opt-in: gap and edge from the design rules too, keepout areas, HTML report
gap, edge, notes = sp.apply_rules(rules)
r = sp.process(text, "In2.Cu", ["5V", "3.3V", "VBUS"], gap=gap, edge=edge, keepouts=True, rules=rules)
sp.write_report("report.html", r, "board.kicad_pcb")

# opt-in: are the zones wide enough for their currents? (a check; the zones do not change)
r = sp.process(text, "In2.Cu", ["5V", "3.3V", "VBUS"], currents={"5V": 3, "3.3V": 1.5})
r.currents           # {"5V": {"amps": 3, "needs_mm": 3.56, "narrowest_mm": None, "ok": True}, ...}
```

## Website

`web/` contains the documentation page; `python web/make_figures.py` renders its figures and `python web/make_gif.py` the animation. `./deploy.sh` builds it as one self-contained file (`dist/kicad-splitplane.html`), `./deploy.sh --serve` previews it locally, `./deploy.sh user@host:public_html` uploads it.

## Tips and limitations

- A clean split is not always found. Of 122 open-source boards, 73 come out with no warning, and 97.2% of the supply vias are joined to their net's main zone (version 0.12.0); of 584 further boards that no earlier run had seen, 393. On test boards that are known to have a split, 98 to 100% are solved. The warnings say what is left and where, and where the tool can prove that no split joins a net at `--min-neck`, it says so. With three or more nets, `--suggest` names the net to take off the layer.
- The board outline is read from the drawings on Edge.Cuts. An edge drawn partly inside footprints or with curves, or two boards in one file, can be misread; then the log says that a net got no zone at all and gives the size of the outline that was read.
- Tracks and other zones that are already on the layer are not looked at, so KiCad's fill can still cut a zone there.
- Awkward zones usually mean awkward via placement. Keep each net's vias grouped and use short fanout tracks.
- Signals on the neighbouring layer use the split plane as return path; avoid routing them across the gaps.
- Keepout areas are only respected with `--keepouts`; the edge clearance is also kept from them. Design rules are read from the saved project file, so save the board after changing them.
- Where the log says that copper was left out, the preview shows an empty patch in that zone: a pocket that hung on a neck narrower than `--min-neck` and held no via. A pocket in the middle of a zone stays, because zones are written without holes.
- Zones are written as outlines without holes. Smaller zones get a higher priority so an enclosed island still fills; check the order in KiCad's Zone Manager.
- The current check (`--current`) uses the IPC-2221 formula for a single trace. A plane spreads heat better, so the width it asks for is on the safe side; it is a warning to look at, not a thermal simulation. Vias are not checked: one small via carries about 1 A.
- The command line tool is tested with KiCad 10 files; KiCad 7–9 net syntax is supported too. A file last saved by KiCad 5 or older is not read fully (its through-hole pads are missed): open and save it in a current KiCad first. The plugin needs KiCad 9 or newer. Arcs in the outline are approximated, blind/buried vias are handled roughly.

## Open problem

The tool is a heuristic: when it fails, it cannot say whether the board has no split or whether it did not find one. The geometric problem underneath (one tree per net through all its vias, with a minimum width and a gap, among obstacles; or a proof that there is none) is NP-hard, already for two nets, so no fast method can always say, unless P = NP. The boards that make it hard are artificial; for boards like real ones most questions are open.

- [docs/split-plane-problem.md](docs/split-plane-problem.md): the formal statement, what is known, open questions, and how well the tool does.
- [proof/](proof/): the NP-hardness proof, as a [ten-page note](proof/split-two-nets.pdf) and a Lean 4 proof of its main equivalence ([doi:10.5281/zenodo.25015271](https://doi.org/10.5281/zenodo.25015271)). Not peer-reviewed.
- [bench/](bench/): the benchmark behind those numbers. `bench/splitbench.py` generates boards with a known valid split (among them the street boards of the hardness proof) and random boards, `bench/realboards.py` runs the tool on open-source boards from GitHub.

In short: all of the test boards with a known split are solved when there is about three times the minimum width of room, 97.7% when there is twice (0.6.0: 98% and 73%), and 99.9% of the street boards. Of 122 real boards from GitHub, 73 pass without a warning (64 before version 0.12.0, which makes the split again on a finer grid when warnings remain), and 97% of all supply vias are joined to their net's zone; of 584 further boards that no earlier run had seen, 393 (0.11.0: 344). The larger runs, which compare versions and settings on many boards, were made on ETH Zurich's Euler cluster.

## Tests

```bash
python -m pytest tests/        # plugin tests run when kicad-python is installed, MCP tests when mcp is
```

## Feedback and contact

Found a bug, have an idea for an improvement, or interested in collaborating? Write me an email at [atuzlak@ethz.ch](mailto:atuzlak@ethz.ch). Issues and pull requests are welcome too.

## License

MIT, © 2026 Aleksandar Tuzlak

<!-- mcp-name: io.github.atuzlak/kicad-splitplane -->
