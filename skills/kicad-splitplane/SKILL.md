---
name: kicad-splitplane
description: Split one copper layer of a KiCad board (.kicad_pcb) into one continuous zone per supply net (e.g. +5V, +3V3, +1V8 sharing an inner power layer), and handle the tool's warnings. Use when the user wants a split power plane, power zones for several voltages on one layer, or asks why a supply zone is broken into islands.
---

# kicad-splitplane

kicad-splitplane computes, from the vias and through-hole pads of each supply
net, a split of one copper layer into exactly one continuous zone per net, and
writes the zones into a copy of the board. It needs no KiCad installation.

## Tools

Use the MCP server if it is connected (`list_power_nets`, `split_plane`).
Otherwise use the command line with `--json`:

```bash
pip install kicad-splitplane                                   # or: uvx --from kicad-splitplane kicad-splitplane ...
kicad-splitplane board.kicad_pcb --list-nets --json
kicad-splitplane board.kicad_pcb --layer In2.Cu --nets +5V +3V3 +1V8 --json
```

Both give the same result: `ok`, per-net `zones` (`parts`, `area_mm2`,
`seeds`), `warnings`, `log` and the written `files`. Exit code 0 = clean,
1 = warnings or error, 2 = bad arguments.

## Workflow

1. **Find the nets and the layer.** Call `list_power_nets(board_path)` (or
   `--list-nets --json`). It lists supply-like nets with their via/THT and SMD
   pad counts, and the board's copper layers. If the user's supplies have
   unusual names, use `all_nets=True`.
2. **Choose with the user.** Pick the supply nets that share one inner layer
   (usually `In2.Cu` on a 4-layer board; ask if unsure).
   - At least two nets.
   - **Never GND** and never signal nets. GND belongs on its own solid plane.
   - Nets with only a few vias are fine; nets with 0 vias/THT but SMD pads are
     not fanned out yet (see step 3).
3. **Not fanned out yet?** If a net has no vias/THT pads, run once with
   `include_smd=True` (`--include-smd`). SMD pads then stand in for vias. This
   is a **preview only**, to plan where the power vias should go. Tell the
   user to place the vias, then run again without `include_smd` for the real
   split.
4. **Split.** Call `split_plane(board_path, nets, layer)` (defaults: gap 0.5,
   edge 0.5, min_neck 1.0, res 0.5 mm). If the board has a project file
   (`<board>.kicad_pro`), the tool reads it by itself for the clearance to
   other nets' pads and vias. `use_rules=True` also takes gap and edge from
   the design rules; that brings the zones as close together as the rules
   allow, so use it when warnings remain and the user agrees. If the board
   has keepout areas (antenna, mounting holes), add `keepouts=True`. For a summary the user can read or print, add
   `report=True`. If the user tells you how much current a net carries, add
   `currents={"+5V": 3}`: the tool then also checks that the zone is wide
   enough for it (never guess a current). It writes
   `<board>_splitplane.kicad_pcb`, a preview `<board>_splitplane.png` and
   project copies (`.kicad_pro`/`.kicad_prl`). The input board is never
   changed. Show the user the preview PNG if you can.
5. **Handle the warnings** (below). Change the board or the options and run
   again until `ok` is true, or explain the remaining warnings to the user.
6. **Finish in KiCad.** You cannot fill zones or run DRC. Tell the user to
   open the new board in KiCad (close the original first), press **B** to fill
   all zones and run **DRC**.

## Warnings and what to do

Each warning names the net and usually a position in mm (KiCad coordinates).

| Warning | Meaning | What to do |
|---|---|---|
| `via at (x, y) is trapped by other nets -> move it to ~(x', y')` | The via is enclosed by other nets; no continuous zone can reach it. | Ask the user to move that via to the suggested position (fanout length is given). The tool has already tried finer grids (0.4 and 0.3 mm) by itself. |
| `split into N islands on this layer` | The net cannot be one zone with the current via positions. | Move or add vias so the net's vias are grouped, or put the net on another layer. |
| `other nets' pads/vias cut the copper into N pieces (e.g. no room between header pins)` | A row of foreign pads (header, BGA) splits the zone after filling. | Move vias so the zone goes around the row, or reduce `gap` if the design rules allow. |
| `has a neck narrower than W mm` | The zone gets thin between two of its own vias (current bottleneck). | Move vias to give it room, or accept it for a low current. Not an error by itself. |
| `NET: narrower than W mm in places, but only towards copper without a via or pad of NET; all of them are joined at W mm` | Not a warning: the thin spot leads to an empty pocket, between connector pins for example. | Nothing. |
| `pad/via at (x, y) is not connected to its zone` | That pad or via will not connect after filling. | Move the via, or reduce `gap`. |
| `got no zone at all; are its pads/vias inside the board outline (Edge.Cuts)?` | The net got no room on the layer: its vias lie outside the outline the tool read from Edge.Cuts, or in a keepout. | Compare the line `board outline as read from Edge.Cuts: W x H mm, from ... to ...` with the board. If the vias are inside the real board edge, the outline was misread (the edge drawn partly inside footprints, curves, or two boards in one file): tell the user; the split of this board cannot be trusted. |
| `zone runs over a NET pad/via at (x, y)` | A zone overlaps another supply's copper. | Move that via, or reduce `gap`. |
| Islands after a run with `plain=True` | Plain mode does not connect the vias. | Run again without `plain`. |
| `NET: I A needs W mm (...), but between its vias the zone narrows to about X mm` | With `currents`: the zone is thinner than IPC-2221 asks for that current. | Move vias to give the zone room, or accept it if the current is a short peak. The estimate is on the safe side for a plane. Check the copper thickness (`copper_um`): inner layers are often 17.5 µm. |
| `zones grown width first (...)` or `paths routed again with a wider berth, zones grown width first (...)` | Not a warning: the first split had warnings, the tool tried again by itself and this split is the better one. | Nothing. The warnings that are still listed are the ones that remain. |
| `paths routed in another order of the nets (...), zones grown width first (...)` | Not a warning: the split still had warnings after the attempts above, another routing order of the nets gave a better one. | Nothing. |
| `paths settled among the nets, zones grown width first (...)` | Not a warning: the attempt in which no net is routed first gave a better split. | Nothing. |
| `on a finer grid (0.3 mm instead of 0.5 mm) the split is better` | Not a warning: the last attempt, the whole split again on a grid of 0.4 or 0.3 mm, gave a better split. | Nothing. |
| `copper that hangs on a neck and holds no via of its net is left out: NET A mm2` | Not a warning: a pocket of copper behind a neck held no via, so it was cut out of the zone and that neck is gone. The area stays empty (visible in the preview). Also in the result as `left_out_mm2`. | Nothing. Mention the empty patch to the user if it is large. |
| `clearance to other nets' pads and vias as in the design rules: X mm instead of Y mm (...)` | Not a warning: the split had warnings with the usual clearance (half the gap), the board's design rules allow less, and with that the same zones check out better. The zones are written with X mm. Also in the result as `clearance`. | Nothing. |
| `design rules: the nets' clearance is X mm, more than the Y mm the zones would ask for ...` or `design rules: N pad(s)/via(s) of net classes that ask for more clearance ...` | Not a warning: KiCad fills with the larger clearance, so the tool plans and checks with it. | Nothing. |
| `NET: no split can join the via/pad at (x, y) to the rest of NET with copper W mm wide: ... only X mm fits, narrowest near (x, y)` or `NET: no split can connect the via/pad at (x, y) on this layer` | Not a warning but a proof: that net cannot be joined at `min_neck` even with the whole layer to itself, so no other split, grid or retry option can fix the warnings about that via. It holds for the clearance named in the message. Also in the result as `impossible` (`net`, `widest_mm`, `vias`, `near`). | Do not retry with other options. Move the named via towards open space (away from the spot named after "narrowest near"), put the net on another layer, or tell the user that X mm is what fits and let them accept the neck. If the message ends with "the design rules allow Z mm", less clearance is allowed: `use_rules=True` uses it. If it says "use a smaller gap if the design rules allow", there is no project file and only the user can say. |
| `each net alone can be joined at W mm, so a split without these warnings may exist; the tool did not find one and cannot tell` | Nothing proves the board impossible: the warnings may be the tool's. | Move vias of the warned nets apart. Finer grids (0.4 and 0.3 mm) have already been tried. |
| `via/pad at (x, y) lies in a keepout area` | With `keepouts=True`: a via of the net sits where copper pours are forbidden. | Move the via out of the keepout, or check the keepout's layers in KiCad. |

Errors (no result, `ok: false` with `error`):

- `Select at least two nets.`: give two or more nets.
- `Layer X not in board (...)`: use one of the listed copper layers.
- `No vias/THT pads found for: NET`: the net is not fanned out; see step 3,
  or check the net name with `list_power_nets`.
- `Could not build a closed board outline from Edge.Cuts.`: the board outline
  is open; the user has to close it in KiCad.

## Options

| Option | Default | Use |
|---|---|---|
| `layer` | `In2.Cu` | Copper layer to split |
| `gap` | 0.5 mm | Copper gap between zones (should satisfy the board's clearance rules) |
| `edge` | 0.5 mm | Clearance to the board edge |
| `min_neck` | 1.0 mm | Warn below this copper width |
| `res` | 0.5 mm | Grid resolution (smaller is slower). If a split has warnings, 0.4 and 0.3 mm are tried by themselves |
| `include_smd` | false | SMD pads as stand-in vias (preview before fanout) |
| `plain` | false | Fast plain Voronoi, may create islands; only for a quick look |
| `keep_old` | false | Keep existing zones of these nets on the layer (default: replaced) |
| `out_path` | `<board>_splitplane.kicad_pcb` | Output board; must differ from the input |
| `use_rules` | false | Gap and edge from the design rules in `<board>.kicad_pro` (net class clearances, minimum clearance, copper-to-edge); given gap/edge are minimums. Custom `.kicad_dru` rules are not read (the log notes it) |
| `ignore_rules` | false | Do not read the project file at all. By default it is read for the clearance to other nets' pads and vias: never less than KiCad keeps, and the rules' own clearance instead of half the gap where that removes warnings |
| `keepouts` | false | Leave the layer's keepout areas (no copper pour) free; zones go around them |
| `suggest` | false | If a split of three or more nets has warnings: also find out which single net to take off the layer so that the others split without warnings. Returned as `clean_without` (empty list: no single net helps); one more split per net, zones unchanged. Offer it when warnings remain, then ask the user where that net could go |
| `report` | false | Also write `<out>_report.html` (preview, zones, warnings, settings) |
| `currents` | none | `{net: amperes}`: also check that these zones are wide enough for their current (IPC-2221). Adds log lines and `currents` to the result; the zones do not change |
| `copper_um` | stackup, else 35 | With `currents`: copper thickness of the layer in µm |
| `temp_rise` | 10 | With `currents`: allowed temperature rise in K |

## Good to know

- Zones are written without holes; smaller zones get a higher priority so an
  enclosed island still fills.
- Signals on the neighbouring layer use the plane as return path; they should
  not cross the gaps between zones.
- Documentation: https://people.ee.ethz.ch/~atuzlak/kicad-splitplane.html
