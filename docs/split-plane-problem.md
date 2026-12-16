# The split-plane problem

A problem statement for the task kicad-splitplane solves, what is known about
it, and how well the current algorithm does. Written for people who work on
computational geometry, routing or EDA and might want to take it further.

## 1. In words

Several supply voltages share one copper layer of a circuit board. Each
voltage (a *net*) has vias and pads on that layer, and all of them must be
joined by one piece of copper. Copper of different nets must keep a gap, no
piece may become too thin to carry current, and the vias of other nets are in
the way.

**Find one connected copper zone per net, or show that there is none.**

## 2. Formal statement

**Input.**

- A polygonal domain $P \subset \mathbb{R}^2$: the board. Closed, connected,
  possibly with holes.
- A finite set $D$ of pairwise disjoint closed disks in $P$: the pads and
  vias. They come in classes $D = D_0 \cup D_1 \cup \dots \cup D_k$. The disks
  in $D_i$, $i \ge 1$, are the *terminals* of net $i$. The disks in $D_0$ are
  *obstacles*: copper of nets that are not part of the split, and drill holes.
- Three lengths: the minimum width $w > 0$, the gap $g \ge 0$ between zones
  of different nets, and the clearance $c \ge 0$ between a zone and a pad of
  another net.

Write $d(X, Y)$ for the Euclidean distance between two sets, and
$X \oplus r = \lbrace x : d(x, X) \le r \rbrace$ for the set $X$ thickened by $r$.

**Solution.** Trees $S_1, \dots, S_k \subset P$, each a connected union of
finitely many straight segments (the *skeletons*), such that

1. **reach:** $S_i$ meets every terminal $t \in D_i$;
2. **separation:** $d(S_i, S_j) \ge w + g$ for all $i \ne j$;
3. **clearance:** $d(S_i, t) \ge w/2 + c$ for every disk $t \in D \setminus D_i$,
   and $d(S_i, \partial P) \ge w/2$.

The copper zone of net $i$ is the thickened skeleton $Z_i = S_i \oplus w/2$.
It is connected, at least $w$ wide along the whole skeleton, at least $g$ away
from every other zone, at least $c$ away from every foreign pad, and inside
the board.

Seen from the zones instead of the skeletons: $k$ pairwise disjoint regions,
at least $g$ apart, where region $i$ still joins all terminals of net $i$
after it has been shrunk by $w/2$ on all sides.

A solution can always be grown until the zones fill the board: give every
free point to the nearest skeleton (distance measured inside the free space)
and pull each border back by $g/2$. Growing keeps every zone connected. So the
skeletons are the whole problem; the zones follow.

**Problems.**

| Name | Question |
|---|---|
| SPLIT | Given $(P, D, w, g, c)$: does a solution exist? Output one, or a proof that there is none. |
| MAX-WIDTH | For fixed $g$ and $c$: the largest $w$ that has a solution, and that solution. |
| Weighted | Net $i$ needs its own width $w_i$ (from the current it carries). Separation becomes $d(S_i, S_j) \ge (w_i + w_j)/2 + g$. Decide, or maximise a common scale factor. |
| Electrical | Among all valid splits, minimise the largest voltage drop inside a net, given the current at every terminal. |

## 3. What is certain

**(a) Smaller is easier.** A solution for width $w$ is a solution for every
smaller width, with the same skeletons. So MAX-WIDTH reduces to SPLIT by
bisection.

**(b) With zero width there is always a solution.** Let $w = g = c = 0$, let
the terminals be points in the interior of $P$, and let that interior be
connected. Then a solution exists for every number of nets and every
placement, and the nets can be routed one after the other in any order.

*Why.* A tree drawn inside a connected open set $U$ of the plane does not cut
it in two: $U$ minus the tree is still connected. So join the terminals of net
1 by a tree that avoids all other terminals. What is left of $U$ is open,
connected and contains every other terminal; continue with net 2.

*Consequence.* **No board is unsolvable for a topological reason.** If there
is no split, it is because some passage is too narrow for everything that has
to go through it. All of the difficulty comes from $w$, $g$ and $c$.

**(c) With widths, the choice of sides matters.** Every skeleton passes every
foreign pad on one side or the other. These choices (the *topology*, formally
the homotopy class of each tree in the board minus the pads) fix how much
copper has to fit through each passage between two pads, or between a pad and
the board edge. Routing the nets one after the other fixes the choices of the
early nets before anyone knows what the later nets need.

**(d) If the topology is given, the problem is classical.** For wires with two
ends, single-layer routing with widths and separations is decided in
polynomial time by *cut conditions*: for every straight cut between two
features, the wires that are forced to cross it must fit side by side
[Cole–Siegel 1984, Leiserson–Maley 1985, Maley 1987, Gao et al. 1988]. A cut
that is too short is a proof that this topology cannot be routed.

**(e) With a free topology, SPLIT is NP-hard, already for two nets.** Take the
$n \times n$ grid graph, make every edge a street of width 1 and leave the
squares between the streets as holes of the board. Put a terminal at some of
the vertices, of net 1 or of net 2. For every width $1/\sqrt2 < w \le 1$ and
every gap $g \ge 0$ with $w + g \le 2$, this board has a split exactly if the
remaining vertices can be given to the two nets so that each net's vertices
induce a connected subgraph. That graph problem is NP-complete [Demaine et
al. 2021]. Consequences:

- SPLIT is NP-hard for two nets, for every fixed ratio $g/w$ from 0 to 1.
- MAX-WIDTH cannot be approximated within any factor below $\sqrt2$ in
  polynomial time, unless P = NP.
- The holes are not needed. A square hole can be replaced by round obstacles
  inside it, so both statements also hold on a board without holes whose only
  obstacles are disks. For the hardness, four disks per square are enough; for
  a factor close to $\sqrt2$ it takes more.

The proof is in [the note](../proof/split-two-nets.pdf), and the equivalence
between the board and the graph problem is checked in Lean
([proof/lean](../proof/lean)). It is not peer-reviewed.

The hard boards are artificial: many terminals, and many holes or obstacles
that leave no room except the streets. Both are needed. With a constant
number of terminals, holes and obstacles the problem can be solved in
polynomial time,
by going through all topologies and, for each one, making the wires as thick
as they can be [Gao et al. 1988, Duncan et al. 2006] (V. Polishchuk, personal
communication). The number of topologies grows exponentially with the number
of holes.

Hardness was known before for related problems: two vertex-disjoint connected
subgraphs through two given sets of terminals in a planar graph [Gray et
al.], many two-terminal nets on a grid [Kramer–van Leeuwen 1984, Richards
1984], and thick non-crossing paths with two ends each in a polygonal domain
with an unbounded number of holes [Polishchuk–Mitchell 2007].

## 4. Closest prior work

| Work | What it has | What is missing compared with SPLIT |
|---|---|---|
| Coloured non-crossing Euclidean Steiner forest [Bereg et al. 2015]; MapSets [Efrat et al. 2015] | Many terminals per colour, free topology, non-crossing trees; MapSets grows regions from the trees | No width, gap or obstacles, so a solution always exists; the goal is short trees or convex regions |
| Thick non-crossing paths [Polishchuk–Mitchell 2007] | Thickness, polygonal domain with holes, free topology | Paths with two ends, terminals on the boundary; minimises length |
| Single-layer routability [Cole–Siegel, Leiserson–Maley, Maley, Gao et al.] | Widths and separations, exact test with a certificate | The topology is part of the input |
| Shortest non-crossing walks [Erickson–Nayyeri 2011]; non-crossing Steiner forests in plane graphs [Kusakari et al. 2001] | Free topology, non-crossing | Zero width; terminals on few faces |
| Split-plane patent [Smith–Smith 2006] | The same task on a PCB: a wireframe per voltage from the source to the loads, crossings between wireframes removed by reconnecting them, each segment sized for the current through it, then widened until the layer is full | No statement of when it works; crossings it cannot remove are left to the user |
| Island-minimising partition [Liao et al. 2022] | The same task as a partition of the layer with as few pieces per net as possible, found by a genetic search around a classifier. Its baseline is the skeleton-then-grow method: a tree per net, routed one net after the other, then nearest-tree growing | Pins are points: no width, gap or obstacles; no decision procedure |
| Package power planes [Lin et al. 2024, Liang et al. 2026] | Planes for chip packages: from a Voronoi diagram [Lin et al.]; from skeletons grown at speeds that even out the voltage drop, then refined [Liang et al.] | A different goal (area used, voltage drop); no decision procedure |

The method of kicad-splitplane (a skeleton per net, then growing) is not new
as an idea: it is the method of the patent, the baseline of Liao et al. and the
first stage of Liang et al. Liao et al. and Liang et al. both call automatic
power-plane generation an open problem in practice. (Of Lin et al. only the
abstract was available for this write-up.) To my knowledge the exact question above (free topology, many
terminals per net, widths, obstacles, and a proof when there is no solution)
had not been posed. Its complexity in general is settled in 3(e); what is left
is in section 5.

## 5. Open questions

1. **Complexity, what is left.** SPLIT is NP-hard for two nets when there are
   many terminals and many holes or obstacles, and polynomial when both
   numbers are constant (3e). In between: is it hard in a simple polygon
   without obstacles, where only the terminals of the other nets are in the
   way, when there are many terminals? Is it hard with a bounded number of
   holes and obstacles? And for MAX-WIDTH: is there an algorithm with a
   constant factor, or is a factor above $\sqrt2$ hard as well?
2. **Certificates.** When there is no split, is there a short proof? For a
   given topology one overfull cut is enough (3d). What replaces it when the
   topology is free? (Since 0.9.0 the tool reports the simplest case, a net
   that does not fit even with the layer to itself: section 6.8.)
3. **Algorithms.** An exact algorithm that is practical for the sizes that
   occur on boards (2 to 8 nets, up to a few hundred terminals), or an
   approximation that always finds a split of width at least $w^*/\alpha$
   when one of width $w^*$ exists.
4. **The price of routing one net at a time.** How much narrower than $w^*$
   can the best split be that sequential routing finds, over all orders of the
   nets? What is the smallest board on which every order fails?
5. **Currents.** The weighted and the electrical version above: per-net
   widths from the current, and the split with the smallest voltage drop.
   (Since 0.7.0 the tool can check a finished split against a current per
   net, `--current`; the split itself does not use the currents.)

## 6. How well kicad-splitplane does

Sections 6.1 to 6.6 are the analysis of version 0.6.0 with its default
settings (gap 0.5 mm, minimum width 1.0 mm, 0.5 mm grid); the real boards
also on version 0.7.0, which has the two fixes described in 6.5. Section 6.7
is what version 0.8.0 does about the failures found, and how far that gets;
section 6.8 is what version 0.9.0 adds after the hardness result of 3(e);
section 6.9 is version 0.10.0, 6.10 is version 0.11.0, and 6.11 is version
0.12.0, with the numbers as they stand today.
"Solved" means the tool's own check passes with no warning: one connected zone
per net that reaches all of its vias, no zone over a foreign pad, no neck
under the minimum width.

### 6.1 The method, in the terms of section 2

1. **Skeletons, one net after the other.** On a 0.5 mm grid the vias of a net
   are joined by a tree of shortest paths. Paths may not come closer than
   0.85 mm to an earlier skeleton and are steered away from narrow passages by
   a cost, not by a hard limit. Up to 24 orders of the nets are tried; the one
   with the fewest unreachable vias and the shortest trees wins.
2. **Growing.** Every pad keeps a ring of its own net. Every other grid cell
   goes to the nearest skeleton or ring. Borders are pulled back by half the
   gap and straightened.

The skeleton step enforces weaker limits than conditions 2 and 3 of the
formal statement, and the growing step puts every border halfway between a
skeleton and its neighbour. Neither step knows the minimum width as a hard
requirement. Width is checked at the end, not guaranteed by construction.

### 6.2 Test boards

| Family | How it is made | Is there a solution? |
|---|---|---|
| Planted | A valid split is built first (a 12 x 8 grid of cells divided into connected groups, one per net), then vias are dropped into it. The planted split is verified with the tool's own check. Cell sizes from 5 mm down to 2 mm. | Yes, proven for each board |
| Walled | Planted, plus rows of foreign vias along 50% or 80% of the borders between nets. The openings are shortcuts through another net's territory. | Yes, proven for each board |
| Clustered | The vias of each net gather around one or two spots, with a few strays. | Unknown |
| Uniform | Vias of all nets mixed uniformly at random. | Unknown |
| Streets (since 0.9.0) | The boards of the hardness proof: a grid of streets between square keepouts, each street with room for one zone. See 6.8. | Yes, proven for each board |
| Real | 150 open-source KiCad boards with inner layers from GitHub, one per repository. Supply nets with at least two vias, split on an inner layer. | Unknown; on 38 boards the designer had split that layer by hand |

### 6.3 Results

Boards on which a split is known to exist:

| Family | Boards | Solved | 2 nets | 3 | 4 | 5 | 6 nets |
|---|---|---|---|---|---|---|---|
| Planted, cells of 3 mm and 5 mm | 1800 | 97.9% | 99.4% | 98.6% | 98.9% | 97.2% | 95.3% |
| Planted, cells of 2 mm and 2.5 mm | 1800 | 73.0% | 90.3% | 76.4% | 74.2% | 63.9% | 60.3% |
| Walled, cells of 3 mm and 5 mm | 1600 | 93.3% | 98.8% | 94.7% | 95.3% | 91.9% | 85.9% |

With a minimum width of 1 mm and a gap of 0.5 mm, a 2.5 mm cell leaves a net
a corridor 2 mm wide: twice the minimum width. So the tool is reliable when
there is about three times the minimum width of room, and loses a quarter to
40% of the solvable boards when there is only twice.

Boards on which nobody knows whether a split exists:

| Family | Boards | Solved | 2 nets | 3 | 4 | 5 | 6 nets |
|---|---|---|---|---|---|---|---|
| Clustered | 1500 | 46.6% | 89.3% | 70.3% | 43.3% | 16.7% | 13.3% |
| Uniform | 1500 | 25.9% | 74.0% | 34.0% | 17.0% | 4.0% | 0.7% |

The 95% confidence interval of every figure in the per-net columns is at most
6 percentage points to either side.

### 6.4 What fails, and why

- **On solvable boards the skeleton step never failed.** Not one of the 5200
  planted and walled boards produced a via that could not be reached. All 631
  failures appear afterwards. The warnings on those boards (a board can have
  several): a neck under 1 mm on 548, a zone in two or more pieces on 74, a
  zone cut by foreign pads on 22, a crash on 7.
- **The cause is how the room is divided, not the route.** An early net takes
  the direct line between two vias of another net. The passage is wide enough
  for a path, but once each foreign via has its ring and the border is put
  halfway, what remains is under the minimum width or closes completely.
- **Stronger settings do not repair it.** Of 160 failed planted boards run
  again, a grid twice as fine solved 15, choosing the routing order by the
  final check instead of by path length solved 4, keeping paths further from
  foreign vias solved 4, and no smoothing solved none: 21 in total (13%). On
  the walled boards a finer grid solved half of the 107 failures.
- **On the random boards at least a fifth of the failures are the tool's.**
  Of 160 failed clustered and uniform boards run again, 32 (20%) were solved
  by one of the stronger settings, 22 of them by choosing the routing order by
  the final check. For those boards a split exists. For the other 128 nobody
  knows.
- **A crash, now fixed.** On 309 of the 3000 random boards (and 7 of the 5200
  solvable ones) the step that straightens the borders failed inside the
  geometry library, and the tool raised an error instead of reporting trapped
  vias and necks. The fix keeps the unstraightened outline in that case. It
  was checked on all 310 boards that crashed at the time (none crash any
  more) and on 300 others (identical zones and messages before and after).

![A board with three nets. Left: a valid split. Right: the result of version 0.6.0, where the orange net is in two pieces.](img/failure-example.png)

*A planted board with 3 mm cells that version 0.6.0 does not solve. Left: a
valid split. Right: the orange net was routed first and took the direct line
between two blue vias; after growing, its zone is pinched off there. (Version
0.8.0 solves this board: section 6.7.)*

### 6.5 Real boards

150 open-source boards with inner layers; 24 of them have fewer than two
supply nets with vias, which leaves 126.

**Version 0.6.0** could not read the outline of 28 of the 126 boards (22%):
arcs in the older file format, line ends that do not meet exactly, outlines
drawn inside a footprint, circles, curves. On 6 more boards it crashed in the
border straightening, and one ran into a 10-minute limit.

**Version 0.7.0** has two fixes made during this work (keep the unstraightened outline
when straightening fails; a second outline reader that is used only when the
first one fails, and that refuses an outline with fewer than 95% of the
board's pads inside). With them, 122 of the 126 boards give a result. Three outlines
remain unreadable, and on one board a chosen net has no via on the layer.
300 generated boards and the boards that already worked come out identical
with and without the fixes.

On the 122 boards:

- The zones join 93% of all supply vias (5372 of 5757) to the main zone of
  their net, and every via on 66 boards.
- 14 boards (11%) pass the check with no warning. On 103 boards at least one
  zone has a neck under 1 mm.
- Half of the boards take under 8 seconds, five take more than a minute, the
  slowest 285 seconds.

How hand-made splits compare, on the 45 boards where the designer had split
that layer among the same nets and the file contains the filled copper:

| | Tool | Designer's copper |
|---|---|---|
| Supply vias joined to the net's main piece | 92% | 84% |
| Boards where every via is joined | 25 | 10 |
| Boards with no neck under 1 mm | 5 | 11 |
| Boards that pass the tool's full check | 4 | 3 |

So the strict goal of section 2 (every via of a net in one zone, at full
width everywhere) is rarely met on real boards, by the tool or by hand.
Designers join most vias through the plane, connect the rest elsewhere, and
accept thin spots. The tool joins more vias and produces more thin spots.
This is an argument for the optimisation versions of the problem (MAX-WIDTH,
or: join as many terminals as possible at a given width) over the plain
yes-or-no question.

### 6.6 What these numbers do not say

- The synthetic families are not a model of real boards. They show where the
  method breaks, not how often a user meets that case.
- On the clustered, uniform and real boards a failure can mean "there is no
  split" or "the tool did not find it". Nothing today can tell the two apart;
  that is open question 2.
- On real boards the nets and the layer were chosen automatically. A designer
  would choose them with the layout in mind.
- "Solved" is the tool's own check with a 1 mm minimum width. It models what
  KiCad fills; it does not run KiCad. (For versions 0.10.0 and 0.11.0 the
  zones of the real boards that pass were filled by KiCad as a test: 6.9,
  6.10.)

### 6.7 Version 0.8.0: more attempts when there are warnings

Section 6.4 found that the paths were not the problem, but the way the room
is divided afterwards. Version 0.8.0 keeps the first result when it has no
warning (those boards come out exactly as before) and otherwise tries twice
more. An attempt is kept only if it is better: fewer vias cut off from their
net's main piece of copper, then fewer warnings that break a zone, then fewer
necks.

1. **Width first.** The same paths, but before the layer is shared, every net
   keeps a corridor around its paths that is wide enough for the minimum
   width once the gap is pulled back. Only the ground another net must have
   around its own pads is off limits. The rest is shared halfway as before,
   and straightening may not cut a zone into more pieces. The two ideas, that
   the skeleton stays with its net and that space goes first to the net that
   needs it, are from Liang et al. 2026, who grow package planes at speeds
   set by their voltage drop.
2. **Wider berth.** If warnings remain, the paths are routed again. A passage
   now counts as tight unless it holds more cells across than the minimum
   width plus the gap, measured between whatever limits it: other nets'
   ground around their pads, the corridors of paths routed earlier, other
   copper and the board edge. Tight cells cost 50 times more, because a plane
   fills the layer whatever the length of its path, so a long way round at
   full width beats a short squeeze. The order of the nets is chosen again
   under this rule. Then the zones are grown width first. This is conditions
   2 and 3 of section 2 used as a preference: the first routing had only
   weaker limits, and none at the board edge.

| Family | Boards | 0.6.0 | 0.8.0 |
|---|---|---|---|
| Planted, cells of 3 mm and 5 mm | 1800 | 97.9% | 99.3% |
| Planted, cells of 2 mm and 2.5 mm | 1800 | 73.0% | 93.7% |
| Walled | 1600 | 93.3% | 96.6% |
| Clustered (unknown whether a split exists) | 1500 | 46.6% | 62.0% |
| Uniform (unknown whether a split exists) | 1500 | 25.9% | 37.3% |

Width first alone gives 95.5% on all planted boards (85.4% before), 96.4% on
the walled ones, 55.2% and 30.2% on the two random families; the second
routing adds the rest. By number of nets, the planted boards go from 95, 88,
87, 81 and 78% (2 to 6 nets) to 99, 98, 97, 95 and 94%.

On the 122 real boards: 19 pass with no warning (14 before), 95.6% of the
supply vias are joined to their net's main zone (93.3%), every via on 80
boards (66). No board has fewer vias joined than before, 31 have more. On the
45 boards with a hand-made split the tool now joins 94% of the vias (the
designers' copper 84%), every via on 28 boards (designers 10); 6 boards have
no neck under 1 mm (designers 11).

**What still fails.** Of the 5200 boards with a known split, 181 remain: of
the 631 that version 0.6.0 did not solve, 450 are solved now.

- 110 of the 127 planted ones have cells of 2 mm, that is 1.5 times the
  minimum width of room. On 54 of the 127 a zone is exactly as wide as the
  minimum (a strip of three grid cells less the gap), which the check counts
  as too thin: the same zones pass a check for 0.98 mm. The planted split has
  such strips too, but only as dead ends, which the check does not count. On
  64 a zone really is thinner, and 9 have another warning.
- Of the 54 walled ones, 38 have a neck that really is thinner and 16 a zone
  that is cut or in pieces.

**What it costs.** A board without warnings takes as long as before. A board
with warnings is grown a second time and, if warnings remain, routed a second
time. Almost every real board has some warning (section 6.5), so on real
boards that is the usual case. Measured on the 122 real boards, four at a
time on a laptop: a typical board takes 9 s instead of 4 s, nine in ten are
done within 45 s instead of 18 s, the slowest takes 145 s instead of 119 s;
in total 2.1 times as long. The 14 boards without warnings took the same
time. On the largest boards (by number of orders, vias and grid cells) the
second routing only uses the order of the first, to limit the time.
`--no-retry` gives the first attempt only.

**What it does not change.** A failure still does not say whether a split
exists. The attempts are more heuristics, chosen by what the benchmark
showed; none of them is a decision procedure.

### 6.8 Version 0.9.0: other orders, a net that cannot fit, street boards

Three additions that came out of the hardness result (3e). As before, a split
without warnings is not touched.

**1. Other routing orders.** The order in which the nets are routed is chosen
by the paths alone: fewest unreachable vias, then shortest trees. Which order
gives the best zones only shows once the zones exist; in 6.4, choosing the
order by the final check was the setting that solved the most failed random
boards. So if warnings remain after the two attempts of 6.7, up to three other orders are
tried, the most promising first and only those whose paths differ. Each is
grown width first and, if that is not enough, routed with the wider berth and
grown again. An order is kept only if it is better by the measure of 6.7.

| Family | Boards | 0.8.0 | 0.9.0 |
|---|---|---|---|
| Planted, cells of 3 mm and 5 mm | 1800 | 99.3% | 99.8% |
| Planted, cells of 2 mm and 2.5 mm | 1800 | 93.7% | 94.1% |
| Walled | 1600 | 96.6% | 96.8% |
| Clustered (unknown whether a split exists) | 1500 | 62.0% | 67.7% |
| Uniform (unknown whether a split exists) | 1500 | 37.3% | 40.3% |

The gain on the boards with a known split is small. Of the 181 that 0.8.0
did not solve, 20 are solved now (17 planted, 3 walled), 19 of them with five
or six nets, where there are the most orders to choose from. 161 remain; 107
of the 110 planted ones have cells of 2 mm and a neck, as before.

On the random boards it does more: of the 1511 that 0.8.0 did not solve, 131
are solved now, and on 641 another order gave a better split. Most of the
gain is with five or six nets (clustered with five nets: 47% instead of 35%).

**2. Street boards.** The boards of the hardness proof (3e) as a test family:
crossings on a grid, joined by streets 2.8 mm wide, with a square keepout
area of 1 mm in every mesh and vias at some of the crossings. The edge
clearance and half the gap come off on each side of a street, which leaves
1.3 mm of copper: room for one zone of the minimum width, not for two. (The
proof needs the width to be more than $1/\sqrt2$ of the street's; here it is
$1/1.3 = 0.77$.) Which net gets which street is the whole question. A valid
split is planted: a spanning tree of the grid is cut into one connected part
per net, and each net gets vias at 15% or 40% of its crossings. For two nets
there are also *mixed* boards, where the vias are placed first, at random,
and a board is kept if an exhaustive search finds two disjoint connected sets
of crossings through them. Grids of 5 x 4, 7 x 5 and 9 x 7 crossings, 30
boards per configuration, run with `--keepouts`.

| Nets | Boards | Solved |
|---|---|---|
| 2 | 480 | 100% |
| 3 | 360 | 99.2% |
| 4 | 360 | 96.1% |
| 6 | 360 | 91.4% |
| All | 1560 | 96.9% |

All 120 mixed boards are among the solved ones. The 48 failures have a neck
(38 boards) or a zone in pieces (11); other orders solved 2 boards. That the
boards with two nets are all solved does not contradict 3(e): hardness is a
statement about the worst case, and boards drawn at random as here are far
from it. What makes the tool fail on them is, as on the planted boards, the
number of nets.

![A street board with six nets. Left: a valid split. Middle: the usual split, where one zone has two necks. Right: the split of version 0.9.0, from another routing order.](img/streets-example.png)

*A street board with six nets. Left: the planted split. Middle: the paths in
the order that looks best by the paths alone; the red zone has two necks
(circles). Right: another order of the nets, found by version 0.9.0.*

**3. Is it the board?** For every net that still has a warning, the tool
tests whether that net could be joined at the minimum width if it had the
layer to itself: the board without the edge clearance and the keepouts, minus
half the gap around every pad, via and hole of another net. If it could not,
no split can do it, and the log says so, with the widest copper that reaches
all of the net's vias and the place where it gets too narrow:

```
+5V: no split can join the via/pad at (20.00, 10.00) to the rest of +5V with copper 1 mm wide: past other nets' pads and vias (with 0.25 mm of clearance), keepouts and the board edge only 0.43 mm fits, narrowest near (19.29, 8.29).
```

This is the one case in which "no" has a short proof (question 2 of section
5): one net and one cut. The test errs on the side of "possible". The room is
taken too large rather than too small: no gap to other zones, a rounded pad
with its true outline where the split uses the bounding box, no edge
clearance on an outline with arcs (those are read only approximately). The
width is measured as the tool's check measures it, and the decision is made
0.02 mm below the minimum width. Tracks and other zones on the layer are not
looked at. The result holds for the gap in use; with a smaller gap more may
fit.

On the 7560 generated boards that have a split by construction (3600 planted,
2400 walled, 1560 street boards), tested for every net, it makes no claim. On
the 1380 random boards that still have a warning it makes none either:
whatever stands in the way there, it is not one net alone.

On the 122 real boards, 100 still have a warning. On 22 of them the test
shows for at least one net (33 nets in all) that no split can join it at 1 mm
with the default gap: 7 nets have a via that copper cannot reach at all,
typically inside a field of pads, and for the other 26 the widest passage is
between 0.07 mm and 0.8 mm. On 14 of the 22 boards the designer had split the
layer by hand. So part of the warnings on real boards (6.5) is neither the
tool's doing nor the board's: the default gap and minimum width are stricter
than what the designer used. Run on every net instead of only the ones with a
warning, the test finds the same 33 nets: it never contradicts a zone that the
tool's check accepts.

The test says nothing when every net fits alone and they do not fit together.
That is the hard case of 3(e). The log then says so: "each net alone can be
joined at 1 mm, so a split without these warnings may exist; the tool did not
find one and cannot tell".

**What stays the same, and what it costs.** Versions 0.8.0 and 0.9.0 were run
side by side on 600 boards drawn from all five generated families. The 513
boards that 0.8.0 solves come out identical, zones and messages, in the same
time. Of the other 87, 51 keep their zones and gain one line in the log; 36
get another split, always from another order, and 10 of those now pass. These
87 boards take twice as long (2362 s instead of 1201 s in total).

On the 122 real boards, both versions run on the same files, four at a time
on a laptop: 22 boards pass with no warning (0.8.0: 19), 96.2% of the supply
vias are joined to their net's main zone (95.6%), every via on 83 boards
(80). No board has fewer vias joined than with 0.8.0, 8 have more; another
order was the better one on 19 boards. The boards without warnings take the
same time. The others take 2.2 times as long (median; nine in ten less than
3.8 times): a typical board 22 s instead of 10 s, nine in ten within 125 s
instead of 57 s, the slowest 328 s instead of 136 s. The test of step 3 is a
small part of that: 2 s on a typical real board, 29 s on the largest.
`--no-retry` still gives the first attempt only, and with it neither the
other orders nor the longer wait.


### 6.9 Version 0.10.0: dead ends, paths settled among the nets, the clearance of the design rules

Three more steps for a split that still has warnings, and one correction to
the check. The steps come after everything in 6.7 and 6.8, so a board that
those solve comes out as before, and a split without warnings is still not
touched.

**1. Dead ends are left out.** The check counts a neck wherever a zone is
thinner than the minimum width. Many of the necks that were left lead
nowhere: the zone squeezes through a gap in a row of foreign vias into a
pocket that holds none of its own vias. That copper joins nothing. Section 2
does not ask the regions to cover the board, only to join each net's
terminals at the full width, so the split is valid without it, and the tool
now takes it out. Copper of a zone that is wide enough by itself, has no via
or pad of the net within reach and hangs on the rest by thinner copper is cut
out of the zone, together with the thin copper that leads only to it. The
area stays empty. A pocket in the middle of a zone stays, because zones are
written without holes. Every split looked at in the earlier attempts is tried
this way, and the result is kept if it is better by the measure of 6.7.

| Family | Boards | 0.9.0 | 0.10.0 |
|---|---|---|---|
| Planted | 3600 | 96.9% | 96.9% |
| Walled | 1600 | 96.8% | 98.5% |
| Streets | 1560 | 96.9% | 99.2% |

Of the 51 walled boards that 0.9.0 does not solve, 27 are solved now, and 36
of the 48 street boards, every one of them with copper left out. The street
boards with six nets go from 91.4% to 98.6%. None of the 110 planted boards
is solved. On them there is no dead end to leave out: the necks lie on the
way between a net's own vias (107 of the boards have cells of 2 mm).

![A walled board with three nets. Left: a valid split. Middle: the split of version 0.9.0, where one zone reaches through a neck into a pocket that holds none of its vias. Right: the pocket is left out.](img/dead-end-example.png)

*A walled board with three nets. Left: the planted split. Middle: the best
split of version 0.9.0; the blue zone reaches through a gap in a row of
foreign vias (grey) into a pocket without a blue via, and the gap is a neck
(circle). Right: the pocket is left out, 13 mm2 stay empty, and the split
passes.*

**2. Paths settled among the nets.** All attempts so far route the nets one
after the other, and the net that goes first takes its way without regard for
those that follow. Trying other orders (6.8) only changes who goes first. In
the last attempt no net goes first. Every net is routed as if it were alone.
Then, round after round, each net whose path comes too close to another's is
routed again and pays for every cell near another net's path, a price that
doubles from round to round and stays higher where nets keep meeting, so a
net that has another way takes it. This is the negotiated routing of
PathFinder (McMurchie and Ebeling 1995), where the signals of an FPGA settle
who gets which wire. After at most six rounds the paths are routed for good,
one net after the other, each leaving room where a later net has settled, and
the zones are grown width first.

| Family | Boards | 0.9.0 | 0.10.0 |
|---|---|---|---|
| Clustered (unknown whether a split exists) | 1500 | 67.7% | 71.9% |
| Uniform (unknown whether a split exists) | 1500 | 40.3% | 46.1% |

Of the 1380 random boards that 0.9.0 does not solve, 150 are solved now, 145
of them with settled paths (9 with copper left out, 4 with both), and on 511
the settled paths gave a better split. The gain grows with the number of
nets: uniform boards with six nets 13.3% instead of 4.7%, with five 26.7%
instead of 17.7%; clustered boards with six nets 39.0% instead of 32.3%. On
the boards with a known split the settled paths are part of two solutions
(one walled board, one street board): there the paths were not what failed.

**3. The clearance of the design rules.** KiCad fills a zone with the larger
of two clearances: the one the zone asks for, and the one of the net classes
involved. (Tried with KiCad 10.0.8: a zone that asked for 0.076 mm, on a
board whose rules say 0.152 mm, was filled with 0.153 mm of clearance.) The
tool writes its zones with half the gap, 0.25 mm by default, and its check
assumed that value whatever the board's rules say. If the board has a project
file, it is now read, for this one thing:

- *Never less than KiCad keeps.* If the class of the chosen nets asks for
  more than half the gap, the zones ask for that and the check uses it. Pads
  and vias of a class with a larger clearance are kept clear by that much.
- *Less, if that helps.* Of the 122 real boards, 108 have a project file, and
  on 105 of them the rules allow less than 0.25 mm (most often 0.2 mm, down
  to 0.09 mm). If a split has warnings, the same zones are checked with the
  clearance of the rules, also without their dead ends, and written with that
  clearance if the result is better.
- The gap between the zones and the edge clearance come from the rules only
  with `--rules`, as before: they change every zone. Until 0.9.0 `--rules`
  also made the check use half of the rule's clearance, which is less than
  KiCad keeps. That is corrected.

**Real boards.** The 122 boards of 6.5, the same files as for 0.9.0, with
their project files and, for comparison, without them:

| | 0.9.0 | 0.10.0 | 0.10.0, project files not read |
|---|---|---|---|
| Boards that pass with no warning | 22 | 38 | 36 |
| Supply vias joined to their net's main zone | 96.2% | 96.5% | 96.3% |
| Boards where every via is joined | 83 | 83 | 83 |
| Boards with a neck under 1 mm | 98 | 79 | 82 |
| Boards with a net that no split can join (6.8) | 22 | 19 | 22 |

No board has fewer vias joined than with 0.9.0, and 7 have more. Of the 16
boards that pass now and did not before, 15 have copper left out (between
0.8 and 32 mm2 on a board, 4 mm2 on a typical one), 2 have settled paths and
2 the clearance of the rules. Over all 122 boards a better split came from
leaving out dead ends on 31, from the clearance of the rules on 13 and from
settled paths on 8. Where the clearance of the rules is used, the test of 6.8
uses it too, and for 4 of the 33 nets it no longer finds that no split can
join them.

**Tested against KiCad's own fill.** "Solved" is the tool's check, which
models what KiCad fills (6.6). For the 38 real boards that pass, the written
zones were therefore also filled by KiCad 10.0.8, and the filled copper was
tested: are all vias of each net on one piece that is 1 mm wide? The
designer's tracks and other zones were taken off the layer first, because the
tool does not look at them. One board is a file of a newer KiCad that 10.0.8
does not open. On all 22 boards that pass in 0.9.0 the answer is yes. On the
15 that pass only now it is yes on 12. Two of the other three have keepout
areas on the layer, which the tool leaves free only with `--keepouts`;
without those areas KiCad's fill joins everything on both. The third is a
file in the format of KiCad 5, in which the tool does not see through-hole
pads. That is a reading error of every version so far, found by this test; 7
of the 122 boards are in that format.

**What stays the same, and what it costs.** Versions 0.9.0 and 0.10.0 were
run side by side on 600 boards drawn from all five generated families. The
523 boards that 0.9.0 solves come out identical, zones and messages. Of the
other 77, 49 stay as they were and 28 get another split; 11 of those now
pass. The 22 real boards that pass in 0.9.0 come out identical as well, with
and without their project files.

The extra steps cost little in sum, because the check got faster in the same
version. For every net the check needs the shape that its zone has to keep
clear of: all pads and vias of the other nets, grown by the clearance. Until
0.9.0 that shape was worked out again for every split that was looked at,
which on a board with many pads was most of the time of a check. Now it is
kept. Measured with both versions back to back in one process:

| Boards | 0.9.0 | 0.10.0 | |
|---|---|---|---|
| 523 generated boards that 0.9.0 solves | 1146 s | 836 s | 0.73 times |
| 77 generated boards with warnings in 0.9.0 | 1781 s | 1756 s | 0.99 times |
| 69 random boards with warnings in 0.9.0 | 1770 s | 1842 s | 1.04 times |
| 50 of the 100 real boards with warnings in 0.9.0 | 3944 s | 4182 s | 1.06 times |

A single board can take longer. Of the 50 real boards, 33 are faster than
with 0.9.0 (a typical one takes 0.85 times as long), one in ten takes more
than 1.9 times as long, the slowest 2.8 times. Settling the paths is the
larger part of the new work: with that step switched off the 50 boards take
0.81 times as long as with 0.9.0. Before the shape was kept, 0.10.0 took
twice as long as 0.9.0 (measured on 29 of these boards). `--no-retry` still
gives the first attempt only.

One real board (M8SBC-486, 1723 pads) takes four minutes by itself and about
ten when other boards run beside it, which is the limit per board in
`bench/realboards.py`. When the limit strikes during one of the last steps,
the tool goes on with what it has by then. In one such run the board kept the
split of an earlier attempt, with the same vias joined and the same warnings;
in another the test of 6.8 was not finished for it. The results on file are
from runs in which this board finished within the limit.


### 6.10 Version 0.11.0: a neck that separates no vias, which net to take off, cut-outs

Two changes to what the tool reports, which leave the zones exactly as they
are, and one correction in reading the board.

**1. A neck counts only if it separates vias.** The check of 6.1 warns
wherever a zone is thinner than the minimum width. On many real boards the
thin copper leads only to a pocket that holds no via or pad of the net, often
between the pins of a connector. Leaving out dead ends (6.9) cannot take such
a pocket out, for example when it lies in the middle of the zone, because
zones are written without holes. Section 2 asks only that each net's
terminals are joined at the full width, so such a pocket does no harm.
Before the result is reported, every net with a neck warning is now tested
the way the test of 6.8 measures width: do all its vias and pads lie on one
piece of the filled copper that stays in one piece when it is opened by the
minimum width (shrunk by half of it and grown back)? If they do, the warning
becomes a note:

```
+3V3: narrower than 1.0 mm in places, but only towards copper without a via or pad of +3V3; all of them are joined at 1.0 mm
```

The attempts of 6.7 to 6.9 still judge every split with the strict check, so
the tool looks for the same splits and keeps the same ones. Only the last
lines of the report change.

| | Boards | 0.10.0 | 0.11.0 |
|---|---|---|---|
| Real boards that pass with no warning | 122 | 38 | 63 |
| Walled | 1600 | 98.5% | 98.9% |
| Clustered (unknown whether a split exists) | 1500 | 71.9% | 72.0% |
| Planted, streets, uniform | 6660 | unchanged | unchanged |

On the generated boards the necks are almost always real: they lie on the way
between a net's own vias, as 6.9 found for the planted boards. Of the 1376
generated boards with warnings, 456 had nothing but a neck, and 7 of those
pass now (6 walled, 1 clustered). On the real boards it is the other way
round: 25 of the 84 boards with warnings pass now, and boards with a neck
warning go from 79 to 49. The supply vias joined to their net's main zone
(96.5%) and the boards where every via is joined (83) stay as they were, as
they must with the same zones.

The 25 real boards that pass now were found in an experiment beforehand,
which ran the 84 real boards with warnings again on ETH Zurich's Euler
cluster (23 core hours). It also tried moving vias by 0.3 to 2.5 mm, clear
of pads, other vias and tracks: only 7 of the other 59 boards came out
clean, with one or two moves of at most 1 mm each. That is too little for a
feature, and it was not built.

**Tested against KiCad's own fill.** The written zones of the 25 boards were
filled by KiCad 10.0.8, after the designer's tracks and other zones had been
taken off the layer, as in 6.9. On all 25 every via of each net is on one
piece of copper, and on 24 that piece is 1 mm wide everywhere. The
exception is a board with five round cut-outs drawn on Edge.Cuts inside the
outline. Until this version the tool did not read such circles and planned
copper across them. KiCad leaves them free, and there the copper was
narrower. This version reads them (3. below), and with that KiCad's fill
joins all vias of this board at 1 mm as well.

**2. Which net to take off the layer.** If a split of three or more nets
still has warnings, `--suggest` (also in the plugin and the MCP server)
computes the split again without each net in turn, the nets with the fewest
vias first, and names every net without which the others split with no
warning. A net that no split can join (6.8) stays that way whatever else
leaves the layer, so then only that net is tried (none, if there are two). Without the option, the
log of such a board ends with a hint that it exists.

Of the 58 real boards with warnings, 39 have three or more nets. On 20 of
them the tool names a net: one net on 10, two on 6, three on 2 and four on 2.
It costs one split per net: about three times the time of the split itself,
3.5 minutes on a typical board, 25 minutes on the slowest. That is why it
is not on by default.

**3. Cut-outs inside the board.** Found by the test above. The simple
reader of the outline (6.5) takes the lines and arcs on Edge.Cuts, or else
the first rectangle or polygon it finds, and nothing else. Round cut-outs,
further rectangles and polygons, and shapes drawn on Edge.Cuts inside a
footprint were left out, so the tool planned copper across them. Where the
outline is drawn from lines and a rectangle lies inside it, the rectangle
was taken for the whole board. Now these shapes are read too: a closed shape
inside the outline that holds no pad or via is cut out of it, and if a shape
encloses the outline, the thorough reader of 6.5 is used. A board without
such shapes gets exactly the outline it had.

The outline changes on 21 of the 150 downloaded boards, 14 of them among the
122 that are used, and on none of the 9760 generated boards. KiCad 10.0.8
builds the outline of 20 of the 21. On all 20 the tool now finds the same
holes as KiCad, and the areas agree within 0.2%. Before, most of these holes
were missing, and one board was read as a cut-out of 46 mm2 instead of the
board of 3122 mm2. The rest of the difference comes from arcs, which the
simple reader still approximates by two chords each. Of the 14 real boards,
one passes now: a part of 440 mm2 with two vias in it was missing from its
outline, which also made one of its nets look impossible to join. One loses
its warning about a trapped via. On one, the test of 6.8 now finds a second
net that no split can join, because the holes take room. The other 11 keep
their result. For the boards whose outline changes, the fill test above was
made with this correction. Of the five among them that pass, KiCad's fill
joins all vias at 1 mm on four; the fifth passed before this version, too,
and is one of the two boards with keepout areas of 6.9.

**Real boards, all of 0.11.0:**

| | 0.10.0 | 0.11.0 |
|---|---|---|
| Boards that pass with no warning | 38 | 64 |
| Supply vias joined to their net's main zone | 96.5% | 96.5% |
| Boards where every via is joined | 83 | 84 |
| Boards with a neck warning | 79 | 49 |
| Boards with a net that no split can join (6.8) | 19 | 18 |

All 26 boards that pass newly were filled by KiCad as above, and on all of
them every via of each net is on one piece of copper that is 1 mm wide
everywhere.

**What stays the same, and what it costs.** Versions 0.10.0 and 0.11.0 were
run side by side on all 122 real boards. The zones and settings come out
identical on every board, and so does the test of 6.8. Without `--suggest`
the new test of the necks takes no measurable time: 6849 s of processor
time in total against 6906 s, both versions in the same process. For the generated boards the code that makes the zones is
the same, and only the boards whose only warning was a neck can come out
differently. Those 456 boards were run again.

### 6.11 Version 0.12.0: a finer grid as the last attempt

The zones are found on a grid of 0.5 mm (6.1), so a border can only run
along the cells. Where a passage has just enough room, the path through it
comes out a fraction of a millimetre too thin, or the passage closes. Of the
planted boards that version 0.8.0 still did not solve, 54 had a zone exactly
as wide as the minimum (6.7). A finer grid puts the borders closer to where
they belong, but the time grows with the number of cells, so it is not used
from the start.

**What it does.** If a split still has warnings after all the attempts of
6.7 to 6.9, the whole split is made again on a grid of 0.4 mm and, if that
one has warnings too, of 0.3 mm. A split on a finer grid is kept only if it
is better: no warnings, or else fewer vias cut off from their net, then fewer
warnings that break a zone, then fewer necks. A split without warnings is
never touched, so a board can only get better. The attempt belongs to the
retries: `--no-retry` and `--plain` turn it off, and it does not run when the
given grid is 0.3 mm or finer already. `--suggest` (6.10) stays on the given
grid. The log says when the finer grid was kept:

```
on a finer grid (0.3 mm instead of 0.5 mm) the split is better and has no warnings
```

**Measured before it was built.** Every board with warnings in 0.11.0, 1369
generated and 59 real, was run with and without the new attempt on ETH
Zurich's Euler cluster (21 core hours). Not one board got worse, and none
crashed or ran out of time.

| | Boards | With warnings in 0.11.0 | Pass now | 0.11.0 | 0.12.0 |
|---|---|---|---|---|---|
| Planted, cells of 3 mm and 5 mm | 1800 | 3 | 3 | 99.8% | 100.0% |
| Planted, cells of 2 mm and 2.5 mm | 1800 | 107 | 66 | 94.1% | 97.7% |
| Walled | 1600 | 18 | 16 | 98.9% | 99.9% |
| Streets | 1560 | 12 | 11 | 99.2% | 99.9% |
| Clustered (unknown whether a split exists) | 1500 | 420 | 70 | 72.0% | 76.7% |
| Uniform (unknown whether a split exists) | 1500 | 809 | 58 | 46.1% | 49.9% |

On the planted boards, where a split is known to exist, 69 of the 110 that
failed pass now, and all of those with about three times the minimum width
of room. On the street boards of the hardness proof (6.8) all of 3 and 4
nets pass, and 99.7% of 6 nets. On the random boards the gain is largest for
few nets (clustered: 2 nets 99.3 to 100%, 6 nets 39.0 to 44.7%).

**Real boards, all of 0.12.0:**

| | 0.11.0 | 0.12.0 |
|---|---|---|
| Boards that pass with no warning | 64 | 73 |
| Supply vias joined to their net's main zone | 96.5% | 97.2% |
| Boards where every via is joined | 84 | 92 |
| Boards with a neck warning | 49 | 44 |
| Boards with a net that no split can join (6.8) | 18 | 19 |

The 9 boards that pass newly are the ones the cluster run had found. On 19
boards more vias are joined, 39 in all, and on none fewer. The board that is
new among those with a proof of 6.8 had its split in 0.11.0 with the
clearance of its design rules (0.2 mm instead of 0.25 mm), which still left
one via cut off. On the finer grid the usual clearance gives the better
split, with every via joined, and at that clearance the test proves that one
net cannot be joined at 1 mm; the message says that the design rules allow
less. Of the 45 boards whose designer had split the same layer by hand, the
tool now joins every via on 31 (the hand-made splits on 10).

**Tested against KiCad's own fill**, as in 6.9 and 6.10: the written zones
of the 9 boards that pass newly were filled by KiCad 10.0.8, with the
designer's tracks and other zones taken off the layer. On 8 of them every
via of each net is on one piece of copper that joins them at 1 mm. The ninth
has a keepout area over its NFC antenna on the split layer, with the vias of
two NFC supplies inside it. KiCad pours no copper there, and the tool leaves
keepout areas free only when asked (`--keepouts`). Until this version that
option ended in an error on this board, because one net had no room left
outside the keepout; now the log says which vias lie in the keepout area.

**What it costs.** Only boards that still have warnings pay. The time is
processor time on the cluster, with and without the attempt, each run in a
process of its own on the same node. On
those boards it takes 2.6 times as long on the planted ones (median), 6 times
on the random ones and 4.4 times on the real ones (at most 7 times; the
slowest real board took 15.5 minutes instead of 3). A board without
warnings takes as long as before.

**Which grids.** A second run on the cluster (27 core hours) split every
board of the table above once on each grid alone, to choose the grids of
the last attempt. The generated boards are the 1369 with warnings in 0.11.0,
the real ones the 59:

| Last attempt | Generated boards solved | Real boards solved | Time on these boards |
|---|---|---|---|
| 0.3 mm only | 192 | 8 | 0.7 times |
| 0.4, then 0.3 mm (this version) | 224 | 10 | 1 |
| 0.4, 0.3, then 0.2 mm | 300 | 10 | 1.7 times |
| 0.4, 0.3, 0.25, then 0.2 mm | 313 | 10 | 2.3 times |

Grids finer than 0.3 mm help above all the planted boards with cells of
2 mm, whose room is 1.5 times the minimum width: 103 of the 110 planted
boards that failed in 0.11.0 pass with them, instead of 69. On the real
boards they solve none more, and a board that keeps its warnings takes
about twice as long again. So they are not used. Leaving out the 0.4 mm
grid saves 30% of the time but solves 32 boards fewer, two of them real.
None of the runs ran out of time or crashed. On the new boards below the
picture is less clear: of the 186 that keep warnings in 0.12.0, 13 pass on
0.25 or 0.2 mm alone (11 on 0.2 mm), although on about 50 those grids join
fewer vias than 0.12.0. Kept only where better, they would take about 2.3
times as long on these boards. That is left to a later version.

**On 841 boards never used before.** After the version was built, it was
run on real boards that no earlier measurement had seen: 841 KiCad boards
with inner layers from other GitHub repositories than the 150 above (median
1 star, 89 with 10 or more), each split by every version from 0.8.0 to
0.12.0 on the Euler cluster (25 core hours, none ran out of time). 584 of
them have at least two supply nets with vias; the layer and the nets are
chosen as for the 150. On the 570 that every version splits without an
error:

| | 0.8.0 | 0.9.0 | 0.10.0 | 0.11.0 | 0.12.0 |
|---|---|---|---|---|---|
| Boards that pass with no warning | 137 (24.0%) | 147 (25.8%) | 220 (38.6%) | 340 (59.6%) | 388 (68.1%) |
| Supply vias joined to their net's main zone | 96.1% | 96.4% | 96.6% | 96.6% | 97.9% |
| Boards where every via is joined | 434 | 443 | 452 | 452 | 472 |
| Boards with a neck warning | 421 | 412 | 326 | 189 | 157 |
| Processor time, all 570 boards | 1.7 h | 2.9 h | 2.8 h | 2.8 h | 7.2 h |

From 0.11.0 to 0.12.0, 48 boards pass newly and none stops passing; on 67
boards more vias are joined, 331 in all, and on none fewer. The gain is
largest with many nets: of the boards with 6 nets 29 of 72 pass instead of
18, of those with 2 nets 208 of 258 instead of 197. Boards that pass in
0.11.0 take as long as before; the others take 3.3 times as long (median, at
most 5.7 times; the slowest took 25 minutes). Of the 158 boards whose
designer had split the same layer by hand, the tool joins every via on 125,
the hand-made splits on 42 (vias joined: 97.7% against 81.5%). Not every
earlier version was better than the one before on every board: in 0.10.0
two boards lost vias (one of 36, four of 30), and in 0.11.0 two boards
stopped passing, one of which passes again in 0.12.0. Counting all 584
boards, 0.12.0 passes 393 (67.3%) and joins every via on 478.

**A net with no zone at all.** On five of the new boards the vias of the
split nets lie outside the board outline as the tool reads it from
Edge.Cuts. On four of them the outline is misread: KiCad reads a board of
96 by 83 mm, for example, where the tool reads a closed drawing of 36 by
12 mm; their edges are drawn partly inside footprints or with curves, or the
file holds two boards. On the fifth the vias do lie outside the board. Up to
0.11.0 each of these boards ended in an error. Before the fix below, 0.12.0
still did on three of them and passed the other two with no via joined: the
check measures the distance from each via to its net's copper, and with no
copper at all that distance is not a number, which passed the test. Now a
net that gets no zone at all is a warning, followed by the outline that was
read:

```
! +5V: got no zone at all; are its pads/vias inside the board outline (Edge.Cuts)?
board outline as read from Edge.Cuts: 36.0 x 11.8 mm, from (...) to (...)
```

No other board of the 991 real boards that can be read has a net without a
via inside the outline, so no other result changes; the numbers above are
with the fix. Reading such outlines as KiCad does is left to a later
version.

### 6.12 Reproduce

```
pip install "shapely>=2.1" numpy scipy matplotlib
python bench/splitbench.py run --n 30 --only planted --out planted.jsonl
python bench/splitbench.py run --n 20 --only walled --out walled.jsonl
python bench/splitbench.py run --n 50 --only uniform clustered --out random.jsonl
python bench/splitbench.py run --n 30 --only streets --out streets.jsonl
python bench/splitbench.py retry planted.jsonl       # failures again, stronger settings
python bench/splitbench.py rerun old.jsonl new.jsonl # the boards not solved in old.jsonl, with the current code
python bench/show.py example.png planted 19 --k 3 --pitch 2 --style maze --density 0.2
python bench/show.py example.png streets 8 --k 6 --nx 9 --ny 7 --style blob --density 0.4
python bench/realboards.py fetch DIR && python bench/realboards.py run DIR --out real.jsonl
python bench/realboards.py run DIR --out real-no-rules.jsonl --no-rules   # without the boards' project files
python bench/realboards.py fetch DIR --like bench/results/real.jsonl   # the same boards as an earlier run
```

All generated boards come from fixed seeds, so the runs repeat exactly. The
outcomes of the runs reported here are in `bench/results/`: `0.6.0/` (all
families), `0.7.0/real.jsonl` (the real boards with the two fixes of 6.5),
`0.8.0/`, `0.9.0/`, `0.10.0/`, `0.11.0/` and, directly in the folder, version 0.12.0. The real
boards are whatever GitHub returned on the day of the first run; the later
runs use the same list. For version 0.9.0 the files were downloaded again on
10 December 2026 (one board had changed since), and 0.8.0 was run again on
these files so that the two versions are compared like for like:
`0.8.0/real-again.jsonl`. Version 0.10.0 ran on the same files; `fetch` now
also gets the project file of each board (130 of the 150 have one), and
`0.10.0/real-no-rules.jsonl` is the run without them. For version 0.11.0
the generated boards whose only warning in 0.10.0 was a neck were run again
with `rerun`; their rows carry the warnings of 0.10.0 in `was`. Every other
board cannot change, so its row is the one of 0.10.0, and for those with
warnings `was` repeats them. For version 0.12.0 every board with warnings in
0.11.0 was run again with the finer grid; its row carries the warnings of
0.11.0 in `was`. `grids.jsonl` holds the comparison of grids in 6.11: for
each of these boards the outcome and processor time on every grid alone.
`new-boards.jsonl` holds the 841 boards never used before: for each the
repository, the file, the branch and, for every version from 0.8.0 to
0.12.0 (and 0.25 and 0.2 mm alone where 0.12.0 has warnings), the outcome as
in `real.jsonl`. For the five boards of the fix above, the row of 0.12.0 is
the run with the final code.

The runs that compare versions or settings on many boards (6.10, 6.11) were
made on ETH Zurich's Euler cluster, as Slurm array jobs with one core per
board: 73 core hours before 0.12.0 was built and 25 for the new boards, 98 in
all. The 122 real boards of 6.11 were run again on a laptop with the final
code.

## 7. References

- S. Bereg, K. Fleszar, P. Kindermann, S. Pupyrev, J. Spoerhase, A. Wolff.
  Colored non-crossing Euclidean Steiner forest. ISAAC 2015, LNCS 9472,
  429–441. [doi:10.1007/978-3-662-48971-0_37](https://doi.org/10.1007/978-3-662-48971-0_37),
  [arXiv:1509.05681](https://arxiv.org/abs/1509.05681)
- R. Cole, A. Siegel. River routing every which way, but loose. FOCS 1984.
  [doi:10.1109/SFCS.1984.715902](https://doi.org/10.1109/SFCS.1984.715902)
- E. D. Demaine, J. Lynch, M. Rudoy, Y. Uno. Yin-Yang puzzles are NP-complete.
  CCCG 2021. [arXiv:2106.15585](https://arxiv.org/abs/2106.15585)
- C. A. Duncan, A. Efrat, S. G. Kobourov, C. Wenk. Drawing with fat edges.
  Int. J. Found. Comput. Sci. 17(5), 1143–1163, 2006.
- A. Efrat, Y. Hu, S. Kobourov, S. Pupyrev. MapSets: visualizing embedded and
  clustered graphs. J. Graph Algorithms Appl. 19(2), 571–593, 2015.
  [doi:10.7155/jgaa.00364](https://doi.org/10.7155/jgaa.00364)
- J. Erickson, A. Nayyeri. Shortest non-crossing walks in the plane. SODA 2011.
  [doi:10.1137/1.9781611973082.25](https://doi.org/10.1137/1.9781611973082.25)
- S. Gao, M. Jerrum, M. Kaufmann, K. Mehlhorn, W. Rülling, C. Storb. On
  continuous homotopic one layer routing. SoCG 1988, 392–402.
  [doi:10.1145/73393.73433](https://doi.org/10.1145/73393.73433)
- C. Gray, F. Kammer, M. Löffler, R. I. Silveira. Removing local extrema from
  imprecise terrains. [arXiv:1002.2580](https://arxiv.org/abs/1002.2580)
  (contains the NP-hardness of planar 2-disjoint connected subgraphs).
- M. R. Kramer, J. van Leeuwen. The complexity of wire routing and finding
  minimum area layouts for arbitrary VLSI circuits. Advances in Computing
  Research 2, 129–146, 1984.
- Y. Kusakari, D. Masubuchi, T. Nishizeki. Finding a noncrossing Steiner
  forest in plane graphs under a 2-face condition. J. Comb. Optim. 5(2),
  249–266, 2001. [doi:10.1023/A:1011425821069](https://doi.org/10.1023/A:1011425821069)
- C. E. Leiserson, F. M. Maley. Algorithms for routing and testing
  routability of planar VLSI layouts. STOC 1985, 69–78.
  [doi:10.1145/22145.22153](https://doi.org/10.1145/22145.22153)
- S. Liang, Z. Zhuang, K.-Y. Chao, B. Yu, T.-Y. Ho. Multilayer package
  power/ground planes synthesis with balanced DC IR drops: a game-theoretic
  optimization approach. IEEE TCAD 45(1), 453–465, 2026.
  [doi:10.1109/TCAD.2025.3577971](https://doi.org/10.1109/TCAD.2025.3577971)
- H. Liao, V. Patil, X. Dong, D. Shanbhag, E. Fallon, T. Hogan, M. Spasojevic,
  L. B. Kara. Hierarchical automatic power plane generation with genetic
  optimization and multilayer perceptron.
  [arXiv:2210.16314](https://arxiv.org/abs/2210.16314), 2022.
- C.-W. Lin, J.-Y. Weng, I-T. Lin, H.-C. Hsu, C.-M. Liu, M. P.-H. Lin. Voronoi
  diagram-based multiple power plane generation on redistribution layers in 3D
  ICs. DAC 2024. [doi:10.1145/3649329.3657315](https://doi.org/10.1145/3649329.3657315)
- F. M. Maley. Single-layer wire routing. PhD thesis, MIT, 1987.
  [hdl:1721.1/14657](https://hdl.handle.net/1721.1/14657)
- L. McMurchie, C. Ebeling. PathFinder: a negotiation-based
  performance-driven router for FPGAs. FPGA 1995, 111–117.
  [doi:10.1145/201310.201328](https://doi.org/10.1145/201310.201328)
- A. Tuzlak. The split-plane problem is NP-hard, already for two nets. Note,
  December 2026. [proof/split-two-nets.pdf](../proof/split-two-nets.pdf),
  [doi:10.5281/zenodo.25015271](https://doi.org/10.5281/zenodo.25015271)
- V. Polishchuk, J. S. B. Mitchell. Thick non-crossing paths and minimum-cost
  flows in polygonal domains. SoCG 2007, 56–65.
  [doi:10.1145/1247069.1247079](https://doi.org/10.1145/1247069.1247079)
- D. Richards. Complexity of single-layer routing. IEEE Trans. Computers
  C-33(3), 286–288, 1984. [doi:10.1109/TC.1984.1676428](https://doi.org/10.1109/TC.1984.1676428)
- D. J. Smith, E. F. Smith (Mentor Graphics). Generating a split power plane of
  a multi-layer printed circuit board. US patent 7,124,390 B2, 2006.
  [Google Patents](https://patents.google.com/patent/US7124390B2/en)
