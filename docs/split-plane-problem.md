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

**(e) With a free topology, the graph versions are NP-hard.** Deciding whether
a planar graph contains two vertex-disjoint connected subgraphs through two
given sets of terminals is NP-hard [Gray et al.]. Many two-terminal nets on a
grid are NP-complete [Kramer–van Leeuwen 1984, Richards 1984]. Thick
non-crossing paths with two ends each, in a polygonal domain with holes, are
NP-hard when the number of holes is unbounded [Polishchuk–Mitchell 2007].
These make it plausible that SPLIT is NP-hard. None of them proves it: here
the obstacles are disks in the plane, not an arbitrary planar graph, and the
nets have many terminals.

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
has not been posed or classified.

## 5. Open questions

1. **Complexity.** Is SPLIT NP-hard? Already for two nets? Is it polynomial
   for a fixed number of nets? In a simple polygon without obstacles, where
   only the terminals of the other nets are in the way?
2. **Certificates.** When there is no split, is there a short proof? For a
   given topology one overfull cut is enough (3d). What replaces it when the
   topology is free?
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

## 6. How well kicad-splitplane does today

Measured on version 0.6.0 with its default settings (gap 0.5 mm, minimum
width 1.0 mm, 0.5 mm grid); the real boards also on version 0.7.0, which
has the two fixes described in 6.5. "Solved" means the tool's own check passes with no
warning: one connected zone per net that reaches all of its vias, no zone over
a foreign pad, no neck under the minimum width.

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

![A board with three nets. Left: a valid split. Right: the tool's result, where the orange net is in two pieces.](img/failure-example.png)

*A planted board with 3 mm cells that the tool does not solve. Left: a valid
split. Right: the orange net was routed first and took the direct line between
two blue vias; after growing, its zone is pinched off there.*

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
  KiCad fills; it does not run KiCad.

### 6.7 Reproduce

```
pip install "shapely>=2.1" numpy scipy matplotlib
python bench/splitbench.py run --n 30 --only planted --out planted.jsonl
python bench/splitbench.py run --n 20 --only walled --out walled.jsonl
python bench/splitbench.py run --n 50 --only uniform clustered --out random.jsonl
python bench/splitbench.py retry planted.jsonl       # failures again, stronger settings
python bench/show.py example.png planted 7 --k 3 --pitch 3 --style maze --density 0.2
python bench/realboards.py fetch DIR && python bench/realboards.py run DIR --out real.jsonl
```

All boards are generated from fixed seeds, so the runs repeat exactly. The
outcomes of the runs reported here are in `bench/results/` (`real_0.6.0.jsonl`
is the run of the real boards before the two fixes). The real boards are
whatever GitHub returns on the day; the list used here is in `real.jsonl`.

## 7. References

- S. Bereg, K. Fleszar, P. Kindermann, S. Pupyrev, J. Spoerhase, A. Wolff.
  Colored non-crossing Euclidean Steiner forest. ISAAC 2015, LNCS 9472,
  429–441. [doi:10.1007/978-3-662-48971-0_37](https://doi.org/10.1007/978-3-662-48971-0_37),
  [arXiv:1509.05681](https://arxiv.org/abs/1509.05681)
- R. Cole, A. Siegel. River routing every which way, but loose. FOCS 1984.
  [doi:10.1109/SFCS.1984.715902](https://doi.org/10.1109/SFCS.1984.715902)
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
- V. Polishchuk, J. S. B. Mitchell. Thick non-crossing paths and minimum-cost
  flows in polygonal domains. SoCG 2007, 56–65.
  [doi:10.1145/1247069.1247079](https://doi.org/10.1145/1247069.1247079)
- D. Richards. Complexity of single-layer routing. IEEE Trans. Computers
  C-33(3), 286–288, 1984. [doi:10.1109/TC.1984.1676428](https://doi.org/10.1109/TC.1984.1676428)
- D. J. Smith, E. F. Smith (Mentor Graphics). Generating a split power plane of
  a multi-layer printed circuit board. US patent 7,124,390 B2, 2006.
  [Google Patents](https://patents.google.com/patent/US7124390B2/en)
