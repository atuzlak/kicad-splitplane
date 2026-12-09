# The split-plane problem with two nets: a reduction checked in Lean

These files go with the note "The split-plane problem is NP-hard, already for
two nets" (Aleksandar Tuzlak, 9 December 2026). They
contain a Lean 4 proof, on top of the library Mathlib, of the equivalences
that the note uses.

## What is proved

### The theorem of the note

Take the m × n grid graph. Put vertex (i, j) at the point (2i, 2j). The
corridors (the note calls them streets) are the axis-parallel rectangles that
reach 1/2 to every side of an edge: a grid of streets of width 1, with open
unit squares, the blocks, between them. The region is the union of the
corridors, so the blocks are square holes. Put a pad of radius 1/4 at every
vertex of A (net 1) and of B (net 2). There are no obstacles.

**Theorem** (`rectGrid_hasTreeSplit_iff_general` in `Splitplane/Tree.lean`).
For non-empty A and B, every width w with 1/√2 < w ≤ 1, every gap g ≥ 0 with
w + g ≤ 2 and every clearance c with w/2 + c + 1/4 ≤ 2, the board has a split
whose skeletons are trees if and only if the vertices of the grid graph can be
partitioned into A' ⊇ A and B' ⊇ B that both induce connected subgraphs. The
Lean theorem also allows any distance L ≥ 3/2 between neighbouring vertices in
place of 2. `rectGrid_hasSplit_iff_general` in `Splitplane/GridWidth.lean` is
the same when a skeleton is any connected finite union of segments.

The right-hand side is Grid Graph Connected Partition Completion, which is
NP-complete (Demaine, Lynch, Rudoy, Uno, "Yin-Yang Puzzles are NP-complete",
CCCG 2021, arXiv:2106.15585, Theorem 2).

**Largest width** (`rectGrid_width_gap_tree`). If the partition can be
completed there is a split of width 1, and if it cannot there is no split of
any width above 1/√2.

### Its corollary: round obstacles in place of the squares

Now the region is the plain rectangle `discRect` that reaches 1/2 beyond the
outer vertices; it has no holes. The obstacles are closed discs of any radii
at any places, given as a set `O` of pairs (centre, radius); `discUnion O` is
their union. Two things are asked, for a clearance c ≥ 0 and a tolerance
δ ≥ 0:

1. no centre of an obstacle is in a corridor, and the open disc of radius
   s + c around the centre of an obstacle of radius s does not meet a
   corridor;
2. every point of the rectangle outside the corridors is within s + c + δ of
   the centre of some obstacle of radius s.

**Corollary** (`rectGrid_hasTreeSplitRound_iff` in `Splitplane/Round.lean`).
For non-empty A and B, every width w ≤ 1 with w − 2δ > 1/√2, every gap g ≥ 0
with w + g ≤ 2 and w/2 + c + 1/4 ≤ 2, the board has a split whose skeletons
are trees and keep w/2 + c from every point of every obstacle, if and only if
the partition can be completed. `rectGrid_hasSplitRound_iff` is the same when
a skeleton is any connected finite union of segments.

**An array of equal discs in every block** (`vias k`). Cut every block into
k × k squares of side 1/k and put a disc of radius s at the centre of each,
with s + c ≤ 1/(2k). `rectGrid_hasTreeSplitObst_vias_iff`: the equivalence
holds for every δ ≥ 0 with 0.71/k ≤ s + c + δ, so for every width w ≤ 1 with
w + 2(s + c) − 1.42/k > 1/√2. `rectGrid_hasTreeSplitObst_vias_iff_touching`:
when s + c = 1/(2k) this is w − 21/(50k) > 1/√2.
`rectGrid_hasTreeSplitObst_four_vias_iff`: four discs per block (k = 2) and
every width 23/25 ≤ w ≤ 1. `rectGrid_width_gap_vias`: for every w₀ > 1/√2
there is a k such that a board whose partition cannot be completed has no
split of any width from w₀ on, while a board whose partition can be completed
has a split of width 1. `rectGrid_width_gap_round` is the same statement for
any board of the corollary with δ ≤ 1/7. `legal_vias`: for 2s < 1/k the discs
and the pads lie in the rectangle and are pairwise disjoint.
`yesInstanceVias`, `noInstanceVias`: a square with four round obstacles, once
with a split and once without.

### What else is in the files

The note mentions the following only in its remarks, or not at all. They are
the steps by which the theorem and the corollary were reached.

**Width 1** (`rectGrid_hasSplit_iff_of_gap` in `Splitplane/GridFine.lean`):
the theorem for nets exactly as wide as the corridors, with every gap
0 ≤ g ≤ 1 and clearance 0. `rectGrid_width_gap` is the statement about the
largest width when a skeleton is a union of segments.

`GridEmbedding.hasSplit_iff_of_gap` and `GridEmbedding.hasSplit_iff_of_width`
state the same for every graph drawn on the square lattice, with "two disjoint
connected subgraphs through A and B" as the graph problem.

**One round obstacle per block** (`rectGrid_hasSplitObst_iff` in
`Splitplane/Discs.lean`). Now the board is the plain rectangle that reaches 1/2
beyond the outer vertices; it has no holes. At the centre (2i+1, 2j+1) of
every cell of the grid there is an obstacle, a closed disc of radius ro, and
the clearance is c, with ro + c = 1/2 (for example ro = 1/2 and c = 0). With
pads of radius 1/4, width 1 and any gap 0 ≤ g ≤ 1, the board has a split if
and only if the partition can be completed. `hasSplitObst_iff` says why this
is the same kind of board: an obstacle with its clearance is a round hole of
radius ro + c.

**Any width** (`hasSplit_smul_iff`, `hasSplitObst_smul_iff` in
`Splitplane/Scaling.lean`). Multiplying every length by a factor s > 0 does
not change the answer, so width 1 is no restriction.
`rectGrid_hasSplit_iff_any_width` and `rectGrid_hasSplitObst_iff_any_width`
state the two main theorems for any width w > 0.

**Round obstacles, narrower nets** (`rectGrid_hasSplitObst_iff_of_width` and
`rectGrid_width_gap_obst` in `Splitplane/DiscsWidth.lean`). The same
equivalence holds for every width 93/100 ≤ w ≤ 1 and every gap g ≥ 0 with
w + g ≤ 2. If the partition can be completed there is a split of width 1, and
if it cannot there is no split of any width from 93/100 on.

**Small obstacles** (`Splitplane/Pinholes.lean`). On the board with pitch 2
and on the board with round obstacles, every hole, and every obstacle
together with its clearance, is as large as a net is wide. That is not
needed. Fix k ≥ 1 (the condition on the width below can only be met for
k ≥ 5) and put, in every cell of the grid, the (2k−1) × (2k−1) points
(2i+1 + a/(2k), 2j+1 + b/(2k)) with −k < a, b < k (`pinholes k`): a square
lattice of spacing 1/(2k) in the place of the former hole.
`rectGrid_hasSplitObst_pinholes_iff`: on the plain rectangle with an obstacle
of radius ro ≥ 0 at every such point and clearance c ≥ 0, ro + c ≤ 1/(2k), a
split of width w exists if and only if the partition can be completed, for
every w ≤ 1 with w − 71/(50k) > 1/√2 and every gap g ≥ 0 with w + g ≤ 2. For
width 1 every k ≥ 5 will do (`rectGrid_hasSplitObst_pinholes_iff_unit`). The
radius and the clearance may be zero: then the obstacles are points
(`rectGrid_hasSplitObst_points_iff`). `rectGrid_hasSplit_pinholes_iff` is the
same for round holes of radius 0 < ε ≤ 1/(2k) in place of obstacles.
`rectGrid_width_gap_pinholes`: for every w₀ > 1/√2 there is a k such that a
board whose partition cannot be completed has no split of any width from w₀
on. So with fine enough groups of point obstacles every factor below √2 is
reached; a fixed k gives the factors below 1/(1/√2 + 1.42/k).
`rectGrid_hasSplitObst_pinholes_iff_any_width` is the statement for a net of
any width. The proof is short: a ball of radius w/2 in the rectangle that
contains none of these points lies, after its radius is reduced by
δ = 0.71/k, in the board with square holes (`ball_subset_of_dense`), so a
split here is a split there with width w − 2δ, gap g + 2δ and clearance c + δ
(`IsSplitOf.shrink`).

**The general form: any region, any obstacles** (`Splitplane/General.lean`).
The board with square holes and the boards with small obstacles are cases of
one statement. Let the graph be drawn on the lattice with pitch L ≥ 3/2 and
let K be its corridors of width 1. Let P be any set that contains K, and let T
be any set of points: the union of all obstacles, of any shape
(`HasSplitAvoiding` asks that every point of both skeletons is at least
w/2 + c from every point of T). Suppose that

1. no point of T is in K or closer than the clearance c to a point of K, and
2. every point of P outside K is within δ of a point outside P, or within
   δ + c of a point of T.

`GridEmbedding.hasSplitAvoiding_iff`: for every width w ≤ 1 with
w − 2δ > 1/√2, every gap g ≥ 0 with w + g ≤ L, pads of radius r ≤ 1/4 and
c ≥ 0 with w/2 + c + r ≤ L, a split exists if and only if the graph has two
disjoint connected subgraphs through A and B.
`rectGrid_hasSplitAvoiding_iff` is the same for the m × n grid graph, with the
completion of a partition as the graph problem.
`rectGrid_hasSplitAvoiding_iff_unit` is the case of pitch 2, width 1 and any
δ ≤ 1/7, and `rectGrid_width_gap_avoiding` is the statement about the largest
width: if the partition cannot be completed there is no split of any width w
with w − 2δ > 1/√2. The versions with `_of_free` in the name ask condition 1
in a weaker form: a net that runs inside the corridors keeps its clearance
from T. `hasSplitObst_iff_avoiding` and `hasSplitAvoiding_empty` say that
round obstacles and no obstacles are cases of `HasSplitAvoiding`. The two
`example`s at the end of the file derive `rectGrid_hasSplit_iff_general` and
`rectGrid_hasSplitObst_pinholes_iff` from the general form. The board with one
round obstacle per cell is not a case of it: there the corners of a cell are
0.207 from the obstacle with its clearance, and for width 1 the tolerance δ
has to stay below 0.146. `Splitplane/Round.lean` specialises this form to
round obstacles in the plain rectangle, which is the corollary of the note.

**Trees** (`Splitplane/Tree.lean`). The problem statement asks for skeletons
that are trees. `IsTreeSkeleton` says that a set is a tree made of straight
segments: it is built from one point by attaching one segment at a time, and
each new segment meets what is already there in exactly one point, one of its
ends. Such a set contains no simple closed curve
(`IsTreeSkeleton.not_injective_of_circle`). `HasTreeSplit` and
`HasTreeSplitObst` are the problem with such skeletons. All theorems above also hold in this form:
`rectGrid_hasTreeSplit_iff_of_gap`, `rectGrid_hasTreeSplit_iff_general`,
`rectGrid_width_gap_tree`, `rectGrid_hasTreeSplitObst_iff`,
`rectGrid_hasTreeSplitObst_iff_of_width`, `rectGrid_width_gap_obst_tree`,
`rectGrid_hasTreeSplit_iff_any_width`, `rectGrid_hasTreeSplitObst_iff_any_width`,
and in `Pinholes.lean` `rectGrid_hasTreeSplit_pinholes_iff`,
`rectGrid_hasTreeSplitObst_pinholes_iff`, `rectGrid_hasTreeSplit_pinholes_iff_unit`,
`rectGrid_hasTreeSplitObst_pinholes_iff_unit`, `rectGrid_hasTreeSplitObst_points_iff`,
`rectGrid_hasTreeSplitObst_pinholes_iff_any_width`, `rectGrid_width_gap_pinholes_tree`,
and in `General.lean`, with `HasTreeSplitAvoiding`,
`GridEmbedding.hasTreeSplitAvoiding_iff`, `rectGrid_hasTreeSplitAvoiding_iff`,
`rectGrid_hasTreeSplitAvoiding_iff_unit` (and `rectGrid_width_gap_avoiding`
gives its split of width 1 with trees). The theorems of `Round.lean` are
stated with trees from the start.
The proof takes a spanning tree of each of the two vertex sets
(`Layout.exists_tree`).

**Where the width bounds stop** (`Splitplane/PlusLimit.lean`,
`Splitplane/DiscsLimit.lean`). The lower bounds on the width are needed.
`plus_width_bound_sharp`: on the board of the plus-shaped graph (one vertex
with four neighbours), for gap 0 and every width w ≤ 1/√2, there is a split
although the graph has no two disjoint connected subgraphs through the pads.
So 1/√2 cannot be lowered. `discs_width_bound_limit`: on the rectangle with
round obstacles of the 5 × 3 grid graph, for gap 0 and every width
w ≤ 457/500 = 0.914, there is a split although the partition cannot be
completed. In both examples two nets pass through one crossing.
`Splitplane/LimitTrees.lean` gives both with trees.

## What is not proved here

- The cited NP-completeness theorem, and the notion "NP-hard".
- That the board can be written down in polynomial time (it has O(mn) corners
  with half-integer coordinates, or O(mn) discs with integer centres, or
  (2k−1)² · O(mn) points whose coordinates are multiples of 1/(2k)). In the
  general form the region and the obstacles are arbitrary sets; whether a
  given family of them can be written down is a separate question.
- That the Lean definitions say what the problem statement says. To judge this
  you only need the definitions listed under "What to read".
- That every tree made of segments can be built by the steps of
  `IsTreeSkeleton` (the usual construction, one edge at a time from a root).
- That every skeleton with a cycle, on every region, can be cut open into a
  tree. This is not needed: on the boards of this project the theorems are
  proved once with trees (`HasTreeSplit`) and once with connected finite unions
  of segments (`HasSplit`), and the answer is the same.

## What to read

The statements of the theorems depend on these definitions and nothing else of
this project:

| Definition | File | Meaning |
|---|---|---|
| `IsSplitOf` | `Layout.lean` | two skeletons are a valid split of a region |
| `IsSegmentUnion`, `HasSplit` | `Layout.lean` | a split exists whose skeletons are finite unions of segments |
| `IsTreeSkeleton`, `HasTreeSplit`, `HasTreeSplitObst` | `Tree.lean` | a tree made of segments; a split exists whose skeletons are trees |
| `ConnIn` | `Reduction.lean` | a vertex set induces a connected subgraph |
| `TwoDisjointConnected` | `Reduction.lean` | the graph problem for any graph: two disjoint connected vertex sets through A and B |
| `PartitionCompletion` | `Grid.lean` | the graph problem for a connected graph: the two sets use every vertex |
| `UnitStep`, `latticePt`, `GridEmbedding`, `pos`, `corridors` | `Grid.lean` | the drawing and the board |
| `rectGrid`, `rectGridEmbedding` | `Grid.lean` | the m × n grid graph and its drawing |
| `HasSplitObst` | `Discs.lean` | a split exists that also keeps its distance from the obstacles |
| `discRect`, `discCentres` | `Discs.lean` | the rectangle and the centres of the obstacles |
| `pinholes`, `pinholeBoard` | `Pinholes.lean` | the centres of the small obstacles; the rectangle minus small round holes |
| `HasSplitAvoiding`, `HasTreeSplitAvoiding` | `General.lean` | a split exists that keeps its distance from a set of obstacle points of any shape |
| `discUnion` | `Round.lean` | the union of round obstacles given as pairs (centre, radius) |
| `vias` | `Round.lean` | the centres of a k × k array in every block |
| `plusGraph`, `plusEmbedding` | `PlusLimit.lean` | the plus-shaped graph and its drawing |
| `limA`, `limB` | `DiscsLimit.lean` | the pads of the example with round obstacles |

Differences from the written problem statement: the plane is ℂ with its usual
distance; "the skeleton keeps w/2 from the boundary of the region" is written
as "the open disc of radius w/2 around every point of the skeleton lies in the
region"; the board is a set, not a list of polygon corners; a single point
counts as a segment. In `HasSplit` a skeleton may contain a cycle, in
`HasTreeSplit` it is a tree.
`GridEmbedding.split_iff_of_gap` and `GridEmbedding.split_iff_of_width` are the
same theorems with arbitrary connected sets as skeletons.

`Splitplane/Instance.lean` shows that the board with holes is a union of
closed rectangles, that the pads lie in it and are pairwise disjoint, and
gives one board with a split and one without.
`Splitplane/Scaling.lean` adds that this board is closed and connected.
`Splitplane/DiscsInstance.lean` does the same for the rectangle with round
obstacles: the rectangle is closed and convex, there are finitely many
obstacles, obstacles and pads lie in the rectangle and are pairwise disjoint
(`legal_discs`), and a square with one obstacle is given once with a split and
once without. `legal_pinholes` in `Splitplane/Pinholes.lean` is the same for
the small obstacles, when their diameter is below their spacing.
`pinholes_ncard` counts them: (2k−1)² in every cell. `yesInstancePoints` and
`noInstancePoints` give a square with 81 point obstacles, once with a split
and once without.

## How to check it

1. Install Lean with `elan`, as described at
   <https://leanprover-community.github.io/get_started.html>.
2. In this folder run

       lake exe cache get
       lake build

   The first command downloads a compiled Mathlib (about 8 GB on disk, plus
   about 3 GB for Lean itself). The second checks the eighteen files; that takes
   about three minutes.
3. The build must finish without errors. For each main theorem it prints the
   axioms the proof depends on, and that list must be
   `[propext, Classical.choice, Quot.sound]`, the three standard axioms of
   Lean. There is no `sorry` in the files.

The Lean version is fixed in `lean-toolchain` and the Mathlib version in
`lakefile.toml` and `lake-manifest.json` (both `v4.37.0-rc2`).

## Files

| File | Lines | Content |
|---|---|---|
| `Splitplane/Reduction.lean` | 454 | An abstract "corridor board" (rooms, pieces, centre lines) has a split if and only if the graph has two disjoint connected subgraphs. |
| `Splitplane/Layout.lean` | 333 | The split-plane problem in a normed space. A drawing, a region and one closed cell per edge with a list of metric properties give a corridor board. |
| `Splitplane/Drawing.lean` | 188 | The case where the cell of an edge is its whole corridor. This needs a gap that is large compared to the width. |
| `Splitplane/Grid.lean` | 721 | Graphs drawn on the square lattice, the board as a union of rectangles, the graph problem, and a first theorem for gaps above 0.4143 of the width. |
| `Splitplane/GridFine.lean` | 746 | Every gap down to zero, by looking at where a skeleton can be near a crossing. |
| `Splitplane/GridWidth.lean` | 482 | Nets narrower than the corridors, and the statement about the largest width. |
| `Splitplane/Instance.lean` | 169 | The board is a legal instance; a yes-instance and a no-instance. |
| `Splitplane/Discs.lean` | 742 | The problem with obstacles; obstacles are round holes; the rectangle with one round obstacle per cell. |
| `Splitplane/DiscsInstance.lean` | 278 | That board is a legal instance (`legal_discs`); a yes-instance and a no-instance. |
| `Splitplane/DiscsWidth.lean` | 587 | Round obstacles with nets narrower than the openings, and the statement about the largest width. |
| `Splitplane/Scaling.lean` | 411 | Multiplying all lengths by a factor does not change the answer; the main theorems for any width; the board with holes is closed and connected. |
| `Splitplane/Tree.lean` | 886 | Trees made of segments, and that they contain no closed curve; a spanning tree of a connected vertex set; all main theorems with skeletons that are trees. |
| `Splitplane/PlusLimit.lean` | 380 | The plus-shaped board: for widths up to 1/√2 the equivalence fails, so that bound is sharp. |
| `Splitplane/DiscsLimit.lean` | 594 | A board with round obstacles on which the equivalence fails for widths up to 0.914. |
| `Splitplane/LimitTrees.lean` | 139 | The skeletons of these two examples are trees. |
| `Splitplane/Pinholes.lean` | 1290 | Many small round obstacles, small round holes or points in place of each square hole: the equivalences, the statement about the largest width, the number of obstacles, that the instance is legal, and a yes-instance and a no-instance. |
| `Splitplane/Round.lean` | 546 | The corollary of the note: round obstacles of any radii in the plain rectangle. Arrays of k × k equal discs per block, the statement about the largest width, that the instance is legal, and a yes-instance and a no-instance. |
| `Splitplane/General.lean` | 444 | The general form: any region and any set of obstacle points that leave the corridors free and block the rest up to a tolerance δ. The boards with square holes and with small obstacles as special cases. |
