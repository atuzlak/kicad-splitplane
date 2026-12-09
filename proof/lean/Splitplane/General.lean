import Mathlib
import Splitplane.Pinholes

/-!
# The general form: it does not matter what is in the way

The boards of the other files have square holes, or many small round obstacles,
or points. This file states what they have in common. Take a graph drawn on the
square lattice and its corridors of width 1. Let the board be **any** region
`P`, and let the obstacles be **any** set `T` of points (the union of all
obstacles, of whatever shape). Two conditions are asked:

1. *The corridors are free.* They lie in `P`, and no point of `T` is in the
   corridors or closer than the clearance `c` to them.
2. *Everything else is blocked, up to `δ`.* Every point of `P` outside the
   corridors is within `δ` of a point outside `P`, or within `δ + c` of a point
   of `T`.

Then, for nets of width `w ≤ 1` with `w - 2 δ > 1 / √2`, the board has a split
if and only if the graph has two disjoint connected subgraphs through the pads.

* `HasSplitAvoiding`, `HasTreeSplitAvoiding`: the problem with obstacles of any
  shape. `hasSplitObst_iff_avoiding`: round obstacles are the case where `T` is
  a union of discs. `hasSplitAvoiding_empty`: no obstacles.
* `GridEmbedding.hasSplitAvoiding_iff`: the general theorem, for every graph
  drawn on the lattice. `GridEmbedding.hasTreeSplitAvoiding_iff`: with trees.
  The versions `_of_free` ask condition 1 in a weaker form: a net that runs
  inside the corridors keeps its clearance from `T`.
* `rectGrid_hasSplitAvoiding_iff`: for the `m × n` grid graph, with the
  completion of a colouring as the graph problem.
* `rectGrid_hasSplitAvoiding_iff_unit`: width 1, pitch 2, any `δ ≤ 1/7`.
* `rectGrid_width_gap_avoiding`: the two statements about the largest width.
* Two `example`s at the end: the board with square holes and the board with
  pinholes are special cases.

The board with one round obstacle per cell (`Discs.lean`) is not a special
case: there the corners of a cell are 0.207 from the obstacle with its
clearance, which is more than the `δ < 0.1465` that this theorem allows for
width 1.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {G : SimpleGraph V}

/-! ## Obstacles of any shape -/

/-- A split of the region `P` that keeps away from obstacles of any shape. `T`
is the set of all points of all obstacles: every point of both skeletons is at
least `w / 2 + c` from every point of `T`. -/
def HasSplitAvoiding (P : Set ℂ) (w g c r : ℝ) (pos : V → ℂ) (R B : Set V) (T : Set ℂ) : Prop :=
  ∃ S₁ S₂, IsSplitOf P w g c r pos R B S₁ S₂ ∧ IsSegmentUnion S₁ ∧ IsSegmentUnion S₂ ∧
    ∀ x ∈ S₁ ∪ S₂, ∀ t ∈ T, w / 2 + c ≤ dist x t

/-- The same with skeletons that are trees. -/
def HasTreeSplitAvoiding (P : Set ℂ) (w g c r : ℝ) (pos : V → ℂ) (R B : Set V) (T : Set ℂ) :
    Prop :=
  ∃ S₁ S₂, IsSplitOf P w g c r pos R B S₁ S₂ ∧ IsTreeSkeleton S₁ ∧ IsTreeSkeleton S₂ ∧
    ∀ x ∈ S₁ ∪ S₂, ∀ t ∈ T, w / 2 + c ≤ dist x t

theorem HasTreeSplitAvoiding.hasSplitAvoiding {P : Set ℂ} {w g c r : ℝ} {pos : V → ℂ}
    {R B : Set V} {T : Set ℂ} (h : HasTreeSplitAvoiding P w g c r pos R B T) :
    HasSplitAvoiding P w g c r pos R B T := by
  obtain ⟨S₁, S₂, hs, h1, h2, hT⟩ := h
  exact ⟨S₁, S₂, hs, h1.isSegmentUnion, h2.isSegmentUnion, hT⟩

/-- Round obstacles are the case where `T` is the union of the discs. -/
theorem hasSplitObst_iff_avoiding {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} :
    HasSplitObst P w g c r pos R B O ro ↔
      HasSplitAvoiding P w g c r pos R B (⋃ o ∈ O, closedBall o ro) := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, hO⟩
    refine ⟨S₁, S₂, hs, h1, h2, fun x hx t ht => ?_⟩
    obtain ⟨o, ho, hto⟩ := mem_iUnion₂.mp ht
    exact hO x hx o ho t hto
  · rintro ⟨S₁, S₂, hs, h1, h2, hT⟩
    exact ⟨S₁, S₂, hs, h1, h2, fun x hx o ho y hy => hT x hx y (mem_iUnion₂.mpr ⟨o, ho, hy⟩)⟩

theorem hasTreeSplitObst_iff_avoiding {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} :
    HasTreeSplitObst P w g c r pos R B O ro ↔
      HasTreeSplitAvoiding P w g c r pos R B (⋃ o ∈ O, closedBall o ro) := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, hO⟩
    refine ⟨S₁, S₂, hs, h1, h2, fun x hx t ht => ?_⟩
    obtain ⟨o, ho, hto⟩ := mem_iUnion₂.mp ht
    exact hO x hx o ho t hto
  · rintro ⟨S₁, S₂, hs, h1, h2, hT⟩
    exact ⟨S₁, S₂, hs, h1, h2, fun x hx o ho y hy => hT x hx y (mem_iUnion₂.mpr ⟨o, ho, hy⟩)⟩

/-- Without obstacles this is the problem of `Layout.lean`. -/
theorem hasSplitAvoiding_empty {P : Set ℂ} {w g c r : ℝ} {pos : V → ℂ} {R B : Set V} :
    HasSplitAvoiding P w g c r pos R B ∅ ↔ HasSplit P w g c r pos R B := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, -⟩
    exact ⟨S₁, S₂, hs, h1, h2⟩
  · rintro ⟨S₁, S₂, hs, h1, h2⟩
    exact ⟨S₁, S₂, hs, h1, h2, fun _ _ t ht => ((Set.mem_empty_iff_false t).mp ht).elim⟩

theorem hasTreeSplitAvoiding_empty {P : Set ℂ} {w g c r : ℝ} {pos : V → ℂ} {R B : Set V} :
    HasTreeSplitAvoiding P w g c r pos R B ∅ ↔ HasTreeSplit P w g c r pos R B := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, -⟩
    exact ⟨S₁, S₂, hs, h1, h2⟩
  · rintro ⟨S₁, S₂, hs, h1, h2⟩
    exact ⟨S₁, S₂, hs, h1, h2, fun _ _ t ht => ((Set.mem_empty_iff_false t).mp ht).elim⟩

/-- A split stays a split when the width goes down. -/
theorem HasSplitAvoiding.mono_width {P : Set ℂ} {w w' g c r : ℝ} {pos : V → ℂ} {R B : Set V}
    {T : Set ℂ} (h : HasSplitAvoiding P w' g c r pos R B T) (hw : w ≤ w') :
    HasSplitAvoiding P w g c r pos R B T := by
  obtain ⟨S₁, S₂, hs, h1, h2, hT⟩ := h
  refine ⟨S₁, S₂, hs.mono_width hw, h1, h2, fun x hx t ht => ?_⟩
  have := hT x hx t ht
  linarith

/-! ## The two steps -/

/-- **From the board to the corridors.** If every point of the region `P`
outside `P₀` is within `δ` of a point outside `P`, or within `δ + c` of a point
of `T`, then a split of `P` that avoids `T` is a split of `P₀` with width
`w - 2 δ`, gap `g + 2 δ` and clearance `c + δ`, with the same skeletons. -/
theorem IsSplitOf.shrink_of_blocked {P P₀ T : Set ℂ} {w g c r δ : ℝ} {pos : V → ℂ}
    {R B : Set V} {S₁ S₂ : Set ℂ} (hs : IsSplitOf P w g c r pos R B S₁ S₂) (hδ0 : 0 ≤ δ)
    (hav : ∀ x ∈ S₁ ∪ S₂, ∀ t ∈ T, w / 2 + c ≤ dist x t)
    (hblocked : ∀ y ∈ P, y ∉ P₀ →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c) :
    IsSplitOf P₀ (w - 2 * δ) (g + 2 * δ) (c + δ) r pos R B S₁ S₂ := by
  apply hs.shrink
  intro x hx y hy
  have hin : ball x (w / 2) ⊆ P := by
    rcases hx with hx' | hx'
    · exact hs.inside₁ x hx'
    · exact hs.inside₂ x hx'
  have hyx : dist y x < w / 2 - δ := mem_ball.mp hy
  have hyP : y ∈ P := hin (mem_ball.mpr (by linarith))
  by_contra hy0
  rcases hblocked y hyP hy0 with ⟨z, hz, hd⟩ | ⟨t, ht, hd⟩
  · apply hz
    apply hin
    rw [mem_ball]
    have h1 := dist_triangle z y x
    rw [dist_comm z y] at h1
    linarith
  · have h1 := hav x hx t ht
    have h2 := dist_triangle x y t
    rw [dist_comm x y] at h2
    linarith

/-- **Condition 1.** If no point of `T` is in `P₀` or closer than `c` to it, a
net that runs inside `P₀` keeps its clearance from `T`. -/
theorem avoiding_of_dist {P₀ T : Set ℂ} {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hT0 : ∀ t ∈ T, t ∉ P₀) (hT : ∀ t ∈ T, ∀ y ∈ P₀, c ≤ dist y t) :
    ∀ x, ball x (w / 2) ⊆ P₀ → ∀ t ∈ T, w / 2 + c ≤ dist x t := by
  intro x hin t ht
  refine clear_of_inside_corridors (ro := 0) hw hc le_rfl hT0 (fun z hz => ?_) hin t ht t
    (mem_closedBall_self le_rfl)
  rw [Set.disjoint_left]
  intro y hy hyP
  have h1 := hT z hz y hyP
  have h2 : dist y z < 0 + c := mem_ball.mp hy
  linarith

/-! ## The general theorem -/

namespace GridEmbedding

/-- The general form, with condition 1 as: a net that runs inside the corridors
keeps its clearance from `T`. -/
theorem hasSplitAvoiding_iff_of_free [Finite V] (e : GridEmbedding G)
    (hnbr : ∀ v, ∃ u, G.Adj v u) {L w g c r δ : ℝ} {P T : Set ℂ} (hL : 3 / 2 ≤ L)
    (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (hc : w / 2 + c + r ≤ L)
    (hP : e.corridors L 1 ⊆ P)
    (hfree : ∀ x, ball x (w / 2) ⊆ e.corridors L 1 → ∀ t ∈ T, w / 2 + c ≤ dist x t)
    (hblocked : ∀ y ∈ P, y ∉ e.corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitAvoiding P w g c r (e.pos L) A B T ↔ TwoDisjointConnected G A B := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, hav⟩
    exact (e.hasSplit_iff_of_width hnbr hL hwδ hw (by linarith) (by linarith) (by linarith) hr0
      hr (by linarith) hA hB).mp ⟨S₁, S₂, hs.shrink_of_blocked hδ0 hav hblocked, h1, h2⟩
  · intro h
    obtain ⟨S₁, S₂, hs, h1, h2⟩ := (e.hasSplit_iff_of_width hnbr hL (by linarith)
      (one_lt_two_mul_sq_of_shrunk hδ0 hwδ hw) hw1 hg hgL hr0 hr hc hA hB).mpr h
    refine ⟨S₁, S₂, hs.mono_region hP, h1, h2, ?_⟩
    rintro x (hx | hx) t ht
    · exact hfree x (hs.inside₁ x hx) t ht
    · exact hfree x (hs.inside₂ x hx) t ht

/-- The same with skeletons that are trees. -/
theorem hasTreeSplitAvoiding_iff_of_free [Finite V] (e : GridEmbedding G)
    (hnbr : ∀ v, ∃ u, G.Adj v u) {L w g c r δ : ℝ} {P T : Set ℂ} (hL : 3 / 2 ≤ L)
    (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (hc : w / 2 + c + r ≤ L)
    (hP : e.corridors L 1 ⊆ P)
    (hfree : ∀ x, ball x (w / 2) ⊆ e.corridors L 1 → ∀ t ∈ T, w / 2 + c ≤ dist x t)
    (hblocked : ∀ y ∈ P, y ∉ e.corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitAvoiding P w g c r (e.pos L) A B T ↔ TwoDisjointConnected G A B := by
  constructor
  · intro h
    exact (e.hasSplitAvoiding_iff_of_free hnbr hL hδ0 hwδ hw hw1 hg hgL hr0 hr hc hP hfree
      hblocked hA hB).mp h.hasSplitAvoiding
  · intro h
    obtain ⟨S₁, S₂, hs, h1, h2⟩ := (e.hasTreeSplit_iff_of_width hnbr hL (by linarith)
      (one_lt_two_mul_sq_of_shrunk hδ0 hwδ hw) hw1 hg hgL hr0 hr hc hA hB).mpr h
    refine ⟨S₁, S₂, hs.mono_region hP, h1, h2, ?_⟩
    rintro x (hx | hx) t ht
    · exact hfree x (hs.inside₁ x hx) t ht
    · exact hfree x (hs.inside₂ x hx) t ht

/-- **The general form.** `G` is a graph drawn on the square lattice with pitch
`L ≥ 3/2`, `P` is any region and `T` any set of obstacle points, such that
(1) the corridors of width 1 lie in `P`, and no point of `T` is in the
corridors or closer than `c` to them, and (2) every point of `P` outside the
corridors is within `δ` of a point outside `P` or within `δ + c` of a point of
`T`. Then for every width `w ≤ 1` with `w - 2 δ > 1 / √2` the board has a split
that avoids `T` if and only if `G` has two disjoint connected subgraphs through
the pads. -/
theorem hasSplitAvoiding_iff [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {L w g c r δ : ℝ} {P T : Set ℂ} (hL : 3 / 2 ≤ L) (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ)
    (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hc0 : 0 ≤ c) (hc : w / 2 + c + r ≤ L)
    (hP : e.corridors L 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ e.corridors L 1)
    (hT : ∀ t ∈ T, ∀ y ∈ e.corridors L 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ e.corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitAvoiding P w g c r (e.pos L) A B T ↔ TwoDisjointConnected G A B :=
  e.hasSplitAvoiding_iff_of_free hnbr hL hδ0 hwδ hw hw1 hg hgL hr0 hr hc hP
    (avoiding_of_dist (by linarith) hc0 hT0 hT) hblocked hA hB

/-- The general form with skeletons that are trees. -/
theorem hasTreeSplitAvoiding_iff [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {L w g c r δ : ℝ} {P T : Set ℂ} (hL : 3 / 2 ≤ L) (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ)
    (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hc0 : 0 ≤ c) (hc : w / 2 + c + r ≤ L)
    (hP : e.corridors L 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ e.corridors L 1)
    (hT : ∀ t ∈ T, ∀ y ∈ e.corridors L 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ e.corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitAvoiding P w g c r (e.pos L) A B T ↔ TwoDisjointConnected G A B :=
  e.hasTreeSplitAvoiding_iff_of_free hnbr hL hδ0 hwδ hw hw1 hg hgL hr0 hr hc hP
    (avoiding_of_dist (by linarith) hc0 hT0 hT) hblocked hA hB

end GridEmbedding

/-! ## The grid graph -/

/-- The grid graph, with condition 1 as: a net that runs inside the corridors
keeps its clearance from `T`. -/
theorem rectGrid_hasSplitAvoiding_iff_of_free (m n : ℕ) {L w g c δ : ℝ} {P T : Set ℂ}
    (hL : 3 / 2 ≤ L) (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L) (hc : w / 2 + c + 1 / 4 ≤ L)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 ⊆ P)
    (hfree : ∀ x, ball x (w / 2) ⊆ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 →
      ∀ t ∈ T, w / 2 + c ≤ dist x t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitAvoiding P w g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B T ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hG := rectGrid_preconnected m n
  rw [partitionCompletion_iff hG]
  exact (rectGridEmbedding _ _).hasSplitAvoiding_iff_of_free (exists_adj_of_preconnected hG) hL
    hδ0 hwδ hw hw1 hg hgL (by norm_num) (by norm_num) hc hP hfree hblocked hA hB

/-- The same with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitAvoiding_iff_of_free (m n : ℕ) {L w g c δ : ℝ} {P T : Set ℂ}
    (hL : 3 / 2 ≤ L) (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L) (hc : w / 2 + c + 1 / 4 ≤ L)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 ⊆ P)
    (hfree : ∀ x, ball x (w / 2) ⊆ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 →
      ∀ t ∈ T, w / 2 + c ≤ dist x t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitAvoiding P w g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B T ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hG := rectGrid_preconnected m n
  rw [partitionCompletion_iff hG]
  exact (rectGridEmbedding _ _).hasTreeSplitAvoiding_iff_of_free (exists_adj_of_preconnected hG)
    hL hδ0 hwδ hw hw1 hg hgL (by norm_num) (by norm_num) hc hP hfree hblocked hA hB

/-- **The general form for the `m × n` grid graph.** `P` is any region that
contains the corridors, `T` any set of obstacle points, none of them in the
corridors or closer than `c` to them, and every point of `P` outside the
corridors is within `δ` of a point outside `P` or within `δ + c` of a point of
`T`. Then the board has a split of width `w` that avoids `T` if and only if the
colouring of the grid graph can be completed. -/
theorem rectGrid_hasSplitAvoiding_iff (m n : ℕ) {L w g c δ : ℝ} {P T : Set ℂ} (hL : 3 / 2 ≤ L)
    (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgL : w + g ≤ L) (hc0 : 0 ≤ c) (hc : w / 2 + c + 1 / 4 ≤ L)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1)
    (hT : ∀ t ∈ T, ∀ y ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitAvoiding P w g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B T ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasSplitAvoiding_iff_of_free m n hL hδ0 hwδ hw hw1 hg hgL hc hP
    (avoiding_of_dist (by linarith) hc0 hT0 hT) hblocked hA hB

/-- The same with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitAvoiding_iff (m n : ℕ) {L w g c δ : ℝ} {P T : Set ℂ}
    (hL : 3 / 2 ≤ L) (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L) (hc0 : 0 ≤ c) (hc : w / 2 + c + 1 / 4 ≤ L)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1)
    (hT : ∀ t ∈ T, ∀ y ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors L 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitAvoiding P w g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B T ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasTreeSplitAvoiding_iff_of_free m n hL hδ0 hwδ hw hw1 hg hgL hc hP
    (avoiding_of_dist (by linarith) hc0 hT0 hT) hblocked hA hB

theorem unit_width_bounds {δ : ℝ} (hδ : δ ≤ 1 / 7) :
    0 < (1 : ℝ) - 2 * δ ∧ 1 < 2 * ((1 : ℝ) - 2 * δ) ^ 2 := by
  have h : (5 / 7 : ℝ) ≤ 1 - 2 * δ := by linarith
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

/-- **The general form, width 1.** Pitch 2, corridors and nets of width 1, a
gap `0 ≤ g ≤ 1`, a clearance `0 ≤ c ≤ 5/4`, and any `δ ≤ 1/7`. -/
theorem rectGrid_hasSplitAvoiding_iff_unit (m n : ℕ) {g c δ : ℝ} {P T : Set ℂ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 7) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 5 / 4)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (hT : ∀ t ∈ T, ∀ y ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitAvoiding P 1 g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B T ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasSplitAvoiding_iff m n (by norm_num) hδ0 (unit_width_bounds hδ).1
    (unit_width_bounds hδ).2 le_rfl hg0 (by linarith) hc0 (by linarith) hP hT0 hT hblocked hA hB

/-- The same with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitAvoiding_iff_unit (m n : ℕ) {g c δ : ℝ} {P T : Set ℂ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 7) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 5 / 4)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (hT : ∀ t ∈ T, ∀ y ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitAvoiding P 1 g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B T ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasTreeSplitAvoiding_iff m n (by norm_num) hδ0 (unit_width_bounds hδ).1
    (unit_width_bounds hδ).2 le_rfl hg0 (by linarith) hc0 (by linarith) hP hT0 hT hblocked hA hB

/-- **The largest width, in the general form.** With the board and the
obstacles as in `rectGrid_hasSplitAvoiding_iff_unit`: if the colouring can be
completed there is a split of width 1 whose skeletons are trees. If it cannot,
there is no split of any width `w` with `w - 2 δ > 1 / √2`. -/
theorem rectGrid_width_gap_avoiding (m n : ℕ) {g c δ : ℝ} {P T : Set ℂ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 7) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 5 / 4)
    (hP : (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ⊆ P)
    (hT0 : ∀ t ∈ T, t ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (hT : ∀ t ∈ T, ∀ y ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1, c ≤ dist y t)
    (hblocked : ∀ y ∈ P, y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 →
      (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ T, dist y t ≤ δ + c)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasTreeSplitAvoiding P 1 g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
          T) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, 0 < w - 2 * δ →
        1 < 2 * (w - 2 * δ) ^ 2 →
        ¬HasSplitAvoiding P w g c (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B T) := by
  have hone := rectGrid_hasSplitAvoiding_iff_unit m n hδ0 hδ hg0 hg1 hc0 hc hP hT0 hT hblocked
    hA hB
  refine ⟨(rectGrid_hasTreeSplitAvoiding_iff_unit m n hδ0 hδ hg0 hg1 hc0 hc hP hT0 hT hblocked
    hA hB).mpr, fun hno w hwδ hw hsplit => hno ?_⟩
  rcases le_total w 1 with hw1 | hw1
  · exact (rectGrid_hasSplitAvoiding_iff m n (by norm_num) hδ0 hwδ hw hw1 hg0 (by linarith) hc0
      (by linarith) hP hT0 hT hblocked hA hB).mp hsplit
  · exact hone.mp (hsplit.mono_width hw1)

/-! ## The earlier boards are special cases -/

/-- The board with square holes (`rectGrid_hasSplit_iff_general`): the region
is the corridors themselves, there are no obstacles, and `δ = 0`. -/
example (m n : ℕ) {w g c L : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L) (hc : w / 2 + c + 1 / 4 ≤ L)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors L 1) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [← hasSplitAvoiding_empty]
  exact rectGrid_hasSplitAvoiding_iff_of_free m n (δ := 0) hL le_rfl (by linarith)
    (by simpa using hw) hw1 hg hgL hc subset_rfl
    (fun _ _ t ht => ((Set.mem_empty_iff_false t).mp ht).elim) (fun y hy hyc => absurd hy hyc)
    hA hB

/-- The board with pinholes (`rectGrid_hasSplitObst_pinholes_iff`): the region
is the rectangle, `T` is the union of the discs around the pinholes, and
`δ = 71/50 · 1 / (2 k)`. -/
example {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c ro : ℝ}
    (hwk : 0 < w - 71 / (50 * (k : ℝ))) (hw : 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasSplitObst_iff_avoiding]
  rw [← two_mul_density] at hwk hw
  have hδ0 : (0 : ℝ) ≤ 71 / 50 * (1 / (2 * (k : ℝ))) :=
    mul_nonneg (by norm_num) (spacing_pos hk).le
  have hw0 : 0 < w := by linarith
  have hhalf := spacing_le_half hk
  refine rectGrid_hasSplitAvoiding_iff_of_free m n (L := 2) (by norm_num) hδ0 hwk hw hw1 hg hgw
    (by linarith) (corridors_subset_discRect m n) ?_ ?_ hA hB
  · intro x hin t ht
    obtain ⟨o, ho, hto⟩ := mem_iUnion₂.mp ht
    exact clear_of_inside_corridors hw0 hc0 hro (fun z hz => pinhole_not_mem_corridors _ hk hz)
      (fun z hz => pinhole_ball_disjoint _ hk hz hsum) hin o ho t hto
  · intro y hy hyc
    obtain ⟨z, hz, hd⟩ := pinholes_dense hk m n hy hyc
    exact Or.inr ⟨z, mem_iUnion₂.mpr ⟨z, hz, mem_closedBall_self hro⟩, by linarith⟩

end SplitPlane

#print axioms SplitPlane.GridEmbedding.hasSplitAvoiding_iff_of_free
#print axioms SplitPlane.GridEmbedding.hasTreeSplitAvoiding_iff_of_free
#print axioms SplitPlane.GridEmbedding.hasSplitAvoiding_iff
#print axioms SplitPlane.GridEmbedding.hasTreeSplitAvoiding_iff
#print axioms SplitPlane.rectGrid_hasSplitAvoiding_iff
#print axioms SplitPlane.rectGrid_hasTreeSplitAvoiding_iff
#print axioms SplitPlane.rectGrid_hasSplitAvoiding_iff_unit
#print axioms SplitPlane.rectGrid_hasTreeSplitAvoiding_iff_unit
#print axioms SplitPlane.rectGrid_width_gap_avoiding
