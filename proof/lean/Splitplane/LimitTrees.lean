import Mathlib
import Splitplane.Tree
import Splitplane.PlusLimit
import Splitplane.DiscsLimit

/-!
# The two limit examples, with trees

`PlusLimit.lean` and `DiscsLimit.lean` give boards that have a split although
the graph problem has no solution, for nets that are too narrow. The skeletons
there are polylines without self-intersections. This file checks that they are
trees in the sense of `IsTreeSkeleton`, so the two examples also hold for the
problem with trees:

* `plus_hasTreeSplit`, `plus_width_bound_sharp_tree`: the plus-shaped board,
  every width `w` with `2 w² ≤ 1`, gap 0.
* `lim_hasTreeSplitObst`, `discs_width_bound_limit_tree`: the `5 × 3` board
  with round obstacles, every width `0 < w ≤ 457/500`, gap 0.

A polyline is built with `IsTreeSkeleton.attach_of_hull`: each new segment
leaves a half-plane that contains all the corners so far.
-/

open Set Metric

namespace SplitPlane

set_option hygiene false in
/-- Checks a half-plane condition on an explicit finite set of points. -/
macro "hull_check" : tactic =>
  `(tactic| (intro p hp; simp only [mem_insert_iff, mem_singleton_iff] at hp;
             rcases hp with hp | hp | hp | hp | hp | hp | hp <;>
               first | (subst hp; norm_num) | norm_num))

/-! ## The plus -/

theorem plusSkel₁_isTree : IsTreeSkeleton plusSkel₁ := by
  have h0 : IsTreeSkeleton ({(⟨-2, 0⟩ : ℂ)} : Set ℂ) := IsTreeSkeleton.point _
  have s0 : ({(⟨-2, 0⟩ : ℂ)} : Set ℂ) ⊆ convexHull ℝ {(⟨-2, 0⟩ : ℂ)} := subset_convexHull ℝ _
  obtain ⟨h1, s1⟩ := h0.attach_of_hull s0 (b := ⟨-(1 / 2), 0⟩) rfl 1 0 (by hull_check)
    (by norm_num)
  obtain ⟨h2, s2⟩ := h1.attach_of_hull s1 (a := ⟨-(1 / 2), 0⟩) (b := ⟨0, 1 / 2⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 1 0 (by hull_check) (by norm_num)
  obtain ⟨h3, -⟩ := h2.attach_of_hull s2 (a := ⟨0, 1 / 2⟩) (b := ⟨0, 2⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 0 1 (by hull_check) (by norm_num)
  unfold plusSkel₁
  rwa [union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ _ _))] at h3

theorem plusSkel₂_isTree : IsTreeSkeleton plusSkel₂ := by
  have h0 : IsTreeSkeleton ({(⟨2, 0⟩ : ℂ)} : Set ℂ) := IsTreeSkeleton.point _
  have s0 : ({(⟨2, 0⟩ : ℂ)} : Set ℂ) ⊆ convexHull ℝ {(⟨2, 0⟩ : ℂ)} := subset_convexHull ℝ _
  obtain ⟨h1, s1⟩ := h0.attach_of_hull s0 (b := ⟨1 / 2, 0⟩) rfl (-1) 0 (by hull_check)
    (by norm_num)
  obtain ⟨h2, s2⟩ := h1.attach_of_hull s1 (a := ⟨1 / 2, 0⟩) (b := ⟨0, -(1 / 2)⟩)
    (Or.inr (right_mem_segment ℝ _ _)) (-1) 0 (by hull_check) (by norm_num)
  obtain ⟨h3, -⟩ := h2.attach_of_hull s2 (a := ⟨0, -(1 / 2)⟩) (b := ⟨0, -2⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 0 (-1) (by hull_check) (by norm_num)
  unfold plusSkel₂
  rwa [union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ _ _))] at h3

/-- For every width `w` with `2 w² ≤ 1` and gap 0, the plus-shaped board has a
split whose skeletons are trees. -/
theorem plus_hasTreeSplit {w : ℝ} (hw0 : 0 < w) (hw : 2 * w ^ 2 ≤ 1) :
    HasTreeSplit (plusEmbedding.corridors 2 1) w 0 0 (1 / 4) (plusEmbedding.pos 2) {3, 2}
      {4, 1} :=
  ⟨plusSkel₁, plusSkel₂, plus_isSplitOf hw0 hw, plusSkel₁_isTree, plusSkel₂_isTree⟩

/-- **The width bound `1 / √2` is sharp, with trees.** For `2 w² ≤ 1` the
equivalence of `GridEmbedding.hasTreeSplit_iff_of_width` fails on the plus. -/
theorem plus_width_bound_sharp_tree {w : ℝ} (hw0 : 0 < w) (hw : 2 * w ^ 2 ≤ 1) :
    ¬(HasTreeSplit (plusEmbedding.corridors 2 1) w 0 0 (1 / 4) (plusEmbedding.pos 2) {3, 2}
        {4, 1} ↔
      TwoDisjointConnected plusGraph {3, 2} {4, 1}) :=
  fun h => plus_not_twoDisjointConnected (h.mp (plus_hasTreeSplit hw0 hw))

/-! ## Round obstacles -/

theorem limSkel₁_isTree : IsTreeSkeleton limSkel₁ := by
  have h0 : IsTreeSkeleton ({(⟨6, 0⟩ : ℂ)} : Set ℂ) := IsTreeSkeleton.point _
  have s0 : ({(⟨6, 0⟩ : ℂ)} : Set ℂ) ⊆ convexHull ℝ {(⟨6, 0⟩ : ℂ)} := subset_convexHull ℝ _
  obtain ⟨h1, s1⟩ := h0.attach_of_hull s0 (b := ⟨8, 0⟩) rfl 1 0 (by hull_check) (by norm_num)
  obtain ⟨h2, s2⟩ := h1.attach_of_hull s1 (a := ⟨8, 0⟩) (b := ⟨8, 4⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 0 1 (by hull_check) (by norm_num)
  obtain ⟨h3, s3⟩ := h2.attach_of_hull s2 (a := ⟨8, 4⟩) (b := ⟨4, 4⟩)
    (Or.inr (right_mem_segment ℝ _ _)) (-1) 1 (by hull_check) (by norm_num)
  obtain ⟨h4, s4⟩ := h3.attach_of_hull s3 (a := ⟨4, 4⟩) (b := ⟨4, 2 + 1293 / 2000⟩)
    (Or.inr (right_mem_segment ℝ _ _)) (-2) (-1) (by hull_check) (by norm_num)
  obtain ⟨h5, s5⟩ := h4.attach_of_hull s4 (a := ⟨4, 2 + 1293 / 2000⟩)
    (b := ⟨4 - 1293 / 2000, 2⟩) (Or.inr (right_mem_segment ℝ _ _)) (-2) (-1) (by hull_check)
    (by norm_num)
  obtain ⟨h6, -⟩ := h5.attach_of_hull s5 (a := ⟨4 - 1293 / 2000, 2⟩) (b := ⟨2, 2⟩)
    (Or.inr (right_mem_segment ℝ _ _)) (-2) (-1) (by hull_check) (by norm_num)
  unfold limSkel₁
  rwa [union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ _ _))] at h6

theorem limSkel₂_isTree : IsTreeSkeleton limSkel₂ := by
  have h0 : IsTreeSkeleton ({(⟨2, 4⟩ : ℂ)} : Set ℂ) := IsTreeSkeleton.point _
  have s0 : ({(⟨2, 4⟩ : ℂ)} : Set ℂ) ⊆ convexHull ℝ {(⟨2, 4⟩ : ℂ)} := subset_convexHull ℝ _
  obtain ⟨h1, s1⟩ := h0.attach_of_hull s0 (b := ⟨0, 4⟩) rfl (-1) 0 (by hull_check)
    (by norm_num)
  obtain ⟨h2, s2⟩ := h1.attach_of_hull s1 (a := ⟨0, 4⟩) (b := ⟨0, 0⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 0 (-1) (by hull_check) (by norm_num)
  obtain ⟨h3, s3⟩ := h2.attach_of_hull s2 (a := ⟨0, 0⟩) (b := ⟨4, 0⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 1 (-1) (by hull_check) (by norm_num)
  obtain ⟨h4, s4⟩ := h3.attach_of_hull s3 (a := ⟨4, 0⟩) (b := ⟨4, 2 - 1293 / 2000⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 2 1 (by hull_check) (by norm_num)
  obtain ⟨h5, s5⟩ := h4.attach_of_hull s4 (a := ⟨4, 2 - 1293 / 2000⟩)
    (b := ⟨4 + 1293 / 2000, 2⟩) (Or.inr (right_mem_segment ℝ _ _)) 2 1 (by hull_check)
    (by norm_num)
  obtain ⟨h6, -⟩ := h5.attach_of_hull s5 (a := ⟨4 + 1293 / 2000, 2⟩) (b := ⟨6, 2⟩)
    (Or.inr (right_mem_segment ℝ _ _)) 2 1 (by hull_check) (by norm_num)
  unfold limSkel₂
  rwa [union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ _ _))] at h6

/-- For gap 0 and every width `0 < w ≤ 457/500`, the `5 × 3` board with round
obstacles has a split whose skeletons are trees. -/
theorem lim_hasTreeSplitObst {w c ro : ℝ} (hw0 : 0 < w) (hw : w ≤ 457 / 500) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2) :
    HasTreeSplitObst (discRect (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) w 0 c (1 / 4)
      ((rectGridEmbedding (3 + 2) (2 + 1)).pos 2) limA limB
      (discCentres (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) ro :=
  ⟨limSkel₁, limSkel₂, lim_isSplitOf hw0 hw hc hro hsum, limSkel₁_isTree, limSkel₂_isTree,
    lim_obst hw0 hw hc hro hsum⟩

/-- **Round obstacles, with trees: the equivalence fails for narrow nets.**
For gap 0 and every width `0 < w ≤ 457/500` the equivalence of
`rectGrid_hasTreeSplitObst_iff_of_width` fails on the `5 × 3` board. -/
theorem discs_width_bound_limit_tree {w c ro : ℝ} (hw0 : 0 < w) (hw : w ≤ 457 / 500)
    (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2) :
    ¬(HasTreeSplitObst (discRect (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) w 0 c (1 / 4)
        ((rectGridEmbedding (3 + 2) (2 + 1)).pos 2) limA limB
        (discCentres (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) ro ↔
      PartitionCompletion (rectGrid (3 + 2) (2 + 1)) limA limB) :=
  fun h => lim_not_partitionCompletion (h.mp (lim_hasTreeSplitObst hw0 hw hc hro hsum))

end SplitPlane

#print axioms SplitPlane.plus_width_bound_sharp_tree
#print axioms SplitPlane.discs_width_bound_limit_tree
