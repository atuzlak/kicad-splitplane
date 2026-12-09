import Mathlib
import Splitplane.Tree
import Splitplane.DiscsInstance

/-!
# The size of the holes does not matter

In `rectGrid_hasSplit_iff_general` every hole is a square as wide as a net. Here
every square hole is replaced by a group of small round holes, or small round
obstacles, placed so close together that a net does not fit between them. The
equivalence with the completion of a colouring stays true, so the problem is
as hard as before, although every hole is now much smaller than the width of
a net.

* `IsSplitOf.mono_region`: a split stays a split when the region grows.
* `IsSplitOf.shrink`: if around every point of the skeletons the ball of
  radius `w / 2 - δ` lies in a region `P`, the same skeletons are a split of
  `P` with width `w - 2 δ`, gap `g + 2 δ` and clearance `c + δ`.
* `ball_subset_of_dense`: if every point of `Rc` outside `P` is within `δ` of
  a point of `Z`, a ball in `Rc` whose centre is at least its radius from
  every point of `Z` lies in `P` after its radius is reduced by `δ`.
* `hasSplit_iff_of_dense`, `hasSplitObst_iff_of_dense`: the equivalence for
  any set `Z` of centres that lies outside the corridors and is `δ`-dense in
  the rest of the rectangle.
* `pinholes k`: in every cell of the grid, `(2 k - 1) × (2 k - 1)` centres with
  spacing `1 / (2 k)`. `pinholes_dense`: every point of the rectangle outside
  the corridors is within `71/50 · 1 / (2 k)` of a centre.
* `rectGrid_hasSplit_pinholes_iff`: the rectangle minus round holes of any
  radius `0 < ε ≤ 1 / (2 k)` around these centres, for every width `w ≤ 1` with
  `w - 71 / (50 k) > 1 / √2`.
* `rectGrid_hasSplitObst_pinholes_iff`: the plain rectangle with round
  obstacles of radius `ro` and clearance `c` at these centres, for any
  `0 ≤ ro`, `0 ≤ c` with `ro + c ≤ 1 / (2 k)`. This includes `ro = 0` and
  `c = 0`: obstacles that are points.
* `rectGrid_hasSplit_pinholes_iff_unit`, `rectGrid_hasSplitObst_pinholes_iff_unit`,
  `rectGrid_hasSplitObst_points_iff`: width 1, for every `k ≥ 5`.
* `rectGrid_hasSplitObst_pinholes_iff_any_width`: a net of any width `s`.
* `rectGrid_width_gap_pinholes`: for every `w₀ > 1 / √2` there is a `k` such
  that a board whose colouring cannot be completed has no split of any width
  `w ≥ w₀`. So with fine enough groups of point obstacles every factor below
  `√2` is reached, as in `rectGrid_width_gap`. For a fixed `k` the widths are
  those with `w - 71 / (50 k) > 1 / √2`, which needs `k ≥ 5`.
* `rectGrid_hasTreeSplit_pinholes_iff`, `rectGrid_hasTreeSplitObst_pinholes_iff`,
  `rectGrid_hasTreeSplitObst_points_iff`, `rectGrid_width_gap_pinholes_tree` and
  the theorems with `TreeSplit` in the last three sections: the same with
  skeletons that are trees.
* `pinholes_finite`, `pinholes_ncard`, `legal_pinholes`: there are
  `(2 k - 1)² · M · N` pinholes, and the instance is legal.
* `yesInstancePoints`, `noInstancePoints`: a square with 81 point obstacles,
  once with a split and once without.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*}

/-! ## Changing the region -/

/-- A split stays a split when the region grows. -/
theorem IsSplitOf.mono_region {E : Type*} [NormedAddCommGroup E] {P P' : Set E} {w g c r : ℝ}
    {pos : V → E} {R B : Set V} {S₁ S₂ : Set E} (h : IsSplitOf P w g c r pos R B S₁ S₂)
    (hP : P ⊆ P') : IsSplitOf P' w g c r pos R B S₁ S₂ where
  conn₁ := h.conn₁
  conn₂ := h.conn₂
  inside₁ := fun x hx => (h.inside₁ x hx).trans hP
  inside₂ := fun x hx => (h.inside₂ x hx).trans hP
  reach₁ := h.reach₁
  reach₂ := h.reach₂
  sep := h.sep
  clear₁ := h.clear₁
  clear₂ := h.clear₂

/-- If around every point of the skeletons the ball of radius `w / 2 - δ`
lies in `P`, the skeletons are a split of `P` with width `w - 2 δ`, gap
`g + 2 δ` and clearance `c + δ`. The distances that are asked for stay the
same: `(w - 2 δ) + (g + 2 δ) = w + g` and `(w - 2 δ) / 2 + (c + δ) = w / 2 + c`. -/
theorem IsSplitOf.shrink {E : Type*} [NormedAddCommGroup E] {P P' : Set E} {w g c r δ : ℝ}
    {pos : V → E} {R B : Set V} {S₁ S₂ : Set E} (h : IsSplitOf P' w g c r pos R B S₁ S₂)
    (hP : ∀ x ∈ S₁ ∪ S₂, ball x (w / 2 - δ) ⊆ P) :
    IsSplitOf P (w - 2 * δ) (g + 2 * δ) (c + δ) r pos R B S₁ S₂ where
  conn₁ := h.conn₁
  conn₂ := h.conn₂
  inside₁ := fun x hx => by
    rw [show (w - 2 * δ) / 2 = w / 2 - δ by ring]
    exact hP x (Or.inl hx)
  inside₂ := fun x hx => by
    rw [show (w - 2 * δ) / 2 = w / 2 - δ by ring]
    exact hP x (Or.inr hx)
  reach₁ := h.reach₁
  reach₂ := h.reach₂
  sep := fun x hx y hy => by have := h.sep x hx y hy; linarith
  clear₁ := fun x hx v hv y hy => by have := h.clear₁ x hx v hv y hy; linarith
  clear₂ := fun x hx v hv y hy => by have := h.clear₂ x hx v hv y hy; linarith

/-- If every point of `Rc` outside `P` is within `δ` of a point of `Z`, then a
ball in `Rc` whose centre is at least its radius from every point of `Z` lies
in `P` after its radius is reduced by `δ`. -/
theorem ball_subset_of_dense {E : Type*} [PseudoMetricSpace E] {Rc P Z : Set E} {x : E}
    {ρ δ : ℝ} (hδ : 0 ≤ δ) (hdense : ∀ y ∈ Rc, y ∉ P → ∃ z ∈ Z, dist y z ≤ δ)
    (hR : ball x ρ ⊆ Rc) (hZ : ∀ z ∈ Z, ρ ≤ dist x z) : ball x (ρ - δ) ⊆ P := by
  intro y hy
  by_contra hyP
  have hy' : dist y x < ρ - δ := mem_ball.mp hy
  have hyR : y ∈ Rc := hR (mem_ball.mpr (by linarith))
  obtain ⟨z, hz, hd⟩ := hdense y hyR hyP
  have h1 := hZ z hz
  have h2 : dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
  rw [dist_comm x y] at h2
  linarith

theorem abs_lt_of_mem_ball {x o : ℂ} {r : ℝ} (hx : x ∈ ball o r) :
    |x.re - o.re| < r ∧ |x.im - o.im| < r := by
  have h := mem_ball.mp hx
  rw [Complex.dist_eq] at h
  have h1 := Complex.abs_re_le_norm (x - o)
  have h2 := Complex.abs_im_le_norm (x - o)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  exact ⟨lt_of_le_of_lt h1 h, lt_of_le_of_lt h2 h⟩

/-! ## The corridors and the cells of the grid -/

theorem rectGrid_pos_re (m n : ℕ) (v : Fin (m + 2) × Fin (n + 1)) :
    ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).re =
      2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) := latticePt_re _ _

theorem rectGrid_pos_im (m n : ℕ) (v : Fin (m + 2) × Fin (n + 1)) :
    ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).im =
      2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) := latticePt_im _ _

/-- The corridors lie in the rectangle. -/
theorem corridors_subset_discRect (m n : ℕ) :
    (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ⊆ discRect ((m : ℤ) + 1) (n : ℤ) := by
  intro x hx
  rw [GridEmbedding.mem_corridors_iff_rect _ _ _ (by norm_num)] at hx
  obtain ⟨u, v, -, h1, h2, h3, h4⟩ := hx
  obtain ⟨u1, u2, u3, u4⟩ := rectGrid_range m n u
  obtain ⟨v1, v2, v3, v4⟩ := rectGrid_range m n v
  rw [rectGrid_pos_re, rectGrid_pos_re] at h1 h2
  rw [rectGrid_pos_im, rectGrid_pos_im] at h3 h4
  have cu1 : (0 : ℝ) ≤ (((rectGridEmbedding (m + 2) (n + 1)).coord u).1 : ℝ) := by
    exact_mod_cast u1
  have cu2 : (((rectGridEmbedding (m + 2) (n + 1)).coord u).1 : ℝ) ≤ (((m : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast u2
  have cu3 : (0 : ℝ) ≤ (((rectGridEmbedding (m + 2) (n + 1)).coord u).2 : ℝ) := by
    exact_mod_cast u3
  have cu4 : (((rectGridEmbedding (m + 2) (n + 1)).coord u).2 : ℝ) ≤ ((n : ℤ) : ℝ) := by
    exact_mod_cast u4
  have cv1 : (0 : ℝ) ≤ (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) := by
    exact_mod_cast v1
  have cv2 : (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) ≤ (((m : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast v2
  have cv3 : (0 : ℝ) ≤ (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) := by
    exact_mod_cast v3
  have cv4 : (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) ≤ ((n : ℤ) : ℝ) := by
    exact_mod_cast v4
  have a1 := le_min (show (0 : ℝ) ≤ 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord u).1 : ℝ) by
    linarith) (show (0 : ℝ) ≤ 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) by linarith)
  have a2 := max_le
    (show 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord u).1 : ℝ) ≤
      2 * (((m : ℤ) + 1 : ℤ) : ℝ) by linarith)
    (show 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) ≤
      2 * (((m : ℤ) + 1 : ℤ) : ℝ) by linarith)
  have a3 := le_min (show (0 : ℝ) ≤ 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord u).2 : ℝ) by
    linarith) (show (0 : ℝ) ≤ 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) by linarith)
  have a4 := max_le
    (show 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord u).2 : ℝ) ≤ 2 * ((n : ℤ) : ℝ) by linarith)
    (show 2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) ≤ 2 * ((n : ℤ) : ℝ) by linarith)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A point strictly inside a cell of the lattice is not in the corridors. -/
theorem GridEmbedding.not_mem_corridors_of_cell {G : SimpleGraph V} (e : GridEmbedding G) {x : ℂ}
    {i j : ℤ} (h1 : 2 * (i : ℝ) + 1 / 2 < x.re) (h2 : x.re < 2 * (i : ℝ) + 3 / 2)
    (h3 : 2 * (j : ℝ) + 1 / 2 < x.im) (h4 : x.im < 2 * (j : ℝ) + 3 / 2) :
    x ∉ e.corridors 2 1 := by
  rintro ⟨u, v, huv, p, hp, hre, him⟩
  have hp' : p ∈ segment ℝ (latticePt 2 (e.coord u)) (latticePt 2 (e.coord v)) := hp
  obtain ⟨θ, -, -, pre, pim⟩ := mem_segment_latticePt hp'
  have hstep := e.step u v huv
  unfold UnitStep at hstep
  rcases hstep with ⟨h, -⟩ | ⟨h, -⟩
  · have hr : ((e.coord v).1 : ℝ) = ((e.coord u).1 : ℝ) := by exact_mod_cast h.symm
    rw [pre, hr] at hre
    have e1 : 2 * (((e.coord u).1 : ℝ) + θ * (((e.coord u).1 : ℝ) - (e.coord u).1)) =
        2 * (e.coord u).1 := by ring
    rw [e1] at hre
    obtain ⟨c1, c2⟩ := abs_le.mp hre
    have d1 : (i : ℝ) < ((e.coord u).1 : ℝ) := by linarith
    have d2 : ((e.coord u).1 : ℝ) < ((i + 1 : ℤ) : ℝ) := by push_cast; linarith
    have d1' : i < (e.coord u).1 := by exact_mod_cast d1
    have d2' : (e.coord u).1 < i + 1 := by exact_mod_cast d2
    omega
  · have hr : ((e.coord v).2 : ℝ) = ((e.coord u).2 : ℝ) := by exact_mod_cast h.symm
    rw [pim, hr] at him
    have e1 : 2 * (((e.coord u).2 : ℝ) + θ * (((e.coord u).2 : ℝ) - (e.coord u).2)) =
        2 * (e.coord u).2 := by ring
    rw [e1] at him
    obtain ⟨c1, c2⟩ := abs_le.mp him
    have d1 : (j : ℝ) < ((e.coord u).2 : ℝ) := by linarith
    have d2 : ((e.coord u).2 : ℝ) < ((j + 1 : ℤ) : ℝ) := by push_cast; linarith
    have d1' : j < (e.coord u).2 := by exact_mod_cast d1
    have d2' : (e.coord u).2 < j + 1 := by exact_mod_cast d2
    omega

/-- The corridor of the horizontal edge from `(i, j)` to `(i + 1, j)`. -/
theorem rectGrid_mem_corridors_h (m n : ℕ) {x : ℂ} {i j : ℤ} (hi0 : 0 ≤ i)
    (hi1 : i < (m : ℤ) + 1) (hj0 : 0 ≤ j) (hj1 : j ≤ (n : ℤ)) (h1 : 2 * (i : ℝ) - 1 / 2 ≤ x.re)
    (h2 : x.re ≤ 2 * (i : ℝ) + 5 / 2) (h3 : 2 * (j : ℝ) - 1 / 2 ≤ x.im)
    (h4 : x.im ≤ 2 * (j : ℝ) + 1 / 2) :
    x ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 := by
  obtain ⟨u, hu⟩ := rectGrid_exists_vertex m n (p := (i, j)) ⟨hi0, hi1.le, hj0, hj1⟩
  obtain ⟨v, hv⟩ := rectGrid_exists_vertex m n (p := (i + 1, j))
    ⟨show (0 : ℤ) ≤ i + 1 by omega, show i + 1 ≤ (m : ℤ) + 1 by omega, hj0, hj1⟩
  have hadj : (rectGrid (m + 2) (n + 1)).Adj u v := by
    apply rectGrid_adj_of_unitStep
    rw [hu, hv]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  have ure : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u).re = 2 * (i : ℝ) := by
    rw [rectGrid_pos_re, hu]
  have vre : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).re = 2 * (i : ℝ) + 2 := by
    rw [rectGrid_pos_re, hv]; push_cast; ring
  have uim : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u).im = 2 * (j : ℝ) := by
    rw [rectGrid_pos_im, hu]
  have vim : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).im = 2 * (j : ℝ) := by
    rw [rectGrid_pos_im, hv]
  rw [GridEmbedding.mem_corridors_iff_rect _ _ _ (by norm_num)]
  refine ⟨u, v, hadj, ?_, ?_, ?_, ?_⟩
  · rw [ure, vre]
    have := min_le_left (2 * (i : ℝ)) (2 * (i : ℝ) + 2)
    linarith
  · rw [ure, vre]
    have := le_max_right (2 * (i : ℝ)) (2 * (i : ℝ) + 2)
    linarith
  · rw [uim, vim, min_self]; linarith
  · rw [uim, vim, max_self]; linarith

/-- The corridor of the vertical edge from `(i, j)` to `(i, j + 1)`. -/
theorem rectGrid_mem_corridors_v (m n : ℕ) {x : ℂ} {i j : ℤ} (hi0 : 0 ≤ i)
    (hi1 : i ≤ (m : ℤ) + 1) (hj0 : 0 ≤ j) (hj1 : j < (n : ℤ)) (h1 : 2 * (i : ℝ) - 1 / 2 ≤ x.re)
    (h2 : x.re ≤ 2 * (i : ℝ) + 1 / 2) (h3 : 2 * (j : ℝ) - 1 / 2 ≤ x.im)
    (h4 : x.im ≤ 2 * (j : ℝ) + 5 / 2) :
    x ∈ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 := by
  obtain ⟨u, hu⟩ := rectGrid_exists_vertex m n (p := (i, j)) ⟨hi0, hi1, hj0, hj1.le⟩
  obtain ⟨v, hv⟩ := rectGrid_exists_vertex m n (p := (i, j + 1))
    ⟨hi0, hi1, show (0 : ℤ) ≤ j + 1 by omega, show j + 1 ≤ (n : ℤ) by omega⟩
  have hadj : (rectGrid (m + 2) (n + 1)).Adj u v := by
    apply rectGrid_adj_of_unitStep
    rw [hu, hv]
    exact Or.inl ⟨rfl, Or.inl rfl⟩
  have ure : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u).re = 2 * (i : ℝ) := by
    rw [rectGrid_pos_re, hu]
  have vre : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).re = 2 * (i : ℝ) := by
    rw [rectGrid_pos_re, hv]
  have uim : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u).im = 2 * (j : ℝ) := by
    rw [rectGrid_pos_im, hu]
  have vim : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).im = 2 * (j : ℝ) + 2 := by
    rw [rectGrid_pos_im, hv]; push_cast; ring
  rw [GridEmbedding.mem_corridors_iff_rect _ _ _ (by norm_num)]
  refine ⟨u, v, hadj, ?_, ?_, ?_, ?_⟩
  · rw [ure, vre, min_self]; linarith
  · rw [ure, vre, max_self]; linarith
  · rw [uim, vim]
    have := min_le_left (2 * (j : ℝ)) (2 * (j : ℝ) + 2)
    linarith
  · rw [uim, vim]
    have := le_max_right (2 * (j : ℝ)) (2 * (j : ℝ) + 2)
    linarith

/-- A point of the rectangle that is not in the corridors lies strictly inside
one of the cells of the grid. -/
theorem rectGrid_exists_cell (m n : ℕ) {y : ℂ} (hy : y ∈ discRect ((m : ℤ) + 1) (n : ℤ))
    (hyc : y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) :
    ∃ i j : ℤ, 0 ≤ i ∧ i < (m : ℤ) + 1 ∧ 0 ≤ j ∧ j < (n : ℤ) ∧
      2 * (i : ℝ) + 1 / 2 < y.re ∧ y.re < 2 * (i : ℝ) + 3 / 2 ∧
      2 * (j : ℝ) + 1 / 2 < y.im ∧ y.im < 2 * (j : ℝ) + 3 / 2 := by
  obtain ⟨y1, y2, y3, y4⟩ := hy
  obtain ⟨i, i_le, i_lt⟩ : ∃ i : ℤ, (i : ℝ) ≤ (y.re + 1 / 2) / 2 ∧ (y.re + 1 / 2) / 2 < (i : ℝ) + 1 :=
    ⟨⌊(y.re + 1 / 2) / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨j, j_le, j_lt⟩ : ∃ j : ℤ, (j : ℝ) ≤ (y.im + 1 / 2) / 2 ∧ (y.im + 1 / 2) / 2 < (j : ℝ) + 1 :=
    ⟨⌊(y.im + 1 / 2) / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have i0 : 0 ≤ i := by
    have h : ((-1 : ℤ) : ℝ) < (i : ℝ) := by push_cast; linarith
    have h' : -1 < i := by exact_mod_cast h
    omega
  have j0 : 0 ≤ j := by
    have h : ((-1 : ℤ) : ℝ) < (j : ℝ) := by push_cast; linarith
    have h' : -1 < j := by exact_mod_cast h
    omega
  have iM : i ≤ (m : ℤ) + 1 := by
    have h : (i : ℝ) < ((((m : ℤ) + 1 : ℤ) + 1 : ℤ) : ℝ) := by push_cast at y2 ⊢; linarith
    have h' : i < (m : ℤ) + 1 + 1 := by exact_mod_cast h
    omega
  have jN : j ≤ (n : ℤ) := by
    have h : (j : ℝ) < (((n : ℤ) + 1 : ℤ) : ℝ) := by push_cast at y4 ⊢; linarith
    have h' : j < (n : ℤ) + 1 := by exact_mod_cast h
    omega
  -- above the horizontal corridor of row `j`
  have him : 2 * (j : ℝ) + 1 / 2 < y.im := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    apply hyc
    by_cases hi' : i < (m : ℤ) + 1
    · exact rectGrid_mem_corridors_h m n i0 hi' j0 jN (by linarith) (by linarith) (by linarith) hcon
    · have hiM : i = (m : ℤ) + 1 := by omega
      have hiR : (i : ℝ) = (((m : ℤ) + 1 : ℤ) : ℝ) := by exact_mod_cast hiM
      refine rectGrid_mem_corridors_h m n (i := i - 1) (by omega) (by omega) j0 jN ?_ ?_
        (by linarith) hcon
      · push_cast; linarith
      · push_cast; linarith
  have jN' : j < (n : ℤ) := by
    have h : (j : ℝ) < ((n : ℤ) : ℝ) := by linarith
    exact_mod_cast h
  -- to the right of the vertical corridor of column `i`
  have hre : 2 * (i : ℝ) + 1 / 2 < y.re := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    apply hyc
    exact rectGrid_mem_corridors_v m n i0 iM j0 jN' (by linarith) hcon (by linarith) (by linarith)
  have iM' : i < (m : ℤ) + 1 := by
    have h : (i : ℝ) < (((m : ℤ) + 1 : ℤ) : ℝ) := by linarith
    exact_mod_cast h
  exact ⟨i, j, i0, iM', j0, jN', hre, by linarith, him, by linarith⟩

/-! ## The equivalence for a dense set of centres -/

/-- From a split in the rectangle whose skeletons stay `w / 2` away from a set
of centres that is `δ`-dense outside the corridors, to a completion of the
colouring. -/
theorem partitionCompletion_of_isSplitOf_dense (m n : ℕ) {w g c δ : ℝ} {Z : Set ℂ} (hδ0 : 0 ≤ δ)
    (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g)
    (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2)
    (hdense : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 → ∃ z ∈ Z, dist y z ≤ δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) {S₁ S₂ : Set ℂ}
    (hs : IsSplitOf (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
      ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B S₁ S₂)
    (h1 : IsSegmentUnion S₁) (h2 : IsSegmentUnion S₂)
    (hZ : ∀ x ∈ S₁ ∪ S₂, ∀ z ∈ Z, w / 2 ≤ dist x z) :
    PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hs' : IsSplitOf ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) (w - 2 * δ)
      (g + 2 * δ) (c + δ) (1 / 4) ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B S₁ S₂ := by
    apply hs.shrink
    intro x hx
    apply ball_subset_of_dense hδ0 hdense
    · rcases hx with hx | hx
      · exact hs.inside₁ x hx
      · exact hs.inside₂ x hx
    · exact hZ x hx
  exact (rectGrid_hasSplit_iff_general m n (L := 2) (by norm_num) hwδ hw (by linarith)
    (by linarith) (by linarith) (by linarith) hA hB).mp ⟨S₁, S₂, hs', h1, h2⟩

theorem one_lt_two_mul_sq_of_shrunk {w δ : ℝ} (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ)
    (hw : 1 < 2 * (w - 2 * δ) ^ 2) : 1 < 2 * w ^ 2 := by
  nlinarith [mul_nonneg hδ0 (show 0 ≤ w - δ by linarith)]

/-- The corridors lie in the rectangle minus discs that do not meet them. -/
theorem corridors_subset_punctured (m n : ℕ) {ε : ℝ} {Z : Set ℂ}
    (hZ : ∀ z ∈ Z, Disjoint (ball z ε) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)) :
    (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ⊆
      discRect ((m : ℤ) + 1) (n : ℤ) \ ⋃ z ∈ Z, ball z ε := by
  intro x hx
  refine ⟨corridors_subset_discRect m n hx, fun hxU => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hxU
  exact Set.disjoint_left.mp (hZ z hz) hxz hx

/-- A skeleton point of a split in the rectangle minus the discs is at least
`w / 2` from every centre. -/
theorem half_width_le_dist_centre {P Z : Set ℂ} {x : ℂ} {w ε : ℝ} (hε : 0 < ε)
    (hin : ball x (w / 2) ⊆ P \ ⋃ z ∈ Z, ball z ε) {z : ℂ} (hz : z ∈ Z) : w / 2 ≤ dist x z := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have hzb : z ∈ ball x (w / 2) := by rw [mem_ball, dist_comm]; exact hlt
  exact (hin hzb).2 (mem_iUnion₂.mpr ⟨z, hz, mem_ball_self hε⟩)

/-- **Holes around a dense set of centres.** Let `Z` be a set of points such
that the discs of radius `ε` around them do not meet the corridors and such
that every point of the rectangle outside the corridors is within `δ` of a
point of `Z`. If `1 / √2 < w - 2 δ`, the rectangle minus these discs has a
split of width `w` exactly when the colouring can be completed. -/
theorem hasSplit_iff_of_dense (m n : ℕ) {w g c δ ε : ℝ} {Z : Set ℂ} (hδ0 : 0 ≤ δ)
    (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g)
    (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2) (hε : 0 < ε)
    (hZ : ∀ z ∈ Z, Disjoint (ball z ε) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hdense : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 → ∃ z ∈ Z, dist y z ≤ δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit (discRect ((m : ℤ) + 1) (n : ℤ) \ ⋃ z ∈ Z, ball z ε) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2⟩
    refine partitionCompletion_of_isSplitOf_dense m n hδ0 hwδ hw hw1 hg hgw hc hdense hA hB
      (hs.mono_region sdiff_subset) h1 h2 ?_
    intro x hx z hz
    rcases hx with hx | hx
    · exact half_width_le_dist_centre hε (hs.inside₁ x hx) hz
    · exact half_width_le_dist_centre hε (hs.inside₂ x hx) hz
  · intro h
    obtain ⟨S₁, S₂, hs, h1, h2⟩ := (rectGrid_hasSplit_iff_general m n (L := 2) (by norm_num)
      (by linarith) (one_lt_two_mul_sq_of_shrunk hδ0 hwδ hw) hw1 hg hgw hc hA hB).mpr h
    exact ⟨S₁, S₂, hs.mono_region (corridors_subset_punctured m n hZ), h1, h2⟩

/-- The same with skeletons that are trees. -/
theorem hasTreeSplit_iff_of_dense (m n : ℕ) {w g c δ ε : ℝ} {Z : Set ℂ} (hδ0 : 0 ≤ δ)
    (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g)
    (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2) (hε : 0 < ε)
    (hZ : ∀ z ∈ Z, Disjoint (ball z ε) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hdense : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 → ∃ z ∈ Z, dist y z ≤ δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplit (discRect ((m : ℤ) + 1) (n : ℤ) \ ⋃ z ∈ Z, ball z ε) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  constructor
  · intro h
    exact (hasSplit_iff_of_dense m n hδ0 hwδ hw hw1 hg hgw hc hε hZ hdense hA hB).mp h.hasSplit
  · intro h
    obtain ⟨S₁, S₂, hs, h1, h2⟩ := (rectGrid_hasTreeSplit_iff_general m n (L := 2) (by norm_num)
      (by linarith) (one_lt_two_mul_sq_of_shrunk hδ0 hwδ hw) hw1 hg hgw hc hA hB).mpr h
    exact ⟨S₁, S₂, hs.mono_region (corridors_subset_punctured m n hZ), h1, h2⟩

/-- A point whose ball of radius `w / 2` lies in the corridors keeps the
distance `w / 2 + c` from every obstacle of radius `ro` whose centre is outside
the corridors and whose disc of radius `ro + c` does not meet them. -/
theorem clear_of_inside_corridors {P Z : Set ℂ} {x : ℂ} {w c ro : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hZ0 : ∀ z ∈ Z, z ∉ P) (hZ : ∀ z ∈ Z, Disjoint (ball z (ro + c)) P)
    (hin : ball x (w / 2) ⊆ P) :
    ∀ o ∈ Z, ∀ y ∈ closedBall o ro, w / 2 + c ≤ dist x y := by
  intro o ho y hy
  by_cases hpos : 0 < ro + c
  · have hsub : ball x (w / 2) ⊆ P \ ⋃ o ∈ Z, ball o (ro + c) := by
      intro p hp
      refine ⟨hin hp, fun hpU => ?_⟩
      obtain ⟨z, hz, hpz⟩ := mem_iUnion₂.mp hpU
      exact Set.disjoint_left.mp (hZ z hz) hpz (hin hp)
    exact ((ball_subset_punctured_iff hw hc hro hpos).mp hsub).2 o ho y hy
  · have hro0 : ro = 0 := by linarith
    have hc0 : c = 0 := by linarith
    rw [hro0] at hy
    have hyo : y = o := dist_le_zero.mp (mem_closedBall.mp hy)
    rw [hyo, hc0, add_zero]
    by_contra hlt
    have hlt := not_le.mp hlt
    exact hZ0 o ho (hin (by rw [mem_ball, dist_comm]; exact hlt))

/-- **Obstacles at a dense set of centres.** The plain rectangle with round
obstacles of radius `ro ≥ 0` and clearance `c ≥ 0` at the points of `Z`. The
radius and the clearance may both be zero: then the obstacles are points. -/
theorem hasSplitObst_iff_of_dense (m n : ℕ) {w g c ro δ : ℝ} {Z : Set ℂ} (hδ0 : 0 ≤ δ)
    (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g)
    (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hZ0 : ∀ z ∈ Z, z ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (hZ : ∀ z ∈ Z,
      Disjoint (ball z (ro + c)) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hdense : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 → ∃ z ∈ Z, dist y z ≤ δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B Z ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hw0 : 0 < w := by linarith
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, hO⟩
    refine partitionCompletion_of_isSplitOf_dense m n hδ0 hwδ hw hw1 hg hgw hc hdense hA hB hs
      h1 h2 ?_
    intro x hx z hz
    have := hO x hx z hz z (mem_closedBall_self hro)
    linarith
  · intro h
    obtain ⟨S₁, S₂, hs, h1, h2⟩ := (rectGrid_hasSplit_iff_general m n (L := 2) (by norm_num)
      hw0 (one_lt_two_mul_sq_of_shrunk hδ0 hwδ hw) hw1 hg hgw hc hA hB).mpr h
    refine ⟨S₁, S₂, hs.mono_region (corridors_subset_discRect m n), h1, h2, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact clear_of_inside_corridors hw0 hc0 hro hZ0 hZ (hs.inside₁ x hx)
    · exact clear_of_inside_corridors hw0 hc0 hro hZ0 hZ (hs.inside₂ x hx)

/-- The same with skeletons that are trees. -/
theorem hasTreeSplitObst_iff_of_dense (m n : ℕ) {w g c ro δ : ℝ} {Z : Set ℂ} (hδ0 : 0 ≤ δ)
    (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g)
    (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hZ0 : ∀ z ∈ Z, z ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (hZ : ∀ z ∈ Z,
      Disjoint (ball z (ro + c)) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hdense : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 → ∃ z ∈ Z, dist y z ≤ δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B Z ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hw0 : 0 < w := by linarith
  constructor
  · intro h
    exact (hasSplitObst_iff_of_dense m n hδ0 hwδ hw hw1 hg hgw hc hc0 hro hZ0 hZ hdense hA
      hB).mp h.hasSplitObst
  · intro h
    obtain ⟨S₁, S₂, hs, h1, h2⟩ := (rectGrid_hasTreeSplit_iff_general m n (L := 2) (by norm_num)
      hw0 (one_lt_two_mul_sq_of_shrunk hδ0 hwδ hw) hw1 hg hgw hc hA hB).mpr h
    refine ⟨S₁, S₂, hs.mono_region (corridors_subset_discRect m n), h1, h2, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact clear_of_inside_corridors hw0 hc0 hro hZ0 hZ (hs.inside₁ x hx)
    · exact clear_of_inside_corridors hw0 hc0 hro hZ0 hZ (hs.inside₂ x hx)

/-! ## The pinholes -/

/-- The centres of the pinholes, for a fineness `k ≥ 1`: in the cell with
middle `(2 i + 1, 2 j + 1)`, `0 ≤ i < M`, `0 ≤ j < N`, the
`(2 k - 1) × (2 k - 1)` points `(2 i + 1 + a / (2 k), 2 j + 1 + b / (2 k))` with
`-k < a, b < k`. Neighbouring centres are `1 / (2 k)` apart. -/
def pinholes (k : ℕ) (M N : ℤ) : Set ℂ :=
  {z | ∃ i j a b : ℤ, 0 ≤ i ∧ i < M ∧ 0 ≤ j ∧ j < N ∧ -(k : ℤ) < a ∧ a < k ∧ -(k : ℤ) < b ∧
    b < k ∧ z = ⟨2 * (i : ℝ) + 1 + (a : ℝ) / (2 * k), 2 * (j : ℝ) + 1 + (b : ℝ) / (2 * k)⟩}

/-- The rectangle minus the open discs of radius `ε` around the pinholes. -/
noncomputable def pinholeBoard (k : ℕ) (M N : ℤ) (ε : ℝ) : Set ℂ :=
  discRect M N \ ⋃ z ∈ pinholes k M N, ball z ε

theorem spacing_pos {k : ℕ} (hk : 0 < k) : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact one_div_pos.mpr (by linarith)

theorem spacing_le_half {k : ℕ} (hk : 0 < k) : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The offsets `a / (2 k)`, `-k < a < k`, stay `1 / (2 k)` away from `± 1/2`. -/
theorem offset_bounds {k : ℕ} (hk : 0 < k) {a : ℤ} (h1 : -(k : ℤ) < a) (h2 : a < k) :
    -(1 / 2) + 1 / (2 * (k : ℝ)) ≤ (a : ℝ) / (2 * k) ∧
      (a : ℝ) / (2 * k) ≤ 1 / 2 - 1 / (2 * (k : ℝ)) := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK2 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have a1 : -(k : ℤ) + 1 ≤ a := by omega
  have a2 : a ≤ (k : ℤ) - 1 := by omega
  have a1' : -(k : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast a1
  have a2' : (a : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast a2
  have hc : 1 / (2 * (k : ℝ)) * (2 * (k : ℝ)) = 1 := one_div_mul_cancel hK2.ne'
  constructor
  · rw [le_div_iff₀ hK2]
    have e : (-(1 / 2) + 1 / (2 * (k : ℝ))) * (2 * k) =
        -(k : ℝ) + 1 / (2 * (k : ℝ)) * (2 * (k : ℝ)) := by ring
    rw [e, hc]
    exact a1'
  · rw [div_le_iff₀ hK2]
    have e : (1 / 2 - 1 / (2 * (k : ℝ))) * (2 * k) =
        (k : ℝ) - 1 / (2 * (k : ℝ)) * (2 * (k : ℝ)) := by ring
    rw [e, hc]
    exact a2'

/-- Every number strictly between -1/2 and 1/2 is within `1 / (2 k)` of one of
the offsets `a / (2 k)`, `-k < a < k`. -/
theorem exists_offset {k : ℕ} (hk : 0 < k) {t : ℝ} (h1 : -(1 / 2) < t) (h2 : t < 1 / 2) :
    ∃ a : ℤ, -(k : ℤ) < a ∧ a < k ∧ |t - (a : ℝ) / (2 * k)| ≤ 1 / (2 * (k : ℝ)) := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK2 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have key : ∀ a : ℤ, |2 * (k : ℝ) * t - a| ≤ 1 →
      |t - (a : ℝ) / (2 * k)| ≤ 1 / (2 * (k : ℝ)) := by
    intro a ha
    have e : t - (a : ℝ) / (2 * k) = (2 * (k : ℝ) * t - a) / (2 * k) := by
      rw [sub_div, mul_div_cancel_left₀ _ hK2.ne']
    rw [e, abs_div, abs_of_pos hK2]
    exact div_le_div_of_nonneg_right ha hK2.le
  obtain ⟨f, f_le, f_lt⟩ : ∃ f : ℤ, (f : ℝ) ≤ 2 * (k : ℝ) * t ∧ 2 * (k : ℝ) * t < (f : ℝ) + 1 :=
    ⟨⌊2 * (k : ℝ) * t⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have t1 : -(k : ℝ) < 2 * (k : ℝ) * t := by
    nlinarith [mul_pos hK2 (show 0 < t + 1 / 2 by linarith)]
  have t2 : 2 * (k : ℝ) * t < (k : ℝ) := by
    nlinarith [mul_pos hK2 (show 0 < 1 / 2 - t by linarith)]
  have hf1 : -(k : ℤ) ≤ f := by
    have h : ((-(k : ℤ) - 1 : ℤ) : ℝ) < (f : ℝ) := by push_cast; linarith
    have h' : -(k : ℤ) - 1 < f := by exact_mod_cast h
    omega
  have hf2 : f < (k : ℤ) := by
    have h : (f : ℝ) < ((k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  by_cases hf : f = -(k : ℤ)
  · refine ⟨-(k : ℤ) + 1, by omega, by omega, key _ ?_⟩
    have hf' : (f : ℝ) = -(k : ℝ) := by rw [hf]; push_cast; ring
    rw [abs_le]
    push_cast
    constructor <;> linarith
  · refine ⟨f, by omega, hf2, key _ ?_⟩
    rw [abs_le]
    constructor <;> linarith

theorem dist_le_of_coords_le {y z : ℂ} {h : ℝ} (hh : 0 ≤ h) (h1 : |y.re - z.re| ≤ h)
    (h2 : |y.im - z.im| ≤ h) : dist y z ≤ 71 / 50 * h := by
  have hd := dist_sq_le_of_coords h1 h2
  by_contra hc
  have hc := not_le.mp hc
  nlinarith [mul_pos (sub_pos.mpr hc) (sub_pos.mpr hc), mul_nonneg hh (sub_pos.mpr hc).le]

/-- **The pinholes are dense.** Every point of the rectangle that is not in the
corridors is within `71/50 · 1 / (2 k)` of a pinhole (`71/50` stands for `√2`). -/
theorem pinholes_dense {k : ℕ} (hk : 0 < k) (m n : ℕ) {y : ℂ}
    (hy : y ∈ discRect ((m : ℤ) + 1) (n : ℤ))
    (hyc : y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) :
    ∃ z ∈ pinholes k ((m : ℤ) + 1) (n : ℤ), dist y z ≤ 71 / 50 * (1 / (2 * (k : ℝ))) := by
  obtain ⟨i, j, hi0, hi1, hj0, hj1, h1, h2, h3, h4⟩ := rectGrid_exists_cell m n hy hyc
  obtain ⟨a, ha1, ha2, ha⟩ := exists_offset hk (t := y.re - (2 * (i : ℝ) + 1)) (by linarith)
    (by linarith)
  obtain ⟨b, hb1, hb2, hb⟩ := exists_offset hk (t := y.im - (2 * (j : ℝ) + 1)) (by linarith)
    (by linarith)
  refine ⟨⟨2 * (i : ℝ) + 1 + (a : ℝ) / (2 * k), 2 * (j : ℝ) + 1 + (b : ℝ) / (2 * k)⟩,
    ⟨i, j, a, b, hi0, hi1, hj0, hj1, ha1, ha2, hb1, hb2, rfl⟩, ?_⟩
  apply dist_le_of_coords_le (spacing_pos hk).le
  · rw [show y.re - (2 * (i : ℝ) + 1 + (a : ℝ) / (2 * k)) =
      y.re - (2 * (i : ℝ) + 1) - (a : ℝ) / (2 * k) by ring]
    exact ha
  · rw [show y.im - (2 * (j : ℝ) + 1 + (b : ℝ) / (2 * k)) =
      y.im - (2 * (j : ℝ) + 1) - (b : ℝ) / (2 * k) by ring]
    exact hb

/-- A point that is less than `1 / (2 k)` from a pinhole in both coordinates is
not in the corridors. -/
theorem not_mem_corridors_of_near_pinhole {G : SimpleGraph V} (e : GridEmbedding G) {k : ℕ}
    (hk : 0 < k) {M N : ℤ} {z x : ℂ} (hz : z ∈ pinholes k M N)
    (h1 : |x.re - z.re| < 1 / (2 * (k : ℝ))) (h2 : |x.im - z.im| < 1 / (2 * (k : ℝ))) :
    x ∉ e.corridors 2 1 := by
  obtain ⟨i, j, a, b, -, -, -, -, ha1, ha2, hb1, hb2, rfl⟩ := hz
  dsimp only at h1 h2
  obtain ⟨c1, c2⟩ := abs_lt.mp h1
  obtain ⟨d1, d2⟩ := abs_lt.mp h2
  obtain ⟨a1, a2⟩ := offset_bounds hk ha1 ha2
  obtain ⟨b1, b2⟩ := offset_bounds hk hb1 hb2
  exact e.not_mem_corridors_of_cell (i := i) (j := j) (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- A pinhole is not in the corridors. -/
theorem pinhole_not_mem_corridors {G : SimpleGraph V} (e : GridEmbedding G) {k : ℕ} (hk : 0 < k)
    {M N : ℤ} {z : ℂ} (hz : z ∈ pinholes k M N) : z ∉ e.corridors 2 1 :=
  not_mem_corridors_of_near_pinhole e hk hz (by rw [sub_self, abs_zero]; exact spacing_pos hk)
    (by rw [sub_self, abs_zero]; exact spacing_pos hk)

/-- The disc of radius at most `1 / (2 k)` around a pinhole does not meet the
corridors. -/
theorem pinhole_ball_disjoint {G : SimpleGraph V} (e : GridEmbedding G) {k : ℕ} (hk : 0 < k)
    {M N : ℤ} {z : ℂ} (hz : z ∈ pinholes k M N) {ε : ℝ} (hε : ε ≤ 1 / (2 * (k : ℝ))) :
    Disjoint (ball z ε) (e.corridors 2 1) := by
  rw [Set.disjoint_left]
  intro x hx
  obtain ⟨h1, h2⟩ := abs_lt_of_mem_ball hx
  exact not_mem_corridors_of_near_pinhole e hk hz (by linarith) (by linarith)

/-! ## The theorems for the pinholes -/

theorem two_mul_density (k : ℕ) :
    2 * (71 / 50 * (1 / (2 * (k : ℝ)))) = 71 / (50 * (k : ℝ)) := by ring

/-- **Small round holes.** The rectangle minus round holes of radius `ε`
around the pinholes of fineness `k`, for any `0 < ε ≤ 1 / (2 k)`, has a split of
width `w` exactly when the colouring of the grid graph can be completed. Here
`w ≤ 1` and `w - 71 / (50 k) > 1 / √2`. The holes may be as small as one likes
compared with the width of a net. -/
theorem rectGrid_hasSplit_pinholes_iff {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c ε : ℝ}
    (hwk : 0 < w - 71 / (50 * (k : ℝ))) (hw : 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasSplit (pinholeBoard k ((m : ℤ) + 1) (n : ℤ) ε) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [← two_mul_density] at hwk hw
  exact hasSplit_iff_of_dense m n (δ := 71 / 50 * (1 / (2 * (k : ℝ))))
    (mul_nonneg (by norm_num) (spacing_pos hk).le) hwk hw hw1 hg hgw hc hε0
    (fun _ hz => pinhole_ball_disjoint _ hk hz hε)
    (fun _ hy hyc => pinholes_dense hk m n hy hyc) hA hB

/-- The same with skeletons that are trees. -/
theorem rectGrid_hasTreeSplit_pinholes_iff {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c ε : ℝ}
    (hwk : 0 < w - 71 / (50 * (k : ℝ))) (hw : 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc : w / 2 + c + 1 / 4 ≤ 2) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplit (pinholeBoard k ((m : ℤ) + 1) (n : ℤ) ε) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [← two_mul_density] at hwk hw
  exact hasTreeSplit_iff_of_dense m n (δ := 71 / 50 * (1 / (2 * (k : ℝ))))
    (mul_nonneg (by norm_num) (spacing_pos hk).le) hwk hw hw1 hg hgw hc hε0
    (fun _ hz => pinhole_ball_disjoint _ hk hz hε)
    (fun _ hy hyc => pinholes_dense hk m n hy hyc) hA hB

/-- **Small round obstacles.** The plain rectangle with a round obstacle of
radius `ro` at every pinhole of fineness `k` and clearance `c`, for any
`0 ≤ ro`, `0 ≤ c` with `ro + c ≤ 1 / (2 k)`, has a split of width `w` exactly
when the colouring of the grid graph can be completed. Here `w ≤ 1` and
`w - 71 / (50 k) > 1 / √2`. -/
theorem rectGrid_hasSplitObst_pinholes_iff {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c ro : ℝ}
    (hwk : 0 < w - 71 / (50 * (k : ℝ))) (hw : 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [← two_mul_density] at hwk hw
  have hc : w / 2 + c + 1 / 4 ≤ 2 := by
    have := spacing_le_half hk
    linarith
  exact hasSplitObst_iff_of_dense m n (δ := 71 / 50 * (1 / (2 * (k : ℝ))))
    (mul_nonneg (by norm_num) (spacing_pos hk).le) hwk hw hw1 hg hgw hc hc0 hro
    (fun _ hz => pinhole_not_mem_corridors _ hk hz)
    (fun _ hz => pinhole_ball_disjoint _ hk hz hsum)
    (fun _ hy hyc => pinholes_dense hk m n hy hyc) hA hB

/-- The same with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitObst_pinholes_iff {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c ro : ℝ}
    (hwk : 0 < w - 71 / (50 * (k : ℝ))) (hw : 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [← two_mul_density] at hwk hw
  have hc : w / 2 + c + 1 / 4 ≤ 2 := by
    have := spacing_le_half hk
    linarith
  exact hasTreeSplitObst_iff_of_dense m n (δ := 71 / 50 * (1 / (2 * (k : ℝ))))
    (mul_nonneg (by norm_num) (spacing_pos hk).le) hwk hw hw1 hg hgw hc hc0 hro
    (fun _ hz => pinhole_not_mem_corridors _ hk hz)
    (fun _ hz => pinhole_ball_disjoint _ hk hz hsum)
    (fun _ hy hyc => pinholes_dense hk m n hy hyc) hA hB

/-! ## Width 1 -/

/-- For a fineness `k ≥ 5` the width 1 is allowed. -/
theorem width_one_bounds {k : ℕ} (hk : 5 ≤ k) :
    0 < (1 : ℝ) - 71 / (50 * (k : ℝ)) ∧ 1 < 2 * ((1 : ℝ) - 71 / (50 * (k : ℝ))) ^ 2 := by
  have hK : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h : 71 / (50 * (k : ℝ)) ≤ 71 / 250 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h' : (179 / 250 : ℝ) ≤ 1 - 71 / (50 * (k : ℝ)) := by linarith
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h')]

/-- **Small round holes, width 1.** For a fineness `k ≥ 5` and round holes of
any radius `0 < ε ≤ 1 / (2 k)` around the pinholes: a split of width 1 with gap
`0 ≤ g ≤ 1` exists exactly when the colouring can be completed. -/
theorem rectGrid_hasSplit_pinholes_iff_unit {k : ℕ} (hk : 5 ≤ k) (m n : ℕ) {g c ε : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc : c ≤ 5 / 4) (hε0 : 0 < ε) (hε : ε ≤ 1 / (2 * (k : ℝ)))
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit (pinholeBoard k ((m : ℤ) + 1) (n : ℤ) ε) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasSplit_pinholes_iff (by omega) m n (width_one_bounds hk).1 (width_one_bounds hk).2
    le_rfl hg0 (by linarith) (by linarith) hε0 hε hA hB

/-- **Small round obstacles, width 1.** For a fineness `k ≥ 5`, obstacles of
radius `ro ≥ 0` at the pinholes and clearance `c ≥ 0` with `ro + c ≤ 1 / (2 k)`:
a split of width 1 with gap `0 ≤ g ≤ 1` exists exactly when the colouring can
be completed. -/
theorem rectGrid_hasSplitObst_pinholes_iff_unit {k : ℕ} (hk : 5 ≤ k) (m n : ℕ) {g c ro : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c ≤ 1 / (2 * (k : ℝ)))
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasSplitObst_pinholes_iff (by omega) m n (width_one_bounds hk).1
    (width_one_bounds hk).2 le_rfl hg0 (by linarith) hc0 hro hsum hA hB

/-- **Obstacles that are points.** The plain rectangle with a point obstacle at
every pinhole of fineness `k ≥ 5` and no clearance: the skeleton of a net of
width 1 has to keep the distance 1/2 from every point. There is a split
exactly when the colouring of the grid graph can be completed. -/
theorem rectGrid_hasSplitObst_points_iff {k : ℕ} (hk : 5 ≤ k) (m n : ℕ) {g : ℝ} (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g 0 (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) 0 ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasSplitObst_pinholes_iff_unit hk m n hg0 hg1 le_rfl le_rfl
    (by rw [add_zero]; exact (spacing_pos (by omega)).le) hA hB

/-- The same with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitObst_points_iff {k : ℕ} (hk : 5 ≤ k) (m n : ℕ) {g : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g 0 (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) 0 ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasTreeSplitObst_pinholes_iff (by omega) m n (width_one_bounds hk).1
    (width_one_bounds hk).2 le_rfl hg0 (by linarith) le_rfl le_rfl
    (by rw [add_zero]; exact (spacing_pos (by omega)).le) hA hB

/-- **Small round obstacles, for a net of any width.** The board scaled by
`s > 0`: nets of width `s`, a gap `0 ≤ g ≤ s`, and at every scaled pinhole of
fineness `k ≥ 5` an obstacle of radius `ro` with clearance `c`, where
`ro + c ≤ s / (2 k)`. -/
theorem rectGrid_hasSplitObst_pinholes_iff_any_width {k : ℕ} (hk : 5 ≤ k) (m n : ℕ)
    {s g c ro : ℝ} (hs : 0 < s) (hg0 : 0 ≤ g) (hg1 : g ≤ s) (hc : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ s / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst ((fun x : ℂ => s • x) '' discRect ((m : ℤ) + 1) (n : ℤ)) s g c (s / 4)
        (fun v => s • (rectGridEmbedding (m + 2) (n + 1)).pos 2 v) A B
        ((fun x : ℂ => s • x) '' pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hg1' : g / s ≤ 1 := (div_le_one hs).mpr hg1
  have hsum' : ro / s + c / s ≤ 1 / (2 * (k : ℝ)) := by
    rw [← add_div, div_le_iff₀ hs]
    have e : 1 / (2 * (k : ℝ)) * s = s / (2 * (k : ℝ)) := by ring
    rw [e]
    exact hsum
  have h := rectGrid_hasSplitObst_pinholes_iff_unit hk m n (g := g / s) (c := c / s)
    (ro := ro / s) (div_nonneg hg0 hs.le) hg1' (div_nonneg hc hs.le) (div_nonneg hro hs.le)
    hsum' hA hB
  have key := (hasSplitObst_smul_iff (P := discRect ((m : ℤ) + 1) (n : ℤ)) (w := 1)
    (g := g / s) (c := c / s) (r := 1 / 4) (ro := ro / s)
    (pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2) (R := A) (B := B)
    (O := pinholes k ((m : ℤ) + 1) (n : ℤ)) hs).trans h
  have e2 : s * (g / s) = g := by field_simp
  have e3 : s * (c / s) = c := by field_simp
  have e4 : s * (ro / s) = ro := by field_simp
  rw [mul_one, e2, e3, e4, show s * (1 / 4) = s / 4 by ring] at key
  exact key

/-! ## The largest width -/

/-- For every width above `1 / √2` there is a fineness that is enough. -/
theorem exists_fineness {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : 1 < 2 * w₀ ^ 2) :
    ∃ k : ℕ, 0 < k ∧ ∀ w : ℝ, w₀ ≤ w →
      0 < w - 71 / (50 * (k : ℝ)) ∧ 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2 := by
  obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < w₀ ∧ 1 < 2 * (w₀ - η) ^ 2 := by
    have h4 : (0 : ℝ) < 4 * w₀ := by linarith
    have hmul : (2 * w₀ ^ 2 - 1) / (4 * w₀) * (4 * w₀) = 2 * w₀ ^ 2 - 1 :=
      div_mul_cancel₀ _ h4.ne'
    have hpos : 0 < (2 * w₀ ^ 2 - 1) / (4 * w₀) := div_pos (by linarith) h4
    refine ⟨(2 * w₀ ^ 2 - 1) / (4 * w₀), hpos, ?_, ?_⟩
    · by_contra hcon
      have hcon := not_lt.mp hcon
      nlinarith [mul_le_mul_of_nonneg_right hcon h4.le]
    · nlinarith [mul_pos hpos hpos]
  obtain ⟨k, hk⟩ := exists_nat_gt (71 / (50 * η))
  have hk0 : (0 : ℝ) < (k : ℝ) := lt_trans (div_pos (by norm_num) (by linarith)) hk
  refine ⟨k, by exact_mod_cast hk0, fun w hw' => ?_⟩
  have hsmall : 71 / (50 * (k : ℝ)) < η := by
    rw [div_lt_iff₀ (by linarith)]
    have h := (div_lt_iff₀ (show (0 : ℝ) < 50 * η by linarith)).mp hk
    nlinarith
  have h1 : w₀ - η ≤ w - 71 / (50 * (k : ℝ)) := by linarith
  have h2 : 0 < w₀ - η := by linarith
  refine ⟨by linarith, ?_⟩
  nlinarith [mul_self_le_mul_self h2.le h1]

/-- The two statements about widths for a fineness `k` that is enough for all
widths from `min w₀ 1` on. If the colouring can be completed there is a split
of width 1 whose skeletons are trees. If it cannot, there is no split of any
width `w ≥ w₀`, with trees or without. -/
theorem width_gap_of_fineness {k : ℕ} (hk : 0 < k) {w₀ : ℝ}
    (hbound : ∀ w : ℝ, min w₀ 1 ≤ w →
      0 < w - 71 / (50 * (k : ℝ)) ∧ 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2)
    (m n : ℕ) {g c ro : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
          (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, w₀ ≤ w →
        ¬HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
          (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro) := by
  have b1 := hbound 1 (min_le_right _ _)
  have htree := rectGrid_hasTreeSplitObst_pinholes_iff hk m n b1.1 b1.2 le_rfl hg0
    (by linarith) hc0 hro hsum hA hB
  have hone := rectGrid_hasSplitObst_pinholes_iff hk m n b1.1 b1.2 le_rfl hg0 (by linarith)
    hc0 hro hsum hA hB
  refine ⟨htree.mpr, fun hno w hw' hsplit => hno ?_⟩
  rcases le_total w 1 with hw1 | hw1
  · have hb := hbound w ((min_le_left _ _).trans hw')
    exact (rectGrid_hasSplitObst_pinholes_iff hk m n hb.1 hb.2 hw1 hg0 (by linarith) hc0 hro
      hsum hA hB).mp hsplit
  · exact hone.mp (hsplit.mono_width hw1)

theorem exists_fineness_min {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : 1 < 2 * w₀ ^ 2) :
    ∃ k : ℕ, 0 < k ∧ ∀ w : ℝ, min w₀ 1 ≤ w →
      0 < w - 71 / (50 * (k : ℝ)) ∧ 1 < 2 * (w - 71 / (50 * (k : ℝ))) ^ 2 := by
  have hmin0 : 0 < min w₀ 1 := lt_min hw₀ one_pos
  have hmin : 1 < 2 * (min w₀ 1) ^ 2 := by
    rcases le_total w₀ 1 with h | h
    · rw [min_eq_left h]; exact hw
    · rw [min_eq_right h]; norm_num
  exact exists_fineness hmin0 hmin

/-- **The largest width, with small obstacles.** For every `w₀ > 1 / √2` there
is a fineness `k` such that on every board with obstacles of radius `ro ≥ 0`
at the pinholes and clearance `c ≥ 0`, `ro + c ≤ 1 / (2 k)`: if the colouring
can be completed there is a split of width 1, and if it cannot there is no
split of any width `w ≥ w₀`. The radius and the clearance may be zero. -/
theorem rectGrid_width_gap_pinholes {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : 1 < 2 * w₀ ^ 2) :
    ∃ k : ℕ, 0 < k ∧ ∀ (m n : ℕ) (g c ro : ℝ), 0 ≤ g → g ≤ 1 → 0 ≤ c → 0 ≤ ro →
      ro + c ≤ 1 / (2 * (k : ℝ)) →
      ∀ A B : Set (Fin (m + 2) × Fin (n + 1)), A.Nonempty → B.Nonempty →
        (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
          HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro) ∧
        (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, w₀ ≤ w →
          ¬HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro) := by
  obtain ⟨k, hk, hbound⟩ := exists_fineness_min hw₀ hw
  refine ⟨k, hk, fun m n g c ro hg0 hg1 hc0 hro hsum A B hA hB => ?_⟩
  obtain ⟨h1, h2⟩ := width_gap_of_fineness hk hbound m n hg0 hg1 hc0 hro hsum hA hB
  exact ⟨fun h => (h1 h).hasSplitObst, h2⟩

/-- The same with skeletons that are trees. -/
theorem rectGrid_width_gap_pinholes_tree {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : 1 < 2 * w₀ ^ 2) :
    ∃ k : ℕ, 0 < k ∧ ∀ (m n : ℕ) (g c ro : ℝ), 0 ≤ g → g ≤ 1 → 0 ≤ c → 0 ≤ ro →
      ro + c ≤ 1 / (2 * (k : ℝ)) →
      ∀ A B : Set (Fin (m + 2) × Fin (n + 1)), A.Nonempty → B.Nonempty →
        (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
          HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro) ∧
        (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, w₀ ≤ w →
          ¬HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro) := by
  obtain ⟨k, hk, hbound⟩ := exists_fineness_min hw₀ hw
  refine ⟨k, hk, fun m n g c ro hg0 hg1 hc0 hro hsum A B hA hB => ?_⟩
  obtain ⟨h1, h2⟩ := width_gap_of_fineness hk hbound m n hg0 hg1 hc0 hro hsum hA hB
  exact ⟨h1, fun hno w hw' hs => h2 hno w hw' hs.hasSplitObst⟩

/-! ## The instance is legal -/

/-- There are finitely many pinholes. -/
theorem pinholes_finite (k : ℕ) (M N : ℤ) : (pinholes k M N).Finite := by
  have : pinholes k M N ⊆
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => (⟨2 * (q.1.1 : ℝ) + 1 + (q.2.1 : ℝ) / (2 * k),
        2 * (q.1.2 : ℝ) + 1 + (q.2.2 : ℝ) / (2 * k)⟩ : ℂ)) ''
        ((Set.Ico (0 : ℤ) M ×ˢ Set.Ico (0 : ℤ) N) ×ˢ
          (Set.Ioo (-(k : ℤ)) k ×ˢ Set.Ioo (-(k : ℤ)) k)) := by
    rintro z ⟨i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
    exact ⟨((i, j), (a, b)), ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩, rfl⟩
  exact ((((Set.finite_Ico 0 M).prod (Set.finite_Ico 0 N)).prod
    ((Set.finite_Ioo _ _).prod (Set.finite_Ioo _ _))).image _).subset this

/-- The difference of two pinhole coordinates is an integer multiple of the
spacing `1 / (2 k)`. -/
theorem pinhole_coord_sub {k : ℕ} (hk : 0 < k) (i a i' a' : ℤ) :
    2 * (i : ℝ) + 1 + (a : ℝ) / (2 * k) - (2 * (i' : ℝ) + 1 + (a' : ℝ) / (2 * k)) =
      ((4 * (k : ℤ) * i + a - (4 * (k : ℤ) * i' + a') : ℤ) : ℝ) / (2 * k) := by
  have hK : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  push_cast
  field_simp
  ring

/-- Two different pinholes are at least `1 / (2 k)` apart. -/
theorem spacing_le_dist_pinholes {k : ℕ} (hk : 0 < k) {M N : ℤ} {z z' : ℂ}
    (hz : z ∈ pinholes k M N) (hz' : z' ∈ pinholes k M N) (hne : z ≠ z') :
    1 / (2 * (k : ℝ)) ≤ dist z z' := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK2 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  obtain ⟨i, j, a, b, -, -, -, -, -, -, -, -, rfl⟩ := hz
  obtain ⟨i', j', a', b', -, -, -, -, -, -, -, -, rfl⟩ := hz'
  by_cases hre : 4 * (k : ℤ) * i + a - (4 * (k : ℤ) * i' + a') = 0
  · have him : 4 * (k : ℤ) * j + b - (4 * (k : ℤ) * j' + b') ≠ 0 := by
      intro him
      apply hne
      have e1 := pinhole_coord_sub hk i a i' a'
      rw [hre, Int.cast_zero, zero_div, sub_eq_zero] at e1
      have e2 := pinhole_coord_sub hk j b j' b'
      rw [him, Int.cast_zero, zero_div, sub_eq_zero] at e2
      rw [e1, e2]
    apply le_dist_of_im
    dsimp only
    have h1 : (1 : ℝ) ≤ |((4 * (k : ℤ) * j + b - (4 * (k : ℤ) * j' + b') : ℤ) : ℝ)| := by
      have := Int.one_le_abs him
      exact_mod_cast this
    rw [pinhole_coord_sub hk, abs_div, abs_of_pos hK2]
    exact div_le_div_of_nonneg_right h1 hK2.le
  · apply le_dist_of_re
    dsimp only
    have h1 : (1 : ℝ) ≤ |((4 * (k : ℤ) * i + a - (4 * (k : ℤ) * i' + a') : ℤ) : ℝ)| := by
      have := Int.one_le_abs hre
      exact_mod_cast this
    rw [pinhole_coord_sub hk, abs_div, abs_of_pos hK2]
    exact div_le_div_of_nonneg_right h1 hK2.le

/-- Two different obstacles at pinholes are disjoint when their diameter is
below the spacing. -/
theorem pinhole_discs_disjoint {k : ℕ} (hk : 0 < k) {M N : ℤ} {z z' : ℂ}
    (hz : z ∈ pinholes k M N) (hz' : z' ∈ pinholes k M N) (hne : z ≠ z') {ro : ℝ}
    (hro : 2 * ro < 1 / (2 * (k : ℝ))) : Disjoint (closedBall z ro) (closedBall z' ro) := by
  apply closedBall_disjoint_closedBall
  have := spacing_le_dist_pinholes hk hz hz' hne
  linarith

/-- A pinhole is more than 1/2 from every lattice point. -/
theorem half_le_dist_pinhole_lattice {k : ℕ} (hk : 0 < k) {M N : ℤ} {z : ℂ}
    (hz : z ∈ pinholes k M N) (p : ℤ × ℤ) :
    1 / 2 + 1 / (2 * (k : ℝ)) ≤ dist z (latticePt 2 p) := by
  obtain ⟨i, j, a, b, -, -, -, -, ha1, ha2, -, -, rfl⟩ := hz
  obtain ⟨a1, a2⟩ := offset_bounds hk ha1 ha2
  apply le_dist_of_re
  rw [latticePt_re]
  dsimp only
  rw [le_abs]
  rcases le_or_gt p.1 i with h | h
  · left
    have h' : (p.1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
    linarith
  · right
    have h' : (i : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
    linarith

/-- An obstacle of radius `ro` at a pinhole and a pad of radius `r` at a
lattice point are disjoint when `ro + r ≤ 1/2`. -/
theorem pinhole_disc_disjoint_pad {k : ℕ} (hk : 0 < k) {M N : ℤ} {z : ℂ}
    (hz : z ∈ pinholes k M N) (p : ℤ × ℤ) {ro r : ℝ} (h : ro + r ≤ 1 / 2) :
    Disjoint (closedBall z ro) (closedBall (latticePt 2 p) r) := by
  apply closedBall_disjoint_closedBall
  have h1 := half_le_dist_pinhole_lattice hk hz p
  have h2 := spacing_pos hk
  linarith

/-- An obstacle of radius at most 1 at a pinhole lies in the rectangle. -/
theorem pinhole_disc_subset_discRect {k : ℕ} (hk : 0 < k) {M N : ℤ} {z : ℂ}
    (hz : z ∈ pinholes k M N) {ro : ℝ} (hro : ro ≤ 1) : closedBall z ro ⊆ discRect M N := by
  obtain ⟨i, j, a, b, hi0, hi1, hj0, hj1, ha1, ha2, hb1, hb2, rfl⟩ := hz
  intro x hx
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedBall hx
  obtain ⟨c1, c2⟩ := abs_le.mp h1
  obtain ⟨d1, d2⟩ := abs_le.mp h2
  dsimp only at c1 c2 d1 d2
  have i0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have i1 : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hi1
  have j0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have j1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hj1
  obtain ⟨a1, a2⟩ := offset_bounds hk ha1 ha2
  obtain ⟨b1, b2⟩ := offset_bounds hk hb1 hb2
  have hsp := spacing_pos hk
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **The pinhole instance is legal.** For obstacles at the pinholes whose
diameter is below the spacing `1 / (2 k)`, and pads of radius 1/4: there are
finitely many obstacles, every obstacle and every pad lies in the rectangle,
two obstacles are disjoint, an obstacle and a pad are disjoint, and the pads
at two different vertices are disjoint. -/
theorem legal_pinholes {k : ℕ} (hk : 0 < k) (m n : ℕ) (ro : ℝ)
    (hro : 2 * ro < 1 / (2 * (k : ℝ))) :
    (pinholes k ((m : ℤ) + 1) (n : ℤ)).Finite ∧
      (∀ z ∈ pinholes k ((m : ℤ) + 1) (n : ℤ),
        closedBall z ro ⊆ discRect ((m : ℤ) + 1) (n : ℤ)) ∧
      (∀ v : Fin (m + 2) × Fin (n + 1),
        closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4) ⊆
          discRect ((m : ℤ) + 1) (n : ℤ)) ∧
      (∀ z ∈ pinholes k ((m : ℤ) + 1) (n : ℤ),
        ∀ z' ∈ pinholes k ((m : ℤ) + 1) (n : ℤ), z ≠ z' →
          Disjoint (closedBall z ro) (closedBall z' ro)) ∧
      (∀ z ∈ pinholes k ((m : ℤ) + 1) (n : ℤ), ∀ v : Fin (m + 2) × Fin (n + 1),
        Disjoint (closedBall z ro)
          (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4))) ∧
      (∀ u v : Fin (m + 2) × Fin (n + 1), u ≠ v →
        Disjoint (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u) (1 / 4))
          (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4))) := by
  have hhalf := spacing_le_half hk
  refine ⟨pinholes_finite _ _ _, fun z hz => pinhole_disc_subset_discRect hk hz (by linarith),
    fun v => pad_subset_discRect m n v (by norm_num),
    fun z hz z' hz' hne => pinhole_discs_disjoint hk hz hz' hne hro,
    fun z hz v => pinhole_disc_disjoint_pad hk hz _ (by linarith),
    fun u v huv => (rectGridEmbedding (m + 2) (n + 1)).pads_disjoint (by norm_num)
      (by norm_num) huv⟩

/-- The board with round holes is closed. -/
theorem isClosed_pinholeBoard (k : ℕ) (M N : ℤ) (ε : ℝ) : IsClosed (pinholeBoard k M N ε) :=
  (isClosed_discRect M N).sdiff (isOpen_biUnion fun _ _ => isOpen_ball)

/-! ## Width 1 and any width, with trees -/

/-- `rectGrid_hasSplit_pinholes_iff_unit` with skeletons that are trees. -/
theorem rectGrid_hasTreeSplit_pinholes_iff_unit {k : ℕ} (hk : 5 ≤ k) (m n : ℕ) {g c ε : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc : c ≤ 5 / 4) (hε0 : 0 < ε) (hε : ε ≤ 1 / (2 * (k : ℝ)))
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplit (pinholeBoard k ((m : ℤ) + 1) (n : ℤ) ε) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasTreeSplit_pinholes_iff (by omega) m n (width_one_bounds hk).1
    (width_one_bounds hk).2 le_rfl hg0 (by linarith) (by linarith) hε0 hε hA hB

/-- `rectGrid_hasSplitObst_pinholes_iff_unit` with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitObst_pinholes_iff_unit {k : ℕ} (hk : 5 ≤ k) (m n : ℕ)
    {g c ro : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ 1 / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasTreeSplitObst_pinholes_iff (by omega) m n (width_one_bounds hk).1
    (width_one_bounds hk).2 le_rfl hg0 (by linarith) hc0 hro hsum hA hB

/-- `rectGrid_hasSplitObst_pinholes_iff_any_width` with skeletons that are trees. -/
theorem rectGrid_hasTreeSplitObst_pinholes_iff_any_width {k : ℕ} (hk : 5 ≤ k) (m n : ℕ)
    {s g c ro : ℝ} (hs : 0 < s) (hg0 : 0 ≤ g) (hg1 : g ≤ s) (hc : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c ≤ s / (2 * (k : ℝ))) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst ((fun x : ℂ => s • x) '' discRect ((m : ℤ) + 1) (n : ℤ)) s g c (s / 4)
        (fun v => s • (rectGridEmbedding (m + 2) (n + 1)).pos 2 v) A B
        ((fun x : ℂ => s • x) '' pinholes k ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hg1' : g / s ≤ 1 := (div_le_one hs).mpr hg1
  have hsum' : ro / s + c / s ≤ 1 / (2 * (k : ℝ)) := by
    rw [← add_div, div_le_iff₀ hs]
    have e : 1 / (2 * (k : ℝ)) * s = s / (2 * (k : ℝ)) := by ring
    rw [e]
    exact hsum
  have h := rectGrid_hasTreeSplitObst_pinholes_iff_unit hk m n (g := g / s) (c := c / s)
    (ro := ro / s) (div_nonneg hg0 hs.le) hg1' (div_nonneg hc hs.le) (div_nonneg hro hs.le)
    hsum' hA hB
  have key := (hasTreeSplitObst_smul_iff (P := discRect ((m : ℤ) + 1) (n : ℤ)) (w := 1)
    (g := g / s) (c := c / s) (r := 1 / 4) (ro := ro / s)
    (pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2) (R := A) (B := B)
    (O := pinholes k ((m : ℤ) + 1) (n : ℤ)) hs).trans h
  have e2 : s * (g / s) = g := by field_simp
  have e3 : s * (c / s) = c := by field_simp
  have e4 : s * (ro / s) = ro := by field_simp
  rw [mul_one, e2, e3, e4, show s * (1 / 4) = s / 4 by ring] at key
  exact key

/-! ## The number of pinholes -/

/-- Different parameters give different pinholes. -/
theorem pinhole_param_inj {k : ℕ} (hk : 0 < k) {i j a b i' j' a' b' : ℤ}
    (ha1 : -(k : ℤ) < a) (ha2 : a < k) (hb1 : -(k : ℤ) < b) (hb2 : b < k)
    (ha1' : -(k : ℤ) < a') (ha2' : a' < k) (hb1' : -(k : ℤ) < b') (hb2' : b' < k)
    (h : (⟨2 * (i : ℝ) + 1 + (a : ℝ) / (2 * k), 2 * (j : ℝ) + 1 + (b : ℝ) / (2 * k)⟩ : ℂ) =
      ⟨2 * (i' : ℝ) + 1 + (a' : ℝ) / (2 * k), 2 * (j' : ℝ) + 1 + (b' : ℝ) / (2 * k)⟩) :
    i = i' ∧ j = j' ∧ a = a' ∧ b = b' := by
  have hK : (0 : ℝ) < 2 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only at hre him
  have key : ∀ {i a i' a' : ℤ}, -(k : ℤ) < a → a < k → -(k : ℤ) < a' → a' < k →
      2 * (i : ℝ) + 1 + (a : ℝ) / (2 * k) = 2 * (i' : ℝ) + 1 + (a' : ℝ) / (2 * k) →
      i = i' ∧ a = a' := by
    intro i a i' a' h1 h2 h1' h2' he
    have e := pinhole_coord_sub hk i a i' a'
    rw [he, sub_self] at e
    have e' : ((4 * (k : ℤ) * i + a - (4 * (k : ℤ) * i' + a') : ℤ) : ℝ) = 0 := by
      have := e.symm
      rw [div_eq_zero_iff] at this
      rcases this with h0 | h0
      · exact h0
      · exact absurd h0 hK.ne'
    have e'' : 4 * (k : ℤ) * i + a - (4 * (k : ℤ) * i' + a') = 0 := by exact_mod_cast e'
    have hi : i = i' := by
      rcases lt_trichotomy i i' with hlt | heq | hgt
      · exfalso
        nlinarith [mul_nonneg hk'.le (show (0 : ℤ) ≤ i' - i - 1 by omega)]
      · exact heq
      · exfalso
        nlinarith [mul_nonneg hk'.le (show (0 : ℤ) ≤ i - i' - 1 by omega)]
    subst hi
    exact ⟨rfl, by linarith⟩
  obtain ⟨hi, ha⟩ := key ha1 ha2 ha1' ha2' hre
  obtain ⟨hj, hb⟩ := key hb1 hb2 hb1' hb2' him
  exact ⟨hi, hj, ha, hb⟩

/-- **The number of pinholes**: `(2 k - 1)²` in each of the `M · N` cells. -/
theorem pinholes_ncard {k : ℕ} (hk : 0 < k) (M N : ℕ) :
    (pinholes k (M : ℤ) (N : ℤ)).ncard = (2 * k - 1) ^ 2 * (M * N) := by
  let f : (ℤ × ℤ) × (ℤ × ℤ) → ℂ := fun q => ⟨2 * (q.1.1 : ℝ) + 1 + (q.2.1 : ℝ) / (2 * k),
        2 * (q.1.2 : ℝ) + 1 + (q.2.2 : ℝ) / (2 * k)⟩
  let S : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (Finset.Ico (0 : ℤ) M ×ˢ Finset.Ico (0 : ℤ) N) ×ˢ
      (Finset.Ioo (-(k : ℤ)) k ×ˢ Finset.Ioo (-(k : ℤ)) k)
  have himg : pinholes k (M : ℤ) (N : ℤ) = f '' (S : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    ext z
    constructor
    · rintro ⟨i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
      refine ⟨((i, j), (a, b)), ?_, rfl⟩
      simp only [S, Finset.coe_product, Finset.coe_Ico, Finset.coe_Ioo, Set.mem_prod, Set.mem_Ico,
        Set.mem_Ioo]
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
    · rintro ⟨⟨⟨i, j⟩, ⟨a, b⟩⟩, hq, rfl⟩
      simp only [S, Finset.coe_product, Finset.coe_Ico, Finset.coe_Ioo, Set.mem_prod, Set.mem_Ico,
        Set.mem_Ioo] at hq
      obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ := hq
      exact ⟨i, j, a, b, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
  have hinj : Set.InjOn f (S : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩ hq ⟨⟨i', j'⟩, ⟨a', b'⟩⟩ hq' hff
    simp only [S, Finset.coe_product, Finset.coe_Ico, Finset.coe_Ioo, Set.mem_prod, Set.mem_Ico,
      Set.mem_Ioo] at hq hq'
    obtain ⟨-, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ := hq
    obtain ⟨-, ⟨⟨h5', h6'⟩, ⟨h7', h8'⟩⟩⟩ := hq'
    obtain ⟨r1, r2, r3, r4⟩ := pinhole_param_inj hk h5 h6 h7 h8 h5' h6' h7' h8' hff
    subst r1 r2 r3 r4
    rfl
  rw [himg, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset]
  simp only [S, Finset.card_product, Int.card_Ico, Int.card_Ioo]
  have e1 : ((k : ℤ) - -(k : ℤ) - 1).toNat = 2 * k - 1 := by omega
  have e2 : ((M : ℤ) - 0).toNat = M := by omega
  have e3 : ((N : ℤ) - 0).toNat = N := by omega
  rw [e1, e2, e3]
  ring

/-! ## Both answers occur -/

/-- A square with 81 point obstacles and one pad of each net that has a split,
with trees. -/
theorem yesInstancePoints : HasTreeSplitObst (discRect 1 1) 1 0 0 (1 / 4)
    ((rectGridEmbedding 2 2).pos 2) ({(0, 0)} : Set (Fin 2 × Fin 2)) {(1, 1)}
    (pinholes 5 1 1) 0 := by
  have key := (rectGrid_hasTreeSplitObst_points_iff (k := 5) le_rfl 0 1 (g := 0) le_rfl
    (by norm_num) (A := {(0, 0)}) (B := {(1, 1)}) ⟨_, rfl⟩ ⟨_, rfl⟩).mpr
  apply key
  refine ⟨{(0, 0), (0, 1)}, {(1, 0), (1, 1)}, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    fin_cases i <;> fin_cases j <;> simp at h1 h2
  · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  · refine ⟨⟨(0, 0), by simp⟩, ?_⟩
    have hadj : (rectGrid 2 2).Adj ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (1 : Fin 2)) := by
      simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    rintro u (rfl | rfl) v (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hadj, by simp, by simp⟩
    · exact Relation.ReflTransGen.single ⟨hadj.symm, by simp, by simp⟩
    · exact Relation.ReflTransGen.refl
  · refine ⟨⟨(1, 0), by simp⟩, ?_⟩
    have hadj : (rectGrid 2 2).Adj ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) := by
      simp [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
    rintro u (rfl | rfl) v (rfl | rfl)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hadj, by simp, by simp⟩
    · exact Relation.ReflTransGen.single ⟨hadj.symm, by simp, by simp⟩
    · exact Relation.ReflTransGen.refl

/-- The same square with the pads of each net at opposite corners has no
split, with trees or without. -/
theorem noInstancePoints : ¬HasSplitObst (discRect 1 1) 1 0 0 (1 / 4)
    ((rectGridEmbedding 2 2).pos 2) ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) {(0, 1), (1, 0)}
    (pinholes 5 1 1) 0 := by
  intro h
  have h := (rectGrid_hasSplitObst_points_iff (k := 5) le_rfl 0 1 (g := 0) le_rfl (by norm_num)
    (A := {(0, 0), (1, 1)}) (B := {(0, 1), (1, 0)}) ⟨(0, 0), by simp⟩ ⟨(0, 1), by simp⟩).mp h
  obtain ⟨A', B', hA, hB, hd, -, hcA, -⟩ := h
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∉ A' := fun h =>
    Set.disjoint_left.mp hd h (hB (by simp))
  have h10 : ((1 : Fin 2), (0 : Fin 2)) ∉ A' := fun h =>
    Set.disjoint_left.mp hd h (hB (by simp))
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ A' := hA (by simp)
  have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ A' := hA (by simp)
  have hw := hcA.2 _ h00 _ h11
  have key : ∀ b, Relation.ReflTransGen
      (fun a b => (rectGrid 2 2).Adj a b ∧ a ∈ A' ∧ b ∈ A') ((0 : Fin 2), (0 : Fin 2)) b →
      b = (0, 0) := by
    intro b hb
    induction hb with
    | refl => rfl
    | @tail b c _ hbc ih =>
      subst ih
      obtain ⟨hadj, -, hc⟩ := hbc
      exfalso
      obtain ⟨i, j⟩ := c
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      fin_cases i <;> fin_cases j <;> simp at hadj
      · exact h01 hc
      · exact h10 hc
  have := key _ hw
  simp at this

end SplitPlane

#print axioms SplitPlane.rectGrid_hasSplit_pinholes_iff
#print axioms SplitPlane.rectGrid_hasTreeSplit_pinholes_iff
#print axioms SplitPlane.rectGrid_hasSplitObst_pinholes_iff
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_pinholes_iff
#print axioms SplitPlane.rectGrid_hasSplit_pinholes_iff_unit
#print axioms SplitPlane.rectGrid_hasSplitObst_pinholes_iff_unit
#print axioms SplitPlane.rectGrid_hasSplitObst_points_iff
#print axioms SplitPlane.rectGrid_hasSplitObst_pinholes_iff_any_width
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_points_iff
#print axioms SplitPlane.rectGrid_width_gap_pinholes
#print axioms SplitPlane.rectGrid_width_gap_pinholes_tree
#print axioms SplitPlane.legal_pinholes
#print axioms SplitPlane.rectGrid_hasTreeSplit_pinholes_iff_unit
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_pinholes_iff_unit
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_pinholes_iff_any_width
#print axioms SplitPlane.pinholes_ncard
#print axioms SplitPlane.yesInstancePoints
#print axioms SplitPlane.noInstancePoints
