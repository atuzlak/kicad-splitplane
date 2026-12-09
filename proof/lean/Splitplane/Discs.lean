import Mathlib
import Splitplane.GridWidth

/-!
# A rectangle with round obstacles

In the other files the copper region has holes: the squares between the
corridors. Here the copper region is a plain rectangle, and what is in the way
are closed discs: one obstacle in the middle of every cell of the grid.

* `HasSplitObst P w g c r pos R B O ro` is the split-plane problem for two nets
  with obstacles: the closed discs of radius `ro` around the points of `O`.
  Every skeleton keeps the distance `w / 2 + c` from every obstacle.
* `hasSplitObst_iff`: this is the same as the problem without obstacles in the
  region `P` minus the open discs of radius `ro + c`.
* The board: the `m × n` grid graph with vertex `(i, j)` at `(2 i, 2 j)`, the
  rectangle that reaches 1/2 beyond the outer vertices (`discRect`), and an
  obstacle at the centre `(2 i + 1, 2 j + 1)` of every cell (`discCentres`).
  With width 1 and `ro + c = 1/2`, two neighbouring obstacles leave exactly
  one net between them.

Main result, `rectGrid_hasSplitObst_iff`: for every gap `0 ≤ g ≤ 1` this board
has a split if and only if the partial two-colouring of the grid graph can be
completed with both colours connected.

The reason is again that two nets cannot share a crossing. The four obstacles
around a vertex leave a star whose arms end between two obstacles. A skeleton
that turns at the vertex crosses a diagonal of the star, and the allowed
points of a diagonal are closer than 0.45 to the vertex.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*}

/-! ## The problem with obstacles -/

/-- The instance with obstacles has a solution: a valid split in `P` whose
skeletons are finite unions of straight segments and keep the distance
`w / 2 + c` from every obstacle, the closed discs of radius `ro` around the
points of `O`. -/
def HasSplitObst (P : Set ℂ) (w g c r : ℝ) (pos : V → ℂ) (R B : Set V) (O : Set ℂ) (ro : ℝ) :
    Prop :=
  ∃ S₁ S₂, IsSplitOf P w g c r pos R B S₁ S₂ ∧ IsSegmentUnion S₁ ∧ IsSegmentUnion S₂ ∧
    ∀ x ∈ S₁ ∪ S₂, ∀ o ∈ O, ∀ y ∈ closedBall o ro, w / 2 + c ≤ dist x y

/-- Keeping `w / 2 + c` from the obstacles and `w / 2` inside `P` is the same
as keeping `w / 2` inside `P` minus the open discs of radius `ro + c`. -/
theorem ball_subset_punctured_iff {P O : Set ℂ} {x : ℂ} {w c ro : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hpos : 0 < ro + c) :
    ball x (w / 2) ⊆ P \ ⋃ o ∈ O, ball o (ro + c) ↔
      ball x (w / 2) ⊆ P ∧ ∀ o ∈ O, ∀ y ∈ closedBall o ro, w / 2 + c ≤ dist x y := by
  constructor
  · intro h
    refine ⟨h.trans sdiff_subset, fun o ho y hy => ?_⟩
    by_contra hlt
    have hlt := not_le.mp hlt
    have hxo : dist x o < (ro + c) + w / 2 := by
      have h1 := dist_triangle x y o
      have h2 := mem_closedBall.mp hy
      linarith
    obtain ⟨z, hz1, hz2⟩ := exists_dist_lt_lt (half_pos hw) hpos hxo
    have hzb : z ∈ ball x (w / 2) := by rw [mem_ball, dist_comm]; exact hz1
    exact (h hzb).2 (mem_iUnion₂.mpr ⟨o, ho, mem_ball.mpr hz2⟩)
  · rintro ⟨hP, hO⟩ z hz
    refine ⟨hP hz, fun hmem => ?_⟩
    obtain ⟨o, ho, hzo⟩ := mem_iUnion₂.mp hmem
    have hxo : dist x o < ro + (w / 2 + c) := by
      have h0 := dist_triangle x z o
      have h1 := mem_ball.mp hz
      have h2 := mem_ball.mp hzo
      rw [dist_comm] at h1
      linarith
    obtain ⟨y, hy1, hy2⟩ := exists_dist_lt_le (by linarith : 0 < w / 2 + c) hro hxo
    have := hO o ho y (mem_closedBall.mpr hy2)
    linarith

/-- **Obstacles are holes.** The problem with obstacle discs of radius `ro` in
`P` is the problem without obstacles in `P` minus the open discs of radius
`ro + c`. -/
theorem hasSplitObst_iff {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V} {O : Set ℂ}
    (hw : 0 < w) (hc : 0 ≤ c) (hro : 0 ≤ ro) (hpos : 0 < ro + c) :
    HasSplitObst P w g c r pos R B O ro ↔
      HasSplit (P \ ⋃ o ∈ O, ball o (ro + c)) w g c r pos R B := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, hO⟩
    refine ⟨S₁, S₂, ?_, h1, h2⟩
    exact
      { conn₁ := hs.conn₁
        conn₂ := hs.conn₂
        inside₁ := fun x hx => (ball_subset_punctured_iff hw hc hro hpos).mpr
          ⟨hs.inside₁ x hx, fun o ho y hy => hO x (Or.inl hx) o ho y hy⟩
        inside₂ := fun x hx => (ball_subset_punctured_iff hw hc hro hpos).mpr
          ⟨hs.inside₂ x hx, fun o ho y hy => hO x (Or.inr hx) o ho y hy⟩
        reach₁ := hs.reach₁
        reach₂ := hs.reach₂
        sep := hs.sep
        clear₁ := hs.clear₁
        clear₂ := hs.clear₂ }
  · rintro ⟨S₁, S₂, hs, h1, h2⟩
    refine ⟨S₁, S₂, ?_, h1, h2, ?_⟩
    · exact
        { conn₁ := hs.conn₁
          conn₂ := hs.conn₂
          inside₁ := fun x hx =>
            ((ball_subset_punctured_iff hw hc hro hpos).mp (hs.inside₁ x hx)).1
          inside₂ := fun x hx =>
            ((ball_subset_punctured_iff hw hc hro hpos).mp (hs.inside₂ x hx)).1
          reach₁ := hs.reach₁
          reach₂ := hs.reach₂
          sep := hs.sep
          clear₁ := hs.clear₁
          clear₂ := hs.clear₂ }
    · rintro x (hx | hx) o ho y hy
      · exact ((ball_subset_punctured_iff hw hc hro hpos).mp (hs.inside₁ x hx)).2 o ho y hy
      · exact ((ball_subset_punctured_iff hw hc hro hpos).mp (hs.inside₂ x hx)).2 o ho y hy

/-! ## The board -/

/-- The rectangle that reaches 1/2 beyond the lattice points `(0, 0)` and
`(M, N)`, drawn at `(0, 0)` and `(2 M, 2 N)`. -/
def discRect (M N : ℤ) : Set ℂ :=
  {x | -(1 / 2) ≤ x.re ∧ x.re ≤ 2 * (M : ℝ) + 1 / 2 ∧ -(1 / 2) ≤ x.im ∧
    x.im ≤ 2 * (N : ℝ) + 1 / 2}

/-- The centres of the obstacles: the middle `(2 i + 1, 2 j + 1)` of every
cell of the grid, `0 ≤ i < M`, `0 ≤ j < N`. -/
def discCentres (M N : ℤ) : Set ℂ :=
  {o | ∃ i j : ℤ, 0 ≤ i ∧ i < M ∧ 0 ≤ j ∧ j < N ∧ o = ⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩}

/-- The rectangle minus the open discs of radius 1/2 around the centres. -/
noncomputable def discBoard (M N : ℤ) : Set ℂ :=
  discRect M N \ ⋃ o ∈ discCentres M N, ball o (1 / 2)

/-- What an allowed point of the board satisfies: it is in the rectangle spanned
by the outer vertices and at least 1 from the centre of every cell. -/
structure DiscAllowed (M N : ℤ) (x : ℂ) : Prop where
  re0 : 0 ≤ x.re
  re1 : x.re ≤ 2 * (M : ℝ)
  im0 : 0 ≤ x.im
  im1 : x.im ≤ 2 * (N : ℝ)
  disc : ∀ i j : ℤ, 0 ≤ i → i < M → 0 ≤ j → j < N →
    1 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2

theorem sq_shift_lt {δ : ℝ} (h1 : -(1 / 2) < δ) (h2 : δ < 1 / 2) :
    δ ^ 2 + (0 : ℝ) ^ 2 < (1 / 2) ^ 2 := by
  nlinarith [mul_pos (by linarith : (0 : ℝ) < δ + 1 / 2) (by linarith : (0 : ℝ) < 1 / 2 - δ)]

theorem sq_shift_lt' {δ : ℝ} (h1 : -(1 / 2) < δ) (h2 : δ < 1 / 2) :
    (0 : ℝ) ^ 2 + δ ^ 2 < (1 / 2) ^ 2 := by
  nlinarith [mul_pos (by linarith : (0 : ℝ) < δ + 1 / 2) (by linarith : (0 : ℝ) < 1 / 2 - δ)]

theorem exists_mem_ball_re_lt {x : ℂ} {a : ℝ} (h : x.re < a) :
    ∃ y ∈ ball x (1 / 2), y.re < a - 1 / 2 := by
  by_cases h1 : x.re < a - 1 / 2
  · exact ⟨x, mem_ball_self (by norm_num), h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨-(1 / 2) + (a - x.re) / 2, 0⟩ : ℂ),
      add_mk_mem_ball (by norm_num) (sq_shift_lt (by linarith) (by linarith)), ?_⟩
    rw [add_mk_re]; linarith

theorem exists_mem_ball_re_gt {x : ℂ} {a : ℝ} (h : a < x.re) :
    ∃ y ∈ ball x (1 / 2), a + 1 / 2 < y.re := by
  by_cases h1 : a + 1 / 2 < x.re
  · exact ⟨x, mem_ball_self (by norm_num), h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨1 / 2 - (x.re - a) / 2, 0⟩ : ℂ),
      add_mk_mem_ball (by norm_num) (sq_shift_lt (by linarith) (by linarith)), ?_⟩
    rw [add_mk_re]; linarith

theorem exists_mem_ball_im_lt {x : ℂ} {a : ℝ} (h : x.im < a) :
    ∃ y ∈ ball x (1 / 2), y.im < a - 1 / 2 := by
  by_cases h1 : x.im < a - 1 / 2
  · exact ⟨x, mem_ball_self (by norm_num), h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨0, -(1 / 2) + (a - x.im) / 2⟩ : ℂ),
      add_mk_mem_ball (by norm_num) (sq_shift_lt' (by linarith) (by linarith)), ?_⟩
    rw [add_mk_im]; linarith

theorem exists_mem_ball_im_gt {x : ℂ} {a : ℝ} (h : a < x.im) :
    ∃ y ∈ ball x (1 / 2), a + 1 / 2 < y.im := by
  by_cases h1 : a + 1 / 2 < x.im
  · exact ⟨x, mem_ball_self (by norm_num), h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨0, 1 / 2 - (x.im - a) / 2⟩ : ℂ),
      add_mk_mem_ball (by norm_num) (sq_shift_lt' (by linarith) (by linarith)), ?_⟩
    rw [add_mk_im]; linarith

/-- An allowed point of the board: the open disc of radius 1/2 around it is in
the board. -/
theorem discAllowed_of_ball {M N : ℤ} {x : ℂ} (h : ball x (1 / 2) ⊆ discBoard M N) :
    DiscAllowed M N x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_re_lt (not_le.mp hc)
    have := (h hy).1.1
    linarith
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_re_gt (not_le.mp hc)
    have := (h hy).1.2.1
    linarith
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_im_lt (not_le.mp hc)
    have := (h hy).1.2.2.1
    linarith
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_im_gt (not_le.mp hc)
    have := (h hy).1.2.2.2
    linarith
  · intro i j hi0 hiM hj0 hjN
    by_contra hc
    have hc := not_le.mp hc
    -- the point halfway between `x` and the centre is in both discs
    have hy : x + (⟨(2 * (i : ℝ) + 1 - x.re) / 2, (2 * (j : ℝ) + 1 - x.im) / 2⟩ : ℂ) ∈
        ball x (1 / 2) := by
      apply add_mk_mem_ball (by norm_num)
      nlinarith
    have e : x + (⟨(2 * (i : ℝ) + 1 - x.re) / 2, (2 * (j : ℝ) + 1 - x.im) / 2⟩ : ℂ) =
        (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ) +
          ⟨(x.re - (2 * (i : ℝ) + 1)) / 2, (x.im - (2 * (j : ℝ) + 1)) / 2⟩ := by
      apply Complex.ext
      · change x.re + (2 * (i : ℝ) + 1 - x.re) / 2 =
          2 * (i : ℝ) + 1 + (x.re - (2 * (i : ℝ) + 1)) / 2
        ring
      · change x.im + (2 * (j : ℝ) + 1 - x.im) / 2 =
          2 * (j : ℝ) + 1 + (x.im - (2 * (j : ℝ) + 1)) / 2
        ring
    have hy2 : x + (⟨(2 * (i : ℝ) + 1 - x.re) / 2, (2 * (j : ℝ) + 1 - x.im) / 2⟩ : ℂ) ∈
        ball (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ) (1 / 2) := by
      rw [e]
      apply add_mk_mem_ball (by norm_num)
      nlinarith
    exact (h hy).2 (mem_iUnion₂.mpr ⟨_, ⟨i, j, hi0, hiM, hj0, hjN, rfl⟩, hy2⟩)

/-! ## Where allowed points are -/

/-- The corridor of a grid edge is copper: a point within 1/2 of the edge is
in the board. -/
theorem disc_lower {M N : ℤ} {a b : ℤ × ℤ} (hab : UnitStep a b)
    (ha : 0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) (hb : 0 ≤ b.1 ∧ b.1 ≤ M ∧ 0 ≤ b.2 ∧ b.2 ≤ N)
    {p x : ℂ} (hp : p ∈ segment ℝ (latticePt 2 a) (latticePt 2 b)) (hxp : dist x p ≤ 1 / 2) :
    x ∈ discBoard M N := by
  obtain ⟨θ, h0, h1, pre, pim⟩ := mem_segment_latticePt hp
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  have ra1 : (0 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast a1
  have ra2 : (a.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast a2
  have ra3 : (0 : ℝ) ≤ (a.2 : ℝ) := by exact_mod_cast a3
  have ra4 : (a.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast a4
  have rb1 : (0 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast b1
  have rb2 : (b.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast b2
  have rb3 : (0 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast b3
  have rb4 : (b.2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast b4
  have hθ : 0 ≤ 1 - θ := by linarith
  have hxp' : ‖x - p‖ ≤ 1 / 2 := by rw [← Complex.dist_eq]; exact hxp
  have h1' := Complex.abs_re_le_norm (x - p)
  have h2' := Complex.abs_im_le_norm (x - p)
  rw [Complex.sub_re] at h1'
  rw [Complex.sub_im] at h2'
  obtain ⟨r1, r2⟩ := abs_le.mp (h1'.trans hxp')
  obtain ⟨i1, i2⟩ := abs_le.mp (h2'.trans hxp')
  have pr0 : 0 ≤ p.re := by
    rw [pre]; nlinarith [mul_nonneg h0 rb1, mul_nonneg hθ ra1]
  have pr1 : p.re ≤ 2 * (M : ℝ) := by
    rw [pre]; nlinarith [mul_nonneg h0 (sub_nonneg.mpr rb2), mul_nonneg hθ (sub_nonneg.mpr ra2)]
  have pi0 : 0 ≤ p.im := by
    rw [pim]; nlinarith [mul_nonneg h0 rb3, mul_nonneg hθ ra3]
  have pi1 : p.im ≤ 2 * (N : ℝ) := by
    rw [pim]; nlinarith [mul_nonneg h0 (sub_nonneg.mpr rb4), mul_nonneg hθ (sub_nonneg.mpr ra4)]
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun hmem => ?_⟩
  obtain ⟨o, ⟨i, j, -, -, -, -, rfl⟩, hxo⟩ := mem_iUnion₂.mp hmem
  have hxo' := mem_ball.mp hxo
  -- `p` is on a lattice line, so it is at least 1 from the centre of a cell
  have hpo : 1 ≤ dist p (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ) := by
    rcases hab with ⟨h, -⟩ | ⟨h, -⟩
    · have e1 : ((b.1 : ℤ) : ℝ) = (a.1 : ℝ) := by exact_mod_cast h.symm
      have hre : p.re = 2 * (a.1 : ℝ) := by rw [pre, e1]; ring
      apply le_dist_of_re
      change (1 : ℝ) ≤ |p.re - (2 * (i : ℝ) + 1)|
      rw [hre]
      have hodd : (1 : ℤ) ≤ |2 * a.1 - (2 * i + 1)| := Int.one_le_abs (by omega)
      exact_mod_cast hodd
    · have e1 : ((b.2 : ℤ) : ℝ) = (a.2 : ℝ) := by exact_mod_cast h.symm
      have him : p.im = 2 * (a.2 : ℝ) := by rw [pim, e1]; ring
      apply le_dist_of_im
      change (1 : ℝ) ≤ |p.im - (2 * (j : ℝ) + 1)|
      rw [him]
      have hodd : (1 : ℤ) ≤ |2 * a.2 - (2 * j + 1)| := Int.one_le_abs (by omega)
      exact_mod_cast hodd
  have htri := dist_triangle p x (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ)
  rw [dist_comm p x] at htri
  linarith

/-- An allowed point in the diamond of a horizontal grid edge is within 3/10
of the edge: farther from it, an obstacle above or below is too close. -/
theorem disc_tube_h {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {a : ℤ × ℤ}
    (ha : 0 ≤ a.1 ∧ a.1 + 1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) (hx : x ∈ diamond 2 a (a.1 + 1, a.2)) :
    x ∈ tube (3 / 10) (latticePt 2 a) (latticePt 2 (a.1 + 1, a.2)) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have ht : |x.im - 2 * (a.2 : ℝ)| ≤ 3 / 10 := by
    rw [abs_le]
    constructor
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hj : 0 ≤ a.2 - 1
      · have hdisc := h.disc a.1 (a.2 - 1) a1 (by omega) hj (by omega)
        push_cast at hdisc
        have hs : (x.re - (2 * (a.1 : ℝ) + 1)) ^ 2 ≤ (1 + (x.im - 2 * (a.2 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.im - 2 * (a.2 : ℝ)) - 3 / 10)
          (by linarith : (0 : ℝ) < 17 / 10 + (x.im - 2 * (a.2 : ℝ)))]
      · have e0 : (a.2 : ℝ) = 0 := by exact_mod_cast (by omega : a.2 = 0)
        have := h.im0
        linarith
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hj : a.2 < N
      · have hdisc := h.disc a.1 a.2 a1 (by omega) a3 hj
        have hs : (x.re - (2 * (a.1 : ℝ) + 1)) ^ 2 ≤ (1 - (x.im - 2 * (a.2 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.im - 2 * (a.2 : ℝ)) - 3 / 10)
          (by linarith : (0 : ℝ) < 17 / 10 - (x.im - 2 * (a.2 : ℝ)))]
      · have e0 : (a.2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : a.2 = N)
        have := h.im1
        linarith
  have hle : (2 : ℝ) * (a.1 : ℝ) ≤ 2 * (((a.1 + 1, a.2) : ℤ × ℤ).1 : ℝ) := by
    push_cast; linarith
  apply mem_tube_of_im
  · rfl
  · rw [latticePt_re, latticePt_re, uIcc_of_le hle]
    exact ⟨by linarith, by push_cast; linarith⟩
  · rw [latticePt_im]; exact ht

/-- The same for a vertical grid edge. -/
theorem disc_tube_v {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {a : ℤ × ℤ}
    (ha : 0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 + 1 ≤ N) (hx : x ∈ diamond 2 a (a.1, a.2 + 1)) :
    x ∈ tube (3 / 10) (latticePt 2 a) (latticePt 2 (a.1, a.2 + 1)) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have ht : |x.re - 2 * (a.1 : ℝ)| ≤ 3 / 10 := by
    rw [abs_le]
    constructor
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hi : 0 ≤ a.1 - 1
      · have hdisc := h.disc (a.1 - 1) a.2 hi (by omega) a3 (by omega)
        push_cast at hdisc
        have hs : (x.im - (2 * (a.2 : ℝ) + 1)) ^ 2 ≤ (1 + (x.re - 2 * (a.1 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.re - 2 * (a.1 : ℝ)) - 3 / 10)
          (by linarith : (0 : ℝ) < 17 / 10 + (x.re - 2 * (a.1 : ℝ)))]
      · have e0 : (a.1 : ℝ) = 0 := by exact_mod_cast (by omega : a.1 = 0)
        have := h.re0
        linarith
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hi : a.1 < M
      · have hdisc := h.disc a.1 a.2 a1 hi a3 (by omega)
        have hs : (x.im - (2 * (a.2 : ℝ) + 1)) ^ 2 ≤ (1 - (x.re - 2 * (a.1 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.re - 2 * (a.1 : ℝ)) - 3 / 10)
          (by linarith : (0 : ℝ) < 17 / 10 - (x.re - 2 * (a.1 : ℝ)))]
      · have e0 : (a.1 : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : a.1 = M)
        have := h.re1
        linarith
  have hle : (2 : ℝ) * (a.2 : ℝ) ≤ 2 * (((a.1, a.2 + 1) : ℤ × ℤ).2 : ℝ) := by
    push_cast; linarith
  apply mem_tube_of_re
  · rfl
  · rw [latticePt_im, latticePt_im, uIcc_of_le hle]
    exact ⟨by linarith, by push_cast; linarith⟩
  · rw [latticePt_re]; exact ht

/-- An allowed point in the diamond of a grid edge is within 3/10 of the edge. -/
theorem disc_tube {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {a b : ℤ × ℤ} (hab : UnitStep a b)
    (ha : 0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) (hb : 0 ≤ b.1 ∧ b.1 ≤ M ∧ 0 ≤ b.2 ∧ b.2 ≤ N)
    (hx : x ∈ diamond 2 a b) : x ∈ tube (3 / 10) (latticePt 2 a) (latticePt 2 b) := by
  rcases hab with ⟨h1, hs | hs⟩ | ⟨h1, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h1.symm hs
    exact disc_tube_v h ⟨ha.1, ha.2.1, ha.2.2.1, hb.2.2.2⟩ hx
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h1 hs
    rw [diamond_symm] at hx
    rw [tube_symm]
    exact disc_tube_v h ⟨hb.1, hb.2.1, hb.2.2.1, ha.2.2.2⟩ hx
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h1.symm
    exact disc_tube_h h ⟨ha.1, hb.2.1, ha.2.2.1, ha.2.2.2⟩ hx
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h1
    rw [diamond_symm] at hx
    rw [tube_symm]
    exact disc_tube_h h ⟨hb.1, ha.2.1, hb.2.2.1, hb.2.2.2⟩ hx

/-- An allowed point on a diagonal through a vertex is closer than 9/20 to it:
farther out, the obstacle in that direction is closer than allowed, or the
point is outside the rectangle. -/
theorem disc_corner {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {p : ℤ × ℤ}
    (hp : 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N)
    (hd : x.re - 2 * (p.1 : ℝ) = x.im - 2 * (p.2 : ℝ) ∨
      x.re - 2 * (p.1 : ℝ) = -(x.im - 2 * (p.2 : ℝ)))
    (hs1 : -1 ≤ x.re - 2 * (p.1 : ℝ)) (hs2 : x.re - 2 * (p.1 : ℝ) ≤ 1) :
    (x.re - 2 * (p.1 : ℝ)) ^ 2 + (x.im - 2 * (p.2 : ℝ)) ^ 2 < (9 / 20) ^ 2 := by
  obtain ⟨p1, p2, p3, p4⟩ := hp
  have hre0 := h.re0
  have hre1 := h.re1
  have him0 := h.im0
  have him1 := h.im1
  have key : -(3 / 10) ≤ x.re - 2 * (p.1 : ℝ) ∧ x.re - 2 * (p.1 : ℝ) ≤ 3 / 10 := by
    constructor
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hi : 0 ≤ p.1 - 1
      · rcases hd with hd | hd
        · by_cases hj : 0 ≤ p.2 - 1
          · have hdisc := h.disc (p.1 - 1) (p.2 - 1) hi (by omega) hj (by omega)
            push_cast at hdisc
            have e : (x.re - 2 * (p.1 : ℝ) + 1) ^ 2 = (x.im - 2 * (p.2 : ℝ) + 1) ^ 2 := by
              rw [hd]
            nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.re - 2 * (p.1 : ℝ)) - 3 / 10)
              (by linarith : (0 : ℝ) < 17 / 10 + (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = 0 := by exact_mod_cast (by omega : p.2 = 0)
            linarith
        · by_cases hj : p.2 < N
          · have hdisc := h.disc (p.1 - 1) p.2 hi (by omega) p3 hj
            push_cast at hdisc
            have e : (x.re - 2 * (p.1 : ℝ) + 1) ^ 2 = (-(x.im - 2 * (p.2 : ℝ)) + 1) ^ 2 := by
              rw [hd]
            nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.re - 2 * (p.1 : ℝ)) - 3 / 10)
              (by linarith : (0 : ℝ) < 17 / 10 + (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : p.2 = N)
            linarith
      · have e0 : (p.1 : ℝ) = 0 := by exact_mod_cast (by omega : p.1 = 0)
        linarith
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hi : p.1 < M
      · rcases hd with hd | hd
        · by_cases hj : p.2 < N
          · have hdisc := h.disc p.1 p.2 p1 hi p3 hj
            have e : (x.re - 2 * (p.1 : ℝ) - 1) ^ 2 = (x.im - 2 * (p.2 : ℝ) - 1) ^ 2 := by
              rw [hd]
            nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.re - 2 * (p.1 : ℝ)) - 3 / 10)
              (by linarith : (0 : ℝ) < 17 / 10 - (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : p.2 = N)
            linarith
        · by_cases hj : 0 ≤ p.2 - 1
          · have hdisc := h.disc p.1 (p.2 - 1) p1 hi hj (by omega)
            push_cast at hdisc
            have e : (x.re - 2 * (p.1 : ℝ) - 1) ^ 2 = (-(x.im - 2 * (p.2 : ℝ)) - 1) ^ 2 := by
              rw [hd]
            nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.re - 2 * (p.1 : ℝ)) - 3 / 10)
              (by linarith : (0 : ℝ) < 17 / 10 - (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = 0 := by exact_mod_cast (by omega : p.2 = 0)
            linarith
      · have e0 : (p.1 : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : p.1 = M)
        linarith
  have e0 : (x.im - 2 * (p.2 : ℝ)) ^ 2 = (x.re - 2 * (p.1 : ℝ)) ^ 2 := by
    rcases hd with hd | hd
    · rw [hd]
    · rw [hd]; ring
  have hsq : (x.re - 2 * (p.1 : ℝ)) ^ 2 ≤ (3 / 10) ^ 2 := sq_le_sq' key.1 key.2
  rw [e0]
  linarith

/-- An allowed point in the diamond of the lattice edge to the right of `a`:
either the edge is a grid edge, or the point is a vertex. -/
theorem range_of_diamond_h {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {a : ℤ × ℤ}
    (hx : x ∈ diamond 2 a (a.1 + 1, a.2)) :
    (0 ≤ a.1 ∧ a.1 + 1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) ∨
      ∃ p : ℤ × ℤ, x = latticePt 2 p ∧ 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  have hre0 := h.re0
  have hre1 := h.re1
  have him0 := h.im0
  have him1 := h.im1
  have c1 : (-1 : ℤ) < a.2 := by
    have : (-1 : ℝ) < (a.2 : ℝ) := by linarith
    exact_mod_cast this
  have c2 : a.2 < N + 1 := by
    have : (a.2 : ℝ) < (N : ℝ) + 1 := by linarith
    exact_mod_cast this
  have c3 : (-1 : ℤ) ≤ a.1 := by
    have : (-1 : ℝ) ≤ (a.1 : ℝ) := by linarith
    exact_mod_cast this
  have c4 : a.1 ≤ M := by
    have : (a.1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have c5 : (0 : ℤ) ≤ M := by
    have : (0 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  by_cases hA : 0 ≤ a.1
  · by_cases hB : a.1 + 1 ≤ M
    · exact Or.inl ⟨hA, hB, by omega, by omega⟩
    · right
      have e0 : (a.1 : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : a.1 = M)
      refine ⟨a, ?_, hA, c4, by omega, by omega⟩
      apply Complex.ext
      · rw [latticePt_re]; linarith
      · rw [latticePt_im]; linarith
  · right
    have e0 : (a.1 : ℝ) = -1 := by exact_mod_cast (by omega : a.1 = -1)
    refine ⟨(a.1 + 1, a.2), ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩
    apply Complex.ext
    · rw [latticePt_re]; push_cast; linarith
    · rw [latticePt_im]; linarith

/-- The same for the lattice edge above `a`. -/
theorem range_of_diamond_v {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {a : ℤ × ℤ}
    (hx : x ∈ diamond 2 a (a.1, a.2 + 1)) :
    (0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 + 1 ≤ N) ∨
      ∃ p : ℤ × ℤ, x = latticePt 2 p ∧ 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  have hre0 := h.re0
  have hre1 := h.re1
  have him0 := h.im0
  have him1 := h.im1
  have c1 : (-1 : ℤ) < a.1 := by
    have : (-1 : ℝ) < (a.1 : ℝ) := by linarith
    exact_mod_cast this
  have c2 : a.1 < M + 1 := by
    have : (a.1 : ℝ) < (M : ℝ) + 1 := by linarith
    exact_mod_cast this
  have c3 : (-1 : ℤ) ≤ a.2 := by
    have : (-1 : ℝ) ≤ (a.2 : ℝ) := by linarith
    exact_mod_cast this
  have c4 : a.2 ≤ N := by
    have : (a.2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have c5 : (0 : ℤ) ≤ N := by
    have : (0 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  by_cases hA : 0 ≤ a.2
  · by_cases hB : a.2 + 1 ≤ N
    · exact Or.inl ⟨by omega, by omega, hA, hB⟩
    · right
      have e0 : (a.2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : a.2 = N)
      refine ⟨a, ?_, by omega, by omega, hA, c4⟩
      apply Complex.ext
      · rw [latticePt_re]; linarith
      · rw [latticePt_im]; linarith
  · right
    have e0 : (a.2 : ℝ) = -1 := by exact_mod_cast (by omega : a.2 = -1)
    refine ⟨(a.1, a.2 + 1), ?_, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩
    apply Complex.ext
    · rw [latticePt_re]; linarith
    · rw [latticePt_im]; push_cast; linarith

/-- An allowed point in the diamond of a lattice edge: either both ends of the
edge are in the grid, or the point is a vertex of the grid. -/
theorem range_of_diamond {M N : ℤ} {x : ℂ} (h : DiscAllowed M N x) {a b : ℤ × ℤ}
    (hab : UnitStep a b) (hx : x ∈ diamond 2 a b) :
    ((0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) ∧ (0 ≤ b.1 ∧ b.1 ≤ M ∧ 0 ≤ b.2 ∧ b.2 ≤ N)) ∨
      ∃ p : ℤ × ℤ, x = latticePt 2 p ∧ 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N := by
  rcases hab with ⟨h1, hs | hs⟩ | ⟨h1, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h1.symm hs
    rcases range_of_diamond_v h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨r1, r2, r3, by omega⟩, ⟨r1, r2, by dsimp only; omega, r4⟩⟩
    · exact Or.inr hp
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h1 hs
    rw [diamond_symm] at hx
    rcases range_of_diamond_v h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨r1, r2, by dsimp only; omega, r4⟩, ⟨r1, r2, r3, by omega⟩⟩
    · exact Or.inr hp
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h1.symm
    rcases range_of_diamond_h h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨r1, by omega, r3, r4⟩, ⟨by dsimp only; omega, r2, r3, r4⟩⟩
    · exact Or.inr hp
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h1
    rw [diamond_symm] at hx
    rcases range_of_diamond_h h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨by dsimp only; omega, r2, r3, r4⟩, ⟨r1, by omega, r3, r4⟩⟩
    · exact Or.inr hp

/-! ## The grid graph -/

theorem rectGrid_range (m n : ℕ) (v : Fin (m + 2) × Fin (n + 1)) :
    0 ≤ ((rectGridEmbedding (m + 2) (n + 1)).coord v).1 ∧
      ((rectGridEmbedding (m + 2) (n + 1)).coord v).1 ≤ (m : ℤ) + 1 ∧
      0 ≤ ((rectGridEmbedding (m + 2) (n + 1)).coord v).2 ∧
      ((rectGridEmbedding (m + 2) (n + 1)).coord v).2 ≤ (n : ℤ) := by
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  change (0 : ℤ) ≤ (v.1.val : ℤ) ∧ (v.1.val : ℤ) ≤ (m : ℤ) + 1 ∧ (0 : ℤ) ≤ (v.2.val : ℤ) ∧
    (v.2.val : ℤ) ≤ (n : ℤ)
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem rectGrid_exists_vertex (m n : ℕ) {p : ℤ × ℤ} (hp : 0 ≤ p.1 ∧ p.1 ≤ (m : ℤ) + 1 ∧
    0 ≤ p.2 ∧ p.2 ≤ (n : ℤ)) :
    ∃ v : Fin (m + 2) × Fin (n + 1), (rectGridEmbedding (m + 2) (n + 1)).coord v = p :=
  ⟨(⟨p.1.toNat, by omega⟩, ⟨p.2.toNat, by omega⟩),
    Prod.ext (Int.toNat_of_nonneg hp.1) (Int.toNat_of_nonneg hp.2.2.1)⟩

theorem rectGrid_adj_of_unitStep (m n : ℕ) {u v : Fin m × Fin n}
    (h : UnitStep ((rectGridEmbedding m n).coord u) ((rectGridEmbedding m n).coord v)) :
    (rectGrid m n).Adj u v := by
  have h' : UnitStep ((u.1.val : ℤ), (u.2.val : ℤ)) ((v.1.val : ℤ), (v.2.val : ℤ)) := h
  unfold UnitStep at h'
  dsimp only at h'
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj]
  rcases h' with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inr ⟨Or.inl (by omega), Fin.ext (by omega)⟩
  · exact Or.inr ⟨Or.inr (by omega), Fin.ext (by omega)⟩
  · exact Or.inl ⟨Or.inl (by omega), Fin.ext (by omega)⟩
  · exact Or.inl ⟨Or.inr (by omega), Fin.ext (by omega)⟩

theorem rectGrid_preconnected (m n : ℕ) : (rectGrid (m + 2) (n + 1)).Preconnected :=
  ((SimpleGraph.connected_pathGraph_add_one _).boxProd
    (SimpleGraph.connected_pathGraph_add_one _)).preconnected

/-- Every allowed point of the board is within 9/20 of a vertex or in the
diamond of an edge of the grid graph. -/
theorem disc_cover (m n : ℕ) {x : ℂ} (h : DiscAllowed ((m : ℤ) + 1) (n : ℤ) x) :
    (∃ v, dist x ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) ≤ 9 / 20) ∨
      ∃ u v, (rectGrid (m + 2) (n + 1)).Adj u v ∧
        x ∈ diamond 2 ((rectGridEmbedding (m + 2) (n + 1)).coord u)
          ((rectGridEmbedding (m + 2) (n + 1)).coord v) := by
  obtain ⟨a, b, hab, hxd⟩ := exists_diamond (by norm_num : (0 : ℝ) < 2) x
  rcases range_of_diamond h hab hxd with ⟨ha, hb⟩ | ⟨p, hp, hpr⟩
  · obtain ⟨u, hu⟩ := rectGrid_exists_vertex m n ha
    obtain ⟨v, hv⟩ := rectGrid_exists_vertex m n hb
    refine Or.inr ⟨u, v, rectGrid_adj_of_unitStep _ _ ?_, ?_⟩
    · rw [hu, hv]; exact hab
    · rw [hu, hv]; exact hxd
  · obtain ⟨v, hv⟩ := rectGrid_exists_vertex m n hpr
    refine Or.inl ⟨v, ?_⟩
    change dist x (latticePt 2 ((rectGridEmbedding (m + 2) (n + 1)).coord v)) ≤ 9 / 20
    rw [hv, hp, dist_self]
    norm_num

/-! ## The layout and the theorems -/

/-- The layout of the board with round obstacles: the cell of an edge is its
diamond, the rooms have radius 9/20. -/
noncomputable def discLayout (m n : ℕ) {g c : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc : c ≤ 5 / 4) :
    Layout (rectGrid (m + 2) (n + 1)) ℂ where
  pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2
  P := discBoard ((m : ℤ) + 1) (n : ℤ)
  cell := fun u v => diamond 2 ((rectGridEmbedding (m + 2) (n + 1)).coord u)
    ((rectGridEmbedding (m + 2) (n + 1)).coord v)
  w := 1
  g := g
  c := c
  h := 3 / 10
  ρ := 9 / 20
  r := 1 / 4
  D := 2
  hw := by norm_num
  hh := by norm_num
  hr0 := by norm_num
  hrρ := by norm_num
  hρg := by linarith
  hD1 := by linarith
  hD2 := by norm_num
  hD3 := by norm_num
  hD5 := by linarith
  nbr := exists_adj_of_preconnected (rectGrid_preconnected m n)
  far_vv := fun u v huv => lattice_far_vv (by norm_num)
    (fun h => huv ((rectGridEmbedding (m + 2) (n + 1)).inj h))
  far_ve := fun t u v huv htu htv q hq =>
    lattice_far_ve (by norm_num) ((rectGridEmbedding (m + 2) (n + 1)).step u v huv)
      (fun h => htu ((rectGridEmbedding (m + 2) (n + 1)).inj h))
      (fun h => htv ((rectGridEmbedding (m + 2) (n + 1)).inj h)) hq
  far_ee := fun u v u' v' huv huv' h1 h2 h3 h4 p hp q hq =>
    lattice_far_ee (by norm_num) ((rectGridEmbedding (m + 2) (n + 1)).step u v huv)
      ((rectGridEmbedding (m + 2) (n + 1)).step u' v' huv')
      (fun h => h1 ((rectGridEmbedding (m + 2) (n + 1)).inj h))
      (fun h => h2 ((rectGridEmbedding (m + 2) (n + 1)).inj h))
      (fun h => h3 ((rectGridEmbedding (m + 2) (n + 1)).inj h))
      (fun h => h4 ((rectGridEmbedding (m + 2) (n + 1)).inj h)) hp hq
  lower := by
    intro u v huv x hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact disc_lower ((rectGridEmbedding (m + 2) (n + 1)).step u v huv) (rectGrid_range m n u)
      (rectGrid_range m n v) hp hxp
  cell_closed := fun _ _ => isClosed_diamond _ _ _
  cell_symm := fun _ _ => diamond_symm _ _ _
  cell_tube := fun u v huv x hx hxc =>
    disc_tube (discAllowed_of_ball hx) ((rectGridEmbedding (m + 2) (n + 1)).step u v huv)
      (rectGrid_range m n u) (rectGrid_range m n v) hxc
  cover := fun x hx => disc_cover m n (discAllowed_of_ball hx)
  corner := fun v a b hva hvb hab x hx hxa hxb => by
    obtain ⟨k1, k2, k3⟩ := diag_of_two_diamonds
      ((rectGridEmbedding (m + 2) (n + 1)).step v a hva)
      ((rectGridEmbedding (m + 2) (n + 1)).step v b hvb)
      (fun h => hab ((rectGridEmbedding (m + 2) (n + 1)).inj h)) hxa hxb
    have hsq := disc_corner (discAllowed_of_ball hx) (rectGrid_range m n v) k1 (by linarith)
      (by linarith)
    apply lt_of_sq_lt_sq_of_pos (by norm_num)
    change dist x (latticePt 2 ((rectGridEmbedding (m + 2) (n + 1)).coord v)) ^ 2 < (9 / 20) ^ 2
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      latticePt_re, latticePt_im]
    nlinarith

/-- The board as a region with holes: the rectangle minus the open discs of
radius 1/2 around the centres of the cells. -/
theorem discBoard_hasSplit_iff (m n : ℕ) {g c : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc : c ≤ 5 / 4)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit (discBoard ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [partitionCompletion_iff (rectGrid_preconnected m n)]
  exact (discLayout m n hg0 hg1 hc).hasSplit_iff hA hB

/-- **A rectangle with round obstacles.** Take the `m × n` grid graph
(`m ≥ 2`, `n ≥ 1`) with vertex `(i, j)` at `(2 i, 2 j)`. The copper region is
the rectangle that reaches 1/2 beyond the outer vertices; it has no holes. In
the middle of every cell there is an obstacle, a closed disc of radius `ro`,
and the clearance is `c`, with `ro + c = 1/2` (for example `ro = 1/2`,
`c = 0`). Pads of radius 1/4 are at the terminal vertices, the width is 1 and
the gap is any `0 ≤ g ≤ 1`.

Then the board has a split if and only if the partial two-colouring `A`, `B`
of the grid graph can be completed with both colours connected. -/
theorem rectGrid_hasSplitObst_iff (m n : ℕ) {g c ro : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
        (discCentres ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasSplitObst_iff (by norm_num) hc hro (by linarith), hsum]
  exact discBoard_hasSplit_iff m n hg0 hg1 (by linarith) hA hB

end SplitPlane

#print axioms SplitPlane.hasSplitObst_iff
#print axioms SplitPlane.rectGrid_hasSplitObst_iff
