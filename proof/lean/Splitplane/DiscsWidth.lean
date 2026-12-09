import Mathlib
import Splitplane.Discs

/-!
# Round obstacles: nets narrower than the opening between two obstacles

In `Discs.lean` a net of width 1 fits exactly between two neighbouring
obstacles. Here the nets may be narrower: any width `w` with
`93/100 ≤ w ≤ 1`, with the same obstacles (`ro + c = 1/2`).

* `rectGrid_hasSplitObst_iff_of_width`: the board has a split of width `w` if
  and only if the partial two-colouring of the grid graph can be completed
  with both colours connected.
* `rectGrid_width_gap_obst`: if the colouring can be completed there is a
  split of width 1; if it cannot, there is no split of any width `≥ 93/100`.

All the geometry is done for the smallest width 93/100: a point whose open
disc of radius `w / 2` is in the board also has its open disc of radius
93/200 in the board. Such a point is at least 193/200 from the centre of
every cell and at most 7/200 outside the rectangle spanned by the outer
vertices. On a diagonal through a vertex this leaves only points closer than
0.45 to the vertex, and two points that close to one vertex are less than
`w` apart.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*}

/-! ## Narrower nets with the same skeletons -/

theorem HasSplitObst.mono_width {P : Set ℂ} {w w' g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} (h : HasSplitObst P w' g c r pos R B O ro) (hw : w ≤ w') :
    HasSplitObst P w g c r pos R B O ro := by
  obtain ⟨S₁, S₂, hs, h1, h2, hO⟩ := h
  refine ⟨S₁, S₂, hs.mono_width hw, h1, h2, fun x hx o ho y hy => ?_⟩
  have := hO x hx o ho y hy
  linarith

/-! ## Allowed points for width 93/100 -/

/-- What a point satisfies whose open disc of radius 93/200 is in the board. -/
structure DiscAllowedS (M N : ℤ) (x : ℂ) : Prop where
  re0 : -(7 / 200) ≤ x.re
  re1 : x.re ≤ 2 * (M : ℝ) + 7 / 200
  im0 : -(7 / 200) ≤ x.im
  im1 : x.im ≤ 2 * (N : ℝ) + 7 / 200
  disc : ∀ i j : ℤ, 0 ≤ i → i < M → 0 ≤ j → j < N →
    (193 / 200) ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2

theorem sq_shift_lt_of {δ ρ : ℝ} (h1 : -ρ < δ) (h2 : δ < ρ) : δ ^ 2 + (0 : ℝ) ^ 2 < ρ ^ 2 := by
  nlinarith [mul_pos (by linarith : (0 : ℝ) < δ + ρ) (by linarith : (0 : ℝ) < ρ - δ)]

theorem sq_shift_lt_of' {δ ρ : ℝ} (h1 : -ρ < δ) (h2 : δ < ρ) : (0 : ℝ) ^ 2 + δ ^ 2 < ρ ^ 2 := by
  nlinarith [mul_pos (by linarith : (0 : ℝ) < δ + ρ) (by linarith : (0 : ℝ) < ρ - δ)]

theorem exists_mem_ball_re_lt_of {x : ℂ} {a ρ : ℝ} (hρ : 0 < ρ) (h : x.re < a) :
    ∃ y ∈ ball x ρ, y.re < a - ρ := by
  by_cases h1 : x.re < a - ρ
  · exact ⟨x, mem_ball_self hρ, h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨-ρ + (a - x.re) / 2, 0⟩ : ℂ),
      add_mk_mem_ball hρ (sq_shift_lt_of (by linarith) (by linarith)), ?_⟩
    rw [add_mk_re]; linarith

theorem exists_mem_ball_re_gt_of {x : ℂ} {a ρ : ℝ} (hρ : 0 < ρ) (h : a < x.re) :
    ∃ y ∈ ball x ρ, a + ρ < y.re := by
  by_cases h1 : a + ρ < x.re
  · exact ⟨x, mem_ball_self hρ, h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨ρ - (x.re - a) / 2, 0⟩ : ℂ),
      add_mk_mem_ball hρ (sq_shift_lt_of (by linarith) (by linarith)), ?_⟩
    rw [add_mk_re]; linarith

theorem exists_mem_ball_im_lt_of {x : ℂ} {a ρ : ℝ} (hρ : 0 < ρ) (h : x.im < a) :
    ∃ y ∈ ball x ρ, y.im < a - ρ := by
  by_cases h1 : x.im < a - ρ
  · exact ⟨x, mem_ball_self hρ, h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨0, -ρ + (a - x.im) / 2⟩ : ℂ),
      add_mk_mem_ball hρ (sq_shift_lt_of' (by linarith) (by linarith)), ?_⟩
    rw [add_mk_im]; linarith

theorem exists_mem_ball_im_gt_of {x : ℂ} {a ρ : ℝ} (hρ : 0 < ρ) (h : a < x.im) :
    ∃ y ∈ ball x ρ, a + ρ < y.im := by
  by_cases h1 : a + ρ < x.im
  · exact ⟨x, mem_ball_self hρ, h1⟩
  · have h1 := not_lt.mp h1
    refine ⟨x + (⟨0, ρ - (x.im - a) / 2⟩ : ℂ),
      add_mk_mem_ball hρ (sq_shift_lt_of' (by linarith) (by linarith)), ?_⟩
    rw [add_mk_im]; linarith

/-- A point whose open disc of radius 93/200 is in the board. -/
theorem discAllowedS_of_ball {M N : ℤ} {x : ℂ} (h : ball x (93 / 200) ⊆ discBoard M N) :
    DiscAllowedS M N x := by
  have hρ : (0 : ℝ) < 93 / 200 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_re_lt_of hρ (not_le.mp hc)
    have := (h hy).1.1
    linarith
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_re_gt_of hρ (not_le.mp hc)
    have := (h hy).1.2.1
    linarith
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_im_lt_of hρ (not_le.mp hc)
    have := (h hy).1.2.2.1
    linarith
  · by_contra hc
    obtain ⟨y, hy, hy1⟩ := exists_mem_ball_im_gt_of hρ (not_le.mp hc)
    have := (h hy).1.2.2.2
    linarith
  · intro i j hi0 hiM hj0 hjN
    by_contra hc
    have hc := not_le.mp hc
    -- a point between `x` and the centre is in both discs
    have hy : x + (⟨93 / 193 * (2 * (i : ℝ) + 1 - x.re),
        93 / 193 * (2 * (j : ℝ) + 1 - x.im)⟩ : ℂ) ∈ ball x (93 / 200) := by
      apply add_mk_mem_ball hρ
      nlinarith
    have e : x + (⟨93 / 193 * (2 * (i : ℝ) + 1 - x.re),
        93 / 193 * (2 * (j : ℝ) + 1 - x.im)⟩ : ℂ) =
        (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ) +
          ⟨100 / 193 * (x.re - (2 * (i : ℝ) + 1)), 100 / 193 * (x.im - (2 * (j : ℝ) + 1))⟩ := by
      apply Complex.ext
      · change x.re + 93 / 193 * (2 * (i : ℝ) + 1 - x.re) =
          2 * (i : ℝ) + 1 + 100 / 193 * (x.re - (2 * (i : ℝ) + 1))
        ring
      · change x.im + 93 / 193 * (2 * (j : ℝ) + 1 - x.im) =
          2 * (j : ℝ) + 1 + 100 / 193 * (x.im - (2 * (j : ℝ) + 1))
        ring
    have hy2 : x + (⟨93 / 193 * (2 * (i : ℝ) + 1 - x.re),
        93 / 193 * (2 * (j : ℝ) + 1 - x.im)⟩ : ℂ) ∈
        ball (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ) (1 / 2) := by
      rw [e]
      apply add_mk_mem_ball (by norm_num)
      nlinarith
    exact (h hy).2 (mem_iUnion₂.mpr ⟨_, ⟨i, j, hi0, hiM, hj0, hjN, rfl⟩, hy2⟩)

/-- The same from an open disc of any radius `w / 2` with `93/100 ≤ w`. -/
theorem discAllowedS_of_ball_width {M N : ℤ} {x : ℂ} {w : ℝ} (hw : 93 / 100 ≤ w)
    (h : ball x (w / 2) ⊆ discBoard M N) : DiscAllowedS M N x :=
  discAllowedS_of_ball ((ball_subset_ball (by linarith)).trans h)

/-! ## Where allowed points are -/

/-- An allowed point in the diamond of a horizontal grid edge is within 8/25
of the edge. -/
theorem discS_tube_h {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {a : ℤ × ℤ}
    (ha : 0 ≤ a.1 ∧ a.1 + 1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) (hx : x ∈ diamond 2 a (a.1 + 1, a.2)) :
    x ∈ tube (8 / 25) (latticePt 2 a) (latticePt 2 (a.1 + 1, a.2)) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have ht : |x.im - 2 * (a.2 : ℝ)| ≤ 8 / 25 := by
    rw [abs_le]
    constructor
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hj : 0 ≤ a.2 - 1
      · have hdisc := h.disc a.1 (a.2 - 1) a1 (by omega) hj (by omega)
        push_cast at hdisc
        have hs : (x.re - (2 * (a.1 : ℝ) + 1)) ^ 2 ≤ (1 + (x.im - 2 * (a.2 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.im - 2 * (a.2 : ℝ)) - 8 / 25)
          (by linarith : (0 : ℝ) < 42 / 25 + (x.im - 2 * (a.2 : ℝ)))]
      · have e0 : (a.2 : ℝ) = 0 := by exact_mod_cast (by omega : a.2 = 0)
        have := h.im0
        linarith
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hj : a.2 < N
      · have hdisc := h.disc a.1 a.2 a1 (by omega) a3 hj
        have hs : (x.re - (2 * (a.1 : ℝ) + 1)) ^ 2 ≤ (1 - (x.im - 2 * (a.2 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.im - 2 * (a.2 : ℝ)) - 8 / 25)
          (by linarith : (0 : ℝ) < 42 / 25 - (x.im - 2 * (a.2 : ℝ)))]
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
theorem discS_tube_v {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {a : ℤ × ℤ}
    (ha : 0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 + 1 ≤ N) (hx : x ∈ diamond 2 a (a.1, a.2 + 1)) :
    x ∈ tube (8 / 25) (latticePt 2 a) (latticePt 2 (a.1, a.2 + 1)) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have ht : |x.re - 2 * (a.1 : ℝ)| ≤ 8 / 25 := by
    rw [abs_le]
    constructor
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hi : 0 ≤ a.1 - 1
      · have hdisc := h.disc (a.1 - 1) a.2 hi (by omega) a3 (by omega)
        push_cast at hdisc
        have hs : (x.im - (2 * (a.2 : ℝ) + 1)) ^ 2 ≤ (1 + (x.re - 2 * (a.1 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.re - 2 * (a.1 : ℝ)) - 8 / 25)
          (by linarith : (0 : ℝ) < 42 / 25 + (x.re - 2 * (a.1 : ℝ)))]
      · have e0 : (a.1 : ℝ) = 0 := by exact_mod_cast (by omega : a.1 = 0)
        have := h.re0
        linarith
    · by_contra hcon
      have hcon := not_le.mp hcon
      by_cases hi : a.1 < M
      · have hdisc := h.disc a.1 a.2 a1 hi a3 (by omega)
        have hs : (x.im - (2 * (a.2 : ℝ) + 1)) ^ 2 ≤ (1 - (x.re - 2 * (a.1 : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith) (by linarith)
        nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.re - 2 * (a.1 : ℝ)) - 8 / 25)
          (by linarith : (0 : ℝ) < 42 / 25 - (x.re - 2 * (a.1 : ℝ)))]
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

/-- An allowed point in the diamond of a grid edge is within 8/25 of the edge. -/
theorem discS_tube {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {a b : ℤ × ℤ} (hab : UnitStep a b)
    (ha : 0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) (hb : 0 ≤ b.1 ∧ b.1 ≤ M ∧ 0 ≤ b.2 ∧ b.2 ≤ N)
    (hx : x ∈ diamond 2 a b) : x ∈ tube (8 / 25) (latticePt 2 a) (latticePt 2 b) := by
  rcases hab with ⟨h1, hs | hs⟩ | ⟨h1, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h1.symm hs
    exact discS_tube_v h ⟨ha.1, ha.2.1, ha.2.2.1, hb.2.2.2⟩ hx
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h1 hs
    rw [diamond_symm] at hx
    rw [tube_symm]
    exact discS_tube_v h ⟨hb.1, hb.2.1, hb.2.2.1, ha.2.2.2⟩ hx
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h1.symm
    exact discS_tube_h h ⟨ha.1, hb.2.1, ha.2.2.1, ha.2.2.2⟩ hx
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h1
    rw [diamond_symm] at hx
    rw [tube_symm]
    exact discS_tube_h h ⟨hb.1, ha.2.1, hb.2.2.1, hb.2.2.2⟩ hx

/-- An allowed point on a diagonal through a vertex is closer than 9/20 to it. -/
theorem discS_corner {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {p : ℤ × ℤ}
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
  have key : -(159 / 500) ≤ x.re - 2 * (p.1 : ℝ) ∧ x.re - 2 * (p.1 : ℝ) ≤ 159 / 500 := by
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
            nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.re - 2 * (p.1 : ℝ)) - 159 / 500)
              (by linarith : (0 : ℝ) < 841 / 500 + (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = 0 := by exact_mod_cast (by omega : p.2 = 0)
            linarith
        · by_cases hj : p.2 < N
          · have hdisc := h.disc (p.1 - 1) p.2 hi (by omega) p3 hj
            push_cast at hdisc
            have e : (x.re - 2 * (p.1 : ℝ) + 1) ^ 2 = (-(x.im - 2 * (p.2 : ℝ)) + 1) ^ 2 := by
              rw [hd]
            nlinarith [mul_pos (by linarith : (0 : ℝ) < -(x.re - 2 * (p.1 : ℝ)) - 159 / 500)
              (by linarith : (0 : ℝ) < 841 / 500 + (x.re - 2 * (p.1 : ℝ)))]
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
            nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.re - 2 * (p.1 : ℝ)) - 159 / 500)
              (by linarith : (0 : ℝ) < 841 / 500 - (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : p.2 = N)
            linarith
        · by_cases hj : 0 ≤ p.2 - 1
          · have hdisc := h.disc p.1 (p.2 - 1) p1 hi hj (by omega)
            push_cast at hdisc
            have e : (x.re - 2 * (p.1 : ℝ) - 1) ^ 2 = (-(x.im - 2 * (p.2 : ℝ)) - 1) ^ 2 := by
              rw [hd]
            nlinarith [mul_pos (by linarith : (0 : ℝ) < (x.re - 2 * (p.1 : ℝ)) - 159 / 500)
              (by linarith : (0 : ℝ) < 841 / 500 - (x.re - 2 * (p.1 : ℝ)))]
          · have e0 : (p.2 : ℝ) = 0 := by exact_mod_cast (by omega : p.2 = 0)
            linarith
      · have e0 : (p.1 : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : p.1 = M)
        linarith
  have e0 : (x.im - 2 * (p.2 : ℝ)) ^ 2 = (x.re - 2 * (p.1 : ℝ)) ^ 2 := by
    rcases hd with hd | hd
    · rw [hd]
    · rw [hd]; ring
  have hsq : (x.re - 2 * (p.1 : ℝ)) ^ 2 ≤ (159 / 500) ^ 2 := sq_le_sq' key.1 key.2
  rw [e0]
  linarith

/-- A point within 7/200 of a lattice point in both coordinates is within
9/20 of it. -/
theorem dist_latticePt_le {x : ℂ} {p : ℤ × ℤ} (h1 : |x.re - 2 * (p.1 : ℝ)| ≤ 7 / 200)
    (h2 : |x.im - 2 * (p.2 : ℝ)| ≤ 7 / 200) : dist x (latticePt 2 p) ≤ 9 / 20 := by
  have h := dist_sq_le_of_coords (x := x) (z := latticePt 2 p) (h := 7 / 200)
    (by rw [latticePt_re]; exact h1) (by rw [latticePt_im]; exact h2)
  by_contra hc
  have hc := not_le.mp hc
  nlinarith [dist_nonneg (x := x) (y := latticePt 2 p)]

/-- An allowed point in the diamond of the lattice edge to the right of `a`:
either the edge is a grid edge, or the point is within 9/20 of a vertex. -/
theorem rangeS_of_diamond_h {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {a : ℤ × ℤ}
    (hx : x ∈ diamond 2 a (a.1 + 1, a.2)) :
    (0 ≤ a.1 ∧ a.1 + 1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) ∨
      ∃ p : ℤ × ℤ, dist x (latticePt 2 p) ≤ 9 / 20 ∧ 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N := by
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
  have c3 : (-2 : ℤ) < a.1 := by
    have : (-2 : ℝ) < (a.1 : ℝ) := by linarith
    exact_mod_cast this
  have c4 : a.1 < M + 1 := by
    have : (a.1 : ℝ) < (M : ℝ) + 1 := by linarith
    exact_mod_cast this
  have c5 : (-1 : ℤ) < M := by
    have : (-1 : ℝ) < (M : ℝ) := by linarith
    exact_mod_cast this
  by_cases hA : 0 ≤ a.1
  · by_cases hB : a.1 + 1 ≤ M
    · exact Or.inl ⟨hA, hB, by omega, by omega⟩
    · right
      have e0 : (a.1 : ℝ) = (M : ℝ) := by exact_mod_cast (by omega : a.1 = M)
      refine ⟨a, dist_latticePt_le ?_ ?_, hA, by omega, by omega, by omega⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
  · right
    have e0 : (a.1 : ℝ) = -1 := by exact_mod_cast (by omega : a.1 = -1)
    refine ⟨(a.1 + 1, a.2), dist_latticePt_le ?_ ?_, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega⟩
    · dsimp only; push_cast; rw [abs_le]; constructor <;> linarith
    · dsimp only; rw [abs_le]; constructor <;> linarith

/-- The same for the lattice edge above `a`. -/
theorem rangeS_of_diamond_v {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {a : ℤ × ℤ}
    (hx : x ∈ diamond 2 a (a.1, a.2 + 1)) :
    (0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 + 1 ≤ N) ∨
      ∃ p : ℤ × ℤ, dist x (latticePt 2 p) ≤ 9 / 20 ∧ 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N := by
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
  have c3 : (-2 : ℤ) < a.2 := by
    have : (-2 : ℝ) < (a.2 : ℝ) := by linarith
    exact_mod_cast this
  have c4 : a.2 < N + 1 := by
    have : (a.2 : ℝ) < (N : ℝ) + 1 := by linarith
    exact_mod_cast this
  have c5 : (-1 : ℤ) < N := by
    have : (-1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  by_cases hA : 0 ≤ a.2
  · by_cases hB : a.2 + 1 ≤ N
    · exact Or.inl ⟨by omega, by omega, hA, hB⟩
    · right
      have e0 : (a.2 : ℝ) = (N : ℝ) := by exact_mod_cast (by omega : a.2 = N)
      refine ⟨a, dist_latticePt_le ?_ ?_, by omega, by omega, hA, by omega⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
  · right
    have e0 : (a.2 : ℝ) = -1 := by exact_mod_cast (by omega : a.2 = -1)
    refine ⟨(a.1, a.2 + 1), dist_latticePt_le ?_ ?_, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega⟩
    · dsimp only; rw [abs_le]; constructor <;> linarith
    · dsimp only; push_cast; rw [abs_le]; constructor <;> linarith

/-- An allowed point in the diamond of a lattice edge: either both ends of the
edge are in the grid, or the point is within 9/20 of a vertex of the grid. -/
theorem rangeS_of_diamond {M N : ℤ} {x : ℂ} (h : DiscAllowedS M N x) {a b : ℤ × ℤ}
    (hab : UnitStep a b) (hx : x ∈ diamond 2 a b) :
    ((0 ≤ a.1 ∧ a.1 ≤ M ∧ 0 ≤ a.2 ∧ a.2 ≤ N) ∧ (0 ≤ b.1 ∧ b.1 ≤ M ∧ 0 ≤ b.2 ∧ b.2 ≤ N)) ∨
      ∃ p : ℤ × ℤ, dist x (latticePt 2 p) ≤ 9 / 20 ∧ 0 ≤ p.1 ∧ p.1 ≤ M ∧ 0 ≤ p.2 ∧ p.2 ≤ N := by
  rcases hab with ⟨h1, hs | hs⟩ | ⟨h1, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h1.symm hs
    rcases rangeS_of_diamond_v h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨r1, r2, r3, by omega⟩, ⟨r1, r2, by dsimp only; omega, r4⟩⟩
    · exact Or.inr hp
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h1 hs
    rw [diamond_symm] at hx
    rcases rangeS_of_diamond_v h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨r1, r2, by dsimp only; omega, r4⟩, ⟨r1, r2, r3, by omega⟩⟩
    · exact Or.inr hp
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h1.symm
    rcases rangeS_of_diamond_h h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨r1, by omega, r3, r4⟩, ⟨by dsimp only; omega, r2, r3, r4⟩⟩
    · exact Or.inr hp
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h1
    rw [diamond_symm] at hx
    rcases rangeS_of_diamond_h h hx with ⟨r1, r2, r3, r4⟩ | hp
    · exact Or.inl ⟨⟨by dsimp only; omega, r2, r3, r4⟩, ⟨r1, by omega, r3, r4⟩⟩
    · exact Or.inr hp

/-- Every allowed point of the board is within 9/20 of a vertex or in the
diamond of an edge of the grid graph. -/
theorem discS_cover (m n : ℕ) {x : ℂ} (h : DiscAllowedS ((m : ℤ) + 1) (n : ℤ) x) :
    (∃ v, dist x ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) ≤ 9 / 20) ∨
      ∃ u v, (rectGrid (m + 2) (n + 1)).Adj u v ∧
        x ∈ diamond 2 ((rectGridEmbedding (m + 2) (n + 1)).coord u)
          ((rectGridEmbedding (m + 2) (n + 1)).coord v) := by
  obtain ⟨a, b, hab, hxd⟩ := exists_diamond (by norm_num : (0 : ℝ) < 2) x
  rcases rangeS_of_diamond h hab hxd with ⟨ha, hb⟩ | ⟨p, hp, hpr⟩
  · obtain ⟨u, hu⟩ := rectGrid_exists_vertex m n ha
    obtain ⟨v, hv⟩ := rectGrid_exists_vertex m n hb
    refine Or.inr ⟨u, v, rectGrid_adj_of_unitStep _ _ ?_, ?_⟩
    · rw [hu, hv]; exact hab
    · rw [hu, hv]; exact hxd
  · obtain ⟨v, hv⟩ := rectGrid_exists_vertex m n hpr
    refine Or.inl ⟨v, ?_⟩
    change dist x (latticePt 2 ((rectGridEmbedding (m + 2) (n + 1)).coord v)) ≤ 9 / 20
    rw [hv]
    exact hp

/-! ## The layout and the theorems -/

/-- The layout of the board with round obstacles for nets of width
`93/100 ≤ w ≤ 1`: the cell of an edge is its diamond, the rooms have radius
9/20. -/
noncomputable def discLayoutW (m n : ℕ) {w g c : ℝ} (hw : 93 / 100 ≤ w) (hw1 : w ≤ 1)
    (hg0 : 0 ≤ g) (hg : w + g ≤ 2) (hc : c ≤ 5 / 4) :
    Layout (rectGrid (m + 2) (n + 1)) ℂ where
  pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2
  P := discBoard ((m : ℤ) + 1) (n : ℤ)
  cell := fun u v => diamond 2 ((rectGridEmbedding (m + 2) (n + 1)).coord u)
    ((rectGridEmbedding (m + 2) (n + 1)).coord v)
  w := w
  g := g
  c := c
  h := 8 / 25
  ρ := 9 / 20
  r := 1 / 4
  D := 2
  hw := by linarith
  hh := by norm_num
  hr0 := by norm_num
  hrρ := by norm_num
  hρg := by linarith
  hD1 := hg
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
      (rectGrid_range m n v) hp (hxp.trans (by linarith))
  cell_closed := fun _ _ => isClosed_diamond _ _ _
  cell_symm := fun _ _ => diamond_symm _ _ _
  cell_tube := fun u v huv x hx hxc =>
    discS_tube (discAllowedS_of_ball_width hw hx)
      ((rectGridEmbedding (m + 2) (n + 1)).step u v huv)
      (rectGrid_range m n u) (rectGrid_range m n v) hxc
  cover := fun x hx => discS_cover m n (discAllowedS_of_ball_width hw hx)
  corner := fun v a b hva hvb hab x hx hxa hxb => by
    obtain ⟨k1, k2, k3⟩ := diag_of_two_diamonds
      ((rectGridEmbedding (m + 2) (n + 1)).step v a hva)
      ((rectGridEmbedding (m + 2) (n + 1)).step v b hvb)
      (fun h => hab ((rectGridEmbedding (m + 2) (n + 1)).inj h)) hxa hxb
    have hsq := discS_corner (discAllowedS_of_ball_width hw hx) (rectGrid_range m n v) k1
      (by linarith) (by linarith)
    apply lt_of_sq_lt_sq_of_pos (by norm_num)
    change dist x (latticePt 2 ((rectGridEmbedding (m + 2) (n + 1)).coord v)) ^ 2 < (9 / 20) ^ 2
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      latticePt_re, latticePt_im]
    nlinarith

/-- The board as a region with round holes, for nets of width
`93/100 ≤ w ≤ 1`. -/
theorem discBoard_hasSplit_iff_of_width (m n : ℕ) {w g c : ℝ} (hw : 93 / 100 ≤ w) (hw1 : w ≤ 1)
    (hg0 : 0 ≤ g) (hg : w + g ≤ 2) (hc : c ≤ 5 / 4)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit (discBoard ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [partitionCompletion_iff (rectGrid_preconnected m n)]
  exact (discLayoutW m n hw hw1 hg0 hg hc).hasSplit_iff hA hB

/-- **A rectangle with round obstacles, nets narrower than the openings.**
The board of `rectGrid_hasSplitObst_iff`: obstacles of radius `ro` at the
centres of the cells, clearance `c`, `ro + c = 1/2`, pads of radius 1/4. For
every width `93/100 ≤ w ≤ 1` and every gap `g ≥ 0` with `w + g ≤ 2` the board
has a split if and only if the partial two-colouring `A`, `B` of the grid
graph can be completed with both colours connected. -/
theorem rectGrid_hasSplitObst_iff_of_width (m n : ℕ) {w g c ro : ℝ} (hw : 93 / 100 ≤ w)
    (hw1 : w ≤ 1) (hg0 : 0 ≤ g) (hg : w + g ≤ 2) (hc : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c = 1 / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
        (discCentres ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasSplitObst_iff (by linarith) hc hro (by linarith), hsum]
  exact discBoard_hasSplit_iff_of_width m n hw hw1 hg0 hg (by linarith) hA hB

/-- **The largest width on the board with round obstacles.** If the colouring
can be completed there is a split of width 1. If it cannot, there is no split
of any width `w ≥ 93/100`. -/
theorem rectGrid_width_gap_obst (m n : ℕ) {g c ro : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
          (discCentres ((m : ℤ) + 1) (n : ℤ)) ro) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        ∀ w : ℝ, 93 / 100 ≤ w →
          ¬HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (discCentres ((m : ℤ) + 1) (n : ℤ)) ro) := by
  refine ⟨(rectGrid_hasSplitObst_iff m n hg0 hg1 hc hro hsum hA hB).mpr, fun hno w hw hsplit => ?_⟩
  rcases le_total w 1 with hw1 | hw1
  · exact hno ((rectGrid_hasSplitObst_iff_of_width m n hw hw1 hg0 (by linarith) hc hro hsum
      hA hB).mp hsplit)
  · exact hno ((rectGrid_hasSplitObst_iff m n hg0 hg1 hc hro hsum hA hB).mp
      (hsplit.mono_width hw1))

end SplitPlane

#print axioms SplitPlane.rectGrid_hasSplitObst_iff_of_width
#print axioms SplitPlane.rectGrid_width_gap_obst
