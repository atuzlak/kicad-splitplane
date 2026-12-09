import Mathlib
import Splitplane.GridFine

/-!
# Grid graphs: nets narrower than the corridors

In `Splitplane.GridFine` the nets are exactly as wide as the corridors. Here
the corridors still have width 1 but the nets have any width `w` with
`1 / √2 < w ≤ 1` (written `1 < 2 w²`). The equivalence

  the board has a split  ↔  the graph has two disjoint connected subgraphs

still holds, for every gap `g ≥ 0` with `w + g ≤ L`
(`GridEmbedding.hasSplit_iff_of_width`). So the instances do not have to be
tight: a net may have room to move inside its corridor.

The reason is the same as before. An allowed point (the open disc of radius
`w / 2` around it is copper) in two diamonds at a vertex lies on a diagonal
and is closer than `√(1/8)` to the vertex, because the corner of the hole is
in the way. Two such points are closer than `1 / √2 < w`, so two nets never
turn through the same crossing. At `w = 1 / √2` they can.

Consequence for the largest width (`rectGrid_width_gap`): on the board of a
grid graph, if the partition problem has a solution there is a split of
width 1, and if it has none there is no split of any width above `1 / √2`.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {G : SimpleGraph V}

/-! ## A split stays a split when the width goes down -/

theorem IsSplitOf.mono_width {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {w w' g c r : ℝ} {pos : V → E} {R B : Set V} {S₁ S₂ : Set E}
    (h : IsSplitOf P w' g c r pos R B S₁ S₂) (hw : w ≤ w') :
    IsSplitOf P w g c r pos R B S₁ S₂ where
  conn₁ := h.conn₁
  conn₂ := h.conn₂
  inside₁ := fun x hx => (ball_subset_ball (by linarith)).trans (h.inside₁ x hx)
  inside₂ := fun x hx => (ball_subset_ball (by linarith)).trans (h.inside₂ x hx)
  reach₁ := h.reach₁
  reach₂ := h.reach₂
  sep := fun x hx y hy => by have := h.sep x hx y hy; linarith
  clear₁ := fun x hx v hv y hy => by have := h.clear₁ x hx v hv y hy; linarith
  clear₂ := fun x hx v hv y hy => by have := h.clear₂ x hx v hv y hy; linarith

theorem HasSplit.mono_width {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
    {w w' g c r : ℝ} {pos : V → E} {R B : Set V} (h : HasSplit P w' g c r pos R B)
    (hw : w ≤ w') : HasSplit P w g c r pos R B := by
  obtain ⟨S₁, S₂, hs, h1, h2⟩ := h
  exact ⟨S₁, S₂, hs.mono_width hw, h1, h2⟩

/-! ## Small facts -/

theorem add_mk_re (x : ℂ) (δ1 δ2 : ℝ) : (x + (⟨δ1, δ2⟩ : ℂ)).re = x.re + δ1 := rfl

theorem add_mk_im (x : ℂ) (δ1 δ2 : ℝ) : (x + (⟨δ1, δ2⟩ : ℂ)).im = x.im + δ2 := rfl

theorem add_mk_mem_ball {x : ℂ} {δ1 δ2 ρ : ℝ} (hρ : 0 < ρ) (h : δ1 ^ 2 + δ2 ^ 2 < ρ ^ 2) :
    x + (⟨δ1, δ2⟩ : ℂ) ∈ ball x ρ := by
  rw [mem_ball, Complex.dist_eq, add_sub_cancel_left]
  apply lt_of_sq_lt_sq_of_pos hρ
  rw [Complex.sq_norm, Complex.normSq_apply]
  dsimp only
  have e : δ1 * δ1 + δ2 * δ2 = δ1 ^ 2 + δ2 ^ 2 := by ring
  rw [e]
  exact h

theorem exists_shift_w {L s w : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (h0 : (1 - w) / 2 < s) (h1 : s < L - (1 - w) / 2) :
    ∃ δ : ℝ, |δ| < w / 2 ∧ 1 / 2 < s + δ ∧ s + δ < L - 1 / 2 := by
  by_cases ha : s ≤ 1 / 2
  · exact ⟨(1 / 2 - s + w / 2) / 2, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith,
      by linarith⟩
  · by_cases hb : L - 1 / 2 ≤ s
    · exact ⟨-((s - (L - 1 / 2) + w / 2) / 2), abs_lt.mpr ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · exact ⟨0, by rw [abs_zero]; linarith, by linarith, by linarith⟩

/-- A room radius: at least `√(1/8)` and less than `w / 2`. -/
theorem exists_room {w : ℝ} (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ 1 / 8 ≤ ρ ^ 2 ∧ 2 * ρ < w ∧ 1 / 4 ≤ ρ := by
  have hs : Real.sqrt (1 / 8) ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (1 / 8) := Real.sqrt_nonneg _
  have h4 : 1 / 4 ≤ Real.sqrt (1 / 8) := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : (0 : ℝ) < 1 / 4 + Real.sqrt (1 / 8))]
  refine ⟨Real.sqrt (1 / 8), by linarith, hs.ge, ?_, h4⟩
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [mul_le_mul hc hc hw0.le (by linarith : (0 : ℝ) ≤ 2 * Real.sqrt (1 / 8))]

theorem dist_lt_of_sq_sum_lt {x : ℂ} {L ρ : ℝ} {p : ℤ × ℤ} (hρ : 0 < ρ) (hρ2 : 1 / 8 ≤ ρ ^ 2)
    (h : (x.re - L * p.1) ^ 2 + (x.im - L * p.2) ^ 2 < 1 / 8) : dist x (latticePt L p) < ρ := by
  apply lt_of_sq_lt_sq_of_pos hρ
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    latticePt_re, latticePt_im]
  nlinarith

/-- A point in the diamonds of two different lattice edges at `p` lies on a
diagonal through `p`. -/
theorem diag_of_two_diamonds {L : ℝ} {p a b : ℤ × ℤ} (hpa : UnitStep p a) (hpb : UnitStep p b)
    (hab : a ≠ b) {x : ℂ} (hxa : x ∈ diamond L p a) (hxb : x ∈ diamond L p b) :
    (x.re - L * p.1 = x.im - L * p.2 ∨ x.re - L * p.1 = -(x.im - L * p.2)) ∧
      -(L / 2) ≤ x.re - L * p.1 ∧ x.re - L * p.1 ≤ L / 2 := by
  have ha := diamond_dir_iff.mp hxa
  have hb := diamond_dir_iff.mp hxb
  have hia : (a.1 - p.1 = 1 ∧ a.2 - p.2 = 0) ∨ (a.1 - p.1 = -1 ∧ a.2 - p.2 = 0) ∨
      (a.1 - p.1 = 0 ∧ a.2 - p.2 = 1) ∨ (a.1 - p.1 = 0 ∧ a.2 - p.2 = -1) := by
    unfold UnitStep at hpa; omega
  have hib : (b.1 - p.1 = 1 ∧ b.2 - p.2 = 0) ∨ (b.1 - p.1 = -1 ∧ b.2 - p.2 = 0) ∨
      (b.1 - p.1 = 0 ∧ b.2 - p.2 = 1) ∨ (b.1 - p.1 = 0 ∧ b.2 - p.2 = -1) := by
    unfold UnitStep at hpb; omega
  have hne : ¬(a.1 - p.1 = b.1 - p.1 ∧ a.2 - p.2 = b.2 - p.2) :=
    fun h => hab (Prod.ext (by omega) (by omega))
  generalize a.1 - p.1 = i1 at ha hia hne
  generalize a.2 - p.2 = j1 at ha hia hne
  generalize b.1 - p.1 = i2 at hb hib hne
  generalize b.2 - p.2 = j2 at hb hib hne
  rcases hia with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hib with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
      | exact absurd ⟨rfl, rfl⟩ hne
      | (push_cast at ha hb
         obtain ⟨a1, a2, a3, a4⟩ := abs4 ha
         obtain ⟨b1, b2, b3, b4⟩ := abs4 hb
         refine ⟨?_, by linarith, by linarith⟩
         first
           | exact Or.inl (le_antisymm (by linarith) (by linarith))
           | exact Or.inr (le_antisymm (by linarith) (by linarith)))

namespace GridEmbedding

/-! ## Allowed points for nets of width `w` -/

/-- An allowed point in the diamond of a horizontal lattice edge that is
missing from the graph is within `(1 - w) / 2` of one of its two ends, in both
coordinates. -/
theorem near_end_of_missing_h (e : GridEmbedding G) {L w : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w)
    (hw1 : w ≤ 1) {l : ℤ × ℤ} (hno : ¬e.IsEdgeAt l (l.1 + 1, l.2)) {x : ℂ}
    (hx : x ∈ diamond L l (l.1 + 1, l.2)) (hall : ball x (w / 2) ⊆ e.corridors L 1) :
    (|x.re - L * l.1| ≤ (1 - w) / 2 ∧ |x.im - L * l.2| ≤ (1 - w) / 2) ∨
      (|x.re - L * ((l.1 + 1 : ℤ) : ℝ)| ≤ (1 - w) / 2 ∧ |x.im - L * l.2| ≤ (1 - w) / 2) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  by_cases hA : x.re - L * l.1 ≤ (1 - w) / 2
  · left
    exact ⟨abs_le.mpr ⟨by linarith, hA⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · by_cases hB : L - (1 - w) / 2 ≤ x.re - L * l.1
    · right
      refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · push_cast; linarith
      · push_cast; linarith
    · exfalso
      obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_shift_w hL hw0 hw1 (not_le.mp hA) (not_le.mp hB)
      have hy : x + (⟨δ, 0⟩ : ℂ) ∈ ball x (w / 2) := by
        apply add_mk_mem_ball (by linarith)
        have := sq_lt_sq' (abs_lt.mp hδ).1 (abs_lt.mp hδ).2
        linarith
      refine e.not_mem_of_missing_h hL hno ?_ ?_ ?_ (hall hy)
      · rw [add_mk_re]; linarith
      · rw [add_mk_re]; linarith
      · rw [add_mk_im, add_zero]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The same for a vertical lattice edge. -/
theorem near_end_of_missing_v (e : GridEmbedding G) {L w : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w)
    (hw1 : w ≤ 1) {l : ℤ × ℤ} (hno : ¬e.IsEdgeAt l (l.1, l.2 + 1)) {x : ℂ}
    (hx : x ∈ diamond L l (l.1, l.2 + 1)) (hall : ball x (w / 2) ⊆ e.corridors L 1) :
    (|x.re - L * l.1| ≤ (1 - w) / 2 ∧ |x.im - L * l.2| ≤ (1 - w) / 2) ∨
      (|x.re - L * l.1| ≤ (1 - w) / 2 ∧ |x.im - L * ((l.2 + 1 : ℤ) : ℝ)| ≤ (1 - w) / 2) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  by_cases hA : x.im - L * l.2 ≤ (1 - w) / 2
  · left
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, hA⟩⟩
  · by_cases hB : L - (1 - w) / 2 ≤ x.im - L * l.2
    · right
      refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨?_, ?_⟩⟩
      · push_cast; linarith
      · push_cast; linarith
    · exfalso
      obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_shift_w hL hw0 hw1 (not_le.mp hA) (not_le.mp hB)
      have hy : x + (⟨0, δ⟩ : ℂ) ∈ ball x (w / 2) := by
        apply add_mk_mem_ball (by linarith)
        have := sq_lt_sq' (abs_lt.mp hδ).1 (abs_lt.mp hδ).2
        linarith
      refine e.not_mem_of_missing_v hL hno ?_ ?_ ?_ (hall hy)
      · rw [add_mk_im]; linarith
      · rw [add_mk_im]; linarith
      · rw [add_mk_re, add_zero]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- An allowed point in the diamond of a lattice edge that is missing from the
graph is within `(1 - w) / 2` of one of its two ends, in both coordinates. -/
theorem near_end_of_missing (e : GridEmbedding G) {L w : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w)
    (hw1 : w ≤ 1) {a b : ℤ × ℤ} (hab : UnitStep a b) (hno : ¬e.IsEdgeAt a b) {x : ℂ}
    (hx : x ∈ diamond L a b) (hall : ball x (w / 2) ⊆ e.corridors L 1) :
    (|x.re - L * a.1| ≤ (1 - w) / 2 ∧ |x.im - L * a.2| ≤ (1 - w) / 2) ∨
      (|x.re - L * b.1| ≤ (1 - w) / 2 ∧ |x.im - L * b.2| ≤ (1 - w) / 2) := by
  rcases hab with ⟨h, hs | hs⟩ | ⟨h, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h.symm hs
    exact e.near_end_of_missing_v hL hw0 hw1 hno hx hall
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h hs
    rw [diamond_symm] at hx
    exact (e.near_end_of_missing_v hL hw0 hw1 (fun h' => hno h'.symm) hx hall).symm
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h.symm
    exact e.near_end_of_missing_h hL hw0 hw1 hno hx hall
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h
    rw [diamond_symm] at hx
    exact (e.near_end_of_missing_h hL hw0 hw1 (fun h' => hno h'.symm) hx hall).symm

/-- An allowed point on a diagonal through a lattice point is less than 1/4
along the diagonal: farther out, the corner of the hole next to the diagonal is
closer than `w / 2`. This is where `w > 1 / √2` is used. -/
theorem sq_dist_lt_of_diag (e : GridEmbedding G) {L w : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w)
    (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1) {l : ℤ × ℤ} {x : ℂ}
    (hall : ball x (w / 2) ⊆ e.corridors L 1)
    (hd : x.re - L * l.1 = x.im - L * l.2 ∨ x.re - L * l.1 = -(x.im - L * l.2))
    (hs1 : -(L / 2) ≤ x.re - L * l.1) (hs2 : x.re - L * l.1 ≤ L / 2) :
    (x.re - L * l.1) ^ 2 + (x.im - L * l.2) ^ 2 < 1 / 8 := by
  -- no point of a hole is closer than `w / 2` to `x`
  have nh : ∀ δ1 δ2 : ℝ, δ1 ^ 2 + δ2 ^ 2 < (w / 2) ^ 2 → 1 / 2 < |x.re - L * l.1 + δ1| →
      |x.re - L * l.1 + δ1| < L - 1 / 2 → 1 / 2 < |x.im - L * l.2 + δ2| →
      |x.im - L * l.2 + δ2| < L - 1 / 2 → False := by
    intro δ1 δ2 hδ h1 h2 h3 h4
    have hy : x + (⟨δ1, δ2⟩ : ℂ) ∈ ball x (w / 2) := add_mk_mem_ball (by linarith) hδ
    have e1 : (x + (⟨δ1, δ2⟩ : ℂ)).re - L * l.1 = x.re - L * l.1 + δ1 := by
      rw [add_mk_re]; ring
    have e2 : (x + (⟨δ1, δ2⟩ : ℂ)).im - L * l.2 = x.im - L * l.2 + δ2 := by
      rw [add_mk_im]; ring
    exact e.not_mem_corridors
      (far_of_offset (n := l.1) (by rw [e1]; exact h1) (by rw [e1]; exact h2))
      (far_of_offset (n := l.2) (by rw [e2]; exact h3) (by rw [e2]; exact h4)) (hall hy)
  have hw2 : w ^ 2 ≤ 1 := by nlinarith [mul_nonneg hw0.le (sub_nonneg.mpr hw1)]
  -- a step `d` along the diagonal: longer than 1/4, and `√2 d` is shorter than `w / 2`
  obtain ⟨d, hd1, hd2, hd3⟩ : ∃ d : ℝ, 1 / 4 < d ∧ d ≤ 5 / 16 ∧ 2 * d ^ 2 < (w / 2) ^ 2 :=
    ⟨3 / 16 + w ^ 2 / 8, by linarith, by linarith, by
      nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * w ^ 2 - 1)
        (by linarith : (0 : ℝ) < 9 - 2 * w ^ 2)]⟩
  have hzero : (0 : ℝ) ^ 2 + 0 ^ 2 < (w / 2) ^ 2 := by
    have := pow_pos (half_pos hw0) 2
    linarith
  -- so the point is less than 1/4 along the diagonal
  have quad : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∀ q : ℝ,
      x.re - L * l.1 = σ * q → x.im - L * l.2 = τ * q → 0 ≤ q → q < 1 / 4 := by
    intro σ τ hσ hτ q hsq htq hq0
    by_contra hc
    have hc := not_lt.mp hc
    have hqL : q ≤ L / 2 := by
      rcases hσ with rfl | rfl <;> linarith
    by_cases hbig : 1 / 2 < q
    · apply nh 0 0 hzero
      · rw [add_zero, hsq, abs_sign_mul hσ hq0]; exact hbig
      · rw [add_zero, hsq, abs_sign_mul hσ hq0]; linarith
      · rw [add_zero, htq, abs_sign_mul hτ hq0]; exact hbig
      · rw [add_zero, htq, abs_sign_mul hτ hq0]; linarith
    · have hbig' := not_lt.mp hbig
      have hqd0 : 0 ≤ q + d := by linarith
      have es : x.re - L * l.1 + σ * d = σ * (q + d) := by rw [hsq]; ring
      have et : x.im - L * l.2 + τ * d = τ * (q + d) := by rw [htq]; ring
      apply nh (σ * d) (τ * d)
      · rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> nlinarith
      · rw [es, abs_sign_mul hσ hqd0]; linarith
      · rw [es, abs_sign_mul hσ hqd0]; linarith
      · rw [et, abs_sign_mul hτ hqd0]; linarith
      · rw [et, abs_sign_mul hτ hqd0]; linarith
  have hfin : ∀ q : ℝ, 0 ≤ q → q < 1 / 4 → (x.re - L * l.1) ^ 2 = q ^ 2 →
      (x.im - L * l.2) ^ 2 = q ^ 2 → (x.re - L * l.1) ^ 2 + (x.im - L * l.2) ^ 2 < 1 / 8 := by
    intro q hq0 hq hs ht
    have hq2 : q ^ 2 < 1 / 16 := by
      nlinarith [mul_pos (sub_pos.mpr hq) (by linarith : (0 : ℝ) < 1 / 4 + q)]
    rw [hs, ht]
    linarith
  rcases hd with h | h <;> rcases le_total 0 (x.re - L * l.1) with h0 | h0
  · exact hfin (x.re - L * l.1) h0
      (quad 1 1 (Or.inl rfl) (Or.inl rfl) _ (by ring) (by linarith) h0) rfl (by rw [h])
  · exact hfin (-(x.re - L * l.1)) (by linarith)
      (quad (-1) (-1) (Or.inr rfl) (Or.inr rfl) _ (by ring) (by linarith) (by linarith))
      (by ring) (by rw [h]; ring)
  · exact hfin (x.re - L * l.1) h0
      (quad 1 (-1) (Or.inl rfl) (Or.inr rfl) _ (by ring) (by linarith) h0) rfl
      (by rw [h]; ring)
  · exact hfin (-(x.re - L * l.1)) (by linarith)
      (quad (-1) 1 (Or.inr rfl) (Or.inl rfl) _ (by ring) (by linarith) (by linarith))
      (by ring) (by rw [h]; ring)

/-- Every allowed point is within `ρ` of a vertex or in the diamond of an edge
of the graph. -/
theorem wide_cover (e : GridEmbedding G) {L w ρ : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w)
    (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1) (hρ : 0 < ρ) (hρ2 : 1 / 8 ≤ ρ ^ 2) {x : ℂ}
    (hall : ball x (w / 2) ⊆ e.corridors L 1) :
    (∃ v, dist x (e.pos L v) ≤ ρ) ∨
      ∃ u v, G.Adj u v ∧ x ∈ diamond L (e.coord u) (e.coord v) := by
  have hL0 : 0 < L := by linarith
  have hxP : x ∈ e.corridors L 1 := hall (mem_ball_self (by linarith))
  have hw12 : 1 / 2 < w := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    nlinarith [mul_nonneg (sub_nonneg.mpr hcon) hw0.le]
  have hη2 : ((1 - w) / 2) ^ 2 < 1 / 16 := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 / 2 - (1 - w))
      (by linarith : (0 : ℝ) < 1 / 2 + (1 - w))]
  obtain ⟨a, b, hab, hxd⟩ := exists_diamond hL0 x
  by_cases hE : e.IsEdgeAt a b
  · obtain ⟨u, v, huv, rfl, rfl⟩ := hE
    exact Or.inr ⟨u, v, huv, hxd⟩
  · left
    -- a lattice point this close to the copper point `x` is a vertex
    have hvert : ∀ a : ℤ × ℤ, |x.re - L * a.1| ≤ (1 - w) / 2 → |x.im - L * a.2| ≤ (1 - w) / 2 →
        ∃ v, dist x (e.pos L v) ≤ ρ := by
      intro a h1 h2
      obtain ⟨a1, a2⟩ := abs_le.mp h1
      obtain ⟨a3, a4⟩ := abs_le.mp h2
      have hnear : dist x (latticePt L a) < ρ := by
        apply dist_lt_of_sq_sum_lt hρ hρ2
        have s1 : (x.re - L * a.1) ^ 2 ≤ ((1 - w) / 2) ^ 2 := sq_le_sq' a1 a2
        have s2 : (x.im - L * a.2) ^ 2 ≤ ((1 - w) / 2) ^ 2 := sq_le_sq' a3 a4
        linarith
      obtain ⟨u, v, huv, p, hp, hp1, hp2⟩ := hxP
      obtain ⟨p1, p2⟩ := abs_le.mp hp1
      obtain ⟨p3, p4⟩ := abs_le.mp hp2
      by_cases hu : a = e.coord u
      · exact ⟨u, by rw [hu] at hnear; exact hnear.le⟩
      · by_cases hv : a = e.coord v
        · exact ⟨v, by rw [hv] at hnear; exact hnear.le⟩
        · exfalso
          have hfar := lattice_far_ve hL0.le (e.step u v huv) hu hv hp
          rw [Complex.dist_eq] at hfar
          have hb := Complex.norm_le_abs_re_add_abs_im (latticePt L a - p)
          rw [Complex.sub_re, Complex.sub_im, latticePt_re, latticePt_im] at hb
          have q1 : |L * (a.1 : ℝ) - p.re| ≤ (1 - w) / 2 + 1 / 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have q2 : |L * (a.2 : ℝ) - p.im| ≤ (1 - w) / 2 + 1 / 2 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
    rcases e.near_end_of_missing hL hw0 hw1 hab hE hxd hall with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hvert a h1 h2
    · exact hvert b h1 h2

/-! ## The layout and the theorems -/

/-- The layout for nets of width `w` in corridors of width 1 on the grid: the
cell of an edge is its diamond, and the rooms have radius `ρ`. -/
noncomputable def wideLayout (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {w g c r L ρ : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1)
    (hρ : 0 < ρ) (hρ2 : 1 / 8 ≤ ρ ^ 2) (hρw : 2 * ρ < w) (hg : 0 ≤ g) (hgL : w + g ≤ L)
    (hr0 : 0 ≤ r) (hr : r ≤ ρ) (hc : w / 2 + c + r ≤ L) : Layout G ℂ where
  pos := e.pos L
  P := e.corridors L 1
  cell := fun u v => diamond L (e.coord u) (e.coord v)
  w := w
  g := g
  c := c
  h := 1 / 2
  ρ := ρ
  r := r
  D := L
  hw := hw0
  hh := by norm_num
  hr0 := hr0
  hrρ := hr
  hρg := by linarith
  hD1 := hgL
  hD2 := by linarith
  hD3 := by linarith
  hD5 := hc
  nbr := hnbr
  far_vv := fun u v huv => lattice_far_vv (by linarith) (fun h => huv (e.inj h))
  far_ve := fun t u v huv htu htv q hq =>
    lattice_far_ve (by linarith) (e.step u v huv) (fun h => htu (e.inj h))
      (fun h => htv (e.inj h)) hq
  far_ee := fun u v u' v' huv huv' h1 h2 h3 h4 p hp q hq =>
    lattice_far_ee (by linarith) (e.step u v huv) (e.step u' v' huv') (fun h => h1 (e.inj h))
      (fun h => h2 (e.inj h)) (fun h => h3 (e.inj h)) (fun h => h4 (e.inj h)) hp hq
  lower := by
    intro u v huv x hx
    obtain ⟨p, hp, hxp⟩ := hx
    have hxp' : ‖x - p‖ ≤ 1 / 2 := by rw [← Complex.dist_eq]; linarith
    have h1 := Complex.abs_re_le_norm (x - p)
    have h2 := Complex.abs_im_le_norm (x - p)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    exact ⟨u, v, huv, p, hp, h1.trans hxp', h2.trans hxp'⟩
  cell_closed := fun _ _ => isClosed_diamond _ _ _
  cell_symm := fun _ _ => diamond_symm _ _ _
  cell_tube := fun u v huv x hx hxc =>
    e.mem_tube_of_diamond hL (e.step u v huv) hxc (hx (mem_ball_self (by linarith)))
  cover := fun x hx => e.wide_cover hL hw0 hw hw1 hρ hρ2 hx
  corner := fun v a b hva hvb hab x hx hxa hxb => by
    obtain ⟨k1, k2, k3⟩ := diag_of_two_diamonds (e.step v a hva) (e.step v b hvb)
      (fun h => hab (e.inj h)) hxa hxb
    exact dist_lt_of_sq_sum_lt hρ hρ2 (e.sq_dist_lt_of_diag hL hw0 hw hw1 hx k1 k2 k3)

/-- **Grid graphs, nets narrower than the corridors.** Let `G` be drawn on the
square grid with pitch `L ≥ 3/2` and corridors of width 1. Take nets of width
`w` with `1 / √2 < w ≤ 1`, any gap `g ≥ 0` with `w + g ≤ L`, and pads of radius
`r ≤ 1/4` at the terminal vertices. Then the board has a split for the terminal
sets `R` and `B` if and only if `G` has two disjoint connected subgraphs
through `R` and `B`. -/
theorem hasSplit_iff_of_width [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {w g c r L : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (hc : w / 2 + c + r ≤ L)
    {R B : Set V} (hR : R.Nonempty) (hB : B.Nonempty) :
    HasSplit (e.corridors L 1) w g c r (e.pos L) R B ↔ TwoDisjointConnected G R B := by
  obtain ⟨ρ, hρ, hρ2, hρw, hρr⟩ := exists_room hw0 hw
  exact (e.wideLayout hnbr hL hw0 hw hw1 hρ hρ2 hρw hg hgL hr0 (hr.trans hρr) hc).hasSplit_iff
    hR hB

/-- The same when the skeletons may be arbitrary connected sets. -/
theorem split_iff_of_width [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {w g c r L : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (hc : w / 2 + c + r ≤ L)
    {R B : Set V} (hR : R.Nonempty) (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplitOf (e.corridors L 1) w g c r (e.pos L) R B S₁ S₂) ↔
      TwoDisjointConnected G R B := by
  obtain ⟨ρ, hρ, hρ2, hρw, hρr⟩ := exists_room hw0 hw
  exact (e.wideLayout hnbr hL hw0 hw hw1 hρ hρ2 hρw hg hgL hr0 (hr.trans hρr) hc).split_iff
    hR hB

end GridEmbedding

/-! ## The full grid -/

/-- **The full grid, general form.** The `m × n` grid graph drawn with pitch
`L ≥ 3/2` and corridors of width 1, nets of width `w` with `1 / √2 < w ≤ 1`,
any gap `g ≥ 0` with `w + g ≤ L`, any clearance `c` with `w / 2 + c + 1/4 ≤ L`,
pads of radius 1/4. The board has a split if and only if the partial
two-colouring `A`, `B` can be completed with both colours connected.

Every gap `g ≥ 0` and every clearance `c ≥ 0` is covered by a large enough
pitch. -/
theorem rectGrid_hasSplit_iff_general (m n : ℕ) {w g c L : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w)
    (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L)
    (hc : w / 2 + c + 1 / 4 ≤ L) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors L 1) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hG : (rectGrid (m + 2) (n + 1)).Preconnected :=
    ((SimpleGraph.connected_pathGraph_add_one _).boxProd
      (SimpleGraph.connected_pathGraph_add_one _)).preconnected
  rw [partitionCompletion_iff hG]
  exact (rectGridEmbedding _ _).hasSplit_iff_of_width (exists_adj_of_preconnected hG) hL hw0 hw
    hw1 hg hgL (by norm_num) (by norm_num) hc hA hB

/-- **The largest width is hard to approximate.** On the board of the `m × n`
grid graph (pitch 2, corridors of width 1, clearance 0, any gap `0 ≤ g ≤ 1`):

* if the partial two-colouring can be completed, there is a split of width 1;
* if it cannot, there is no split of any width `w > 1 / √2`.

So the largest width for which a split exists is at least 1 in the first case
and at most `1 / √2` in the second. -/
theorem rectGrid_width_gap (m n : ℕ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) 1 g 0 (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, 0 < w → 1 < 2 * w ^ 2 →
        ¬HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) w g 0 (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B) := by
  refine ⟨fun h => (rectGrid_hasSplit_iff_of_gap m n hg0 hg1 hA hB).mpr h,
    fun hno w hw0 hw hsplit => hno ?_⟩
  rcases le_total w 1 with hw1 | hw1
  · exact (rectGrid_hasSplit_iff_general m n (by norm_num) hw0 hw hw1 hg0 (by linarith)
      (by linarith) hA hB).mp hsplit
  · exact (rectGrid_hasSplit_iff_of_gap m n hg0 hg1 hA hB).mp (hsplit.mono_width hw1)

end SplitPlane

#print axioms SplitPlane.GridEmbedding.hasSplit_iff_of_width
#print axioms SplitPlane.rectGrid_hasSplit_iff_general
#print axioms SplitPlane.rectGrid_width_gap
