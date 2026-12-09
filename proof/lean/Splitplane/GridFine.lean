import Mathlib
import Splitplane.Grid

/-!
# Grid graphs: every gap, down to zero

`Splitplane.Grid` needs a gap `g > 0.4143 w`, because it asks that two nets
never share the square where two corridors cross. This file looks more closely
at where a skeleton can be near such a crossing and removes the condition: on
the same kind of board (corridors of width 1 around the edges of a graph drawn
on the square grid, lattice pitch `L ≥ 3/2`) the equivalence

  the board has a split  ↔  the graph has two disjoint connected subgraphs

holds for every gap `g ≥ 0` with `1 + g ≤ L` (`GridEmbedding.hasSplit_iff_of_gap`).
With `g = 0` this is the problem of two disjoint "thick trees".

The idea. A point is *allowed* if the open disc of radius 1/2 around it is
copper. The plane is tiled by the diamonds of the lattice edges
(`exists_diamond`). An allowed point in the diamond of an edge that is missing
from the graph is a vertex (`eq_end_of_missing`), an allowed point in the
diamond of an edge is within 1/2 of the edge (`mem_tube_of_diamond`), and an
allowed point in two diamonds at a vertex is within 1/4 of that vertex
(`dist_lt_of_two_diamonds`), because the corner of the hole between the two
edges is in the way. So rooms of radius 1/4 around the vertices work, and a
room of diameter 1/2 is too small for two nets whatever the gap is.

The width is fixed to 1 here; the problem does not change when all lengths are
scaled.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {G : SimpleGraph V}

/-! ## Small facts about real numbers -/

theorem abs4 {A B C : ℝ} (h : |A| + |B| ≤ C) :
    A + B ≤ C ∧ A - B ≤ C ∧ -A + B ≤ C ∧ -A - B ≤ C := by
  have a1 := le_abs_self A
  have a2 := neg_le_abs A
  have b1 := le_abs_self B
  have b2 := neg_le_abs B
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem abs_add_abs_le_of {A B C : ℝ} (h1 : A + B ≤ C) (h2 : A - B ≤ C) (h3 : -A + B ≤ C)
    (h4 : -A - B ≤ C) : |A| + |B| ≤ C := by
  rcases abs_cases A with ⟨hA, _⟩ | ⟨hA, _⟩ <;> rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩ <;>
    rw [hA, hB] <;> linarith

theorem lt_of_sq_lt_sq_of_pos {d ρ : ℝ} (hρ : 0 < ρ) (h : d ^ 2 < ρ ^ 2) : d < ρ := by
  by_contra hc
  have hc := not_lt.mp hc
  have := pow_le_pow_left₀ hρ.le hc 2
  linarith

theorem abs_sign_mul {σ q : ℝ} (hσ : σ = 1 ∨ σ = -1) (hq : 0 ≤ q) : |σ * q| = q := by
  rcases hσ with rfl | rfl
  · rw [one_mul, abs_of_nonneg hq]
  · rw [neg_one_mul, abs_neg, abs_of_nonneg hq]

theorem int_le_of_mul_lt {L : ℝ} (hL : 0 < L) {k n : ℤ} (h : L * k < L * n + L) : k ≤ n := by
  by_contra hc
  have h1 : n + 1 ≤ k := by omega
  have h2 : (n : ℝ) + 1 ≤ k := by exact_mod_cast h1
  have h3 := mul_le_mul_of_nonneg_left h2 hL.le
  linarith

/-- A number within `L - 1/2` of the lattice line `n` is more than 1/2 from
every other lattice line. -/
theorem far_of_ne {L z : ℝ} {n k : ℤ} (h : |z - L * n| < L - 1 / 2) (hk : k ≠ n) :
    1 / 2 < |z - L * k| := by
  have hL : 0 < L := by have := abs_nonneg (z - L * n); linarith
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (Int.add_one_le_iff.mpr hlt)
    have hm := mul_le_mul_of_nonneg_left hk' hL.le
    exact lt_abs.mpr (Or.inl (by linarith))
  · have hk' : (n : ℝ) + 1 ≤ k := by exact_mod_cast (Int.add_one_le_iff.mpr hgt)
    have hm := mul_le_mul_of_nonneg_left hk' hL.le
    exact lt_abs.mpr (Or.inr (by linarith))

/-- A number between 1/2 and `L - 1/2` from the lattice line `n` is more than
1/2 from every lattice line. -/
theorem far_of_offset {L z : ℝ} {n : ℤ} (h1 : 1 / 2 < |z - L * n|)
    (h2 : |z - L * n| < L - 1 / 2) (k : ℤ) : 1 / 2 < |z - L * k| := by
  by_cases hk : k = n
  · rw [hk]; exact h1
  · exact far_of_ne h2 hk

theorem exists_shift {L s : ℝ} (hL : 3 / 2 ≤ L) (h0 : 0 < s) (h1 : s < L) :
    ∃ δ : ℝ, |δ| < 1 / 2 ∧ 1 / 2 < s + δ ∧ s + δ < L - 1 / 2 := by
  by_cases ha : s ≤ 1 / 2
  · exact ⟨1 / 2 - s / 2, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · by_cases hb : L - 1 / 2 ≤ s
    · exact ⟨(L - s) / 2 - 1 / 2, abs_lt.mpr ⟨by linarith, by linarith⟩, by linarith,
        by linarith⟩
    · exact ⟨0, by norm_num, by linarith, by linarith⟩

/-! ## Points near an axis-parallel segment -/

theorem mem_tube_of_im {z₁ z₂ x : ℂ} {r : ℝ} (him : z₁.im = z₂.im)
    (hre : x.re ∈ uIcc z₁.re z₂.re) (h : |x.im - z₁.im| ≤ r) : x ∈ tube r z₁ z₂ := by
  obtain ⟨θ, h0, h1, hx⟩ := exists_param_of_mem_uIcc hre
  refine ⟨z₁ + θ • (z₂ - z₁), param_mem_segment h0 h1, ?_⟩
  have e_re : (x - (z₁ + θ • (z₂ - z₁))).re = 0 := by
    simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
    linarith
  have e_im : (x - (z₁ + θ • (z₂ - z₁))).im = x.im - z₁.im := by
    simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]
    rw [him]; ring
  rw [Complex.dist_eq]
  calc ‖x - (z₁ + θ • (z₂ - z₁))‖
      ≤ |(x - (z₁ + θ • (z₂ - z₁))).re| + |(x - (z₁ + θ • (z₂ - z₁))).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |x.im - z₁.im| := by rw [e_im, e_re, abs_zero, zero_add]
    _ ≤ r := h

theorem mem_tube_of_re {z₁ z₂ x : ℂ} {r : ℝ} (hre : z₁.re = z₂.re)
    (him : x.im ∈ uIcc z₁.im z₂.im) (h : |x.re - z₁.re| ≤ r) : x ∈ tube r z₁ z₂ := by
  obtain ⟨θ, h0, h1, hx⟩ := exists_param_of_mem_uIcc him
  refine ⟨z₁ + θ • (z₂ - z₁), param_mem_segment h0 h1, ?_⟩
  have e_im : (x - (z₁ + θ • (z₂ - z₁))).im = 0 := by
    simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]
    linarith
  have e_re : (x - (z₁ + θ • (z₂ - z₁))).re = x.re - z₁.re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
    rw [hre]; ring
  rw [Complex.dist_eq]
  calc ‖x - (z₁ + θ • (z₂ - z₁))‖
      ≤ |(x - (z₁ + θ • (z₂ - z₁))).re| + |(x - (z₁ + θ • (z₂ - z₁))).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |x.re - z₁.re| := by rw [e_im, e_re, abs_zero, add_zero]
    _ ≤ r := h

/-! ## Diamonds -/

/-- The diamond of a lattice edge: the points whose distance to the middle of
the edge, measured along the axes, is at most `L / 2`. The diamonds of all
lattice edges tile the plane. -/
def diamond (L : ℝ) (a b : ℤ × ℤ) : Set ℂ :=
  {x | |x.re - L * (((a.1 : ℝ) + b.1) / 2)| + |x.im - L * (((a.2 : ℝ) + b.2) / 2)| ≤ L / 2}

theorem diamond_symm (L : ℝ) (a b : ℤ × ℤ) : diamond L a b = diamond L b a := by
  unfold diamond
  rw [add_comm (a.1 : ℝ), add_comm (a.2 : ℝ)]

theorem isClosed_diamond (L : ℝ) (a b : ℤ × ℤ) : IsClosed (diamond L a b) :=
  isClosed_le (((Complex.continuous_re.sub continuous_const).abs).add
    ((Complex.continuous_im.sub continuous_const).abs)) continuous_const

/-- The diamond of the edge from `p` to `a`, in coordinates around `p`. -/
theorem diamond_dir_iff {L : ℝ} {p a : ℤ × ℤ} {x : ℂ} :
    x ∈ diamond L p a ↔
      |x.re - L * p.1 - ((a.1 - p.1 : ℤ) : ℝ) * (L / 2)| +
        |x.im - L * p.2 - ((a.2 - p.2 : ℤ) : ℝ) * (L / 2)| ≤ L / 2 := by
  have e1 : x.re - L * p.1 - ((a.1 - p.1 : ℤ) : ℝ) * (L / 2) =
      x.re - L * (((p.1 : ℝ) + a.1) / 2) := by
    push_cast; ring
  have e2 : x.im - L * p.2 - ((a.2 - p.2 : ℤ) : ℝ) * (L / 2) =
      x.im - L * (((p.2 : ℝ) + a.2) / 2) := by
    push_cast; ring
  rw [e1, e2]
  rfl

/-- Every point of the plane is in the diamond of some lattice edge. -/
theorem exists_diamond {L : ℝ} (hL : 0 < L) (x : ℂ) :
    ∃ a b : ℤ × ℤ, UnitStep a b ∧ x ∈ diamond L a b := by
  have hL' : L ≠ 0 := hL.ne'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |x.re / L - k| ≤ 1 / 2 := ⟨_, abs_sub_round _⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, |x.im / L - j| ≤ 1 / 2 := ⟨_, abs_sub_round _⟩
  have hs : |x.re - L * k| ≤ L / 2 := by
    have e : x.re - L * k = L * (x.re / L - k) := by field_simp
    rw [e, abs_mul, abs_of_pos hL]
    have := mul_le_mul_of_nonneg_left hk hL.le
    linarith
  have ht : |x.im - L * j| ≤ L / 2 := by
    have e : x.im - L * j = L * (x.im / L - j) := by field_simp
    rw [e, abs_mul, abs_of_pos hL]
    have := mul_le_mul_of_nonneg_left hj hL.le
    linarith
  obtain ⟨s1, s2⟩ := abs_le.mp hs
  obtain ⟨t1, t2⟩ := abs_le.mp ht
  by_cases c1 : x.im - L * j ≤ x.re - L * k
  · by_cases c2 : -(x.im - L * j) ≤ x.re - L * k
    · refine ⟨(k, j), (k + 1, j), Or.inr ⟨rfl, Or.inl rfl⟩, diamond_dir_iff.mpr ?_⟩
      dsimp only
      push_cast
      apply abs_add_abs_le_of <;> linarith
    · have c2' := not_le.mp c2
      refine ⟨(k, j - 1), (k, j - 1 + 1), Or.inl ⟨rfl, Or.inl rfl⟩, diamond_dir_iff.mpr ?_⟩
      dsimp only
      push_cast
      apply abs_add_abs_le_of <;> linarith
  · have c1' := not_le.mp c1
    by_cases c2 : -(x.im - L * j) ≤ x.re - L * k
    · refine ⟨(k, j), (k, j + 1), Or.inl ⟨rfl, Or.inl rfl⟩, diamond_dir_iff.mpr ?_⟩
      dsimp only
      push_cast
      apply abs_add_abs_le_of <;> linarith
    · have c2' := not_le.mp c2
      refine ⟨(k - 1, j), (k - 1 + 1, j), Or.inr ⟨rfl, Or.inl rfl⟩, diamond_dir_iff.mpr ?_⟩
      dsimp only
      push_cast
      apply abs_add_abs_le_of <;> linarith

namespace GridEmbedding

/-! ## Holes of the board -/

/-- A point that is more than 1/2 from every lattice row and column is not
copper: it is in a hole. -/
theorem not_mem_corridors (e : GridEmbedding G) {L : ℝ} {y : ℂ}
    (hre : ∀ k : ℤ, 1 / 2 < |y.re - L * k|) (him : ∀ j : ℤ, 1 / 2 < |y.im - L * j|) :
    y ∉ e.corridors L 1 := by
  rintro ⟨u, v, huv, p, hp, h1, h2⟩
  obtain ⟨θ, -, -, pre, pim⟩ := mem_segment_latticePt hp
  rcases e.step u v huv with ⟨h, -⟩ | ⟨h, -⟩
  · have e1 : ((e.coord v).1 : ℝ) = (e.coord u).1 := by exact_mod_cast h.symm
    rw [pre, e1, sub_self, mul_zero, add_zero] at h1
    have := hre (e.coord u).1
    linarith
  · have e1 : ((e.coord v).2 : ℝ) = (e.coord u).2 := by exact_mod_cast h.symm
    rw [pim, e1, sub_self, mul_zero, add_zero] at h2
    have := him (e.coord u).2
    linarith

/-- The lattice edge from `a` to `b` is an edge of the graph. -/
def IsEdgeAt (e : GridEmbedding G) (a b : ℤ × ℤ) : Prop :=
  ∃ u v, G.Adj u v ∧ e.coord u = a ∧ e.coord v = b

theorem IsEdgeAt.symm {e : GridEmbedding G} {a b : ℤ × ℤ} (h : e.IsEdgeAt a b) :
    e.IsEdgeAt b a := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  exact ⟨v, u, huv.symm, hv, hu⟩

/-- Where the lattice edge to the right of `l` is missing from the graph, the
strip between its two ends is not copper. -/
theorem not_mem_of_missing_h (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ}
    (hno : ¬e.IsEdgeAt l (l.1 + 1, l.2)) {y : ℂ} (h1 : 1 / 2 < y.re - L * l.1)
    (h2 : y.re - L * l.1 < L - 1 / 2) (h3 : |y.im - L * l.2| < L - 1 / 2) :
    y ∉ e.corridors L 1 := by
  have hL0 : 0 < L := by linarith
  rintro ⟨u, v, huv, p, hp, hp1, hp2⟩
  obtain ⟨θ, h0, hθ, pre, pim⟩ := mem_segment_latticePt hp
  have hLθ0 : 0 ≤ L * θ := mul_nonneg hL0.le h0
  have hLθ1 : L * θ ≤ L := by nlinarith
  rcases e.step u v huv with ⟨h, -⟩ | ⟨h, hs | hs⟩
  · have e1 : ((e.coord v).1 : ℝ) = (e.coord u).1 := by exact_mod_cast h.symm
    rw [pre, e1, sub_self, mul_zero, add_zero] at hp1
    have := far_of_offset (lt_abs.mpr (Or.inl h1)) (abs_lt.mpr ⟨by linarith, h2⟩) (e.coord u).1
    linarith
  · have e2 : ((e.coord v).2 : ℝ) = (e.coord u).2 := by exact_mod_cast h.symm
    have e1 : ((e.coord v).1 : ℝ) = (e.coord u).1 + 1 := by exact_mod_cast hs
    rw [pim, e2, sub_self, mul_zero, add_zero] at hp2
    rw [pre, e1] at hp1
    obtain ⟨q1, q2⟩ := abs_le.mp hp1
    have hrow : (e.coord u).2 = l.2 := by
      by_contra hne
      have := far_of_ne h3 hne
      linarith
    have hc1 : (e.coord u).1 ≤ l.1 := int_le_of_mul_lt hL0 (by nlinarith)
    have hc2 : l.1 ≤ (e.coord u).1 := int_le_of_mul_lt hL0 (by nlinarith)
    exact hno ⟨u, v, huv, Prod.ext (le_antisymm hc1 hc2) hrow,
      Prod.ext (show (e.coord v).1 = l.1 + 1 by omega) (show (e.coord v).2 = l.2 by omega)⟩
  · have e2 : ((e.coord v).2 : ℝ) = (e.coord u).2 := by exact_mod_cast h.symm
    have e1 : ((e.coord u).1 : ℝ) = (e.coord v).1 + 1 := by exact_mod_cast hs
    rw [pim, e2, sub_self, mul_zero, add_zero] at hp2
    rw [pre, e1] at hp1
    obtain ⟨q1, q2⟩ := abs_le.mp hp1
    have hrow : (e.coord u).2 = l.2 := by
      by_contra hne
      have := far_of_ne h3 hne
      linarith
    have hc1 : (e.coord v).1 ≤ l.1 := int_le_of_mul_lt hL0 (by nlinarith)
    have hc2 : l.1 ≤ (e.coord v).1 := int_le_of_mul_lt hL0 (by nlinarith)
    exact hno ⟨v, u, huv.symm, Prod.ext (le_antisymm hc1 hc2) (h.symm.trans hrow),
      Prod.ext (show (e.coord u).1 = l.1 + 1 by omega) hrow⟩

/-- The same for the lattice edge above `l`. -/
theorem not_mem_of_missing_v (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ}
    (hno : ¬e.IsEdgeAt l (l.1, l.2 + 1)) {y : ℂ} (h1 : 1 / 2 < y.im - L * l.2)
    (h2 : y.im - L * l.2 < L - 1 / 2) (h3 : |y.re - L * l.1| < L - 1 / 2) :
    y ∉ e.corridors L 1 := by
  have hL0 : 0 < L := by linarith
  rintro ⟨u, v, huv, p, hp, hp1, hp2⟩
  obtain ⟨θ, h0, hθ, pre, pim⟩ := mem_segment_latticePt hp
  have hLθ0 : 0 ≤ L * θ := mul_nonneg hL0.le h0
  have hLθ1 : L * θ ≤ L := by nlinarith
  rcases e.step u v huv with ⟨h, hs | hs⟩ | ⟨h, -⟩
  · have e2 : ((e.coord v).1 : ℝ) = (e.coord u).1 := by exact_mod_cast h.symm
    have e1 : ((e.coord v).2 : ℝ) = (e.coord u).2 + 1 := by exact_mod_cast hs
    rw [pre, e2, sub_self, mul_zero, add_zero] at hp1
    rw [pim, e1] at hp2
    obtain ⟨q1, q2⟩ := abs_le.mp hp2
    have hcol : (e.coord u).1 = l.1 := by
      by_contra hne
      have := far_of_ne h3 hne
      linarith
    have hc1 : (e.coord u).2 ≤ l.2 := int_le_of_mul_lt hL0 (by nlinarith)
    have hc2 : l.2 ≤ (e.coord u).2 := int_le_of_mul_lt hL0 (by nlinarith)
    exact hno ⟨u, v, huv, Prod.ext hcol (le_antisymm hc1 hc2),
      Prod.ext (show (e.coord v).1 = l.1 by omega) (show (e.coord v).2 = l.2 + 1 by omega)⟩
  · have e2 : ((e.coord v).1 : ℝ) = (e.coord u).1 := by exact_mod_cast h.symm
    have e1 : ((e.coord u).2 : ℝ) = (e.coord v).2 + 1 := by exact_mod_cast hs
    rw [pre, e2, sub_self, mul_zero, add_zero] at hp1
    rw [pim, e1] at hp2
    obtain ⟨q1, q2⟩ := abs_le.mp hp2
    have hcol : (e.coord u).1 = l.1 := by
      by_contra hne
      have := far_of_ne h3 hne
      linarith
    have hc1 : (e.coord v).2 ≤ l.2 := int_le_of_mul_lt hL0 (by nlinarith)
    have hc2 : l.2 ≤ (e.coord v).2 := int_le_of_mul_lt hL0 (by nlinarith)
    exact hno ⟨v, u, huv.symm, Prod.ext (h.symm.trans hcol) (le_antisymm hc1 hc2),
      Prod.ext hcol (show (e.coord u).2 = l.2 + 1 by omega)⟩
  · have e1 : ((e.coord v).2 : ℝ) = (e.coord u).2 := by exact_mod_cast h.symm
    rw [pim, e1, sub_self, mul_zero, add_zero] at hp2
    have := far_of_offset (lt_abs.mpr (Or.inl h1)) (abs_lt.mpr ⟨by linarith, h2⟩) (e.coord u).2
    linarith

/-! ## Allowed points and diamonds -/

/-- An allowed point in the diamond of a horizontal lattice edge that is
missing from the graph is one of the two ends of the edge. -/
theorem eq_end_of_missing_h (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ}
    (hno : ¬e.IsEdgeAt l (l.1 + 1, l.2)) {x : ℂ} (hx : x ∈ diamond L l (l.1 + 1, l.2))
    (hall : ball x (1 / 2) ⊆ e.corridors L 1) :
    x = latticePt L l ∨ x = latticePt L (l.1 + 1, l.2) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  by_cases hs0 : x.re - L * l.1 = 0
  · left
    apply Complex.ext
    · rw [latticePt_re]; linarith
    · rw [latticePt_im]; linarith
  · by_cases hsL : x.re - L * l.1 = L
    · right
      apply Complex.ext
      · rw [latticePt_re]; push_cast; linarith
      · rw [latticePt_im]; linarith
    · exfalso
      have hpos : 0 < x.re - L * l.1 := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
      have hlt : x.re - L * l.1 < L := lt_of_le_of_ne (by linarith) hsL
      obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_shift hL hpos hlt
      have hy : x + (δ : ℂ) ∈ ball x (1 / 2) := by
        rw [mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
        exact hδ
      refine e.not_mem_of_missing_h hL hno ?_ ?_ ?_ (hall hy)
      · rw [Complex.add_re, Complex.ofReal_re]; linarith
      · rw [Complex.add_re, Complex.ofReal_re]; linarith
      · rw [Complex.add_im, Complex.ofReal_im, add_zero]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The same for a vertical lattice edge. -/
theorem eq_end_of_missing_v (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ}
    (hno : ¬e.IsEdgeAt l (l.1, l.2 + 1)) {x : ℂ} (hx : x ∈ diamond L l (l.1, l.2 + 1))
    (hall : ball x (1 / 2) ⊆ e.corridors L 1) :
    x = latticePt L l ∨ x = latticePt L (l.1, l.2 + 1) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  by_cases hs0 : x.im - L * l.2 = 0
  · left
    apply Complex.ext
    · rw [latticePt_re]; linarith
    · rw [latticePt_im]; linarith
  · by_cases hsL : x.im - L * l.2 = L
    · right
      apply Complex.ext
      · rw [latticePt_re]; linarith
      · rw [latticePt_im]; push_cast; linarith
    · exfalso
      have hpos : 0 < x.im - L * l.2 := lt_of_le_of_ne (by linarith) (Ne.symm hs0)
      have hlt : x.im - L * l.2 < L := lt_of_le_of_ne (by linarith) hsL
      obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_shift hL hpos hlt
      have hy : x + (⟨0, δ⟩ : ℂ) ∈ ball x (1 / 2) := by
        rw [mem_ball, Complex.dist_eq, add_sub_cancel_left]
        apply lt_of_sq_lt_sq_of_pos (by norm_num)
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only
        have := abs_lt.mp hδ
        nlinarith
      have e1 : (x + (⟨0, δ⟩ : ℂ)).re - L * l.1 = x.re - L * l.1 := by
        change x.re + 0 - L * (l.1 : ℝ) = x.re - L * l.1
        ring
      have e2 : (x + (⟨0, δ⟩ : ℂ)).im - L * l.2 = x.im - L * l.2 + δ := by
        change x.im + δ - L * (l.2 : ℝ) = x.im - L * l.2 + δ
        ring
      refine e.not_mem_of_missing_v hL hno ?_ ?_ ?_ (hall hy)
      · rw [e2]; linarith
      · rw [e2]; linarith
      · rw [e1]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- An allowed point in the diamond of a lattice edge that is missing from the
graph is one of the two ends of the edge. -/
theorem eq_end_of_missing (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {a b : ℤ × ℤ}
    (hab : UnitStep a b) (hno : ¬e.IsEdgeAt a b) {x : ℂ} (hx : x ∈ diamond L a b)
    (hall : ball x (1 / 2) ⊆ e.corridors L 1) : x = latticePt L a ∨ x = latticePt L b := by
  rcases hab with ⟨h, hs | hs⟩ | ⟨h, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h.symm hs
    exact e.eq_end_of_missing_v hL hno hx hall
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h hs
    rw [diamond_symm] at hx
    exact (e.eq_end_of_missing_v hL (fun h' => hno h'.symm) hx hall).symm
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h.symm
    exact e.eq_end_of_missing_h hL hno hx hall
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h
    rw [diamond_symm] at hx
    exact (e.eq_end_of_missing_h hL (fun h' => hno h'.symm) hx hall).symm

/-- A copper point in the diamond of a horizontal lattice edge is within 1/2
of the edge. -/
theorem mem_tube_of_diamond_h (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ}
    {x : ℂ} (hx : x ∈ diamond L l (l.1 + 1, l.2)) (hxP : x ∈ e.corridors L 1) :
    x ∈ tube (1 / 2) (latticePt L l) (latticePt L (l.1 + 1, l.2)) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  have ht : |x.im - L * l.2| ≤ 1 / 2 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have hts : |x.im - L * l.2| ≤ x.re - L * l.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hts' : |x.im - L * l.2| ≤ L - (x.re - L * l.1) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine e.not_mem_corridors (far_of_offset (n := l.1) ?_ ?_)
      (far_of_offset (n := l.2) hcon ?_) hxP
    · exact lt_abs.mpr (Or.inl (by linarith))
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · linarith
  have hle : L * (l.1 : ℝ) ≤ L * (((l.1 + 1, l.2) : ℤ × ℤ).1 : ℝ) := by
    push_cast; nlinarith
  apply mem_tube_of_im
  · rfl
  · rw [latticePt_re, latticePt_re, uIcc_of_le hle]
    exact ⟨by linarith, by push_cast; linarith⟩
  · rw [latticePt_im]; exact ht

/-- The same for a vertical lattice edge. -/
theorem mem_tube_of_diamond_v (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ}
    {x : ℂ} (hx : x ∈ diamond L l (l.1, l.2 + 1)) (hxP : x ∈ e.corridors L 1) :
    x ∈ tube (1 / 2) (latticePt L l) (latticePt L (l.1, l.2 + 1)) := by
  have hd := diamond_dir_iff.mp hx
  dsimp only at hd
  push_cast at hd
  obtain ⟨d1, d2, d3, d4⟩ := abs4 hd
  have ht : |x.re - L * l.1| ≤ 1 / 2 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have hts : |x.re - L * l.1| ≤ x.im - L * l.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hts' : |x.re - L * l.1| ≤ L - (x.im - L * l.2) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    refine e.not_mem_corridors (far_of_offset (n := l.1) hcon ?_)
      (far_of_offset (n := l.2) ?_ ?_) hxP
    · linarith
    · exact lt_abs.mpr (Or.inl (by linarith))
    · exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hle : L * (l.2 : ℝ) ≤ L * (((l.1, l.2 + 1) : ℤ × ℤ).2 : ℝ) := by
    push_cast; nlinarith
  apply mem_tube_of_re
  · rfl
  · rw [latticePt_im, latticePt_im, uIcc_of_le hle]
    exact ⟨by linarith, by push_cast; linarith⟩
  · rw [latticePt_re]; exact ht

/-- A copper point in the diamond of a lattice edge is within 1/2 of the edge. -/
theorem mem_tube_of_diamond (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {a b : ℤ × ℤ}
    (hab : UnitStep a b) {x : ℂ} (hx : x ∈ diamond L a b) (hxP : x ∈ e.corridors L 1) :
    x ∈ tube (1 / 2) (latticePt L a) (latticePt L b) := by
  rcases hab with ⟨h, hs | hs⟩ | ⟨h, hs | hs⟩
  · obtain rfl : b = (a.1, a.2 + 1) := Prod.ext h.symm hs
    exact e.mem_tube_of_diamond_v hL hx hxP
  · obtain rfl : a = (b.1, b.2 + 1) := Prod.ext h hs
    rw [diamond_symm] at hx
    rw [tube_symm]
    exact e.mem_tube_of_diamond_v hL hx hxP
  · obtain rfl : b = (a.1 + 1, a.2) := Prod.ext hs h.symm
    exact e.mem_tube_of_diamond_h hL hx hxP
  · obtain rfl : a = (b.1 + 1, b.2) := Prod.ext hs h
    rw [diamond_symm] at hx
    rw [tube_symm]
    exact e.mem_tube_of_diamond_h hL hx hxP

/-- An allowed point on a diagonal through a lattice point is within 1/4 of
it: farther out, the corner of the hole next to the diagonal is closer than
1/2. -/
theorem dist_lt_of_diag (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {l : ℤ × ℤ} {x : ℂ}
    (hall : ball x (1 / 2) ⊆ e.corridors L 1)
    (hd : x.re - L * l.1 = x.im - L * l.2 ∨ x.re - L * l.1 = -(x.im - L * l.2))
    (hs1 : -(L / 2) ≤ x.re - L * l.1) (hs2 : x.re - L * l.1 ≤ L / 2) :
    dist x (latticePt L l) < 1 / 4 := by
  -- no point of a hole is closer than 1/2 to `x`
  have nh : ∀ δ1 δ2 : ℝ, δ1 ^ 2 + δ2 ^ 2 < 1 / 4 → 1 / 2 < |x.re - L * l.1 + δ1| →
      |x.re - L * l.1 + δ1| < L - 1 / 2 → 1 / 2 < |x.im - L * l.2 + δ2| →
      |x.im - L * l.2 + δ2| < L - 1 / 2 → False := by
    intro δ1 δ2 hδ h1 h2 h3 h4
    have hy : x + (⟨δ1, δ2⟩ : ℂ) ∈ ball x (1 / 2) := by
      rw [mem_ball, Complex.dist_eq, add_sub_cancel_left]
      apply lt_of_sq_lt_sq_of_pos (by norm_num)
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only
      nlinarith
    have e1 : (x + (⟨δ1, δ2⟩ : ℂ)).re - L * l.1 = x.re - L * l.1 + δ1 := by
      change x.re + δ1 - L * (l.1 : ℝ) = x.re - L * l.1 + δ1
      ring
    have e2 : (x + (⟨δ1, δ2⟩ : ℂ)).im - L * l.2 = x.im - L * l.2 + δ2 := by
      change x.im + δ2 - L * (l.2 : ℝ) = x.im - L * l.2 + δ2
      ring
    exact e.not_mem_corridors
      (far_of_offset (n := l.1) (by rw [e1]; exact h1) (by rw [e1]; exact h2))
      (far_of_offset (n := l.2) (by rw [e2]; exact h3) (by rw [e2]; exact h4)) (hall hy)
  -- so the point is at most 0.17 along the diagonal
  have quad : ∀ σ τ : ℝ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ∀ q : ℝ,
      x.re - L * l.1 = σ * q → x.im - L * l.2 = τ * q → 0 ≤ q → q ≤ 17 / 100 := by
    intro σ τ hσ hτ q hsq htq hq0
    by_contra hc
    have hc := not_le.mp hc
    have hqL : q ≤ L / 2 := by
      rcases hσ with rfl | rfl <;> linarith
    by_cases hbig : 1 / 2 < q
    · apply nh 0 0 (by norm_num)
      · rw [add_zero, hsq, abs_sign_mul hσ hq0]; exact hbig
      · rw [add_zero, hsq, abs_sign_mul hσ hq0]; linarith
      · rw [add_zero, htq, abs_sign_mul hτ hq0]; exact hbig
      · rw [add_zero, htq, abs_sign_mul hτ hq0]; linarith
    · have hbig' := not_lt.mp hbig
      have hc1 : 0 < 13 / 25 - q := by linarith
      have hc2 : 13 / 25 - q < 7 / 20 := by linarith
      have hcc : (13 / 25 - q) ^ 2 < (7 / 20) ^ 2 := by
        nlinarith [mul_pos (sub_pos.mpr hc2) (by linarith : (0 : ℝ) < 7 / 20 + (13 / 25 - q))]
      have es : x.re - L * l.1 + σ * (13 / 25 - q) = σ * (13 / 25) := by rw [hsq]; ring
      have et : x.im - L * l.2 + τ * (13 / 25 - q) = τ * (13 / 25) := by rw [htq]; ring
      apply nh (σ * (13 / 25 - q)) (τ * (13 / 25 - q))
      · rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> nlinarith
      · rw [es, abs_sign_mul hσ (by norm_num)]; norm_num
      · rw [es, abs_sign_mul hσ (by norm_num)]; linarith
      · rw [et, abs_sign_mul hτ (by norm_num)]; norm_num
      · rw [et, abs_sign_mul hτ (by norm_num)]; linarith
  have hfin : ∀ q : ℝ, 0 ≤ q → q ≤ 17 / 100 → (x.re - L * l.1) ^ 2 = q ^ 2 →
      (x.im - L * l.2) ^ 2 = q ^ 2 → dist x (latticePt L l) < 1 / 4 := by
    intro q hq0 hq hs ht
    have hq2 : q ^ 2 ≤ (17 / 100) ^ 2 := pow_le_pow_left₀ hq0 hq 2
    apply lt_of_sq_lt_sq_of_pos (by norm_num)
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      latticePt_re, latticePt_im]
    nlinarith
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

/-- An allowed point in the diamonds of two different lattice edges at `p` is
within 1/4 of `p`. -/
theorem dist_lt_of_two_diamonds (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L)
    {p a b : ℤ × ℤ} (hpa : UnitStep p a) (hpb : UnitStep p b) (hab : a ≠ b) {x : ℂ}
    (hxa : x ∈ diamond L p a) (hxb : x ∈ diamond L p b)
    (hall : ball x (1 / 2) ⊆ e.corridors L 1) : dist x (latticePt L p) < 1 / 4 := by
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
  have key : (x.re - L * p.1 = x.im - L * p.2 ∨ x.re - L * p.1 = -(x.im - L * p.2)) ∧
      -(L / 2) ≤ x.re - L * p.1 ∧ x.re - L * p.1 ≤ L / 2 := by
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
  exact e.dist_lt_of_diag hL hall key.1 key.2.1 key.2.2

/-- Every allowed point is within 1/4 of a vertex or in the diamond of an edge
of the graph. -/
theorem fine_cover (e : GridEmbedding G) {L : ℝ} (hL : 3 / 2 ≤ L) {x : ℂ}
    (hall : ball x (1 / 2) ⊆ e.corridors L 1) :
    (∃ v, dist x (e.pos L v) ≤ 1 / 4) ∨
      ∃ u v, G.Adj u v ∧ x ∈ diamond L (e.coord u) (e.coord v) := by
  have hL0 : 0 < L := by linarith
  have hxP : x ∈ e.corridors L 1 := hall (mem_ball_self (by norm_num))
  obtain ⟨a, b, hab, hxd⟩ := exists_diamond hL0 x
  by_cases hE : e.IsEdgeAt a b
  · obtain ⟨u, v, huv, rfl, rfl⟩ := hE
    exact Or.inr ⟨u, v, huv, hxd⟩
  · left
    have hend := e.eq_end_of_missing hL hab hE hxd hall
    -- `x` is a lattice point in the copper, so it is a vertex
    have hvert : ∀ a : ℤ × ℤ, x = latticePt L a → ∃ v, dist x (e.pos L v) ≤ 1 / 4 := by
      intro a ha
      obtain ⟨u, v, huv, p, hp, h1, h2⟩ := hxP
      have hclose : dist x p ≤ 1 := by
        rw [Complex.dist_eq]
        have := Complex.norm_le_abs_re_add_abs_im (x - p)
        rw [Complex.sub_re, Complex.sub_im] at this
        linarith
      by_cases hu : a = e.coord u
      · refine ⟨u, ?_⟩
        rw [ha, hu]
        change dist (latticePt L (e.coord u)) (latticePt L (e.coord u)) ≤ 1 / 4
        rw [dist_self]; norm_num
      · by_cases hv : a = e.coord v
        · refine ⟨v, ?_⟩
          rw [ha, hv]
          change dist (latticePt L (e.coord v)) (latticePt L (e.coord v)) ≤ 1 / 4
          rw [dist_self]; norm_num
        · have := lattice_far_ve hL0.le (e.step u v huv) hu hv hp
          rw [← ha] at this
          linarith
    rcases hend with h | h
    · exact hvert a h
    · exact hvert b h

/-! ## The layout and the theorems -/

/-- The layout for corridors of width 1 on the grid: rooms of radius 1/4, and
the cell of an edge is its diamond. -/
noncomputable def fineLayout (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u) {g c r L : ℝ}
    (hL : 3 / 2 ≤ L) (hg : 0 ≤ g) (hgL : 1 + g ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4)
    (hc : 1 / 2 + c + r ≤ L) : Layout G ℂ where
  pos := e.pos L
  P := e.corridors L 1
  cell := fun u v => diamond L (e.coord u) (e.coord v)
  w := 1
  g := g
  c := c
  h := 1 / 2
  ρ := 1 / 4
  r := r
  D := L
  hw := by norm_num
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
    have hxp' : ‖x - p‖ ≤ 1 / 2 := by rw [← Complex.dist_eq]; exact hxp
    have h1 := Complex.abs_re_le_norm (x - p)
    have h2 := Complex.abs_im_le_norm (x - p)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    exact ⟨u, v, huv, p, hp, h1.trans hxp', h2.trans hxp'⟩
  cell_closed := fun _ _ => isClosed_diamond _ _ _
  cell_symm := fun _ _ => diamond_symm _ _ _
  cell_tube := fun u v huv x hx hxc =>
    e.mem_tube_of_diamond hL (e.step u v huv) hxc (hx (mem_ball_self (by norm_num)))
  cover := fun x hx => e.fine_cover hL hx
  corner := fun v a b hva hvb hab x hx hxa hxb =>
    e.dist_lt_of_two_diamonds hL (e.step v a hva) (e.step v b hvb) (fun h => hab (e.inj h))
      hxa hxb hx

/-- **Grid graphs, every gap.** Let `G` be drawn on the square grid with
pitch `L ≥ 3/2`, corridors of width 1, any gap `g ≥ 0` with `1 + g ≤ L`, and
pads of radius `r ≤ 1/4` at the terminal vertices. Then the board has a split
for the terminal sets `R` and `B` if and only if `G` has two disjoint connected
subgraphs through `R` and `B`. -/
theorem hasSplit_iff_of_gap [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {g c r L : ℝ} (hL : 3 / 2 ≤ L) (hg : 0 ≤ g) (hgL : 1 + g ≤ L) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hc : 1 / 2 + c + r ≤ L) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    HasSplit (e.corridors L 1) 1 g c r (e.pos L) R B ↔ TwoDisjointConnected G R B :=
  (e.fineLayout hnbr hL hg hgL hr0 hr hc).hasSplit_iff hR hB

/-- The same when the skeletons may be arbitrary connected sets. -/
theorem split_iff_of_gap [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {g c r L : ℝ} (hL : 3 / 2 ≤ L) (hg : 0 ≤ g) (hgL : 1 + g ≤ L) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hc : 1 / 2 + c + r ≤ L) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplitOf (e.corridors L 1) 1 g c r (e.pos L) R B S₁ S₂) ↔
      TwoDisjointConnected G R B :=
  (e.fineLayout hnbr hL hg hgL hr0 hr hc).split_iff hR hB

/-- **Main theorem, every gap from 0 to the width.** Take a connected graph
drawn on the square grid, with corridors of width 1 at lattice pitch 2 (so the
holes of the board are unit squares), clearance 0, pads of radius 1/4 and any
gap `0 ≤ g ≤ 1`. The board has a split if and only if the partial two-colouring
`A`, `B` of the vertices can be completed so that both colours are connected. -/
theorem hasSplit_iff_partitionCompletion_of_gap [Finite V] [Nontrivial V]
    (e : GridEmbedding G) (hG : G.Preconnected) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit (e.corridors 2 1) 1 g 0 (1 / 4) (e.pos 2) A B ↔ PartitionCompletion G A B := by
  rw [partitionCompletion_iff hG]
  exact e.hasSplit_iff_of_gap (exists_adj_of_preconnected hG) (by norm_num) hg0 (by linarith)
    (by norm_num) (by norm_num) (by norm_num) hA hB

end GridEmbedding

/-- **The full grid, every gap from 0 to the width.** On the `m × n` grid graph
(`m ≥ 2`, `n ≥ 1`), drawn with pitch 2 and corridors of width 1: for every gap
`0 ≤ g ≤ 1` the board has a split if and only if the partial two-colouring
`A`, `B` can be completed with both colours connected. -/
theorem rectGrid_hasSplit_iff_of_gap (m n : ℕ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) 1 g 0 (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  (rectGridEmbedding _ _).hasSplit_iff_partitionCompletion_of_gap
    ((SimpleGraph.connected_pathGraph_add_one _).boxProd
      (SimpleGraph.connected_pathGraph_add_one _)).preconnected hg0 hg1 hA hB

end SplitPlane

#print axioms SplitPlane.GridEmbedding.hasSplit_iff_of_gap
#print axioms SplitPlane.rectGrid_hasSplit_iff_of_gap
