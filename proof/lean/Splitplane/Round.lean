import Mathlib
import Splitplane.General

/-!
# Round obstacles in a plain rectangle

Corollary 2 of the note: round obstacles in place of the square holes. The region is the plain
rectangle, without holes. The obstacles are closed discs of any radii at any
places; a disc of radius 0 is a point. The grid graph is drawn with pitch 2,
so the streets (the corridors) are 1 wide and the blocks between them are open
squares of side 1. Two things are asked, for a clearance `c` and a tolerance
`δ`:

1. *The streets are free.* No centre of an obstacle is in a street, and the
   open disc of radius `s + c` around the centre of an obstacle of radius `s`
   does not meet a street.
2. *The blocks are filled, up to `δ`.* Every point of the rectangle outside the
   streets is within `s + c + δ` of the centre of some obstacle of radius `s`.

Then, for nets of width `w ≤ 1` with `w - 2 δ > 1 / √2`, the board has a split
if and only if the colouring of the grid graph can be completed.

* `discUnion`: the union of the discs. `O` is a set of pairs (centre, radius).
* `rectGrid_hasTreeSplitRound_iff`, `rectGrid_hasSplitRound_iff`: the theorem,
  with trees and with connected unions of segments.
* `rectGrid_width_gap_round`: the two statements about the largest width.
* `vias k`: in every block a `k × k` array of centres with spacing `1 / k`.
  `rectGrid_hasTreeSplitObst_vias_iff`: the theorem for equal discs of radius
  `s` at these centres, with `s + c ≤ 1 / (2 k)`.
  `rectGrid_hasTreeSplitObst_vias_iff_touching`: when `s + c = 1 / (2 k)` it
  holds for `w - 21 / (50 k) > 1 / √2`. `rectGrid_hasTreeSplitObst_four_vias_iff`:
  four discs per block (`k = 2`) and every width `23/25 ≤ w ≤ 1`.
  `rectGrid_width_gap_vias`: with fine enough arrays every factor below `√2`
  is reached. `legal_vias`: the instance is legal when `2 s < 1 / k`.
  `yesInstanceVias`, `noInstanceVias`: a board with a split and one without.
-/

open Set Metric

namespace SplitPlane

/-! ## Discs of any radii -/

/-- The union of round obstacles. `O` is a set of pairs (centre, radius). -/
noncomputable def discUnion (O : Set (ℂ × ℝ)) : Set ℂ := ⋃ o ∈ O, closedBall o.1 o.2

theorem mem_discUnion {O : Set (ℂ × ℝ)} {t : ℂ} :
    t ∈ discUnion O ↔ ∃ o ∈ O, t ∈ closedBall o.1 o.2 := by
  simp only [discUnion, mem_iUnion, exists_prop]

/-- A point within `r + ρ` of the centre of a closed disc of radius `r` is
within `ρ` of a point of the disc. -/
theorem exists_mem_closedBall_dist_le (a y : ℂ) {r ρ : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    (h : dist y a ≤ r + ρ) : ∃ t ∈ closedBall a r, dist y t ≤ ρ := by
  by_cases hya : dist y a ≤ r
  · exact ⟨y, mem_closedBall.mpr hya, by rw [dist_self]; exact hρ⟩
  · rw [not_le] at hya
    have hd : 0 < dist y a := lt_of_le_of_lt hr hya
    refine ⟨a + (r / dist y a) • (y - a), ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr hd.le), ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']
    · have e : y - (a + (r / dist y a) • (y - a)) = (1 - r / dist y a) • (y - a) := by
        rw [sub_smul, one_smul]
        abel
      have h1 : 0 ≤ 1 - r / dist y a := by
        rw [sub_nonneg, div_le_one hd]
        exact hya.le
      rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg h1, ← dist_eq_norm, sub_mul, one_mul,
        div_mul_cancel₀ _ hd.ne']
      linarith

/-- Condition 1 for discs: a net that runs inside `K` keeps its clearance. -/
theorem round_free {K : Set ℂ} {O : Set (ℂ × ℝ)} {w c : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hrad : ∀ o ∈ O, 0 ≤ o.2)
    (hfree : ∀ o ∈ O, o.1 ∉ K ∧ Disjoint (ball o.1 (o.2 + c)) K) :
    ∀ x, ball x (w / 2) ⊆ K → ∀ t ∈ discUnion O, w / 2 + c ≤ dist x t := by
  intro x hin t ht
  obtain ⟨o, ho, hto⟩ := mem_discUnion.mp ht
  exact clear_of_inside_corridors (Z := {o.1}) hw hc (hrad o ho)
    (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact (hfree o ho).1)
    (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact (hfree o ho).2) hin o.1 rfl t hto

/-- Condition 2 for discs, in the form that the general theorem asks. -/
theorem round_blocked {P K : Set ℂ} {O : Set (ℂ × ℝ)} {c δ : ℝ} (hδ0 : 0 ≤ δ) (hc : 0 ≤ c)
    (hrad : ∀ o ∈ O, 0 ≤ o.2)
    (hblocked : ∀ y ∈ P, y ∉ K → ∃ o ∈ O, dist y o.1 ≤ o.2 + c + δ) :
    ∀ y ∈ P, y ∉ K → (∃ z, z ∉ P ∧ dist y z ≤ δ) ∨ ∃ t ∈ discUnion O, dist y t ≤ δ + c := by
  intro y hy hyK
  obtain ⟨o, ho, hd⟩ := hblocked y hy hyK
  obtain ⟨t, ht, hdt⟩ := exists_mem_closedBall_dist_le o.1 y (hrad o ho)
    (by linarith : 0 ≤ δ + c) (by linarith)
  exact Or.inr ⟨t, mem_discUnion.mpr ⟨o, ho, ht⟩, hdt⟩

/-- **Round obstacles in a plain rectangle.** The grid graph is drawn with
pitch 2. The region is the rectangle, and the obstacles are the closed discs
`O`, of any radii at any places. If (1) every obstacle with its clearance stays
out of the streets and (2) every point of the rectangle outside the streets is
within `δ` of an obstacle with its clearance, then for every width `w ≤ 1` with
`w - 2 δ > 1 / √2` the board has a split whose skeletons are trees if and only
if the colouring of the grid graph can be completed. -/
theorem rectGrid_hasTreeSplitRound_iff (m n : ℕ) {w g c δ : ℝ} {O : Set (ℂ × ℝ)}
    (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc0 : 0 ≤ c) (hc : w / 2 + c + 1 / 4 ≤ 2)
    (hrad : ∀ o ∈ O, 0 ≤ o.2)
    (hfree : ∀ o ∈ O, o.1 ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ∧
      Disjoint (ball o.1 (o.2 + c)) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hblocked : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 →
      ∃ o ∈ O, dist y o.1 ≤ o.2 + c + δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitAvoiding (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (discUnion O) ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasTreeSplitAvoiding_iff_of_free m n (L := 2) (by norm_num) hδ0 hwδ hw hw1 hg hgw hc
    (corridors_subset_discRect m n) (round_free (by linarith) hc0 hrad hfree)
    (round_blocked hδ0 hc0 hrad hblocked) hA hB

/-- The same when a skeleton is any connected finite union of segments. -/
theorem rectGrid_hasSplitRound_iff (m n : ℕ) {w g c δ : ℝ} {O : Set (ℂ × ℝ)}
    (hδ0 : 0 ≤ δ) (hwδ : 0 < w - 2 * δ) (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgw : w + g ≤ 2) (hc0 : 0 ≤ c) (hc : w / 2 + c + 1 / 4 ≤ 2)
    (hrad : ∀ o ∈ O, 0 ≤ o.2)
    (hfree : ∀ o ∈ O, o.1 ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ∧
      Disjoint (ball o.1 (o.2 + c)) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hblocked : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 →
      ∃ o ∈ O, dist y o.1 ≤ o.2 + c + δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitAvoiding (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (discUnion O) ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  rectGrid_hasSplitAvoiding_iff_of_free m n (L := 2) (by norm_num) hδ0 hwδ hw hw1 hg hgw hc
    (corridors_subset_discRect m n) (round_free (by linarith) hc0 hrad hfree)
    (round_blocked hδ0 hc0 hrad hblocked) hA hB

/-- **The largest width, with round obstacles.** With the board as in
`rectGrid_hasTreeSplitRound_iff`, a gap `0 ≤ g ≤ 1` and `δ ≤ 1/7`: if the
colouring can be completed there is a split of width 1 whose skeletons are
trees. If it cannot, there is no split of any width `w` with
`w - 2 δ > 1 / √2`. -/
theorem rectGrid_width_gap_round (m n : ℕ) {g c δ : ℝ} {O : Set (ℂ × ℝ)} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 7) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 5 / 4)
    (hrad : ∀ o ∈ O, 0 ≤ o.2)
    (hfree : ∀ o ∈ O, o.1 ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 ∧
      Disjoint (ball o.1 (o.2 + c)) ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1))
    (hblocked : ∀ y ∈ discRect ((m : ℤ) + 1) (n : ℤ),
      y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1 →
      ∃ o ∈ O, dist y o.1 ≤ o.2 + c + δ)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasTreeSplitAvoiding (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (discUnion O)) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, 0 < w - 2 * δ →
        1 < 2 * (w - 2 * δ) ^ 2 →
        ¬HasSplitAvoiding (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (discUnion O)) := by
  have hone := rectGrid_hasSplitRound_iff m n hδ0 (unit_width_bounds hδ).1
    (unit_width_bounds hδ).2 le_rfl hg0 (by linarith) hc0 (by linarith) hrad hfree hblocked hA hB
  refine ⟨(rectGrid_hasTreeSplitRound_iff m n hδ0 (unit_width_bounds hδ).1
    (unit_width_bounds hδ).2 le_rfl hg0 (by linarith) hc0 (by linarith) hrad hfree hblocked hA
    hB).mpr, fun hno w hwδ hw hsplit => hno ?_⟩
  rcases le_total w 1 with hw1 | hw1
  · exact (rectGrid_hasSplitRound_iff m n hδ0 hwδ hw hw1 hg0 (by linarith) hc0 (by linarith) hrad
      hfree hblocked hA hB).mp hsplit
  · exact hone.mp (hsplit.mono_width hw1)

/-! ## An array of discs in every block -/

/-- The centres of the vias: in every block of the grid a `k × k` array with
spacing `1 / k`. The block of cell `(i, j)` is the open square with corner
`(2 i + 1/2, 2 j + 1/2)` and side 1; it is cut into `k × k` squares of side
`1 / k`, and the centres of these squares are taken. -/
def vias (k : ℕ) (M N : ℤ) : Set ℂ :=
  {z | ∃ i j a b : ℤ, 0 ≤ i ∧ i < M ∧ 0 ≤ j ∧ j < N ∧ 0 ≤ a ∧ a < k ∧ 0 ≤ b ∧ b < k ∧
    z = ⟨2 * (i : ℝ) + 1 / 2 + (2 * (a : ℝ) + 1) / (2 * k),
      2 * (j : ℝ) + 1 / 2 + (2 * (b : ℝ) + 1) / (2 * k)⟩}

theorem via_coord_eq {k : ℕ} (hk : 0 < k) (i a : ℤ) :
    2 * (i : ℝ) + 1 / 2 + (2 * (a : ℝ) + 1) / (2 * k) =
      2 * (i : ℝ) + 1 + ((2 * a + 1 - (k : ℤ) : ℤ) : ℝ) / (2 * k) := by
  have hK : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  push_cast
  field_simp
  ring

/-- The vias are among the pinholes of the same fineness. -/
theorem vias_subset_pinholes {k : ℕ} (hk : 0 < k) (M N : ℤ) : vias k M N ⊆ pinholes k M N := by
  rintro z ⟨i, j, a, b, hi0, hi, hj0, hj, ha0, ha, hb0, hb, rfl⟩
  refine ⟨i, j, 2 * a + 1 - (k : ℤ), 2 * b + 1 - (k : ℤ), hi0, hi, hj0, hj, by omega, by omega,
    by omega, by omega, ?_⟩
  rw [via_coord_eq hk i a, via_coord_eq hk j b]

theorem exists_via_offset {k : ℕ} (hk : 0 < k) {t : ℝ} (h1 : 0 < t) (h2 : t < 1) :
    ∃ a : ℤ, 0 ≤ a ∧ a < k ∧ |t - (2 * (a : ℝ) + 1) / (2 * k)| ≤ 1 / (2 * (k : ℝ)) := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK2 : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  obtain ⟨f, f_le, f_lt⟩ : ∃ f : ℤ, (f : ℝ) ≤ (k : ℝ) * t ∧ (k : ℝ) * t < (f : ℝ) + 1 :=
    ⟨⌊(k : ℝ) * t⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  have t1 : 0 < (k : ℝ) * t := mul_pos hK h1
  have t2 : (k : ℝ) * t < (k : ℝ) := by nlinarith
  have hf1 : 0 ≤ f := by
    have h : ((-1 : ℤ) : ℝ) < (f : ℝ) := by push_cast; linarith
    have h' : (-1 : ℤ) < f := by exact_mod_cast h
    omega
  have hf2 : f < (k : ℤ) := by
    have h : (f : ℝ) < ((k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h
  refine ⟨f, hf1, hf2, ?_⟩
  have e : t - (2 * (f : ℝ) + 1) / (2 * k) = (2 * ((k : ℝ) * t - f) - 1) / (2 * k) := by
    field_simp
    ring
  have habs : |2 * ((k : ℝ) * t - f) - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  rw [e, abs_div, abs_of_pos hK2]
  exact div_le_div_of_nonneg_right habs hK2.le

/-- Every point of the rectangle outside the streets is within `0.71 / k` of
the centre of a via. -/
theorem vias_dense {k : ℕ} (hk : 0 < k) (m n : ℕ) {y : ℂ}
    (hy : y ∈ discRect ((m : ℤ) + 1) (n : ℤ))
    (hyc : y ∉ (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) :
    ∃ z ∈ vias k ((m : ℤ) + 1) (n : ℤ), dist y z ≤ 71 / (100 * (k : ℝ)) := by
  obtain ⟨i, j, hi0, hi1, hj0, hj1, h1, h2, h3, h4⟩ := rectGrid_exists_cell m n hy hyc
  obtain ⟨a, ha1, ha2, ha⟩ := exists_via_offset hk (t := y.re - (2 * (i : ℝ) + 1 / 2))
    (by linarith) (by linarith)
  obtain ⟨b, hb1, hb2, hb⟩ := exists_via_offset hk (t := y.im - (2 * (j : ℝ) + 1 / 2))
    (by linarith) (by linarith)
  refine ⟨⟨2 * (i : ℝ) + 1 / 2 + (2 * (a : ℝ) + 1) / (2 * k),
    2 * (j : ℝ) + 1 / 2 + (2 * (b : ℝ) + 1) / (2 * k)⟩,
    ⟨i, j, a, b, hi0, hi1, hj0, hj1, ha1, ha2, hb1, hb2, rfl⟩, ?_⟩
  have e : (71 : ℝ) / (100 * (k : ℝ)) = 71 / 50 * (1 / (2 * (k : ℝ))) := by ring
  rw [e]
  apply dist_le_of_coords_le (spacing_pos hk).le
  · rw [show y.re - (2 * (i : ℝ) + 1 / 2 + (2 * (a : ℝ) + 1) / (2 * k)) =
      y.re - (2 * (i : ℝ) + 1 / 2) - (2 * (a : ℝ) + 1) / (2 * k) by ring]
    exact ha
  · rw [show y.im - (2 * (j : ℝ) + 1 / 2 + (2 * (b : ℝ) + 1) / (2 * k)) =
      y.im - (2 * (j : ℝ) + 1 / 2) - (2 * (b : ℝ) + 1) / (2 * k) by ring]
    exact hb

/-- **A `k × k` array of round obstacles in every block.** The region is the
plain rectangle. The obstacles are the closed discs of radius `s` around the
vias, and `s + c ≤ 1 / (2 k)`, so an obstacle with its clearance stays inside
its square of side `1 / k`. Let `δ ≥ 0` with `0.71 / k ≤ s + c + δ`. Then for
every width `w ≤ 1` with `w - 2 δ > 1 / √2` the board has a split whose
skeletons are trees if and only if the colouring can be completed. -/
theorem rectGrid_hasTreeSplitObst_vias_iff {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c s δ : ℝ}
    (hs : 0 ≤ s) (hc0 : 0 ≤ c) (hsum : s + c ≤ 1 / (2 * (k : ℝ))) (hδ0 : 0 ≤ δ)
    (hδ : 71 / (100 * (k : ℝ)) ≤ s + c + δ) (hwδ : 0 < w - 2 * δ)
    (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (vias k ((m : ℤ) + 1) (n : ℤ)) s ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasTreeSplitObst_iff_avoiding]
  have hw0 : 0 < w := by linarith
  have hhalf := spacing_le_half hk
  refine rectGrid_hasTreeSplitAvoiding_iff_of_free m n (L := 2) (by norm_num) hδ0 hwδ hw hw1 hg
    hgw (by linarith) (corridors_subset_discRect m n) ?_ ?_ hA hB
  · intro x hin t ht
    obtain ⟨o, ho, hto⟩ := mem_iUnion₂.mp ht
    exact clear_of_inside_corridors hw0 hc0 hs
      (fun z hz => pinhole_not_mem_corridors _ hk (vias_subset_pinholes hk _ _ hz))
      (fun z hz => pinhole_ball_disjoint _ hk (vias_subset_pinholes hk _ _ hz) hsum) hin o ho t
      hto
  · intro y hy hyc
    obtain ⟨z, hz, hd⟩ := vias_dense hk m n hy hyc
    obtain ⟨t, ht, hdt⟩ := exists_mem_closedBall_dist_le z y hs (by linarith : 0 ≤ δ + c)
      (by linarith)
    exact Or.inr ⟨t, mem_iUnion₂.mpr ⟨z, hz, ht⟩, hdt⟩

/-- The same when a skeleton is any connected finite union of segments. -/
theorem rectGrid_hasSplitObst_vias_iff {k : ℕ} (hk : 0 < k) (m n : ℕ) {w g c s δ : ℝ}
    (hs : 0 ≤ s) (hc0 : 0 ≤ c) (hsum : s + c ≤ 1 / (2 * (k : ℝ))) (hδ0 : 0 ≤ δ)
    (hδ : 71 / (100 * (k : ℝ)) ≤ s + c + δ) (hwδ : 0 < w - 2 * δ)
    (hw : 1 < 2 * (w - 2 * δ) ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (vias k ((m : ℤ) + 1) (n : ℤ)) s ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasSplitObst_iff_avoiding]
  have hw0 : 0 < w := by linarith
  have hhalf := spacing_le_half hk
  refine rectGrid_hasSplitAvoiding_iff_of_free m n (L := 2) (by norm_num) hδ0 hwδ hw hw1 hg
    hgw (by linarith) (corridors_subset_discRect m n) ?_ ?_ hA hB
  · intro x hin t ht
    obtain ⟨o, ho, hto⟩ := mem_iUnion₂.mp ht
    exact clear_of_inside_corridors hw0 hc0 hs
      (fun z hz => pinhole_not_mem_corridors _ hk (vias_subset_pinholes hk _ _ hz))
      (fun z hz => pinhole_ball_disjoint _ hk (vias_subset_pinholes hk _ _ hz) hsum) hin o ho t
      hto
  · intro y hy hyc
    obtain ⟨z, hz, hd⟩ := vias_dense hk m n hy hyc
    obtain ⟨t, ht, hdt⟩ := exists_mem_closedBall_dist_le z y hs (by linarith : 0 ≤ δ + c)
      (by linarith)
    exact Or.inr ⟨t, mem_iUnion₂.mpr ⟨z, hz, ht⟩, hdt⟩

theorem touching_tolerance (k : ℕ) : 2 * (21 / (100 * (k : ℝ))) = 21 / (50 * (k : ℝ)) := by ring

/-- **Obstacles that touch with their clearance.** When `s + c = 1 / (2 k)`,
an obstacle with its clearance fills its square of side `1 / k` as far as a
disc can. Then the equivalence holds for every width `w ≤ 1` with
`w - 0.42 / k > 1 / √2`. For `k = 1` no width is left; for `k = 2` every width
from `0.92` on is allowed. -/
theorem rectGrid_hasTreeSplitObst_vias_iff_touching {k : ℕ} (hk : 0 < k) (m n : ℕ)
    {w g c s : ℝ} (hs : 0 ≤ s) (hc0 : 0 ≤ c) (hsum : s + c = 1 / (2 * (k : ℝ)))
    (hwk : 0 < w - 21 / (50 * (k : ℝ))) (hw : 1 < 2 * (w - 21 / (50 * (k : ℝ))) ^ 2)
    (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgw : w + g ≤ 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (vias k ((m : ℤ) + 1) (n : ℤ)) s ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [← touching_tolerance] at hwk hw
  refine rectGrid_hasTreeSplitObst_vias_iff hk m n hs hc0 hsum.le (by positivity) ?_ hwk hw hw1
    hg hgw hA hB
  rw [hsum]
  apply le_of_eq
  field_simp
  ring

/-- **Four round obstacles per block.** `k = 2`: in every block four discs of
radius `s` in a `2 × 2` array, with `s + c = 1/4`. For every width
`23/25 ≤ w ≤ 1` and every gap `g ≥ 0` with `w + g ≤ 2` the board has a split
if and only if the colouring can be completed. -/
theorem rectGrid_hasTreeSplitObst_four_vias_iff (m n : ℕ) {w g c s : ℝ} (hs : 0 ≤ s)
    (hc0 : 0 ≤ c) (hsum : s + c = 1 / 4) (hw : 23 / 25 ≤ w) (hw1 : w ≤ 1) (hg : 0 ≤ g)
    (hgw : w + g ≤ 2) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B (vias 2 ((m : ℤ) + 1) (n : ℤ)) s ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have h71 : (71 / 100 : ℝ) ≤ w - 21 / 100 := by linarith
  refine rectGrid_hasTreeSplitObst_vias_iff_touching (k := 2) (by norm_num) m n hs hc0
    (by rw [hsum]; norm_num) ?_ ?_ hw1 hg hgw hA hB
  · norm_num
    linarith
  · norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr h71) (sub_nonneg.mpr h71)]

/-- **The largest width, with arrays of round obstacles.** For every
`w₀ > 1 / √2` there is a `k` such that on the boards with `k × k` discs per
block (any radius `s ≥ 0` and clearance `c ≥ 0` with `s + c ≤ 1 / (2 k)`, any
gap `0 ≤ g ≤ 1`): if the colouring can be completed there is a split of width
1 whose skeletons are trees, and if it cannot there is no split of any width
`w ≥ w₀`. -/
theorem rectGrid_width_gap_vias {w₀ : ℝ} (hw₀ : 0 < w₀) (hw : 1 < 2 * w₀ ^ 2) :
    ∃ k : ℕ, 0 < k ∧ ∀ (m n : ℕ) (g c s : ℝ), 0 ≤ g → g ≤ 1 → 0 ≤ c → 0 ≤ s →
      s + c ≤ 1 / (2 * (k : ℝ)) →
      ∀ A B : Set (Fin (m + 2) × Fin (n + 1)), A.Nonempty → B.Nonempty →
        (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
          HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (vias k ((m : ℤ) + 1) (n : ℤ)) s) ∧
        (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, w₀ ≤ w →
          ¬HasSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (vias k ((m : ℤ) + 1) (n : ℤ)) s) := by
  obtain ⟨k, hk, hbound⟩ := exists_fineness_min hw₀ hw
  refine ⟨k, hk, fun m n g c s hg0 hg1 hc0 hs hsum A B hA hB => ?_⟩
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have e : 2 * (71 / (100 * (k : ℝ))) = 71 / (50 * (k : ℝ)) := by ring
  have hδ0 : (0 : ℝ) ≤ 71 / (100 * (k : ℝ)) := by positivity
  have hδ : 71 / (100 * (k : ℝ)) ≤ s + c + 71 / (100 * (k : ℝ)) := by linarith
  have h1 := hbound 1 (min_le_right _ _)
  rw [← e] at h1
  have hone := rectGrid_hasSplitObst_vias_iff hk m n hs hc0 hsum hδ0 hδ h1.1 h1.2 le_rfl hg0
    (by linarith) hA hB
  refine ⟨(rectGrid_hasTreeSplitObst_vias_iff hk m n hs hc0 hsum hδ0 hδ h1.1 h1.2 le_rfl hg0
    (by linarith) hA hB).mpr, fun hno w hw₀w hsplit => hno ?_⟩
  rcases le_total w 1 with hw1 | hw1
  · have h2 := hbound w (le_trans (min_le_left _ _) hw₀w)
    rw [← e] at h2
    exact (rectGrid_hasSplitObst_vias_iff hk m n hs hc0 hsum hδ0 hδ h2.1 h2.2 hw1 hg0
      (by linarith) hA hB).mp hsplit
  · exact hone.mp (hsplit.mono_width hw1)

/-! ## The instance is legal -/

theorem via_coord_sub {k : ℕ} (hk : 0 < k) (i a i' a' : ℤ) :
    2 * (i : ℝ) + 1 / 2 + (2 * (a : ℝ) + 1) / (2 * k) -
        (2 * (i' : ℝ) + 1 / 2 + (2 * (a' : ℝ) + 1) / (2 * k)) =
      ((2 * (k : ℤ) * i + a - (2 * (k : ℤ) * i' + a') : ℤ) : ℝ) / k := by
  have hK : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  push_cast
  field_simp
  ring

/-- Two different vias are at least `1 / k` apart. -/
theorem spacing_le_dist_vias {k : ℕ} (hk : 0 < k) {M N : ℤ} {z z' : ℂ}
    (hz : z ∈ vias k M N) (hz' : z' ∈ vias k M N) (hne : z ≠ z') :
    1 / (k : ℝ) ≤ dist z z' := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨i, j, a, b, -, -, -, -, -, -, -, -, rfl⟩ := hz
  obtain ⟨i', j', a', b', -, -, -, -, -, -, -, -, rfl⟩ := hz'
  by_cases hre : 2 * (k : ℤ) * i + a - (2 * (k : ℤ) * i' + a') = 0
  · have him : 2 * (k : ℤ) * j + b - (2 * (k : ℤ) * j' + b') ≠ 0 := by
      intro him
      apply hne
      have e1 := via_coord_sub hk i a i' a'
      rw [hre, Int.cast_zero, zero_div, sub_eq_zero] at e1
      have e2 := via_coord_sub hk j b j' b'
      rw [him, Int.cast_zero, zero_div, sub_eq_zero] at e2
      rw [e1, e2]
    apply le_dist_of_im
    dsimp only
    have h1 : (1 : ℝ) ≤ |((2 * (k : ℤ) * j + b - (2 * (k : ℤ) * j' + b') : ℤ) : ℝ)| := by
      have := Int.one_le_abs him
      exact_mod_cast this
    rw [via_coord_sub hk, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right h1 hK.le
  · apply le_dist_of_re
    dsimp only
    have h1 : (1 : ℝ) ≤ |((2 * (k : ℤ) * i + a - (2 * (k : ℤ) * i' + a') : ℤ) : ℝ)| := by
      have := Int.one_le_abs hre
      exact_mod_cast this
    rw [via_coord_sub hk, abs_div, abs_of_pos hK]
    exact div_le_div_of_nonneg_right h1 hK.le

/-- **The instance with arrays of discs is legal** when the discs are smaller
than their spacing, `2 s < 1 / k`: there are finitely many obstacles, the
obstacles and the pads lie in the rectangle, and all these discs are pairwise
disjoint. -/
theorem legal_vias {k : ℕ} (hk : 0 < k) (m n : ℕ) (s : ℝ) (hs : 2 * s < 1 / (k : ℝ)) :
    (vias k ((m : ℤ) + 1) (n : ℤ)).Finite ∧
      (∀ z ∈ vias k ((m : ℤ) + 1) (n : ℤ),
        closedBall z s ⊆ discRect ((m : ℤ) + 1) (n : ℤ)) ∧
      (∀ v : Fin (m + 2) × Fin (n + 1),
        closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4) ⊆
          discRect ((m : ℤ) + 1) (n : ℤ)) ∧
      (∀ z ∈ vias k ((m : ℤ) + 1) (n : ℤ),
        ∀ z' ∈ vias k ((m : ℤ) + 1) (n : ℤ), z ≠ z' →
          Disjoint (closedBall z s) (closedBall z' s)) ∧
      (∀ z ∈ vias k ((m : ℤ) + 1) (n : ℤ), ∀ v : Fin (m + 2) × Fin (n + 1),
        Disjoint (closedBall z s)
          (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4))) ∧
      (∀ u v : Fin (m + 2) × Fin (n + 1), u ≠ v →
        Disjoint (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u) (1 / 4))
          (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4))) := by
  have hK : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hone : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hK]
    exact hk1
  have hsub := vias_subset_pinholes hk ((m : ℤ) + 1) (n : ℤ)
  refine ⟨(pinholes_finite _ _ _).subset hsub,
    fun z hz => pinhole_disc_subset_discRect hk (hsub hz) (by linarith),
    fun v => pad_subset_discRect m n v (by norm_num),
    fun z hz z' hz' hne => ?_,
    fun z hz v => ?_,
    fun u v huv => (rectGridEmbedding (m + 2) (n + 1)).pads_disjoint (by norm_num)
      (by norm_num) huv⟩
  · apply closedBall_disjoint_closedBall
    have := spacing_le_dist_vias hk hz hz' hne
    linarith
  · apply closedBall_disjoint_closedBall
    have h : (1 : ℝ) / 2 + 1 / (2 * (k : ℝ)) ≤
        dist z ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) :=
      half_le_dist_pinhole_lattice hk (hsub hz) _
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) / 2 := by ring
    linarith

/-! ## Both answers occur -/

/-- A square with four round obstacles in its one block, of radius `1/5` with
clearance `1/20`, and one pad of each net at opposite corners: it has a split
of width 1 whose skeletons are trees. -/
theorem yesInstanceVias : HasTreeSplitObst (discRect 1 1) 1 0 (1 / 20) (1 / 4)
    ((rectGridEmbedding 2 2).pos 2) ({(0, 0)} : Set (Fin 2 × Fin 2)) {(1, 1)}
    (vias 2 1 1) (1 / 5) := by
  have key := (rectGrid_hasTreeSplitObst_four_vias_iff 0 1 (w := 1) (g := 0) (c := 1 / 20)
    (s := 1 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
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
theorem noInstanceVias : ¬HasSplitObst (discRect 1 1) 1 0 (1 / 20) (1 / 4)
    ((rectGridEmbedding 2 2).pos 2) ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) {(0, 1), (1, 0)}
    (vias 2 1 1) (1 / 5) := by
  intro h
  have h := (rectGrid_hasSplitObst_vias_iff (k := 2) (by norm_num) 0 1 (w := 1) (g := 0)
    (c := 1 / 20) (s := 1 / 5) (δ := 21 / 200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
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

#print axioms SplitPlane.rectGrid_hasTreeSplitRound_iff
#print axioms SplitPlane.rectGrid_hasSplitRound_iff
#print axioms SplitPlane.rectGrid_width_gap_round
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_vias_iff
#print axioms SplitPlane.rectGrid_hasSplitObst_vias_iff
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_vias_iff_touching
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_four_vias_iff
#print axioms SplitPlane.rectGrid_width_gap_vias
#print axioms SplitPlane.legal_vias
#print axioms SplitPlane.yesInstanceVias
#print axioms SplitPlane.noInstanceVias
