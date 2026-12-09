import Mathlib
import Splitplane.GridWidth
import Splitplane.Instance

/-!
# The width bound `1 / √2` cannot be lowered

`GridEmbedding.hasSplit_iff_of_width` says: on the board of a graph drawn on
the square grid, with corridors of width 1, nets of width `w` with
`1 / √2 < w ≤ 1` (written `1 < 2 * w ^ 2`) have a split if and only if the
graph has two disjoint connected subgraphs. This file shows that the
hypothesis `1 < 2 * w ^ 2` cannot be dropped: for every width `w` with
`2 * w ^ 2 ≤ 1`, already at gap 0, two nets fit through one crossing.

The board is a plus: a centre joined to four leaves, drawn with pitch 2.

* `plus_not_twoDisjointConnected`: the graph has no two disjoint connected
  subgraphs through {west, north} and {south, east}, because both would
  contain the centre.
* `plus_isSplitOf`, `plus_hasSplit`: for every `0 < w` with `2 * w ^ 2 ≤ 1`
  the board has a split of width `w`, gap 0 and clearance 0, with the
  skeletons `plusSkel₁` and `plusSkel₂`. Net 1 goes from the west leaf along
  the edge to `(-1/2, 0)`, cuts the corner on the diagonal to `(0, 1/2)`, and
  goes along the edge to the north leaf. Net 2 is the image of net 1 under
  the point reflection through the centre. The two diagonals are `1 / √2`
  apart.
* `plus_width_bound_sharp`: so the equivalence fails for these widths.

Only rational numbers and squares are used, no square roots.
-/

open Set Metric

namespace SplitPlane

/-! ## The graph -/

/-- The plus-shaped graph: a centre `0` joined to four leaves `1, 2, 3, 4`. -/
def plusGraph : SimpleGraph (Fin 5) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.2 h.1)⟩

/-- Centre at the origin, `1` east, `2` north, `3` west, `4` south. -/
def plusEmbedding : GridEmbedding plusGraph where
  coord := ![(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)]
  inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
  step := by
    intro u v h
    rcases h with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · fin_cases v <;> simp [UnitStep] at hv ⊢
    · fin_cases u <;> simp [UnitStep] at hu ⊢

theorem plus_adj (v : Fin 5) (hv : v ≠ 0) : plusGraph.Adj 0 v := Or.inl ⟨rfl, hv⟩

/-- A connected vertex set of the plus with two different vertices contains
the centre. -/
theorem plus_centre_mem {X : Set (Fin 5)} (hX : ConnIn plusGraph X) {a b : Fin 5} (ha : a ∈ X)
    (hb : b ∈ X) (hab : a ≠ b) : (0 : Fin 5) ∈ X := by
  rcases (hX.2 a ha b hb).cases_head with h | ⟨c, ⟨hadj, -, hc⟩, -⟩
  · exact absurd h hab
  · rcases hadj with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [← h0]; exact ha
    · rw [← h0]; exact hc

/-- West and north cannot be joined without the centre, and neither can south
and east: the plus has no two disjoint connected subgraphs through them. -/
theorem plus_not_twoDisjointConnected : ¬TwoDisjointConnected plusGraph {3, 2} {4, 1} := by
  rintro ⟨R', B', hR, hB, hd, hcR, hcB⟩
  have h1 : (0 : Fin 5) ∈ R' :=
    plus_centre_mem hcR (hR (Or.inl rfl)) (hR (Or.inr rfl)) (by decide)
  have h2 : (0 : Fin 5) ∈ B' :=
    plus_centre_mem hcB (hB (Or.inl rfl)) (hB (Or.inr rfl)) (by decide)
  exact Set.disjoint_left.mp hd h1 h2

/-! ## Where the vertices are -/

theorem plus_pos_zero : plusEmbedding.pos 2 0 = (⟨0, 0⟩ : ℂ) := by
  apply Complex.ext <;> simp [GridEmbedding.pos, plusEmbedding]

theorem plus_pos_one : plusEmbedding.pos 2 1 = (⟨2, 0⟩ : ℂ) := by
  apply Complex.ext <;> simp [GridEmbedding.pos, plusEmbedding]

theorem plus_pos_two : plusEmbedding.pos 2 2 = (⟨0, 2⟩ : ℂ) := by
  apply Complex.ext <;> simp [GridEmbedding.pos, plusEmbedding]

theorem plus_pos_three : plusEmbedding.pos 2 3 = (⟨-2, 0⟩ : ℂ) := by
  apply Complex.ext <;> simp [GridEmbedding.pos, plusEmbedding]

theorem plus_pos_four : plusEmbedding.pos 2 4 = (⟨0, -2⟩ : ℂ) := by
  apply Complex.ext <;> simp [GridEmbedding.pos, plusEmbedding]

/-! ## Small facts about the plane -/

/-- A lower bound for a distance from a lower bound for its square. -/
theorem plus_le_dist_of_sq {x y : ℂ} {a : ℝ}
    (h : a ^ 2 ≤ (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) : a ≤ dist x y := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have h2 : dist x y ^ 2 < a ^ 2 := pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h2
  nlinarith

theorem plus_sq_lt_of_mem_ball {x y : ℂ} {ρ : ℝ} (h : y ∈ ball x ρ) :
    (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 < ρ ^ 2 := by
  have h1 : dist y x < ρ := mem_ball.mp h
  have h2 : dist y x ^ 2 < ρ ^ 2 := pow_lt_pow_left₀ h1 dist_nonneg (by norm_num)
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h2
  nlinarith

theorem plus_abs_lt_half {u v : ℝ} (h : u ^ 2 + v ^ 2 < 1 / 8) : |u| < 1 / 2 ∧ |v| < 1 / 2 := by
  constructor <;> rw [abs_lt] <;> constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

theorem plus_coords_of_mem_closedBall {y : ℂ} {a b r : ℝ}
    (h : y ∈ closedBall (⟨a, b⟩ : ℂ) r) : |y.re - a| ≤ r ∧ |y.im - b| ≤ r := by
  have h := mem_closedBall.mp h
  rw [Complex.dist_eq] at h
  have h1 := Complex.abs_re_le_norm (y - ⟨a, b⟩)
  have h2 := Complex.abs_im_le_norm (y - ⟨a, b⟩)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  exact ⟨h1.trans h, h2.trans h⟩

/-- The coordinates of a point of a segment. -/
theorem plus_seg {a1 a2 b1 b2 : ℝ} {x : ℂ} (hx : x ∈ segment ℝ (⟨a1, a2⟩ : ℂ) ⟨b1, b2⟩) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x.re = a1 + θ * (b1 - a1) ∧ x.im = a2 + θ * (b2 - a2) :=
  segment_coords hx

theorem plus_isConnected_segment (a b : ℂ) : IsConnected (segment ℝ a b) :=
  (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩

/-- Three segments in a row form a connected set. -/
theorem plus_isConnected_three (a b c d : ℂ) :
    IsConnected (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d) :=
  IsConnected.union ⟨c, Or.inr (right_mem_segment ℝ b c), left_mem_segment ℝ c d⟩
    (IsConnected.union ⟨b, right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩
      (plus_isConnected_segment a b) (plus_isConnected_segment b c))
    (plus_isConnected_segment c d)

theorem plus_isSegmentUnion_three (a b c d : ℂ) :
    IsSegmentUnion (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d) :=
  ⟨{(a, b), (b, c), (c, d)}, Set.toFinite _, by
    rw [Set.biUnion_insert, Set.biUnion_insert, Set.biUnion_singleton, Set.union_assoc]⟩

/-- Two points whose values of `im - re` differ by at least 1 are at least
`1 / √2`, so at least `w`, apart. -/
theorem plus_far {w : ℝ} (hw : 2 * w ^ 2 ≤ 1) {x y : ℂ}
    (h : 1 ≤ (x.im - x.re) - (y.im - y.re)) : w ≤ dist x y := by
  apply plus_le_dist_of_sq
  nlinarith [sq_nonneg ((x.re - y.re) + (x.im - y.im)),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

/-! ## The board -/

/-- The horizontal bar of the plus is copper. -/
theorem plus_mem_h {y : ℂ} (h1 : |y.im| ≤ 1 / 2) (h2 : |y.re| ≤ 5 / 2) :
    y ∈ plusEmbedding.corridors 2 1 := by
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  rw [plusEmbedding.mem_corridors_iff_rect 2 1 (by norm_num)]
  rcases le_total y.re 0 with h | h
  · refine ⟨0, 3, plus_adj 3 (by decide), ?_, ?_, ?_, ?_⟩ <;>
      rw [plus_pos_zero, plus_pos_three] <;> dsimp only
    · linarith [min_le_right (0 : ℝ) (-2)]
    · linarith [le_max_left (0 : ℝ) (-2)]
    · linarith [min_le_left (0 : ℝ) 0]
    · linarith [le_max_left (0 : ℝ) 0]
  · refine ⟨0, 1, plus_adj 1 (by decide), ?_, ?_, ?_, ?_⟩ <;>
      rw [plus_pos_zero, plus_pos_one] <;> dsimp only
    · linarith [min_le_left (0 : ℝ) 2]
    · linarith [le_max_right (0 : ℝ) 2]
    · linarith [min_le_left (0 : ℝ) 0]
    · linarith [le_max_left (0 : ℝ) 0]

/-- The vertical bar of the plus is copper. -/
theorem plus_mem_v {y : ℂ} (h1 : |y.re| ≤ 1 / 2) (h2 : |y.im| ≤ 5 / 2) :
    y ∈ plusEmbedding.corridors 2 1 := by
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  rw [plusEmbedding.mem_corridors_iff_rect 2 1 (by norm_num)]
  rcases le_total y.im 0 with h | h
  · refine ⟨0, 4, plus_adj 4 (by decide), ?_, ?_, ?_, ?_⟩ <;>
      rw [plus_pos_zero, plus_pos_four] <;> dsimp only
    · linarith [min_le_left (0 : ℝ) 0]
    · linarith [le_max_left (0 : ℝ) 0]
    · linarith [min_le_right (0 : ℝ) (-2)]
    · linarith [le_max_left (0 : ℝ) (-2)]
  · refine ⟨0, 2, plus_adj 2 (by decide), ?_, ?_, ?_, ?_⟩ <;>
      rw [plus_pos_zero, plus_pos_two] <;> dsimp only
    · linarith [min_le_left (0 : ℝ) 0]
    · linarith [le_max_left (0 : ℝ) 0]
    · linarith [min_le_left (0 : ℝ) 2]
    · linarith [le_max_right (0 : ℝ) 2]

/-! ## The two skeletons -/

/-- The skeleton of net 1: from the west leaf `(-2, 0)` along the edge to
`(-1/2, 0)`, on the diagonal to `(0, 1/2)`, and along the edge to the north
leaf `(0, 2)`. -/
noncomputable def plusSkel₁ : Set ℂ :=
  segment ℝ (⟨-2, 0⟩ : ℂ) ⟨-(1 / 2), 0⟩ ∪ segment ℝ (⟨-(1 / 2), 0⟩ : ℂ) ⟨0, 1 / 2⟩ ∪
    segment ℝ (⟨0, 1 / 2⟩ : ℂ) ⟨0, 2⟩

/-- The skeleton of net 2, the image of `plusSkel₁` under the point reflection
through the centre: from the east leaf `(2, 0)` to `(1/2, 0)`, on the diagonal
to `(0, -1/2)`, and to the south leaf `(0, -2)`. -/
noncomputable def plusSkel₂ : Set ℂ :=
  segment ℝ (⟨2, 0⟩ : ℂ) ⟨1 / 2, 0⟩ ∪ segment ℝ (⟨1 / 2, 0⟩ : ℂ) ⟨0, -(1 / 2)⟩ ∪
    segment ℝ (⟨0, -(1 / 2)⟩ : ℂ) ⟨0, -2⟩

theorem plusSkel₁_isConnected : IsConnected plusSkel₁ := plus_isConnected_three _ _ _ _

theorem plusSkel₂_isConnected : IsConnected plusSkel₂ := plus_isConnected_three _ _ _ _

theorem plusSkel₁_isSegmentUnion : IsSegmentUnion plusSkel₁ := plus_isSegmentUnion_three _ _ _ _

theorem plusSkel₂_isSegmentUnion : IsSegmentUnion plusSkel₂ := plus_isSegmentUnion_three _ _ _ _

/-- Skeleton 1 is on or above the line `im - re = 1/2`. -/
theorem plusSkel₁_diag {x : ℂ} (hx : x ∈ plusSkel₁) : 1 / 2 ≤ x.im - x.re := by
  rcases hx with (hx | hx) | hx <;> obtain ⟨θ, h0, h1, hre, him⟩ := plus_seg hx <;>
    rw [hre, him] <;> linarith

/-- Skeleton 2 is on or below the line `im - re = -1/2`. -/
theorem plusSkel₂_diag {x : ℂ} (hx : x ∈ plusSkel₂) : x.im - x.re ≤ -(1 / 2) := by
  rcases hx with (hx | hx) | hx <;> obtain ⟨θ, h0, h1, hre, him⟩ := plus_seg hx <;>
    rw [hre, him] <;> linarith

/-- The copper of width `w` around skeleton 1 is on the board. On the diagonal
piece this is where `2 * w ^ 2 ≤ 1` is used: the inner corner of the board is
at least `√(1/8)` from every point of the diagonal. -/
theorem plus_inside₁ {w : ℝ} (hw : 2 * w ^ 2 ≤ 1) {x : ℂ} (hx : x ∈ plusSkel₁) :
    ball x (w / 2) ⊆ plusEmbedding.corridors 2 1 := by
  intro y hy
  have hsq := plus_sq_lt_of_mem_ball hy
  have hsq' : (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 < 1 / 8 := by nlinarith
  obtain ⟨hu, hv⟩ := plus_abs_lt_half hsq'
  obtain ⟨u1, u2⟩ := abs_lt.mp hu
  obtain ⟨v1, v2⟩ := abs_lt.mp hv
  rcases hx with (hx | hx) | hx <;> obtain ⟨θ, h0, h1, hre, him⟩ := plus_seg hx
  · exact plus_mem_h (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · by_cases hA : y.im ≤ 1 / 2
    · exact plus_mem_h (abs_le.mpr ⟨by linarith, hA⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · by_cases hB : -(1 / 2) ≤ y.re
      · exact plus_mem_v (abs_le.mpr ⟨hB, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · exfalso
        have hA := not_le.mp hA
        have hB := not_le.mp hB
        have e1 : (θ / 2) ^ 2 < (y.re - x.re) ^ 2 := by
          nlinarith [mul_pos (by linarith : (0 : ℝ) < -(y.re - x.re) - θ / 2)
            (by linarith : (0 : ℝ) < -(y.re - x.re) + θ / 2)]
        have e2 : ((1 - θ) / 2) ^ 2 < (y.im - x.im) ^ 2 := by
          nlinarith [mul_pos (by linarith : (0 : ℝ) < (y.im - x.im) - (1 - θ) / 2)
            (by linarith : (0 : ℝ) < (y.im - x.im) + (1 - θ) / 2)]
        nlinarith [sq_nonneg (θ - 1 / 2)]
  · exact plus_mem_v (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The same for skeleton 2. -/
theorem plus_inside₂ {w : ℝ} (hw : 2 * w ^ 2 ≤ 1) {x : ℂ} (hx : x ∈ plusSkel₂) :
    ball x (w / 2) ⊆ plusEmbedding.corridors 2 1 := by
  intro y hy
  have hsq := plus_sq_lt_of_mem_ball hy
  have hsq' : (y.re - x.re) ^ 2 + (y.im - x.im) ^ 2 < 1 / 8 := by nlinarith
  obtain ⟨hu, hv⟩ := plus_abs_lt_half hsq'
  obtain ⟨u1, u2⟩ := abs_lt.mp hu
  obtain ⟨v1, v2⟩ := abs_lt.mp hv
  rcases hx with (hx | hx) | hx <;> obtain ⟨θ, h0, h1, hre, him⟩ := plus_seg hx
  · exact plus_mem_h (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
  · by_cases hA : -(1 / 2) ≤ y.im
    · exact plus_mem_h (abs_le.mpr ⟨hA, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · by_cases hB : y.re ≤ 1 / 2
      · exact plus_mem_v (abs_le.mpr ⟨by linarith, hB⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      · exfalso
        have hA := not_le.mp hA
        have hB := not_le.mp hB
        have e1 : (θ / 2) ^ 2 < (y.re - x.re) ^ 2 := by
          nlinarith [mul_pos (by linarith : (0 : ℝ) < (y.re - x.re) - θ / 2)
            (by linarith : (0 : ℝ) < (y.re - x.re) + θ / 2)]
        have e2 : ((1 - θ) / 2) ^ 2 < (y.im - x.im) ^ 2 := by
          nlinarith [mul_pos (by linarith : (0 : ℝ) < -(y.im - x.im) - (1 - θ) / 2)
            (by linarith : (0 : ℝ) < -(y.im - x.im) + (1 - θ) / 2)]
        nlinarith [sq_nonneg (θ - 1 / 2)]
  · exact plus_mem_v (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith, by linarith⟩)

/-! ## The result -/

/-- **Two nets through one crossing.** For every width `w` with
`2 * w ^ 2 ≤ 1` (that is `w ≤ 1 / √2`) the two skeletons are a valid split of
the plus, drawn with pitch 2 and corridors of width 1, with gap 0 and
clearance 0: net 1 joins the west and the north leaf, net 2 the south and the
east leaf. -/
theorem plus_isSplitOf {w : ℝ} (hw0 : 0 < w) (hw : 2 * w ^ 2 ≤ 1) :
    IsSplitOf (plusEmbedding.corridors 2 1) w 0 0 (1 / 4) (plusEmbedding.pos 2) {3, 2} {4, 1}
      plusSkel₁ plusSkel₂ := by
  refine
    { conn₁ := plusSkel₁_isConnected
      conn₂ := plusSkel₂_isConnected
      inside₁ := fun x hx => plus_inside₁ hw hx
      inside₂ := fun x hx => plus_inside₂ hw hx
      reach₁ := ?_
      reach₂ := ?_
      sep := ?_
      clear₁ := ?_
      clear₂ := ?_ }
  · rintro v (rfl | rfl)
    · exact ⟨⟨-2, 0⟩, Or.inl (Or.inl (left_mem_segment ℝ _ _)), by
        rw [plus_pos_three]; exact mem_closedBall_self (by norm_num)⟩
    · exact ⟨⟨0, 2⟩, Or.inr (right_mem_segment ℝ _ _), by
        rw [plus_pos_two]; exact mem_closedBall_self (by norm_num)⟩
  · rintro v (rfl | rfl)
    · exact ⟨⟨0, -2⟩, Or.inr (right_mem_segment ℝ _ _), by
        rw [plus_pos_four]; exact mem_closedBall_self (by norm_num)⟩
    · exact ⟨⟨2, 0⟩, Or.inl (Or.inl (left_mem_segment ℝ _ _)), by
        rw [plus_pos_one]; exact mem_closedBall_self (by norm_num)⟩
  · intro x hx y hy
    have h1 := plusSkel₁_diag hx
    have h2 := plusSkel₂_diag hy
    rw [add_zero]
    exact plus_far hw (by linarith)
  · rintro x hx v (rfl | rfl) y hy
    · rw [plus_pos_four] at hy
      obtain ⟨c1, c2⟩ := plus_coords_of_mem_closedBall hy
      obtain ⟨c3, c4⟩ := abs_le.mp c1
      obtain ⟨c5, c6⟩ := abs_le.mp c2
      have h1 := plusSkel₁_diag hx
      have := plus_far hw (x := x) (y := y) (by linarith)
      linarith
    · rw [plus_pos_one] at hy
      obtain ⟨c1, c2⟩ := plus_coords_of_mem_closedBall hy
      obtain ⟨c3, c4⟩ := abs_le.mp c1
      obtain ⟨c5, c6⟩ := abs_le.mp c2
      have h1 := plusSkel₁_diag hx
      have := plus_far hw (x := x) (y := y) (by linarith)
      linarith
  · rintro x hx v (rfl | rfl) y hy
    · rw [plus_pos_three] at hy
      obtain ⟨c1, c2⟩ := plus_coords_of_mem_closedBall hy
      obtain ⟨c3, c4⟩ := abs_le.mp c1
      obtain ⟨c5, c6⟩ := abs_le.mp c2
      have h1 := plusSkel₂_diag hx
      have := plus_far hw (x := y) (y := x) (by linarith)
      rw [dist_comm]
      linarith
    · rw [plus_pos_two] at hy
      obtain ⟨c1, c2⟩ := plus_coords_of_mem_closedBall hy
      obtain ⟨c3, c4⟩ := abs_le.mp c1
      obtain ⟨c5, c6⟩ := abs_le.mp c2
      have h1 := plusSkel₂_diag hx
      have := plus_far hw (x := y) (y := x) (by linarith)
      rw [dist_comm]
      linarith

/-- The plus has a split for every width `w` with `2 * w ^ 2 ≤ 1`, gap 0 and
clearance 0. -/
theorem plus_hasSplit {w : ℝ} (hw0 : 0 < w) (hw : 2 * w ^ 2 ≤ 1) :
    HasSplit (plusEmbedding.corridors 2 1) w 0 0 (1 / 4) (plusEmbedding.pos 2) {3, 2} {4, 1} :=
  ⟨plusSkel₁, plusSkel₂, plus_isSplitOf hw0 hw, plusSkel₁_isSegmentUnion,
    plusSkel₂_isSegmentUnion⟩

/-- **The width bound is sharp.** For `2 * w ^ 2 ≤ 1` the equivalence of
`GridEmbedding.hasSplit_iff_of_width` fails on the plus: the board has a
split, the graph has no two disjoint connected subgraphs. So the hypothesis
`1 < 2 * w ^ 2` of that theorem cannot be dropped. -/
theorem plus_width_bound_sharp {w : ℝ} (hw0 : 0 < w) (hw : 2 * w ^ 2 ≤ 1) :
    ¬(HasSplit (plusEmbedding.corridors 2 1) w 0 0 (1 / 4) (plusEmbedding.pos 2) {3, 2} {4, 1} ↔
      TwoDisjointConnected plusGraph {3, 2} {4, 1}) :=
  fun h => plus_not_twoDisjointConnected (h.mp (plus_hasSplit hw0 hw))

end SplitPlane

#print axioms SplitPlane.plus_not_twoDisjointConnected
#print axioms SplitPlane.plus_isSplitOf
#print axioms SplitPlane.plus_hasSplit
#print axioms SplitPlane.plus_width_bound_sharp
