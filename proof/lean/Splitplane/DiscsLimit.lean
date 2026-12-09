import Mathlib
import Splitplane.DiscsWidth

/-!
# Round obstacles: the equivalence fails for narrow nets

`rectGrid_hasSplitObst_iff_of_width` says: on the rectangle with round
obstacles, nets of width `93/100 ≤ w ≤ 1` have a split if and only if the
partial two-colouring of the grid graph can be completed with both colours
connected. This file shows that some lower bound on the width is needed: for
gap 0 and every width `0 < w ≤ 457/500` there is a board of the same family
with a split whose colouring cannot be completed.

The board is that of the `5 × 3` grid graph: vertex `(i, j)` at `(2 i, 2 j)`,
`0 ≤ i ≤ 4`, `0 ≤ j ≤ 2`, and eight obstacles. Net 1 has pads at the grid
vertices `(1, 1)`, `(2, 2)`, `(3, 0)`, net 2 at `(2, 0)`, `(3, 1)`, `(1, 2)`.
The crossing in the middle, the vertex `(2, 1)` at the point `(4, 2)`, has a
pad of net 1 to the west and to the north and a pad of net 2 to the south and
to the east.

* `lim_not_partitionCompletion`: the colouring cannot be completed. Whichever
  colour the middle vertex gets, the other colour has to go around the outside
  to reach its third pad, and that cuts off a pad of the first colour.
* `lim_isSplitOf`, `lim_obst`, `lim_hasSplitObst`: for `0 < w ≤ 457/500`,
  gap 0 and `ro + c = 1/2` the board has a split, with the skeletons
  `limSkel₁` and `limSkel₂`. Both nets turn at the middle crossing, each on a
  diagonal at distance `κ / √2` from the middle, with `κ = 1293/2000`. The two
  diagonals are `√2 κ ≥ 457/500` apart, and each stays `(1 + 457/500) / 2`
  away from the centre of the obstacle it passes.
* `discs_width_bound_limit`: so the equivalence fails for these widths.

Only rational numbers and squares are used, no square roots. The two numerical
facts behind the construction are `(2 - κ)² ≥ 2 (957/1000)²` and
`2 κ² ≥ (457/500)²`.
-/

open Set Metric

namespace SplitPlane

/-! ## The instance -/

/-- The pads of net 1, as vertices of the `5 × 3` grid graph. -/
def limA : Set (Fin (3 + 2) × Fin (2 + 1)) := {(1, 1), (2, 2), (3, 0)}

/-- The pads of net 2. -/
def limB : Set (Fin (3 + 2) × Fin (2 + 1)) := {(2, 0), (3, 1), (1, 2)}

/-! ## The colouring cannot be completed -/

/-- A connected vertex set with a vertex in `U` and a vertex outside `U` has an
edge from `U` to the outside. -/
theorem lim_connIn_crossing {V : Type*} {G : SimpleGraph V} {X : Set V} (hX : ConnIn G X)
    (U : Set V) {a b : V} (ha : a ∈ X) (haU : a ∈ U) (hb : b ∈ X) (hbU : b ∉ U) :
    ∃ x y, G.Adj x y ∧ x ∈ X ∧ x ∈ U ∧ y ∈ X ∧ y ∉ U := by
  have key : ∀ c, Relation.ReflTransGen (fun p q => G.Adj p q ∧ p ∈ X ∧ q ∈ X) a c → c ∉ U →
      ∃ x y, G.Adj x y ∧ x ∈ X ∧ x ∈ U ∧ y ∈ X ∧ y ∉ U := by
    intro c hc
    induction hc with
    | refl => intro h; exact absurd haU h
    | @tail p q _ hpq ih =>
      intro hq
      by_cases hp : p ∈ U
      · exact ⟨p, q, hpq.1, hpq.2.1, hp, hpq.2.2, hq⟩
      · exact ih hp
  exact key b (hX.2 a ha b hb) hbU

/-- **No completion.** If the middle vertex `(2, 1)` has colour 1, colour 1
reaches its pad `(3, 0)` only around the right side, through `(4, 0)`,
`(4, 1)`, `(4, 2)`, `(3, 2)`, and then the pad `(3, 1)` of colour 2 is cut
off. If it has colour 2, the mirror image happens on the left side. -/
theorem lim_not_partitionCompletion :
    ¬PartitionCompletion (rectGrid (3 + 2) (2 + 1)) limA limB := by
  rintro ⟨A', B', hA, hB, hd, huniv, hcA, hcB⟩
  have hAB : ∀ v, v ∈ A' → v ∈ B' → False := fun v h1 h2 => Set.disjoint_left.mp hd h1 h2
  have a11 : ((1, 1) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := hA (by simp [limA])
  have a22 : ((2, 2) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := hA (by simp [limA])
  have a30 : ((3, 0) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := hA (by simp [limA])
  have b20 : ((2, 0) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := hB (by simp [limB])
  have b31 : ((3, 1) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := hB (by simp [limB])
  have b12 : ((1, 2) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := hB (by simp [limB])
  have hz : ((2, 1) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' ∪ B' := by
    rw [huniv]; exact Set.mem_univ _
  rcases hz with az | bz
  · -- the middle has colour 1: colour 1 goes around the right side
    have a40 : ((4, 0) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyA, hyU⟩ :=
        lim_connIn_crossing hcA {(3, 0)} a30 rfl a11 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      obtain rfl : x = (3, 0) := hxU
      fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
        first
          | exact hyA
          | exact (hAB _ hyA b20).elim
          | exact (hAB _ hyA b31).elim
    have a41 : ((4, 1) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyA, hyU⟩ :=
        lim_connIn_crossing hcA {(3, 0), (4, 0)} a30 (by simp) a11 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      rcases hxU with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
        first
          | exact hyA
          | exact (hAB _ hyA b20).elim
          | exact (hAB _ hyA b31).elim
    have a42 : ((4, 2) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyA, hyU⟩ :=
        lim_connIn_crossing hcA {(3, 0), (4, 0), (4, 1)} a30 (by simp) a11 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      rcases hxU with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
        first
          | exact hyA
          | exact (hAB _ hyA b20).elim
          | exact (hAB _ hyA b31).elim
    have a32 : ((3, 2) : Fin (3 + 2) × Fin (2 + 1)) ∈ A' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyA, hyU⟩ :=
        lim_connIn_crossing hcA {(3, 0), (4, 0), (4, 1), (4, 2)} a30 (by simp) a11 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      rcases hxU with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        simp at hadj hyU <;>
        first
          | exact hyA
          | exact (hAB _ hyA b20).elim
          | exact (hAB _ hyA b31).elim
    -- now all four neighbours of the pad `(3, 1)` of colour 2 have colour 1
    obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyB, hyU⟩ :=
      lim_connIn_crossing hcB {(3, 1)} b31 rfl b20 (by simp)
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
    obtain rfl : x = (3, 1) := hxU
    fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
      first
        | exact hAB _ az hyB
        | exact hAB _ a41 hyB
        | exact hAB _ a30 hyB
        | exact hAB _ a32 hyB
  · -- the middle has colour 2: colour 2 goes around the left side
    have b02 : ((0, 2) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyB, hyU⟩ :=
        lim_connIn_crossing hcB {(1, 2)} b12 rfl b20 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      obtain rfl : x = (1, 2) := hxU
      fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
        first
          | exact hyB
          | exact (hAB _ a22 hyB).elim
          | exact (hAB _ a11 hyB).elim
    have b01 : ((0, 1) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyB, hyU⟩ :=
        lim_connIn_crossing hcB {(1, 2), (0, 2)} b12 (by simp) b20 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      rcases hxU with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
        first
          | exact hyB
          | exact (hAB _ a22 hyB).elim
          | exact (hAB _ a11 hyB).elim
    have b00 : ((0, 0) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyB, hyU⟩ :=
        lim_connIn_crossing hcB {(1, 2), (0, 2), (0, 1)} b12 (by simp) b20 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      rcases hxU with rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
        first
          | exact hyB
          | exact (hAB _ a22 hyB).elim
          | exact (hAB _ a11 hyB).elim
    have b10 : ((1, 0) : Fin (3 + 2) × Fin (2 + 1)) ∈ B' := by
      obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyB, hyU⟩ :=
        lim_connIn_crossing hcB {(1, 2), (0, 2), (0, 1), (0, 0)} b12 (by simp) b20 (by simp)
      rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
      rcases hxU with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        simp at hadj hyU <;>
        first
          | exact hyB
          | exact (hAB _ a22 hyB).elim
          | exact (hAB _ a11 hyB).elim
    -- now all four neighbours of the pad `(1, 1)` of colour 1 have colour 2
    obtain ⟨x, ⟨i, j⟩, hadj, -, hxU, hyA, hyU⟩ :=
      lim_connIn_crossing hcA {(1, 1)} a11 rfl a22 (by simp)
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at hadj
    obtain rfl : x = (1, 1) := hxU
    fin_cases i <;> fin_cases j <;> simp at hadj hyU <;>
      first
        | exact hAB _ hyA bz
        | exact hAB _ hyA b01
        | exact hAB _ hyA b10
        | exact hAB _ hyA b12

/-! ## Small facts about the plane -/

/-- A lower bound for a distance from a lower bound for its square. -/
theorem lim_le_dist_of_sq {x y : ℂ} {a : ℝ}
    (h : a ^ 2 ≤ (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2) : a ≤ dist x y := by
  by_contra hlt
  have hlt := not_le.mp hlt
  have h2 : dist x y ^ 2 < a ^ 2 := pow_lt_pow_left₀ hlt dist_nonneg (by norm_num)
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h2
  nlinarith

/-- The coordinates of a point of a segment. -/
theorem lim_seg {a1 a2 b1 b2 : ℝ} {x : ℂ} (hx : x ∈ segment ℝ (⟨a1, a2⟩ : ℂ) ⟨b1, b2⟩) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x.re = a1 + θ * (b1 - a1) ∧ x.im = a2 + θ * (b2 - a2) :=
  segment_coords hx

/-- A point is far from `(a, b)` if one of its coordinates is. -/
theorem lim_dist_of {x : ℂ} {a b L : ℝ}
    (h : L ≤ x.re - a ∨ L ≤ a - x.re ∨ L ≤ x.im - b ∨ L ≤ b - x.im) :
    L ≤ dist x (⟨a, b⟩ : ℂ) := by
  rcases h with h | h | h | h
  · exact le_dist_of_re (le_abs.mpr (Or.inl h))
  · exact le_dist_of_re (le_abs.mpr (Or.inr (by simpa using h)))
  · exact le_dist_of_im (le_abs.mpr (Or.inl h))
  · exact le_dist_of_im (le_abs.mpr (Or.inr (by simpa using h)))

theorem lim_sq_left {u v d : ℝ} (hd : d ^ 2 ≤ 1) (h : 1 ≤ u ∨ 1 ≤ -u) : d ^ 2 ≤ u ^ 2 + v ^ 2 := by
  rcases h with h | h <;> nlinarith [sq_nonneg v]

theorem lim_sq_right {u v d : ℝ} (hd : d ^ 2 ≤ 1) (h : 1 ≤ v ∨ 1 ≤ -v) : d ^ 2 ≤ u ^ 2 + v ^ 2 := by
  rcases h with h | h <;> nlinarith [sq_nonneg u]

/-- If `v - u` is at least `D` in absolute value then `u ^ 2 + v ^ 2` is at
least `D ^ 2 / 2`: two points whose values of `im - re` differ by `D` are at
least `D / √2` apart. -/
theorem lim_sq_diag {u v D d : ℝ} (hd : 2 * d ^ 2 ≤ D ^ 2) (hD : 0 ≤ D)
    (h : D ≤ v - u ∨ D ≤ u - v) : d ^ 2 ≤ u ^ 2 + v ^ 2 := by
  rcases h with h | h <;>
    nlinarith [sq_nonneg (u + v), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h),
      mul_nonneg hD (sub_nonneg.mpr h)]

theorem lim_isConnected_segment (a b : ℂ) : IsConnected (segment ℝ a b) :=
  (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩

/-- A connected set stays connected when a segment is added that starts in it. -/
theorem lim_isConnected_snoc {S : Set ℂ} (hS : IsConnected S) {a : ℂ} (ha : a ∈ S) (b : ℂ) :
    IsConnected (S ∪ segment ℝ a b) :=
  IsConnected.union ⟨a, ha, left_mem_segment ℝ a b⟩ hS (lim_isConnected_segment a b)

/-- Six segments in a row form a connected set. -/
theorem lim_isConnected_six (p0 p1 p2 p3 p4 p5 p6 : ℂ) :
    IsConnected (segment ℝ p0 p1 ∪ segment ℝ p1 p2 ∪ segment ℝ p2 p3 ∪ segment ℝ p3 p4 ∪
      segment ℝ p4 p5 ∪ segment ℝ p5 p6) :=
  lim_isConnected_snoc (lim_isConnected_snoc (lim_isConnected_snoc (lim_isConnected_snoc
    (lim_isConnected_snoc (lim_isConnected_segment p0 p1) (right_mem_segment ℝ p0 p1) p2)
    (Or.inr (right_mem_segment ℝ p1 p2)) p3) (Or.inr (right_mem_segment ℝ p2 p3)) p4)
    (Or.inr (right_mem_segment ℝ p3 p4)) p5) (Or.inr (right_mem_segment ℝ p4 p5)) p6

theorem lim_isSegmentUnion_six (p0 p1 p2 p3 p4 p5 p6 : ℂ) :
    IsSegmentUnion (segment ℝ p0 p1 ∪ segment ℝ p1 p2 ∪ segment ℝ p2 p3 ∪ segment ℝ p3 p4 ∪
      segment ℝ p4 p5 ∪ segment ℝ p5 p6) :=
  ⟨{(p0, p1), (p1, p2), (p2, p3), (p3, p4), (p4, p5), (p5, p6)}, Set.toFinite _, by
    simp only [Set.biUnion_insert, Set.biUnion_singleton, Set.union_assoc]⟩

/-! ## Allowed points of the board -/

/-- The converse of `discAllowed_of_ball`, for any width: a point that is
`w / 2` inside the rectangle and `(1 + w) / 2` from the centre of every cell
has its open disc of radius `w / 2` in the board. -/
theorem lim_ball_subset_discBoard {M N : ℤ} {x : ℂ} {w : ℝ}
    (h1 : -(1 / 2) + w / 2 ≤ x.re) (h2 : x.re ≤ 2 * (M : ℝ) + 1 / 2 - w / 2)
    (h3 : -(1 / 2) + w / 2 ≤ x.im) (h4 : x.im ≤ 2 * (N : ℝ) + 1 / 2 - w / 2)
    (hd : ∀ i j : ℤ, 0 ≤ i → i < M → 0 ≤ j → j < N →
      ((1 + w) / 2) ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2) :
    ball x (w / 2) ⊆ discBoard M N := by
  intro y hy
  have hy' : dist y x < w / 2 := mem_ball.mp hy
  have hre := Complex.abs_re_le_norm (y - x)
  have him := Complex.abs_im_le_norm (y - x)
  rw [Complex.sub_re, ← Complex.dist_eq] at hre
  rw [Complex.sub_im, ← Complex.dist_eq] at him
  obtain ⟨r1, r2⟩ := abs_le.mp hre
  obtain ⟨i1, i2⟩ := abs_le.mp him
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun hmem => ?_⟩
  obtain ⟨o, ⟨i, j, hi0, hi1, hj0, hj1, rfl⟩, hyo⟩ := mem_iUnion₂.mp hmem
  have hyo' := mem_ball.mp hyo
  have hfar : (1 + w) / 2 ≤ dist x (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ) :=
    lim_le_dist_of_sq (hd i j hi0 hi1 hj0 hj1)
  have htri := dist_triangle x y (⟨2 * (i : ℝ) + 1, 2 * (j : ℝ) + 1⟩ : ℂ)
  rw [dist_comm x y] at htri
  linarith

/-- The same for the board of this file and width 457/500. -/
theorem lim_inside_of {x : ℂ} (h1 : 0 ≤ x.re) (h2 : x.re ≤ 8) (h3 : 0 ≤ x.im) (h4 : x.im ≤ 4)
    (hd : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 2 →
      (957 / 1000) ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2) :
    ball x (457 / 500 / 2) ⊆ discBoard 4 2 := by
  apply lim_ball_subset_discBoard
  · linarith
  · push_cast; linarith
  · linarith
  · push_cast; linarith
  · intro i j hi0 hi1 hj0 hj1
    have := hd i j hi0 hi1 hj0 hj1
    norm_num at this ⊢
    linarith

/-- An odd and an even integer differ by at least 1. -/
theorem lim_one_le_sq_even_sub_odd (k i : ℤ) :
    (1 : ℝ) ≤ (2 * (k : ℝ) - (2 * (i : ℝ) + 1)) ^ 2 := by
  rcases (by omega : 2 * k - (2 * i + 1) ≤ -1 ∨ 1 ≤ 2 * k - (2 * i + 1)) with h | h
  · have h' : 2 * (k : ℝ) - (2 * (i : ℝ) + 1) ≤ -1 := by exact_mod_cast h
    nlinarith
  · have h' : (1 : ℝ) ≤ 2 * (k : ℝ) - (2 * (i : ℝ) + 1) := by exact_mod_cast h
    nlinarith

/-- A point on a vertical grid line is at least 1 from the centre of every cell. -/
theorem lim_far_of_re {x : ℂ} {d : ℝ} (hd : d ^ 2 ≤ 1) (k : ℤ) (h : x.re = 2 * (k : ℝ))
    (i j : ℤ) : d ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2 := by
  rw [h]
  linarith [lim_one_le_sq_even_sub_odd k i, sq_nonneg (x.im - (2 * (j : ℝ) + 1))]

/-- A point on a horizontal grid line is at least 1 from the centre of every cell. -/
theorem lim_far_of_im {x : ℂ} {d : ℝ} (hd : d ^ 2 ≤ 1) (k : ℤ) (h : x.im = 2 * (k : ℝ))
    (i j : ℤ) : d ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2 := by
  rw [h]
  linarith [lim_one_le_sq_even_sub_odd k j, sq_nonneg (x.re - (2 * (i : ℝ) + 1))]

/-- The diagonal of net 1, from `(4, 2 + κ)` to `(4 - κ, 2)`: it passes the
obstacle with centre `(3, 3)` at distance `(2 - κ) / √2 ≥ 957/1000`, and every
other centre is at least 1 away in one coordinate. -/
theorem lim_far_diag₁ {x : ℂ} (hre1 : 4 - 1293 / 2000 ≤ x.re) (hre2 : x.re ≤ 4)
    (him1 : 2 ≤ x.im) (hf : x.im - x.re = 1293 / 2000 - 2) (i j : ℤ) (hi0 : 0 ≤ i)
    (hi1 : i < 4) (hj0 : 0 ≤ j) (hj1 : j < 2) :
    (957 / 1000) ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact lim_sq_right (by norm_num) (Or.inl (by push_cast; linarith))
  · rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi
    · exact lim_sq_left (by norm_num) (Or.inl (by push_cast; linarith))
    · exact lim_sq_diag (D := 2 - 1293 / 2000) (by norm_num) (by norm_num)
        (Or.inr (by push_cast; linarith))
    · have hi' : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      exact lim_sq_left (by norm_num) (Or.inr (by linarith))

/-- The diagonal of net 2, from `(4, 2 - κ)` to `(4 + κ, 2)`: it passes the
obstacle with centre `(5, 1)`. -/
theorem lim_far_diag₂ {x : ℂ} (hre1 : 4 ≤ x.re) (hre2 : x.re ≤ 4 + 1293 / 2000)
    (him2 : x.im ≤ 2) (hf : x.im - x.re = -(1293 / 2000) - 2) (i j : ℤ) (hi0 : 0 ≤ i)
    (hi1 : i < 4) (hj0 : 0 ≤ j) (hj1 : j < 2) :
    (957 / 1000) ^ 2 ≤ (x.re - (2 * (i : ℝ) + 1)) ^ 2 + (x.im - (2 * (j : ℝ) + 1)) ^ 2 := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rcases (by omega : i ≤ 1 ∨ i = 2 ∨ i = 3) with hi | rfl | rfl
    · have hi' : (i : ℝ) ≤ 1 := by exact_mod_cast hi
      exact lim_sq_left (by norm_num) (Or.inl (by linarith))
    · exact lim_sq_diag (D := 2 - 1293 / 2000) (by norm_num) (by norm_num)
        (Or.inl (by push_cast; linarith))
    · exact lim_sq_left (by norm_num) (Or.inr (by push_cast; linarith))
  · exact lim_sq_right (by norm_num) (Or.inr (by push_cast; linarith))

/-! ## The two skeletons -/

/-- The skeleton of net 1: from the pad at `(6, 0)` around the right side to
the pad at `(4, 4)`, down to `(4, 2 + κ)`, on the diagonal to `(4 - κ, 2)` and
on to the pad at `(2, 2)`. Here `κ = 1293/2000`. -/
noncomputable def limSkel₁ : Set ℂ :=
  segment ℝ (⟨6, 0⟩ : ℂ) ⟨8, 0⟩ ∪ segment ℝ (⟨8, 0⟩ : ℂ) ⟨8, 4⟩ ∪
    segment ℝ (⟨8, 4⟩ : ℂ) ⟨4, 4⟩ ∪ segment ℝ (⟨4, 4⟩ : ℂ) ⟨4, 2 + 1293 / 2000⟩ ∪
    segment ℝ (⟨4, 2 + 1293 / 2000⟩ : ℂ) ⟨4 - 1293 / 2000, 2⟩ ∪
    segment ℝ (⟨4 - 1293 / 2000, 2⟩ : ℂ) ⟨2, 2⟩

/-- The skeleton of net 2, the image of `limSkel₁` under the point reflection
`(x, y) ↦ (8 - x, 4 - y)`: from the pad at `(2, 4)` around the left side to
the pad at `(4, 0)`, up to `(4, 2 - κ)`, on the diagonal to `(4 + κ, 2)` and
on to the pad at `(6, 2)`. -/
noncomputable def limSkel₂ : Set ℂ :=
  segment ℝ (⟨2, 4⟩ : ℂ) ⟨0, 4⟩ ∪ segment ℝ (⟨0, 4⟩ : ℂ) ⟨0, 0⟩ ∪
    segment ℝ (⟨0, 0⟩ : ℂ) ⟨4, 0⟩ ∪ segment ℝ (⟨4, 0⟩ : ℂ) ⟨4, 2 - 1293 / 2000⟩ ∪
    segment ℝ (⟨4, 2 - 1293 / 2000⟩ : ℂ) ⟨4 + 1293 / 2000, 2⟩ ∪
    segment ℝ (⟨4 + 1293 / 2000, 2⟩ : ℂ) ⟨6, 2⟩

theorem limSkel₁_isConnected : IsConnected limSkel₁ := lim_isConnected_six _ _ _ _ _ _ _

theorem limSkel₂_isConnected : IsConnected limSkel₂ := lim_isConnected_six _ _ _ _ _ _ _

theorem limSkel₁_isSegmentUnion : IsSegmentUnion limSkel₁ := lim_isSegmentUnion_six _ _ _ _ _ _ _

theorem limSkel₂_isSegmentUnion : IsSegmentUnion limSkel₂ := lim_isSegmentUnion_six _ _ _ _ _ _ _

/-- The copper of width 457/500 around skeleton 1 is on the board. -/
theorem limSkel₁_inside {x : ℂ} (hx : x ∈ limSkel₁) :
    ball x (457 / 500 / 2) ⊆ discBoard 4 2 := by
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;>
    obtain ⟨θ, h0, h1, hre, him⟩ := lim_seg hx <;>
    refine lim_inside_of (by linarith) (by linarith) (by linarith) (by linarith) ?_
  · exact fun i j _ _ _ _ => lim_far_of_im (by norm_num) 0 (by push_cast; linarith) i j
  · exact fun i j _ _ _ _ => lim_far_of_re (by norm_num) 4 (by push_cast; linarith) i j
  · exact fun i j _ _ _ _ => lim_far_of_im (by norm_num) 2 (by push_cast; linarith) i j
  · exact fun i j _ _ _ _ => lim_far_of_re (by norm_num) 2 (by push_cast; linarith) i j
  · exact lim_far_diag₁ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact fun i j _ _ _ _ => lim_far_of_im (by norm_num) 1 (by push_cast; linarith) i j

/-- The copper of width 457/500 around skeleton 2 is on the board. -/
theorem limSkel₂_inside {x : ℂ} (hx : x ∈ limSkel₂) :
    ball x (457 / 500 / 2) ⊆ discBoard 4 2 := by
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;>
    obtain ⟨θ, h0, h1, hre, him⟩ := lim_seg hx <;>
    refine lim_inside_of (by linarith) (by linarith) (by linarith) (by linarith) ?_
  · exact fun i j _ _ _ _ => lim_far_of_im (by norm_num) 2 (by push_cast; linarith) i j
  · exact fun i j _ _ _ _ => lim_far_of_re (by norm_num) 0 (by push_cast; linarith) i j
  · exact fun i j _ _ _ _ => lim_far_of_im (by norm_num) 0 (by push_cast; linarith) i j
  · exact fun i j _ _ _ _ => lim_far_of_re (by norm_num) 2 (by push_cast; linarith) i j
  · exact lim_far_diag₂ (by linarith) (by linarith) (by linarith) (by linarith)
  · exact fun i j _ _ _ _ => lim_far_of_im (by norm_num) 1 (by push_cast; linarith) i j

/-- Two points whose values of `im - re` differ by at least `2 κ` are at least
`√2 κ ≥ 457/500` apart. -/
theorem lim_far_diag {x y : ℂ} (h : 2 * (1293 / 2000) ≤ (x.im - x.re) - (y.im - y.re)) :
    (457 / 500 : ℝ) ≤ dist x y := by
  apply lim_le_dist_of_sq
  nlinarith [sq_nonneg ((x.re - y.re) + (x.im - y.im)),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]

/-- The two skeletons are at least 457/500 apart. Next to the middle crossing
the diagonal bound is used, everywhere else they differ by at least 457/500 in
one coordinate. -/
theorem limSkel_sep {x y : ℂ} (hx : x ∈ limSkel₁) (hy : y ∈ limSkel₂) :
    (457 / 500 : ℝ) ≤ dist x y := by
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;>
    rcases hy with ((((hy | hy) | hy) | hy) | hy) | hy <;>
    obtain ⟨s, hs0, hs1, hxre, hxim⟩ := lim_seg hx <;>
    obtain ⟨t, ht0, ht1, hyre, hyim⟩ := lim_seg hy <;>
    first
      | exact le_dist_of_re (le_abs.mpr (Or.inl (by linarith)))
      | exact le_dist_of_re (le_abs.mpr (Or.inr (by linarith)))
      | exact le_dist_of_im (le_abs.mpr (Or.inl (by linarith)))
      | exact le_dist_of_im (le_abs.mpr (Or.inr (by linarith)))
      | exact lim_far_diag (by linarith)

/-- Skeleton 1 is at least 5/4 from the centres of the pads of net 2. -/
theorem limSkel₁_far {x : ℂ} (hx : x ∈ limSkel₁) :
    5 / 4 ≤ dist x (⟨4, 0⟩ : ℂ) ∧ 5 / 4 ≤ dist x (⟨6, 2⟩ : ℂ) ∧ 5 / 4 ≤ dist x (⟨2, 4⟩ : ℂ) := by
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;>
    obtain ⟨θ, h0, h1, hre, him⟩ := lim_seg hx <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
      | exact lim_dist_of (Or.inl (by linarith))
      | exact lim_dist_of (Or.inr (Or.inl (by linarith)))
      | exact lim_dist_of (Or.inr (Or.inr (Or.inl (by linarith))))
      | exact lim_dist_of (Or.inr (Or.inr (Or.inr (by linarith))))

/-- Skeleton 2 is at least 5/4 from the centres of the pads of net 1. -/
theorem limSkel₂_far {x : ℂ} (hx : x ∈ limSkel₂) :
    5 / 4 ≤ dist x (⟨2, 2⟩ : ℂ) ∧ 5 / 4 ≤ dist x (⟨4, 4⟩ : ℂ) ∧ 5 / 4 ≤ dist x (⟨6, 0⟩ : ℂ) := by
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx <;>
    obtain ⟨θ, h0, h1, hre, him⟩ := lim_seg hx <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
      | exact lim_dist_of (Or.inl (by linarith))
      | exact lim_dist_of (Or.inr (Or.inl (by linarith)))
      | exact lim_dist_of (Or.inr (Or.inr (Or.inl (by linarith))))
      | exact lim_dist_of (Or.inr (Or.inr (Or.inr (by linarith))))

/-- A point 5/4 from the centre of a pad keeps the clearance from the pad. -/
theorem lim_clear {x o y : ℂ} {c : ℝ} (hc : c ≤ 1 / 2) (hx : 5 / 4 ≤ dist x o)
    (hy : y ∈ closedBall o (1 / 4)) : 457 / 500 / 2 + c ≤ dist x y := by
  have h1 := mem_closedBall.mp hy
  have h2 := dist_triangle x y o
  linarith

/-! ## Where the pads are -/

theorem lim_pos_11 : (rectGridEmbedding (3 + 2) (2 + 1)).pos 2 (1, 1) = (⟨2, 2⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [GridEmbedding.pos, rectGridEmbedding]

theorem lim_pos_22 : (rectGridEmbedding (3 + 2) (2 + 1)).pos 2 (2, 2) = (⟨4, 4⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [GridEmbedding.pos, rectGridEmbedding]

theorem lim_pos_30 : (rectGridEmbedding (3 + 2) (2 + 1)).pos 2 (3, 0) = (⟨6, 0⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [GridEmbedding.pos, rectGridEmbedding]

theorem lim_pos_20 : (rectGridEmbedding (3 + 2) (2 + 1)).pos 2 (2, 0) = (⟨4, 0⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [GridEmbedding.pos, rectGridEmbedding]

theorem lim_pos_31 : (rectGridEmbedding (3 + 2) (2 + 1)).pos 2 (3, 1) = (⟨6, 2⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [GridEmbedding.pos, rectGridEmbedding]

theorem lim_pos_12 : (rectGridEmbedding (3 + 2) (2 + 1)).pos 2 (1, 2) = (⟨2, 4⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [GridEmbedding.pos, rectGridEmbedding]

/-! ## The result -/

/-- The two skeletons are a valid split of the board with round holes, for
width 457/500 and gap 0. -/
theorem lim_isSplitOf_discBoard {c : ℝ} (hc : c ≤ 1 / 2) :
    IsSplitOf (discBoard 4 2) (457 / 500) 0 c (1 / 4)
      ((rectGridEmbedding (3 + 2) (2 + 1)).pos 2) limA limB limSkel₁ limSkel₂ := by
  refine
    { conn₁ := limSkel₁_isConnected
      conn₂ := limSkel₂_isConnected
      inside₁ := fun x hx => limSkel₁_inside hx
      inside₂ := fun x hx => limSkel₂_inside hx
      reach₁ := ?_
      reach₂ := ?_
      sep := fun x hx y hy => by rw [add_zero]; exact limSkel_sep hx hy
      clear₁ := ?_
      clear₂ := ?_ }
  · rintro v (rfl | rfl | rfl)
    · exact ⟨⟨2, 2⟩, Or.inr (right_mem_segment ℝ _ _), by
        rw [lim_pos_11]; exact mem_closedBall_self (by norm_num)⟩
    · exact ⟨⟨4, 4⟩, Or.inl (Or.inl (Or.inl (Or.inr (right_mem_segment ℝ _ _)))), by
        rw [lim_pos_22]; exact mem_closedBall_self (by norm_num)⟩
    · exact ⟨⟨6, 0⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (left_mem_segment ℝ _ _))))), by
        rw [lim_pos_30]; exact mem_closedBall_self (by norm_num)⟩
  · rintro v (rfl | rfl | rfl)
    · exact ⟨⟨4, 0⟩, Or.inl (Or.inl (Or.inl (Or.inr (right_mem_segment ℝ _ _)))), by
        rw [lim_pos_20]; exact mem_closedBall_self (by norm_num)⟩
    · exact ⟨⟨6, 2⟩, Or.inr (right_mem_segment ℝ _ _), by
        rw [lim_pos_31]; exact mem_closedBall_self (by norm_num)⟩
    · exact ⟨⟨2, 4⟩, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (left_mem_segment ℝ _ _))))), by
        rw [lim_pos_12]; exact mem_closedBall_self (by norm_num)⟩
  · rintro x hx v (rfl | rfl | rfl) y hy
    · rw [lim_pos_20] at hy; exact lim_clear hc (limSkel₁_far hx).1 hy
    · rw [lim_pos_31] at hy; exact lim_clear hc (limSkel₁_far hx).2.1 hy
    · rw [lim_pos_12] at hy; exact lim_clear hc (limSkel₁_far hx).2.2 hy
  · rintro x hx v (rfl | rfl | rfl) y hy
    · rw [lim_pos_11] at hy; exact lim_clear hc (limSkel₂_far hx).1 hy
    · rw [lim_pos_22] at hy; exact lim_clear hc (limSkel₂_far hx).2.1 hy
    · rw [lim_pos_30] at hy; exact lim_clear hc (limSkel₂_far hx).2.2 hy

/-- For every width `w ≤ 457/500` the copper around both skeletons is in the
rectangle minus the open discs of radius `ro + c = 1/2` around the centres of
the cells. -/
theorem lim_ball_subset {w c ro : ℝ} (hw : w ≤ 457 / 500) (hsum : ro + c = 1 / 2) {x : ℂ}
    (hx : x ∈ limSkel₁ ∪ limSkel₂) :
    ball x (w / 2) ⊆ discRect 4 2 \ ⋃ o ∈ discCentres 4 2, ball o (ro + c) := by
  rw [hsum]
  have hsub : ball x (w / 2) ⊆ ball x (457 / 500 / 2) := ball_subset_ball (by linarith)
  rcases hx with hx | hx
  · exact hsub.trans (limSkel₁_inside hx)
  · exact hsub.trans (limSkel₂_inside hx)

/-- **The split, with its skeletons.** For every width `0 < w ≤ 457/500`,
gap 0 and `ro + c = 1/2`, the sets `limSkel₁` and `limSkel₂` are a valid split
of the rectangle of the `5 × 3` grid graph, with the pads of net 1 at `limA`
and those of net 2 at `limB`. -/
theorem lim_isSplitOf {w c ro : ℝ} (hw0 : 0 < w) (hw : w ≤ 457 / 500) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2) :
    IsSplitOf (discRect (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) w 0 c (1 / 4)
      ((rectGridEmbedding (3 + 2) (2 + 1)).pos 2) limA limB limSkel₁ limSkel₂ := by
  have e1 : (((3 : ℕ) : ℤ) + 1) = 4 := by norm_num
  have e2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
  rw [e1, e2]
  have hs := (lim_isSplitOf_discBoard (c := c) (by linarith)).mono_width hw
  exact
    { conn₁ := hs.conn₁
      conn₂ := hs.conn₂
      inside₁ := fun x hx => ((ball_subset_punctured_iff hw0 hc hro (by linarith)).mp
        (lim_ball_subset hw hsum (Or.inl hx))).1
      inside₂ := fun x hx => ((ball_subset_punctured_iff hw0 hc hro (by linarith)).mp
        (lim_ball_subset hw hsum (Or.inr hx))).1
      reach₁ := hs.reach₁
      reach₂ := hs.reach₂
      sep := hs.sep
      clear₁ := hs.clear₁
      clear₂ := hs.clear₂ }

/-- **The skeletons keep the clearance from the obstacles.** Every point of
`limSkel₁` and `limSkel₂` is at least `w / 2 + c` from every obstacle, the
closed discs of radius `ro` around the centres of the cells. -/
theorem lim_obst {w c ro : ℝ} (hw0 : 0 < w) (hw : w ≤ 457 / 500) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2) :
    ∀ x ∈ limSkel₁ ∪ limSkel₂, ∀ o ∈ discCentres (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ),
      ∀ y ∈ closedBall o ro, w / 2 + c ≤ dist x y := by
  have e1 : (((3 : ℕ) : ℤ) + 1) = 4 := by norm_num
  have e2 : ((2 : ℕ) : ℤ) = 2 := by norm_num
  rw [e1, e2]
  intro x hx
  exact ((ball_subset_punctured_iff hw0 hc hro (by linarith)).mp (lim_ball_subset hw hsum hx)).2

/-- **A split without a completion.** The board of the `5 × 3` grid graph
with round obstacles (`ro + c = 1/2`), pads of net 1 at `limA` and of net 2 at
`limB`, has a split with gap 0 for every width `0 < w ≤ 457/500`. -/
theorem lim_hasSplitObst {w c ro : ℝ} (hw0 : 0 < w) (hw : w ≤ 457 / 500) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2) :
    HasSplitObst (discRect (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) w 0 c (1 / 4)
      ((rectGridEmbedding (3 + 2) (2 + 1)).pos 2) limA limB
      (discCentres (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) ro :=
  ⟨limSkel₁, limSkel₂, lim_isSplitOf hw0 hw hc hro hsum, limSkel₁_isSegmentUnion,
    limSkel₂_isSegmentUnion, lim_obst hw0 hw hc hro hsum⟩

/-- **The width bound of the theorem with round obstacles cannot be dropped.**
For gap 0 and every width `0 < w ≤ 457/500` the equivalence of
`rectGrid_hasSplitObst_iff_of_width` (stated there for `93/100 ≤ w ≤ 1`) fails
on this board: it has a split, but the colouring cannot be completed. -/
theorem discs_width_bound_limit {w c ro : ℝ} (hw0 : 0 < w) (hw : w ≤ 457 / 500) (hc : 0 ≤ c)
    (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2) :
    ¬(HasSplitObst (discRect (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) w 0 c (1 / 4)
        ((rectGridEmbedding (3 + 2) (2 + 1)).pos 2) limA limB
        (discCentres (((3 : ℕ) : ℤ) + 1) ((2 : ℕ) : ℤ)) ro ↔
      PartitionCompletion (rectGrid (3 + 2) (2 + 1)) limA limB) :=
  fun h => lim_not_partitionCompletion (h.mp (lim_hasSplitObst hw0 hw hc hro hsum))

end SplitPlane

#print axioms SplitPlane.lim_not_partitionCompletion
#print axioms SplitPlane.lim_isSplitOf
#print axioms SplitPlane.lim_obst
#print axioms SplitPlane.lim_hasSplitObst
#print axioms SplitPlane.discs_width_bound_limit
