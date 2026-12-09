import Mathlib
import Splitplane.GridFine

/-!
# The board is a legal instance, and both answers occur

The main theorems do not need these facts, but the problem statement asks for
them, and they show that the theorems are not empty:

* `mem_corridors_iff_rect`: the copper region is the union, over the edges, of
  closed axis-parallel rectangles. So it is a polygon.
* `pad_subset_corridors`, `pads_disjoint`: the pads lie in the copper and are
  pairwise disjoint.
* `yesInstance`, `noInstance`: a board with a split and a board without one.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {G : SimpleGraph V}

theorem bounds_of_mem_uIcc {a b t : ℝ} (ht : t ∈ uIcc a b) : min a b ≤ t ∧ t ≤ max a b := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at ht; rw [min_eq_left hab, max_eq_right hab]; exact ht
  · rw [uIcc_of_ge hab] at ht; rw [min_eq_right hab, max_eq_left hab]; exact ht

theorem clamp_exists {a b x h : ℝ} (hh : 0 ≤ h) (h1 : min a b - h ≤ x) (h2 : x ≤ max a b + h) :
    ∃ t ∈ uIcc a b, |x - t| ≤ h := by
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h1
    rw [max_eq_right hab] at h2
    rw [uIcc_of_le hab]
    by_cases c1 : x < a
    · exact ⟨a, ⟨le_rfl, hab⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases c2 : b < x
      · exact ⟨b, ⟨hab, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ⟨x, ⟨not_lt.mp c1, not_lt.mp c2⟩, by simpa using hh⟩
  · rw [min_eq_right hab] at h1
    rw [max_eq_left hab] at h2
    rw [uIcc_of_ge hab]
    by_cases c1 : x < b
    · exact ⟨b, ⟨le_rfl, hab⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases c2 : a < x
      · exact ⟨a, ⟨hab, le_rfl⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ⟨x, ⟨not_lt.mp c1, not_lt.mp c2⟩, by simpa using hh⟩

namespace GridEmbedding

/-- The copper region is the union, over the edges `u v`, of the closed
rectangles `[min re - w/2, max re + w/2] × [min im - w/2, max im + w/2]`. -/
theorem mem_corridors_iff_rect (e : GridEmbedding G) (L w : ℝ) (hw : 0 ≤ w) (x : ℂ) :
    x ∈ e.corridors L w ↔ ∃ u v, G.Adj u v ∧
      min (e.pos L u).re (e.pos L v).re - w / 2 ≤ x.re ∧
      x.re ≤ max (e.pos L u).re (e.pos L v).re + w / 2 ∧
      min (e.pos L u).im (e.pos L v).im - w / 2 ≤ x.im ∧
      x.im ≤ max (e.pos L u).im (e.pos L v).im + w / 2 := by
  constructor
  · rintro ⟨u, v, huv, p, hp, h1, h2⟩
    obtain ⟨θ, h0, hθ1, pre, pim⟩ := segment_coords hp
    have hre : p.re ∈ uIcc (e.pos L u).re (e.pos L v).re := by
      rw [pre]; exact param_mem_uIcc h0 hθ1
    have him : p.im ∈ uIcc (e.pos L u).im (e.pos L v).im := by
      rw [pim]; exact param_mem_uIcc h0 hθ1
    obtain ⟨a1, a2⟩ := bounds_of_mem_uIcc hre
    obtain ⟨a3, a4⟩ := bounds_of_mem_uIcc him
    obtain ⟨b1, b2⟩ := abs_le.mp h1
    obtain ⟨b3, b4⟩ := abs_le.mp h2
    exact ⟨u, v, huv, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨u, v, huv, h1, h2, h3, h4⟩
    have hw2 : (0 : ℝ) ≤ w / 2 := by linarith
    rcases e.step u v huv with ⟨h, -⟩ | ⟨h, -⟩
    · -- vertical edge
      have hre : (e.pos L u).re = (e.pos L v).re := by
        change L * ((e.coord u).1 : ℝ) = L * ((e.coord v).1 : ℝ); rw [h]
      rw [← hre, min_self] at h1
      rw [← hre, max_self] at h2
      obtain ⟨t, ht, hxt⟩ := clamp_exists hw2 h3 h4
      obtain ⟨θ, h0, hθ1, htθ⟩ := exists_param_of_mem_uIcc ht
      refine ⟨u, v, huv, e.pos L u + θ • (e.pos L v - e.pos L u), param_mem_segment h0 hθ1,
        ?_, ?_⟩
      · simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
        rw [← hre, sub_self, mul_zero, add_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]
        rw [← htθ]; exact hxt
    · -- horizontal edge
      have him : (e.pos L u).im = (e.pos L v).im := by
        change L * ((e.coord u).2 : ℝ) = L * ((e.coord v).2 : ℝ); rw [h]
      rw [← him, min_self] at h3
      rw [← him, max_self] at h4
      obtain ⟨t, ht, hxt⟩ := clamp_exists hw2 h1 h2
      obtain ⟨θ, h0, hθ1, htθ⟩ := exists_param_of_mem_uIcc ht
      refine ⟨u, v, huv, e.pos L u + θ • (e.pos L v - e.pos L u), param_mem_segment h0 hθ1,
        ?_, ?_⟩
      · simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
        rw [← htθ]; exact hxt
      · simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]
        rw [← him, sub_self, mul_zero, add_zero]
        exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A pad of radius at most 1/2 lies in the copper. -/
theorem pad_subset_corridors (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u) (L : ℝ)
    {r : ℝ} (hr : r ≤ 1 / 2) (v : V) : closedBall (e.pos L v) r ⊆ e.corridors L 1 := by
  intro x hx
  obtain ⟨u, hvu⟩ := hnbr v
  have hx' : ‖x - e.pos L v‖ ≤ 1 / 2 := by
    rw [← Complex.dist_eq]; exact (mem_closedBall.mp hx).trans hr
  have h1 := Complex.abs_re_le_norm (x - e.pos L v)
  have h2 := Complex.abs_im_le_norm (x - e.pos L v)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  exact ⟨v, u, hvu, e.pos L v, left_mem_segment ℝ _ _, h1.trans hx', h2.trans hx'⟩

/-- Pads of radius `r` with `2 r < L` at different vertices are disjoint. -/
theorem pads_disjoint (e : GridEmbedding G) {L r : ℝ} (hL : 0 ≤ L) (hr : 2 * r < L) {u v : V}
    (huv : u ≠ v) : Disjoint (closedBall (e.pos L u) r) (closedBall (e.pos L v) r) := by
  apply closedBall_disjoint_closedBall
  have h2 : L ≤ dist (e.pos L u) (e.pos L v) := lattice_far_vv hL (fun h => huv (e.inj h))
  linarith

end GridEmbedding

/-! ## Both answers occur -/

/-- A board with a split: the `2 × 1` grid with one terminal of each net. -/
theorem yesInstance : HasSplit ((rectGridEmbedding 2 1).corridors 2 1) 1 0 0 (1 / 4)
    ((rectGridEmbedding 2 1).pos 2) ({(0, 0)} : Set (Fin 2 × Fin 1)) {(1, 0)} := by
  apply (rectGrid_hasSplit_iff_of_gap 0 0 (g := 0) le_rfl (by norm_num) ⟨_, rfl⟩ ⟨_, rfl⟩).mpr
  refine ⟨{(0, 0)}, {(1, 0)}, subset_rfl, subset_rfl, ?_, ?_, ?_, ?_⟩
  · simp
  · ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  · exact ⟨⟨_, rfl⟩, by rintro u rfl v rfl; exact Relation.ReflTransGen.refl⟩
  · exact ⟨⟨_, rfl⟩, by rintro u rfl v rfl; exact Relation.ReflTransGen.refl⟩

/-- A board without a split: the `3 × 1` grid, net 1 at the two ends and net 2
in the middle. -/
theorem noInstance : ¬HasSplit ((rectGridEmbedding 3 1).corridors 2 1) 1 0 0 (1 / 4)
    ((rectGridEmbedding 3 1).pos 2) ({(0, 0), (2, 0)} : Set (Fin 3 × Fin 1)) {(1, 0)} := by
  intro h
  have h := (rectGrid_hasSplit_iff_of_gap 1 0 (g := 0) le_rfl (by norm_num)
    ⟨(0, 0), by simp⟩ ⟨_, rfl⟩).mp h
  obtain ⟨A', B', hA, hB, hd, -, hcA, -⟩ := h
  have h1 : ((1 : Fin 3), (0 : Fin 1)) ∉ A' := fun h => Set.disjoint_left.mp hd h (hB rfl)
  have h0 : ((0 : Fin 3), (0 : Fin 1)) ∈ A' := hA (by simp)
  have h2 : ((2 : Fin 3), (0 : Fin 1)) ∈ A' := hA (by simp)
  have hw := hcA.2 _ h0 _ h2
  have key : ∀ b, Relation.ReflTransGen
      (fun a b => (rectGrid 3 1).Adj a b ∧ a ∈ A' ∧ b ∈ A') ((0 : Fin 3), (0 : Fin 1)) b →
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
      exact h1 hc
  have := key _ hw
  simp at this

end SplitPlane

#print axioms SplitPlane.GridEmbedding.mem_corridors_iff_rect
#print axioms SplitPlane.yesInstance
#print axioms SplitPlane.noInstance
