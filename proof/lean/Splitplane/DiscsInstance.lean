import Mathlib
import Splitplane.Discs
import Splitplane.Instance

/-!
# The board with round obstacles is a legal instance, and both answers occur

`rectGrid_hasSplitObst_iff` does not need these facts, but the problem
statement asks for them:

* `obstacle_subset_discRect`: every obstacle lies in the rectangle.
* `obstacles_disjoint`: two obstacles are disjoint.
* `obstacle_disjoint_pad`: an obstacle and a pad are disjoint.
* `pad_subset_discRect`: every pad lies in the rectangle. That the pads are
  pairwise disjoint is `GridEmbedding.pads_disjoint`.
* `isClosed_discRect`, `convex_discRect`, `discRect_nonempty`: the rectangle is
  closed, convex and not empty. `discCentres_finite`: there are finitely many
  obstacles.
* `legal_discs`: all of the above together for the values of the theorem,
  obstacles of radius at most 1/2 and pads of radius 1/4.
* `yesInstanceObst`, `noInstanceObst`: the rectangle with one obstacle, once
  with a split and once without.
-/

open Set Metric

namespace SplitPlane

theorem abs_le_of_mem_closedBall {x o : ℂ} {r : ℝ} (hx : x ∈ closedBall o r) :
    |x.re - o.re| ≤ r ∧ |x.im - o.im| ≤ r := by
  have h := mem_closedBall.mp hx
  rw [Complex.dist_eq] at h
  have h1 := Complex.abs_re_le_norm (x - o)
  have h2 := Complex.abs_im_le_norm (x - o)
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  exact ⟨h1.trans h, h2.trans h⟩

/-- An obstacle of radius at most 3/2 lies in the rectangle. -/
theorem obstacle_subset_discRect {M N : ℤ} {o : ℂ} (ho : o ∈ discCentres M N) {ro : ℝ}
    (hro : ro ≤ 3 / 2) : closedBall o ro ⊆ discRect M N := by
  obtain ⟨i, j, hi0, hi1, hj0, hj1, rfl⟩ := ho
  intro x hx
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedBall hx
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  dsimp only at a1 a2 b1 b2
  have i0 : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi0
  have i1 : (i : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hi1
  have j0 : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have j1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hj1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The centres of two obstacles are at least 2 apart. -/
theorem two_le_dist_centres {M N : ℤ} {o o' : ℂ} (ho : o ∈ discCentres M N)
    (ho' : o' ∈ discCentres M N) (hne : o ≠ o') : 2 ≤ dist o o' := by
  obtain ⟨i, j, -, -, -, -, rfl⟩ := ho
  obtain ⟨i', j', -, -, -, -, rfl⟩ := ho'
  by_cases hi : i = i'
  · have hj : j ≠ j' := by
      rintro rfl
      exact hne (by rw [hi])
    apply le_dist_of_im
    dsimp only
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (j' : ℝ)| := by
      have := Int.one_le_abs (sub_ne_zero.mpr hj)
      exact_mod_cast this
    have h2 : 2 * (j : ℝ) + 1 - (2 * (j' : ℝ) + 1) = 2 * ((j : ℝ) - (j' : ℝ)) := by ring
    rw [h2, abs_mul, abs_two]
    linarith
  · apply le_dist_of_re
    dsimp only
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - (i' : ℝ)| := by
      have := Int.one_le_abs (sub_ne_zero.mpr hi)
      exact_mod_cast this
    have h2 : 2 * (i : ℝ) + 1 - (2 * (i' : ℝ) + 1) = 2 * ((i : ℝ) - (i' : ℝ)) := by ring
    rw [h2, abs_mul, abs_two]
    linarith

/-- Two obstacles of radius below 1 are disjoint. -/
theorem obstacles_disjoint {M N : ℤ} {o o' : ℂ} (ho : o ∈ discCentres M N)
    (ho' : o' ∈ discCentres M N) (hne : o ≠ o') {ro : ℝ} (hro : ro < 1) :
    Disjoint (closedBall o ro) (closedBall o' ro) := by
  apply closedBall_disjoint_closedBall
  have := two_le_dist_centres ho ho' hne
  linarith

/-- The centre of an obstacle is at least 1 from every lattice point. -/
theorem one_le_dist_centre_lattice {M N : ℤ} {o : ℂ} (ho : o ∈ discCentres M N) (a : ℤ × ℤ) :
    1 ≤ dist o (latticePt 2 a) := by
  obtain ⟨i, j, -, -, -, -, rfl⟩ := ho
  apply le_dist_of_re
  rw [latticePt_re]
  dsimp only
  have h0 : 2 * i + 1 - 2 * a.1 ≠ 0 := by omega
  have h1 : (1 : ℝ) ≤ |((2 * i + 1 - 2 * a.1 : ℤ) : ℝ)| := by
    have := Int.one_le_abs h0
    exact_mod_cast this
  have h2 : 2 * (i : ℝ) + 1 - 2 * (a.1 : ℝ) = ((2 * i + 1 - 2 * a.1 : ℤ) : ℝ) := by push_cast; ring
  rw [h2]
  exact h1

/-- An obstacle of radius `ro` and a pad of radius `r` at a lattice point are
disjoint when `ro + r < 1`. -/
theorem obstacle_disjoint_pad {M N : ℤ} {o : ℂ} (ho : o ∈ discCentres M N) (a : ℤ × ℤ)
    {ro r : ℝ} (h : ro + r < 1) : Disjoint (closedBall o ro) (closedBall (latticePt 2 a) r) := by
  apply closedBall_disjoint_closedBall
  have := one_le_dist_centre_lattice ho a
  linarith

/-- A pad of radius at most 1/2 at a vertex of the grid lies in the rectangle. -/
theorem pad_subset_discRect (m n : ℕ) (v : Fin (m + 2) × Fin (n + 1)) {r : ℝ} (hr : r ≤ 1 / 2) :
    closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) r ⊆
      discRect ((m : ℤ) + 1) (n : ℤ) := by
  intro x hx
  obtain ⟨h1, h2⟩ := abs_le_of_mem_closedBall hx
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  obtain ⟨r1, r2, r3, r4⟩ := rectGrid_range m n v
  have hre : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).re =
      2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) := latticePt_re _ _
  have him : ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v).im =
      2 * (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) := latticePt_im _ _
  rw [hre] at a1 a2
  rw [him] at b1 b2
  have c1 : (0 : ℝ) ≤ (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) := by
    exact_mod_cast r1
  have c2 : (((rectGridEmbedding (m + 2) (n + 1)).coord v).1 : ℝ) ≤ (((m : ℤ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast r2
  have c3 : (0 : ℝ) ≤ (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) := by
    exact_mod_cast r3
  have c4 : (((rectGridEmbedding (m + 2) (n + 1)).coord v).2 : ℝ) ≤ ((n : ℤ) : ℝ) := by
    exact_mod_cast r4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## The rectangle and the set of obstacles -/

/-- The rectangle is closed. -/
theorem isClosed_discRect (M N : ℤ) : IsClosed (discRect M N) := by
  have h1 : IsClosed {x : ℂ | -(1 / 2) ≤ x.re} := isClosed_le continuous_const Complex.continuous_re
  have h2 : IsClosed {x : ℂ | x.re ≤ 2 * (M : ℝ) + 1 / 2} :=
    isClosed_le Complex.continuous_re continuous_const
  have h3 : IsClosed {x : ℂ | -(1 / 2) ≤ x.im} := isClosed_le continuous_const Complex.continuous_im
  have h4 : IsClosed {x : ℂ | x.im ≤ 2 * (N : ℝ) + 1 / 2} :=
    isClosed_le Complex.continuous_im continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- The rectangle is convex. So it is connected and has no holes. -/
theorem convex_discRect (M N : ℤ) : Convex ℝ (discRect M N) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    nlinarith

/-- The rectangle is not empty. -/
theorem discRect_nonempty (M N : ℤ) (hM : 0 ≤ M) (hN : 0 ≤ N) : (discRect M N).Nonempty := by
  refine ⟨0, ?_⟩
  have h1 : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- There are finitely many obstacles. -/
theorem discCentres_finite (M N : ℤ) : (discCentres M N).Finite := by
  have : discCentres M N ⊆
      (fun ij : ℤ × ℤ => (⟨2 * (ij.1 : ℝ) + 1, 2 * (ij.2 : ℝ) + 1⟩ : ℂ)) ''
        (Set.Ico (0 : ℤ) M ×ˢ Set.Ico (0 : ℤ) N) := by
    rintro o ⟨i, j, h1, h2, h3, h4, rfl⟩
    exact ⟨(i, j), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
  exact (((Set.finite_Ico 0 M).prod (Set.finite_Ico 0 N)).image _).subset this

/-- **The discs of the instance are legal.** For obstacles of radius at most
1/2 and pads of radius 1/4: every obstacle and every pad lies in the
rectangle, two obstacles are disjoint, an obstacle and a pad are disjoint, and
the pads at two different vertices are disjoint. -/
theorem legal_discs (m n : ℕ) (ro : ℝ) (hro : ro ≤ 1 / 2) :
    (∀ o ∈ discCentres ((m : ℤ) + 1) (n : ℤ),
        closedBall o ro ⊆ discRect ((m : ℤ) + 1) (n : ℤ)) ∧
      (∀ v : Fin (m + 2) × Fin (n + 1),
        closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4) ⊆
          discRect ((m : ℤ) + 1) (n : ℤ)) ∧
      (∀ o ∈ discCentres ((m : ℤ) + 1) (n : ℤ),
        ∀ o' ∈ discCentres ((m : ℤ) + 1) (n : ℤ), o ≠ o' →
          Disjoint (closedBall o ro) (closedBall o' ro)) ∧
      (∀ o ∈ discCentres ((m : ℤ) + 1) (n : ℤ), ∀ v : Fin (m + 2) × Fin (n + 1),
        Disjoint (closedBall o ro)
          (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4))) ∧
      (∀ u v : Fin (m + 2) × Fin (n + 1), u ≠ v →
        Disjoint (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 u) (1 / 4))
          (closedBall ((rectGridEmbedding (m + 2) (n + 1)).pos 2 v) (1 / 4))) := by
  refine ⟨fun o ho => obstacle_subset_discRect ho (by linarith),
    fun v => pad_subset_discRect m n v (by norm_num),
    fun o ho o' ho' hne => obstacles_disjoint ho ho' hne (by linarith),
    fun o ho v => obstacle_disjoint_pad ho _ (by linarith),
    fun u v huv => (rectGridEmbedding (m + 2) (n + 1)).pads_disjoint (by norm_num)
      (by norm_num) huv⟩

/-! ## Both answers occur -/

/-- The `2 × 2` grid has one cell, so the board is a square with one round
obstacle in the middle. With net 1 at the lower left corner and net 2 at the
upper right corner it has a split. -/
theorem yesInstanceObst : HasSplitObst (discRect 1 1) 1 0 0 (1 / 4)
    ((rectGridEmbedding 2 2).pos 2) ({(0, 0)} : Set (Fin 2 × Fin 2)) {(1, 1)}
    (discCentres 1 1) (1 / 2) := by
  have key := (rectGrid_hasSplitObst_iff 0 1 (g := 0) (c := 0) (ro := 1 / 2) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) (A := {(0, 0)}) (B := {(1, 1)}) ⟨_, rfl⟩ ⟨_, rfl⟩).mpr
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

/-- The same square with one obstacle, net 1 at two opposite corners and net 2
at the other two: no split. -/
theorem noInstanceObst : ¬HasSplitObst (discRect 1 1) 1 0 0 (1 / 4)
    ((rectGridEmbedding 2 2).pos 2) ({(0, 0), (1, 1)} : Set (Fin 2 × Fin 2)) {(0, 1), (1, 0)}
    (discCentres 1 1) (1 / 2) := by
  intro h
  have h := (rectGrid_hasSplitObst_iff 0 1 (g := 0) (c := 0) (ro := 1 / 2) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) (A := {(0, 0), (1, 1)}) (B := {(0, 1), (1, 0)})
    ⟨(0, 0), by simp⟩ ⟨(0, 1), by simp⟩).mp h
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

#print axioms SplitPlane.obstacle_subset_discRect
#print axioms SplitPlane.obstacles_disjoint
#print axioms SplitPlane.obstacle_disjoint_pad
#print axioms SplitPlane.pad_subset_discRect
#print axioms SplitPlane.legal_discs
#print axioms SplitPlane.convex_discRect
#print axioms SplitPlane.yesInstanceObst
#print axioms SplitPlane.noInstanceObst
