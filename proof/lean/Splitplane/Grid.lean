import Mathlib
import Splitplane.Drawing

/-!
# Grid graphs: the split-plane problem with gap = width / 2

A graph drawn on the square grid (vertices on lattice points, every edge between
two neighbouring lattice points) is turned into a board whose copper region is
a union of axis-parallel rectangles, one of width `w` around every edge. With
lattice pitch `L = w + g` and any gap `g` with `(w + g)² > 2 w²` (for example
`g = w / 2`), the board has a split if and only if the graph has two disjoint
connected subgraphs (`GridEmbedding.hasSplit_iff`).

For a connected graph this is the same as completing a partial two-colouring of
the vertices so that both colours are connected (`partitionCompletion_iff`),
which is the problem that Demaine, Lynch, Rudoy and Uno prove NP-complete on
grid graphs ("Yin-Yang Puzzles are NP-complete", CCCG 2021, Theorem 2).
`rectGrid_hasSplit_iff` states the result for the full `m × n` grid graph.

Not in this file, and not checked by Lean: the cited theorem itself, and the
(obvious) fact that the board can be written down in polynomial time.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace SplitPlane

variable {V : Type*} {G : SimpleGraph V}

/-! ## Completing a partition into two connected parts -/

/-- The problem of Demaine et al.: extend the two given vertex sets to a
partition of all vertices into two connected parts. -/
def PartitionCompletion (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ A' B' : Set V, A ⊆ A' ∧ B ⊆ B' ∧ Disjoint A' B' ∧ A' ∪ B' = Set.univ ∧
    ConnIn G A' ∧ ConnIn G B'

/-- A connected vertex set stays connected when a neighbour of one of its
vertices is added. -/
theorem ConnIn.add_vertex {A : Set V} (hA : ConnIn G A) {p q : V} (hq : q ∈ A) (hpq : G.Adj p q) :
    ConnIn G (insert p A) := by
  refine ⟨⟨p, mem_insert _ _⟩, ?_⟩
  have lift : ∀ a b, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ A ∧ b ∈ A) a b →
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ insert p A ∧ b ∈ insert p A) a b :=
    fun a b h => Relation.ReflTransGen.mono
      (fun x y hxy => ⟨hxy.1, mem_insert_of_mem _ hxy.2.1, mem_insert_of_mem _ hxy.2.2⟩) a b h
  have toq : ∀ u ∈ insert p A,
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ insert p A ∧ b ∈ insert p A) u q := by
    intro u hu
    rcases (mem_insert_iff.mp hu) with h | h
    · rw [h]
      exact Relation.ReflTransGen.single ⟨hpq, mem_insert _ _, mem_insert_of_mem _ hq⟩
    · exact lift u q (hA.2 u h q hq)
  have fromq : ∀ v ∈ insert p A,
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ insert p A ∧ b ∈ insert p A) q v := by
    intro v hv
    rcases (mem_insert_iff.mp hv) with h | h
    · rw [h]
      exact Relation.ReflTransGen.single ⟨hpq.symm, mem_insert_of_mem _ hq, mem_insert _ _⟩
    · exact lift q v (hA.2 q hq v h)
  intro u hu v hv
  exact (toq u hu).trans (fromq v hv)

/-- On a path from outside a vertex set to inside it, some edge goes from
outside to inside. -/
theorem exists_adj_boundary {U : Set V} {x y : V} (h : Relation.ReflTransGen G.Adj x y)
    (hx : x ∉ U) (hy : y ∈ U) : ∃ p q, G.Adj p q ∧ p ∉ U ∧ q ∈ U := by
  induction h with
  | refl => exact absurd hy hx
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ U
    · exact ih hb
    · exact ⟨b, c, hbc, hb, hy⟩

/-- In a connected graph, two disjoint connected subgraphs through `A` and `B`
can be grown until they use every vertex. So the problem of Demaine et al. and
`TwoDisjointConnected` are the same problem. -/
theorem partitionCompletion_iff [Finite V] (hG : G.Preconnected) {A B : Set V} :
    PartitionCompletion G A B ↔ TwoDisjointConnected G A B := by
  constructor
  · rintro ⟨A', B', hA, hB, hd, _, hcA, hcB⟩
    exact ⟨A', B', hA, hB, hd, hcA, hcB⟩
  · rintro ⟨A', B', hA, hB, hd, hcA, hcB⟩
    generalize hn : (A' ∪ B')ᶜ.ncard = n
    induction n using Nat.strong_induction_on generalizing A' B' with
    | _ n ih =>
      by_cases hall : A' ∪ B' = Set.univ
      · exact ⟨A', B', hA, hB, hd, hall, hcA, hcB⟩
      · obtain ⟨x, hx⟩ : ∃ x, x ∉ A' ∪ B' := by
          by_contra hcon
          exact hall (Set.eq_univ_of_forall fun x => by_contra fun hx => hcon ⟨x, hx⟩)
        obtain ⟨y, hy⟩ := hcA.1
        have hreach : Relation.ReflTransGen G.Adj x y :=
          (SimpleGraph.reachable_iff_reflTransGen x y).mp (hG x y)
        obtain ⟨p, q, hpq, hp, hq⟩ := exists_adj_boundary hreach hx (Or.inl hy)
        have hpA : p ∉ A' := fun h => hp (Or.inl h)
        have hpB : p ∉ B' := fun h => hp (Or.inr h)
        rcases hq with hq | hq
        · have hlt : (insert p A' ∪ B')ᶜ.ncard < n := by
            rw [← hn]
            refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨?_, p, hp, ?_⟩) (Set.toFinite _)
            · exact Set.compl_subset_compl.mpr (Set.union_subset_union_left _ (subset_insert _ _))
            · exact fun h => h (Or.inl (mem_insert _ _))
          exact ih _ hlt (insert p A') B' (hA.trans (subset_insert _ _)) hB
            (Set.disjoint_insert_left.mpr ⟨hpB, hd⟩) (hcA.add_vertex hq hpq) hcB rfl
        · have hlt : (A' ∪ insert p B')ᶜ.ncard < n := by
            rw [← hn]
            refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨?_, p, hp, ?_⟩) (Set.toFinite _)
            · exact Set.compl_subset_compl.mpr (Set.union_subset_union_right _ (subset_insert _ _))
            · exact fun h => h (Or.inr (mem_insert _ _))
          exact ih _ hlt A' (insert p B') hA (hB.trans (subset_insert _ _))
            (Set.disjoint_insert_right.mpr ⟨hpA, hd⟩) hcA (hcB.add_vertex hq hpq) rfl

/-- In a connected graph with at least two vertices every vertex has a neighbour. -/
theorem exists_adj_of_preconnected [Nontrivial V] (hG : G.Preconnected) (v : V) :
    ∃ u, G.Adj v u := by
  obtain ⟨u, hu⟩ := exists_ne v
  have h := (SimpleGraph.reachable_iff_reflTransGen v u).mp (hG v u)
  rcases h.cases_head with h | ⟨c, hvc, _⟩
  · exact absurd h.symm hu
  · exact ⟨c, hvc⟩

/-! ## Numbers on a line -/

/-- A point within `h` of a point of an interval is in the interval or within
`h` of one of its ends. -/
theorem mem_uIcc_or_near {a b y x h : ℝ} (hy : y ∈ uIcc a b) (hx : |x - y| ≤ h) :
    x ∈ uIcc a b ∨ |x - a| ≤ h ∨ |x - b| ≤ h := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    by_cases h1 : x < a
    · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
    · by_cases h2 : b < x
      · exact Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))
      · exact Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩
  · rw [uIcc_of_ge hab] at hy ⊢
    obtain ⟨hy1, hy2⟩ := hy
    by_cases h1 : x < b
    · exact Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩))
    · by_cases h2 : a < x
      · exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
      · exact Or.inl ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem exists_param_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = a + θ * (b - a) := by
  rw [← segment_eq_uIcc, segment_eq_image'] at hx
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hx
  exact ⟨θ, h0, h1, by rw [← hθ]; simp⟩

theorem param_mem_uIcc {a b θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : a + θ * (b - a) ∈ uIcc a b := by
  rw [← segment_eq_uIcc, segment_eq_image']
  exact ⟨θ, ⟨h0, h1⟩, by simp⟩

/-- An integer that is not an end of a unit interval is at least 1 from every
point of the interval. -/
theorem one_le_abs_of_not_end {i j k : ℤ} (hij : j = i + 1 ∨ i = j + 1) (hki : k ≠ i)
    (hkj : k ≠ j) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    1 ≤ |(k : ℝ) - ((i : ℝ) + θ * ((j : ℝ) - i))| := by
  rcases hij with h | h
  · have hj : (j : ℝ) = i + 1 := by exact_mod_cast h
    have hk : k ≤ i - 1 ∨ i + 2 ≤ k := by omega
    rw [hj, le_abs]
    rcases hk with hk | hk
    · have hk' : (k : ℝ) ≤ i - 1 := by exact_mod_cast hk
      right; nlinarith
    · have hk' : (i : ℝ) + 2 ≤ k := by exact_mod_cast hk
      left; nlinarith
  · have hi : (i : ℝ) = j + 1 := by exact_mod_cast h
    have hk : k ≤ j - 1 ∨ j + 2 ≤ k := by omega
    rw [hi, le_abs]
    rcases hk with hk | hk
    · have hk' : (k : ℝ) ≤ j - 1 := by exact_mod_cast hk
      right; nlinarith
    · have hk' : (j : ℝ) + 2 ≤ k := by exact_mod_cast hk
      left; nlinarith

/-- Two unit intervals with four different integer ends are at least 1 apart. -/
theorem one_le_abs_of_disjoint {i j i' j' : ℤ} (h : j = i + 1 ∨ i = j + 1)
    (h' : j' = i' + 1 ∨ i' = j' + 1) (h1 : i ≠ i') (h2 : i ≠ j') (h3 : j ≠ i') (h4 : j ≠ j')
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ |((i : ℝ) + s * ((j : ℝ) - i)) - ((i' : ℝ) + t * ((j' : ℝ) - i'))| := by
  rcases h with h | h <;> rcases h' with h' | h'
  · have e : (j : ℝ) = i + 1 := by exact_mod_cast h
    have e' : (j' : ℝ) = i' + 1 := by exact_mod_cast h'
    have hk : i' + 2 ≤ i ∨ i + 2 ≤ i' := by omega
    rw [e, e', le_abs]
    rcases hk with hk | hk
    · have hk' : (i' : ℝ) + 2 ≤ i := by exact_mod_cast hk
      left; nlinarith
    · have hk' : (i : ℝ) + 2 ≤ i' := by exact_mod_cast hk
      right; nlinarith
  · have e : (j : ℝ) = i + 1 := by exact_mod_cast h
    have e' : (i' : ℝ) = j' + 1 := by exact_mod_cast h'
    have hk : j' + 2 ≤ i ∨ i + 2 ≤ j' := by omega
    rw [e, e', le_abs]
    rcases hk with hk | hk
    · have hk' : (j' : ℝ) + 2 ≤ i := by exact_mod_cast hk
      left; nlinarith
    · have hk' : (i : ℝ) + 2 ≤ j' := by exact_mod_cast hk
      right; nlinarith
  · have e : (i : ℝ) = j + 1 := by exact_mod_cast h
    have e' : (j' : ℝ) = i' + 1 := by exact_mod_cast h'
    have hk : i' + 2 ≤ j ∨ j + 2 ≤ i' := by omega
    rw [e, e', le_abs]
    rcases hk with hk | hk
    · have hk' : (i' : ℝ) + 2 ≤ j := by exact_mod_cast hk
      left; nlinarith
    · have hk' : (j : ℝ) + 2 ≤ i' := by exact_mod_cast hk
      right; nlinarith
  · have e : (i : ℝ) = j + 1 := by exact_mod_cast h
    have e' : (i' : ℝ) = j' + 1 := by exact_mod_cast h'
    have hk : j' + 2 ≤ j ∨ j + 2 ≤ j' := by omega
    rw [e, e', le_abs]
    rcases hk with hk | hk
    · have hk' : (j' : ℝ) + 2 ≤ j := by exact_mod_cast hk
      left; nlinarith
    · have hk' : (j : ℝ) + 2 ≤ j' := by exact_mod_cast hk
      right; nlinarith

theorem scaled_le {L x y : ℝ} (hL : 0 ≤ L) (h : 1 ≤ |x - y|) : L ≤ |L * x - L * y| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hL]
  exact le_mul_of_one_le_right hL h

theorem le_of_sq_le_of_lt {d h ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : d ^ 2 ≤ 2 * h ^ 2)
    (h2 : 2 * h ^ 2 < ρ ^ 2) : d ≤ ρ := by
  by_contra hcon
  have hcon := not_le.mp hcon
  nlinarith [mul_pos (sub_pos.mpr hcon) (by linarith : (0 : ℝ) < d + ρ)]

/-! ## Points and segments of the plane -/

theorem le_dist_of_re {p q : ℂ} {L : ℝ} (h : L ≤ |p.re - q.re|) : L ≤ dist p q := by
  have h1 := Complex.abs_re_le_norm (p - q)
  rw [Complex.sub_re] at h1
  rw [Complex.dist_eq]
  exact h.trans h1

theorem le_dist_of_im {p q : ℂ} {L : ℝ} (h : L ≤ |p.im - q.im|) : L ≤ dist p q := by
  have h1 := Complex.abs_im_le_norm (p - q)
  rw [Complex.sub_im] at h1
  rw [Complex.dist_eq]
  exact h.trans h1

theorem dist_sq_le_of_coords {x z : ℂ} {h : ℝ} (h1 : |x.re - z.re| ≤ h) (h2 : |x.im - z.im| ≤ h) :
    dist x z ^ 2 ≤ 2 * h ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have s1 : (x.re - z.re) ^ 2 ≤ h ^ 2 := sq_le_sq' a1.1 a1.2
  have s2 : (x.im - z.im) ^ 2 ≤ h ^ 2 := sq_le_sq' a2.1 a2.2
  nlinarith

theorem segment_coords {z₁ z₂ p : ℂ} (hp : p ∈ segment ℝ z₁ z₂) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ p.re = z₁.re + θ * (z₂.re - z₁.re) ∧
      p.im = z₁.im + θ * (z₂.im - z₁.im) := by
  rw [segment_eq_image'] at hp
  obtain ⟨θ, ⟨h0, h1⟩, hθ⟩ := hp
  refine ⟨θ, h0, h1, ?_, ?_⟩
  · rw [← hθ]
    simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  · rw [← hθ]
    simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]

theorem param_mem_segment {z₁ z₂ : ℂ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    z₁ + θ • (z₂ - z₁) ∈ segment ℝ z₁ z₂ := by
  rw [segment_eq_image']
  exact ⟨θ, ⟨h0, h1⟩, rfl⟩

/-- A point of the rectangle around a vertical segment is within `h` of the
segment or within `√2 h` of one of its ends. -/
theorem near_of_box_re {z₁ z₂ x p : ℂ} {h : ℝ} (hre : z₁.re = z₂.re) (hp : p ∈ segment ℝ z₁ z₂)
    (h1 : |x.re - p.re| ≤ h) (h2 : |x.im - p.im| ≤ h) :
    x ∈ tube h z₁ z₂ ∨ dist x z₁ ^ 2 ≤ 2 * h ^ 2 ∨ dist x z₂ ^ 2 ≤ 2 * h ^ 2 := by
  obtain ⟨θ, h0, hθ1, pre, pim⟩ := segment_coords hp
  have pre' : p.re = z₁.re := by rw [pre, hre]; ring
  rw [pre'] at h1
  have him : p.im ∈ uIcc z₁.im z₂.im := by rw [pim]; exact param_mem_uIcc h0 hθ1
  rcases mem_uIcc_or_near him h2 with hin | hnear | hnear
  · obtain ⟨θ', h0', h1', hx⟩ := exists_param_of_mem_uIcc hin
    left
    refine ⟨z₁ + θ' • (z₂ - z₁), param_mem_segment h0' h1', ?_⟩
    have e_im : (x - (z₁ + θ' • (z₂ - z₁))).im = 0 := by
      simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]
      linarith
    have e_re : (x - (z₁ + θ' • (z₂ - z₁))).re = x.re - z₁.re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
      rw [hre]; ring
    rw [Complex.dist_eq]
    calc ‖x - (z₁ + θ' • (z₂ - z₁))‖
        ≤ |(x - (z₁ + θ' • (z₂ - z₁))).re| + |(x - (z₁ + θ' • (z₂ - z₁))).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |x.re - z₁.re| := by rw [e_im, e_re, abs_zero, add_zero]
      _ ≤ h := h1
  · exact Or.inr (Or.inl (dist_sq_le_of_coords h1 hnear))
  · rw [hre] at h1
    exact Or.inr (Or.inr (dist_sq_le_of_coords h1 hnear))

/-- The same for a horizontal segment. -/
theorem near_of_box_im {z₁ z₂ x p : ℂ} {h : ℝ} (him : z₁.im = z₂.im) (hp : p ∈ segment ℝ z₁ z₂)
    (h1 : |x.re - p.re| ≤ h) (h2 : |x.im - p.im| ≤ h) :
    x ∈ tube h z₁ z₂ ∨ dist x z₁ ^ 2 ≤ 2 * h ^ 2 ∨ dist x z₂ ^ 2 ≤ 2 * h ^ 2 := by
  obtain ⟨θ, h0, hθ1, pre, pim⟩ := segment_coords hp
  have pim' : p.im = z₁.im := by rw [pim, him]; ring
  rw [pim'] at h2
  have hre : p.re ∈ uIcc z₁.re z₂.re := by rw [pre]; exact param_mem_uIcc h0 hθ1
  rcases mem_uIcc_or_near hre h1 with hin | hnear | hnear
  · obtain ⟨θ', h0', h1', hx⟩ := exists_param_of_mem_uIcc hin
    left
    refine ⟨z₁ + θ' • (z₂ - z₁), param_mem_segment h0' h1', ?_⟩
    have e_re : (x - (z₁ + θ' • (z₂ - z₁))).re = 0 := by
      simp only [Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]
      linarith
    have e_im : (x - (z₁ + θ' • (z₂ - z₁))).im = x.im - z₁.im := by
      simp only [Complex.add_im, Complex.sub_im, Complex.smul_im, smul_eq_mul]
      rw [him]; ring
    rw [Complex.dist_eq]
    calc ‖x - (z₁ + θ' • (z₂ - z₁))‖
        ≤ |(x - (z₁ + θ' • (z₂ - z₁))).re| + |(x - (z₁ + θ' • (z₂ - z₁))).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |x.im - z₁.im| := by rw [e_im, e_re, abs_zero, zero_add]
      _ ≤ h := h2
  · exact Or.inr (Or.inl (dist_sq_le_of_coords hnear h2))
  · rw [him] at h2
    exact Or.inr (Or.inr (dist_sq_le_of_coords hnear h2))

/-! ## Lattice points -/

/-- `b` is the lattice point one step above, below, right or left of `a`. -/
def UnitStep (a b : ℤ × ℤ) : Prop :=
  (a.1 = b.1 ∧ (b.2 = a.2 + 1 ∨ a.2 = b.2 + 1)) ∨ (a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1))

/-- The point of the plane for a lattice point; neighbours are `L` apart. -/
noncomputable def latticePt (L : ℝ) (a : ℤ × ℤ) : ℂ := ⟨L * a.1, L * a.2⟩

@[simp] theorem latticePt_re (L : ℝ) (a : ℤ × ℤ) : (latticePt L a).re = L * a.1 := rfl

@[simp] theorem latticePt_im (L : ℝ) (a : ℤ × ℤ) : (latticePt L a).im = L * a.2 := rfl

theorem mem_segment_latticePt {L : ℝ} {a b : ℤ × ℤ} {p : ℂ}
    (hp : p ∈ segment ℝ (latticePt L a) (latticePt L b)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ p.re = L * ((a.1 : ℝ) + θ * ((b.1 : ℝ) - a.1)) ∧
      p.im = L * ((a.2 : ℝ) + θ * ((b.2 : ℝ) - a.2)) := by
  obtain ⟨θ, h0, h1, pre, pim⟩ := segment_coords hp
  refine ⟨θ, h0, h1, ?_, ?_⟩
  · rw [pre, latticePt_re, latticePt_re]; ring
  · rw [pim, latticePt_im, latticePt_im]; ring

/-- Different lattice points are at least `L` apart. -/
theorem lattice_far_vv {L : ℝ} (hL : 0 ≤ L) {a b : ℤ × ℤ} (hab : a ≠ b) :
    L ≤ dist (latticePt L a) (latticePt L b) := by
  by_cases h1 : a.1 = b.1
  · have h2 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1 h)
    apply le_dist_of_im
    rw [latticePt_im, latticePt_im]
    apply scaled_le hL
    have : (1 : ℤ) ≤ |a.2 - b.2| := Int.one_le_abs (sub_ne_zero.mpr h2)
    exact_mod_cast this
  · apply le_dist_of_re
    rw [latticePt_re, latticePt_re]
    apply scaled_le hL
    have : (1 : ℤ) ≤ |a.1 - b.1| := Int.one_le_abs (sub_ne_zero.mpr h1)
    exact_mod_cast this

/-- A lattice point is at least `L` from a lattice edge it is not an end of. -/
theorem lattice_far_ve {L : ℝ} (hL : 0 ≤ L) {t a b : ℤ × ℤ} (hab : UnitStep a b) (hta : t ≠ a)
    (htb : t ≠ b) {q : ℂ} (hq : q ∈ segment ℝ (latticePt L a) (latticePt L b)) :
    L ≤ dist (latticePt L t) q := by
  obtain ⟨θ, h0, h1, qre, qim⟩ := mem_segment_latticePt hq
  rcases hab with ⟨h, hs⟩ | ⟨h, hs⟩
  · by_cases ht : t.1 = a.1
    · apply le_dist_of_im
      rw [latticePt_im, qim]
      exact scaled_le hL (one_le_abs_of_not_end hs (fun e => hta (Prod.ext ht e))
        (fun e => htb (Prod.ext (ht.trans h) e)) h0 h1)
    · apply le_dist_of_re
      rw [latticePt_re, qre]
      apply scaled_le hL
      have e1 : (b.1 : ℝ) = a.1 := by exact_mod_cast h.symm
      simp only [e1, sub_self, mul_zero, add_zero]
      have : (1 : ℤ) ≤ |t.1 - a.1| := Int.one_le_abs (sub_ne_zero.mpr ht)
      exact_mod_cast this
  · by_cases ht : t.2 = a.2
    · apply le_dist_of_re
      rw [latticePt_re, qre]
      exact scaled_le hL (one_le_abs_of_not_end hs (fun e => hta (Prod.ext e ht))
        (fun e => htb (Prod.ext e (ht.trans h))) h0 h1)
    · apply le_dist_of_im
      rw [latticePt_im, qim]
      apply scaled_le hL
      have e1 : (b.2 : ℝ) = a.2 := by exact_mod_cast h.symm
      simp only [e1, sub_self, mul_zero, add_zero]
      have : (1 : ℤ) ≤ |t.2 - a.2| := Int.one_le_abs (sub_ne_zero.mpr ht)
      exact_mod_cast this

/-- Two lattice edges without a common end are at least `L` apart. -/
theorem lattice_far_ee {L : ℝ} (hL : 0 ≤ L) {a b a' b' : ℤ × ℤ} (hab : UnitStep a b)
    (hab' : UnitStep a' b') (h1 : a ≠ a') (h2 : a ≠ b') (h3 : b ≠ a') (h4 : b ≠ b') {p q : ℂ}
    (hp : p ∈ segment ℝ (latticePt L a) (latticePt L b))
    (hq : q ∈ segment ℝ (latticePt L a') (latticePt L b')) : L ≤ dist p q := by
  obtain ⟨s, hs0, hs1, pre, pim⟩ := mem_segment_latticePt hp
  obtain ⟨t, ht0, ht1, qre, qim⟩ := mem_segment_latticePt hq
  rcases hab with ⟨h, hs⟩ | ⟨h, hs⟩ <;> rcases hab' with ⟨h', hs'⟩ | ⟨h', hs'⟩
  · -- both vertical
    by_cases hc : a.1 = a'.1
    · apply le_dist_of_im
      rw [pim, qim]
      exact scaled_le hL (one_le_abs_of_disjoint hs hs' (fun e => h1 (Prod.ext hc e))
        (fun e => h2 (Prod.ext (hc.trans h') e)) (fun e => h3 (Prod.ext (h.symm.trans hc) e))
        (fun e => h4 (Prod.ext (h.symm.trans (hc.trans h')) e)) hs0 hs1 ht0 ht1)
    · apply le_dist_of_re
      rw [pre, qre]
      apply scaled_le hL
      have e1 : (b.1 : ℝ) = a.1 := by exact_mod_cast h.symm
      have e2 : (b'.1 : ℝ) = a'.1 := by exact_mod_cast h'.symm
      simp only [e1, e2, sub_self, mul_zero, add_zero]
      have : (1 : ℤ) ≤ |a.1 - a'.1| := Int.one_le_abs (sub_ne_zero.mpr hc)
      exact_mod_cast this
  · -- first vertical, second horizontal
    by_cases hc : a.1 ≠ a'.1 ∧ a.1 ≠ b'.1
    · apply le_dist_of_re
      rw [pre, qre]
      apply scaled_le hL
      have e1 : (b.1 : ℝ) = a.1 := by exact_mod_cast h.symm
      simp only [e1, sub_self, mul_zero, add_zero]
      exact one_le_abs_of_not_end hs' hc.1 hc.2 ht0 ht1
    · have hc' : a.1 = a'.1 ∨ a.1 = b'.1 := by
        by_contra hcon
        exact hc ⟨fun e => hcon (Or.inl e), fun e => hcon (Or.inr e)⟩
      have hr1 : a'.2 ≠ a.2 := by
        intro e
        rcases hc' with e1 | e1
        · exact h1 (Prod.ext e1 e.symm)
        · exact h2 (Prod.ext e1 (e.symm.trans h'))
      have hr2 : a'.2 ≠ b.2 := by
        intro e
        rcases hc' with e1 | e1
        · exact h3 (Prod.ext (h.symm.trans e1) e.symm)
        · exact h4 (Prod.ext (h.symm.trans e1) (e.symm.trans h'))
      apply le_dist_of_im
      rw [pim, qim]
      apply scaled_le hL
      have e2 : (b'.2 : ℝ) = a'.2 := by exact_mod_cast h'.symm
      simp only [e2, sub_self, mul_zero, add_zero]
      rw [abs_sub_comm]
      exact one_le_abs_of_not_end hs hr1 hr2 hs0 hs1
  · -- first horizontal, second vertical
    by_cases hc : a.2 ≠ a'.2 ∧ a.2 ≠ b'.2
    · apply le_dist_of_im
      rw [pim, qim]
      apply scaled_le hL
      have e1 : (b.2 : ℝ) = a.2 := by exact_mod_cast h.symm
      simp only [e1, sub_self, mul_zero, add_zero]
      exact one_le_abs_of_not_end hs' hc.1 hc.2 ht0 ht1
    · have hc' : a.2 = a'.2 ∨ a.2 = b'.2 := by
        by_contra hcon
        exact hc ⟨fun e => hcon (Or.inl e), fun e => hcon (Or.inr e)⟩
      have hr1 : a'.1 ≠ a.1 := by
        intro e
        rcases hc' with e1 | e1
        · exact h1 (Prod.ext e.symm e1)
        · exact h2 (Prod.ext (e.symm.trans h') e1)
      have hr2 : a'.1 ≠ b.1 := by
        intro e
        rcases hc' with e1 | e1
        · exact h3 (Prod.ext e.symm (h.symm.trans e1))
        · exact h4 (Prod.ext (e.symm.trans h') (h.symm.trans e1))
      apply le_dist_of_re
      rw [pre, qre]
      apply scaled_le hL
      have e2 : (b'.1 : ℝ) = a'.1 := by exact_mod_cast h'.symm
      simp only [e2, sub_self, mul_zero, add_zero]
      rw [abs_sub_comm]
      exact one_le_abs_of_not_end hs hr1 hr2 hs0 hs1
  · -- both horizontal
    by_cases hc : a.2 = a'.2
    · apply le_dist_of_re
      rw [pre, qre]
      exact scaled_le hL (one_le_abs_of_disjoint hs hs' (fun e => h1 (Prod.ext e hc))
        (fun e => h2 (Prod.ext e (hc.trans h'))) (fun e => h3 (Prod.ext e (h.symm.trans hc)))
        (fun e => h4 (Prod.ext e (h.symm.trans (hc.trans h')))) hs0 hs1 ht0 ht1)
    · apply le_dist_of_im
      rw [pim, qim]
      apply scaled_le hL
      have e1 : (b.2 : ℝ) = a.2 := by exact_mod_cast h.symm
      have e2 : (b'.2 : ℝ) = a'.2 := by exact_mod_cast h'.symm
      simp only [e1, e2, sub_self, mul_zero, add_zero]
      have : (1 : ℤ) ≤ |a.2 - a'.2| := Int.one_le_abs (sub_ne_zero.mpr hc)
      exact_mod_cast this

theorem step_inner {x1 x2 y1 y2 : ℤ}
    (hx : (x1 = 0 ∧ (x2 = 1 ∨ x2 = -1)) ∨ (x2 = 0 ∧ (x1 = 1 ∨ x1 = -1)))
    (hy : (y1 = 0 ∧ (y2 = 1 ∨ y2 = -1)) ∨ (y2 = 0 ∧ (y1 = 1 ∨ y1 = -1)))
    (hne : ¬(x1 = y1 ∧ x2 = y2)) : x1 * y1 + x2 * y2 ≤ 0 := by
  rcases hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    rcases hy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
    first
      | (exfalso; exact hne ⟨rfl, rfl⟩)
      | norm_num

/-- Two different lattice edges at a lattice point make an angle of 90 or 180
degrees. -/
theorem lattice_inner_nonpos {L : ℝ} {v a b : ℤ × ℤ} (hva : UnitStep v a) (hvb : UnitStep v b)
    (hab : a ≠ b) : ⟪latticePt L a - latticePt L v, latticePt L b - latticePt L v⟫ ≤ 0 := by
  have hx : (a.1 - v.1 = 0 ∧ (a.2 - v.2 = 1 ∨ a.2 - v.2 = -1)) ∨
      (a.2 - v.2 = 0 ∧ (a.1 - v.1 = 1 ∨ a.1 - v.1 = -1)) := by
    unfold UnitStep at hva; omega
  have hy : (b.1 - v.1 = 0 ∧ (b.2 - v.2 = 1 ∨ b.2 - v.2 = -1)) ∨
      (b.2 - v.2 = 0 ∧ (b.1 - v.1 = 1 ∨ b.1 - v.1 = -1)) := by
    unfold UnitStep at hvb; omega
  have hne : ¬(a.1 - v.1 = b.1 - v.1 ∧ a.2 - v.2 = b.2 - v.2) :=
    fun h => hab (Prod.ext (by omega) (by omega))
  have hint := step_inner hx hy hne
  have hreal : ((a.1 : ℝ) - v.1) * ((b.1 : ℝ) - v.1) + ((a.2 : ℝ) - v.2) * ((b.2 : ℝ) - v.2) ≤ 0 := by
    exact_mod_cast hint
  have key : ⟪latticePt L a - latticePt L v, latticePt L b - latticePt L v⟫ =
      L ^ 2 * (((a.1 : ℝ) - v.1) * ((b.1 : ℝ) - v.1) + ((a.2 : ℝ) - v.2) * ((b.2 : ℝ) - v.2)) := by
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      latticePt_re, latticePt_im]
    ring
  rw [key]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) hreal

/-! ## Graphs drawn on the square grid -/

/-- A drawing of `G` on the square grid: the vertices are different lattice
points and every edge joins two neighbouring lattice points. -/
structure GridEmbedding (G : SimpleGraph V) where
  coord : V → ℤ × ℤ
  inj : Function.Injective coord
  step : ∀ u v, G.Adj u v → UnitStep (coord u) (coord v)

namespace GridEmbedding

/-- The place of a vertex in the plane, for lattice pitch `L`. -/
noncomputable def pos (e : GridEmbedding G) (L : ℝ) (v : V) : ℂ := latticePt L (e.coord v)

/-- The copper region: around every edge the axis-parallel rectangle that
reaches `w / 2` to every side of the edge. A union of rectangles, so a polygon. -/
def corridors (e : GridEmbedding G) (L w : ℝ) : Set ℂ :=
  {x | ∃ u v, G.Adj u v ∧ ∃ p ∈ segment ℝ (e.pos L u) (e.pos L v),
    |x.re - p.re| ≤ w / 2 ∧ |x.im - p.im| ≤ w / 2}

/-- The drawing on the grid satisfies everything `Drawing` asks for, with
corridor half-width `w / 2`, distance `L` and any room radius `ρ` with
`w / √2 < ρ < (w + g) / 2`. -/
noncomputable def drawing (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u) {w g c r ρ L : ℝ}
    (hw : 0 < w) (hr0 : 0 ≤ r) (hr : r ≤ w / 2) (hρ : w / 2 < ρ) (hρ2 : 2 * (w / 2) ^ 2 < ρ ^ 2)
    (hρg : 2 * ρ < w + g) (hL : w + g ≤ L) (hc : w / 2 + c + r ≤ L) : Drawing G ℂ where
  pos := e.pos L
  w := w
  g := g
  c := c
  h := w / 2
  ρ := ρ
  r := r
  D := L
  hw := hw
  hh := le_refl _
  hr0 := hr0
  hrρ := by linarith
  hρg := hρg
  hD1 := hL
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
  corner := fun v a b hva hvb hab p hp q hq x hxp hxq =>
    dist_lt_of_inner_nonpos (by linarith) hρ2
      (lattice_inner_nonpos (e.step v a hva) (e.step v b hvb) (fun h => hab (e.inj h)))
      hp hq hxp hxq

/-- The union of rectangles is a region that fits the drawing. -/
theorem fits (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u) {w g c r ρ L : ℝ}
    (hw : 0 < w) (hr0 : 0 ≤ r) (hr : r ≤ w / 2) (hρ : w / 2 < ρ) (hρ2 : 2 * (w / 2) ^ 2 < ρ ^ 2)
    (hρg : 2 * ρ < w + g) (hL : w + g ≤ L) (hc : w / 2 + c + r ≤ L) :
    (e.drawing hnbr hw hr0 hr hρ hρ2 hρg hL hc).Fits (e.corridors L w) where
  lower := by
    intro u v huv x hx
    obtain ⟨p, hp, hxp⟩ := hx
    have hxp' : ‖x - p‖ ≤ w / 2 := by rw [← Complex.dist_eq]; exact hxp
    have h1 := Complex.abs_re_le_norm (x - p)
    have h2 := Complex.abs_im_le_norm (x - p)
    rw [Complex.sub_re] at h1
    rw [Complex.sub_im] at h2
    exact ⟨u, v, huv, p, hp, h1.trans hxp', h2.trans hxp'⟩
  upper := by
    intro x hx
    obtain ⟨u, v, huv, p, hp, h1, h2⟩ := hx
    have hρ0 : (0 : ℝ) ≤ ρ := by linarith
    have key : x ∈ tube (w / 2) (e.pos L u) (e.pos L v) ∨
        dist x (e.pos L u) ^ 2 ≤ 2 * (w / 2) ^ 2 ∨ dist x (e.pos L v) ^ 2 ≤ 2 * (w / 2) ^ 2 := by
      rcases e.step u v huv with ⟨h, _⟩ | ⟨h, _⟩
      · exact near_of_box_re (by change L * ((e.coord u).1 : ℝ) = L * ((e.coord v).1 : ℝ); rw [h])
          hp h1 h2
      · exact near_of_box_im (by change L * ((e.coord u).2 : ℝ) = L * ((e.coord v).2 : ℝ); rw [h])
          hp h1 h2
    rcases key with ht | hd | hd
    · exact Or.inr ⟨u, v, huv, ht⟩
    · exact Or.inl ⟨u, le_of_sq_le_of_lt hρ0 hd hρ2⟩
    · exact Or.inl ⟨v, le_of_sq_le_of_lt hρ0 hd hρ2⟩

/-- A room radius between `w / √2` and `(w + g) / 2`. -/
theorem exists_room_radius {w g : ℝ} (hw : 0 < w) (hg : 0 ≤ g) (hwg : 2 * w ^ 2 < (w + g) ^ 2) :
    ∃ ρ : ℝ, w / 2 < ρ ∧ 2 * (w / 2) ^ 2 < ρ ^ 2 ∧ 2 * ρ < w + g := by
  obtain ⟨ρ, hρ1, hρ2⟩ : ∃ ρ : ℝ, Real.sqrt (w ^ 2 / 2) < ρ ∧ ρ < (w + g) / 2 := by
    apply exists_between
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  have h0 : 0 ≤ Real.sqrt (w ^ 2 / 2) := Real.sqrt_nonneg _
  have h1 : Real.sqrt (w ^ 2 / 2) ^ 2 = w ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hsq : w ^ 2 / 2 < ρ ^ 2 := by
    rw [← h1]
    exact pow_lt_pow_left₀ hρ1 h0 (by norm_num)
  have hρpos : w / 2 < ρ := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    nlinarith [mul_nonneg (sub_nonneg.mpr hcon) (by linarith : (0 : ℝ) ≤ w / 2 + ρ)]
  exact ⟨ρ, hρpos, by nlinarith, by linarith⟩

/-- **Grid graphs.** Let `G` be drawn on the square grid with pitch `L ≥ w + g`,
where the gap `g` satisfies `(w + g)² > 2 w²` (any `g > 0.4143 w`, for example
`g = w / 2`). Pads are closed discs of radius `r ≤ w / 2` at the terminal
vertices. Then the union of rectangles has a split for the terminal sets `R`
and `B` if and only if `G` has two disjoint connected subgraphs through `R`
and `B`. -/
theorem hasSplit_iff [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {w g c r L : ℝ} (hw : 0 < w) (hg : 0 ≤ g) (hwg : 2 * w ^ 2 < (w + g) ^ 2) (hr0 : 0 ≤ r)
    (hr : r ≤ w / 2) (hL : w + g ≤ L) (hc : w / 2 + c + r ≤ L) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    HasSplit (e.corridors L w) w g c r (e.pos L) R B ↔ TwoDisjointConnected G R B := by
  obtain ⟨ρ, hρ, hρ2, hρg⟩ := exists_room_radius hw hg hwg
  exact (e.drawing hnbr hw hr0 hr hρ hρ2 hρg hL hc).hasSplit_iff
    (e.fits hnbr hw hr0 hr hρ hρ2 hρg hL hc) hR hB

/-- The same when the skeletons may be arbitrary connected sets. -/
theorem split_iff [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u) {w g c r L : ℝ}
    (hw : 0 < w) (hg : 0 ≤ g) (hwg : 2 * w ^ 2 < (w + g) ^ 2) (hr0 : 0 ≤ r) (hr : r ≤ w / 2)
    (hL : w + g ≤ L) (hc : w / 2 + c + r ≤ L) {R B : Set V} (hR : R.Nonempty) (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplitOf (e.corridors L w) w g c r (e.pos L) R B S₁ S₂) ↔
      TwoDisjointConnected G R B := by
  obtain ⟨ρ, hρ, hρ2, hρg⟩ := exists_room_radius hw hg hwg
  exact (e.drawing hnbr hw hr0 hr hρ hρ2 hρg hL hc).split_iff
    (e.fits hnbr hw hr0 hr hρ hρ2 hρg hL hc) hR hB

/-- **Main theorem.** Take a connected graph drawn on the square grid, with
corridors of width 1 at lattice pitch 3/2, gap 1/2, clearance 0 and pads of
radius 1/4. The board has a split if and only if the partial two-colouring `A`,
`B` of the vertices can be completed so that both colours are connected. -/
theorem hasSplit_iff_partitionCompletion [Finite V] [Nontrivial V] (e : GridEmbedding G)
    (hG : G.Preconnected) {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit (e.corridors (3 / 2) 1) 1 (1 / 2) 0 (1 / 4) (e.pos (3 / 2)) A B ↔
      PartitionCompletion G A B := by
  rw [partitionCompletion_iff hG]
  exact e.hasSplit_iff (exists_adj_of_preconnected hG) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB

/-- The same when the skeletons may be arbitrary connected sets. -/
theorem split_iff_partitionCompletion [Finite V] [Nontrivial V] (e : GridEmbedding G)
    (hG : G.Preconnected) {A B : Set V} (hA : A.Nonempty) (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplitOf (e.corridors (3 / 2) 1) 1 (1 / 2) 0 (1 / 4) (e.pos (3 / 2)) A B S₁ S₂) ↔
      PartitionCompletion G A B := by
  rw [partitionCompletion_iff hG]
  exact e.split_iff (exists_adj_of_preconnected hG) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB

end GridEmbedding

/-! ## The full rectangular grid graph -/

/-- The `m × n` grid graph, with Mathlib's path graph and box product. -/
abbrev rectGrid (m n : ℕ) : SimpleGraph (Fin m × Fin n) :=
  SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n

/-- The obvious drawing of the grid graph. -/
def rectGridEmbedding (m n : ℕ) : GridEmbedding (rectGrid m n) where
  coord := fun a => ((a.1.val : ℤ), (a.2.val : ℤ))
  inj := by
    intro a b h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  step := by
    intro u v huv
    rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj] at huv
    unfold UnitStep
    rcases huv with ⟨h, h2⟩ | ⟨h, h2⟩
    · have h2' := congrArg Fin.val h2
      right
      constructor <;> dsimp only <;> omega
    · have h2' := congrArg Fin.val h2
      left
      constructor <;> dsimp only <;> omega

/-- **The full grid.** On the `m × n` grid graph (`m ≥ 2`, `n ≥ 1`), drawn with pitch
3/2 and corridors of width 1: the board has a split with gap 1/2 if and only if
the partial two-colouring `A`, `B` can be completed with both colours connected. -/
theorem rectGrid_hasSplit_iff (m n : ℕ) {A B : Set (Fin (m + 2) × Fin (n + 1))}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors (3 / 2) 1) 1 (1 / 2) 0 (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos (3 / 2)) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B :=
  (rectGridEmbedding _ _).hasSplit_iff_partitionCompletion
    ((SimpleGraph.connected_pathGraph_add_one _).boxProd
      (SimpleGraph.connected_pathGraph_add_one _)).preconnected hA hB

end SplitPlane

#print axioms SplitPlane.GridEmbedding.hasSplit_iff
#print axioms SplitPlane.GridEmbedding.split_iff
#print axioms SplitPlane.partitionCompletion_iff
#print axioms SplitPlane.rectGrid_hasSplit_iff
