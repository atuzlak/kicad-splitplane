import Mathlib
import Splitplane.Scaling

/-!
# Skeletons that are trees

The problem statement asks for two *trees*. The other files work with
skeletons that are connected finite unions of straight segments
(`IsSegmentUnion`), and such a set may contain a cycle. This file closes that
gap: all the equivalences hold with skeletons that are literally trees.

* `IsTreeSkeleton S`: `S` is a tree made of straight segments. It is built
  from a single point by attaching one segment at a time, and each new
  segment meets what is already there in exactly one point, one of its ends.
  So no step can close a cycle: `IsTreeSkeleton.not_injective_of_circle` says
  that such a set contains no simple closed curve.
* `HasTreeSplit`, `HasTreeSplitObst`: the problem (without and with round
  obstacles) with tree skeletons.
* `Layout.hasTreeSplit_iff`: for every layout, the region has a split with
  tree skeletons if and only if the graph has two disjoint connected
  subgraphs. One direction is the old one, because a tree is a union of
  segments (`HasTreeSplit.hasSplit`). For the other the proof grows a spanning
  tree of each of the two vertex sets, one edge at a time
  (`Layout.exists_tree`).
* The theorems of the other files in this form: `rectGrid_hasTreeSplit_iff_of_gap`,
  `rectGrid_hasTreeSplit_iff_general`, `rectGrid_width_gap_tree`,
  `rectGrid_hasTreeSplitObst_iff`, `rectGrid_hasTreeSplitObst_iff_of_width`,
  `rectGrid_width_gap_obst_tree`, and for any width
  `rectGrid_hasTreeSplit_iff_any_width`, `rectGrid_hasTreeSplitObst_iff_any_width`.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Trees made of straight segments -/

/-- A tree made of straight segments: a single point, or a tree with one more
segment `[a, b]` attached, where `a` is a point of the tree and the segment
meets the tree in `a` only. -/
inductive IsTreeSkeleton : Set E → Prop
  | point (p : E) : IsTreeSkeleton {p}
  | attach {S : Set E} (a b : E) : IsTreeSkeleton S → a ∈ S → segment ℝ a b ∩ S = {a} →
      IsTreeSkeleton (S ∪ segment ℝ a b)

theorem IsTreeSkeleton.isConnected {S : Set E} (h : IsTreeSkeleton S) : IsConnected S := by
  induction h with
  | point p => exact isConnected_singleton
  | attach a b _ ha _ ih =>
    exact IsConnected.union ⟨a, ha, left_mem_segment ℝ a b⟩ ih
      ((convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩)

/-- A tree is a finite union of straight segments. -/
theorem IsTreeSkeleton.isSegmentUnion {S : Set E} (h : IsTreeSkeleton S) : IsSegmentUnion S := by
  induction h with
  | point p =>
    refine ⟨{(p, p)}, finite_singleton _, ?_⟩
    simp
  | attach a b _ _ _ ih =>
    obtain ⟨F, hF, hS⟩ := ih
    refine ⟨insert (a, b) F, hF.insert _, ?_⟩
    rw [biUnion_insert, hS, union_comm]

/-- A single segment is a tree. -/
theorem isTreeSkeleton_segment (a b : E) : IsTreeSkeleton (segment ℝ a b) := by
  have h := IsTreeSkeleton.attach a b (IsTreeSkeleton.point a) rfl
    (inter_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ a b)))
  rwa [union_eq_right.mpr (singleton_subset_iff.mpr (left_mem_segment ℝ a b))] at h

/-- The image of a tree under scaling is a tree. -/
theorem IsTreeSkeleton.smul {S : Set E} (h : IsTreeSkeleton S) {s : ℝ} (hs : s ≠ 0) :
    IsTreeSkeleton ((fun x => s • x) '' S) := by
  induction h with
  | point p =>
    rw [image_singleton]
    exact IsTreeSkeleton.point _
  | @attach S a b _ ha hint ih =>
    rw [image_union, image_smul_segment]
    refine IsTreeSkeleton.attach _ _ ih ⟨a, ha, rfl⟩ ?_
    rw [← image_smul_segment, ← image_inter (smul_right_injective E hs), hint, image_singleton]

/-! ## A tree has no cycle -/

theorem IsTreeSkeleton.isClosed {S : Set E} (h : IsTreeSkeleton S) : IsClosed S := by
  induction h with
  | point p => exact isClosed_singleton
  | attach a b _ _ _ ih => exact ih.union (isCompact_segment_real a b).isClosed

/-- Two points of a segment at the same distance from its first end are equal. -/
theorem eq_of_dist_eq_of_mem_segment {a b z z' : E} (hz : z ∈ segment ℝ a b)
    (hz' : z' ∈ segment ℝ a b) (h : dist z a = dist z' a) : z = z' := by
  rw [segment_eq_image_lineMap] at hz hz'
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨t', ht', rfl⟩ := hz'
  rw [dist_lineMap_left, dist_lineMap_left, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg ht'.1] at h
  by_cases hab : a = b
  · subst hab
    simp
  · have hd : dist a b ≠ 0 := dist_ne_zero.mpr hab
    rw [mul_right_cancel₀ hd h]

/-- A subset of a segment that stays connected when any one point is removed
has at most one point. -/
theorem subsingleton_of_subset_segment {a b : E} {C : Set E} (hC : C ⊆ segment ℝ a b)
    (hcut : ∀ x, IsPreconnected (C \ {x})) : C.Subsingleton := by
  intro p hp q hq
  by_contra hpq
  have hne : dist p a ≠ dist q a := fun h =>
    hpq (eq_of_dist_eq_of_mem_segment (hC hp) (hC hq) h)
  -- on a connected part of `C` through `p` and `q` the distance to `a` takes the middle value
  have key : ∀ D : Set E, IsPreconnected D → p ∈ D → q ∈ D →
      ∃ x ∈ D, dist x a = (dist p a + dist q a) / 2 := by
    intro D hDc hpD hqD
    have himg : IsPreconnected ((fun z => dist z a) '' D) :=
      hDc.image _ (continuous_id.dist continuous_const).continuousOn
    have hp' : dist p a ∈ (fun z => dist z a) '' D := ⟨p, hpD, rfl⟩
    have hq' : dist q a ∈ (fun z => dist z a) '' D := ⟨q, hqD, rfl⟩
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨x, hx, hxv⟩ := himg.Icc_subset hp' hq'
        (show (dist p a + dist q a) / 2 ∈ Icc (dist p a) (dist q a) from
          ⟨by linarith, by linarith⟩)
      exact ⟨x, hx, hxv⟩
    · obtain ⟨x, hx, hxv⟩ := himg.Icc_subset hq' hp'
        (show (dist p a + dist q a) / 2 ∈ Icc (dist q a) (dist p a) from
          ⟨by linarith, by linarith⟩)
      exact ⟨x, hx, hxv⟩
  -- a point different from `p` and `q`
  have hyp : p + (p - q) ≠ p := fun h => hpq (by simpa [sub_eq_zero] using h)
  have hyq : p + (p - q) ≠ q := by
    intro h
    apply hpq
    have h3 : (p - q) + (p - q) = 0 := by
      have h4 : p + (p - q) - q = 0 := sub_eq_zero.mpr h
      rw [← h4]
      abel
    have h5 : (2 : ℝ) • (p - q) = 0 := (two_smul ℝ (p - q)).trans h3
    rcases smul_eq_zero.mp h5 with h6 | h6
    · norm_num at h6
    · exact sub_eq_zero.mp h6
  obtain ⟨x, hxD, hxv⟩ := key (C \ {p + (p - q)}) (hcut _)
    ⟨hp, fun h => hyp (mem_singleton_iff.mp h).symm⟩
    ⟨hq, fun h => hyq (mem_singleton_iff.mp h).symm⟩
  have hxp : x ≠ p := by
    intro h
    rw [h] at hxv
    exact hne (by linarith)
  have hxq : x ≠ q := by
    intro h
    rw [h] at hxv
    exact hne (by linarith)
  obtain ⟨z, hzD, hzv⟩ := key (C \ {x}) (hcut x)
    ⟨hp, fun h => hxp (mem_singleton_iff.mp h).symm⟩
    ⟨hq, fun h => hxq (mem_singleton_iff.mp h).symm⟩
  exact hzD.2 (eq_of_dist_eq_of_mem_segment (hC hzD.1) (hC hxD.1) (hzv.trans hxv.symm))

/-- **A tree has no cycle, first form.** A subset of a tree that stays
connected when any one point is removed has at most one point. (A closed
curve has more than one point and stays connected when a point is removed.) -/
theorem IsTreeSkeleton.subsingleton_of_forall_isPreconnected_diff {S : Set E}
    (hS : IsTreeSkeleton S) :
    ∀ C : Set E, C ⊆ S → (∀ x, IsPreconnected (C \ {x})) → C.Subsingleton := by
  induction hS with
  | point p =>
    intro C hC _
    exact subsingleton_singleton.anti hC
  | @attach S a b hS ha hint ih =>
    intro C hC hcut
    have hclS : IsClosed S := hS.isClosed
    have hclseg : IsClosed (segment ℝ a b) := (isCompact_segment_real a b).isClosed
    have hDsub : C \ {a} ⊆ S ∪ segment ℝ a b := fun z hz => hC hz.1
    by_cases h1 : ((C \ {a}) ∩ S).Nonempty
    · by_cases h2 : ((C \ {a}) ∩ segment ℝ a b).Nonempty
      · -- `C` minus `a` cannot meet both parts
        obtain ⟨z, ⟨_, hza⟩, hzS, hzseg⟩ :=
          isPreconnected_closed_iff.mp (hcut a) S (segment ℝ a b) hclS hclseg hDsub h1 h2
        have hz : z ∈ ({a} : Set E) := by
          rw [← hint]
          exact ⟨hzseg, hzS⟩
        exact absurd hz hza
      · -- `C` lies in the old tree
        apply ih C _ hcut
        intro z hz
        by_cases hza : z = a
        · rw [hza]
          exact ha
        · rcases hC hz with h | h
          · exact h
          · exact absurd ⟨z, ⟨hz, hza⟩, h⟩ h2
    · -- `C` lies in the new segment
      apply subsingleton_of_subset_segment (a := a) (b := b) _ hcut
      intro z hz
      by_cases hza : z = a
      · rw [hza]
        exact left_mem_segment ℝ a b
      · rcases hC hz with h | h
        · exact absurd ⟨z, ⟨hz, hza⟩, h⟩ h1
        · exact h

/-- The circle minus a point is connected. -/
theorem isPreconnected_circle_compl_singleton (p : Circle) :
    IsPreconnected ({p}ᶜ : Set Circle) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective p
  have himg : ({Circle.exp θ}ᶜ : Set Circle) = Circle.exp '' Ioo θ (θ + 2 * Real.pi) := by
    ext z
    constructor
    · intro hz
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have hp : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      have hmem := toIocMod_mem_Ioc hp θ t
      have hexp : Circle.exp (toIocMod hp θ t) = Circle.exp t := by
        rw [← self_sub_toIocDiv_zsmul]
        exact Circle.periodic_exp.sub_zsmul_eq _
      refine ⟨toIocMod hp θ t, ⟨hmem.1, lt_of_le_of_ne hmem.2 ?_⟩, hexp⟩
      intro heq
      apply hz
      rw [mem_singleton_iff, ← hexp, heq]
      exact Circle.periodic_exp θ
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩ hmem
      rw [mem_singleton_iff, Circle.exp_eq_exp] at hmem
      obtain ⟨m, hm⟩ := hmem
      have hpi := Real.pi_pos
      have h1 : (0 : ℝ) < m := by nlinarith
      have h2 : (m : ℝ) < 1 := by nlinarith
      have h1' : 0 < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
  rw [himg]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- **A tree has no cycle.** There is no simple closed curve in a tree: no
continuous map from the circle into it is injective. -/
theorem IsTreeSkeleton.not_injective_of_circle {S : Set E} (hS : IsTreeSkeleton S)
    {γ : Circle → E} (hγ : Continuous γ) (hγS : ∀ z, γ z ∈ S) : ¬Function.Injective γ := by
  intro hinj
  have hsub : (range γ).Subsingleton := by
    apply hS.subsingleton_of_forall_isPreconnected_diff (range γ) (range_subset_iff.mpr hγS)
    intro x
    by_cases hx : x ∈ range γ
    · obtain ⟨p, rfl⟩ := hx
      have himg : range γ \ {γ p} = γ '' {p}ᶜ := by
        ext y
        constructor
        · rintro ⟨⟨q, rfl⟩, hq⟩
          refine ⟨q, fun h => hq ?_, rfl⟩
          rw [mem_singleton_iff] at h ⊢
          rw [h]
        · rintro ⟨q, hq, rfl⟩
          exact ⟨mem_range_self q, fun h => hq (hinj (mem_singleton_iff.mp h))⟩
      rw [himg]
      exact (isPreconnected_circle_compl_singleton p).image _ hγ.continuousOn
    · rw [sdiff_singleton_eq_self hx]
      exact isPreconnected_range hγ
  have h1 : γ (Circle.exp 0) = γ (Circle.exp Real.pi) :=
    hsub (mem_range_self _) (mem_range_self _)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hinj h1)
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by nlinarith
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega

/-! ## Attaching a segment across a half-plane -/

/-- A way to attach a segment: the tree lies in a closed half-plane, the
segment starts on the tree and on the edge of the half-plane and leaves it. -/
theorem IsTreeSkeleton.attach_of_halfPlane {S : Set ℂ} (hS : IsTreeSkeleton S) {a b : ℂ}
    (ha : a ∈ S) (α β : ℝ) (hf : ∀ x ∈ S, α * x.re + β * x.im ≤ α * a.re + β * a.im)
    (hab : α * a.re + β * a.im < α * b.re + β * b.im) :
    IsTreeSkeleton (S ∪ segment ℝ a b) := by
  refine IsTreeSkeleton.attach a b hS ha ?_
  apply Subset.antisymm
  · rintro x ⟨⟨σ, t, hσ, ht, hσt, rfl⟩, hxS⟩
    have h1 := hf _ hxS
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul] at h1
    have hσ' : σ = 1 - t := by linarith
    subst hσ'
    have ht0 : t = 0 := by
      by_contra hne
      have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
      nlinarith
    rw [mem_singleton_iff, ht0]
    simp
  · intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨left_mem_segment ℝ _ _, ha⟩

/-- A segment lies in a closed half-plane that contains its two ends. -/
theorem halfPlane_segment {p q : ℂ} {α β k : ℝ} (hp : α * p.re + β * p.im ≤ k)
    (hq : α * q.re + β * q.im ≤ k) : ∀ x ∈ segment ℝ p q, α * x.re + β * x.im ≤ k := by
  rintro x ⟨σ, t, hσ, ht, hσt, rfl⟩
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hp hσ
  have h2 := mul_le_mul_of_nonneg_left hq ht
  have hσ' : σ = 1 - t := by linarith
  subst hσ'
  nlinarith

/-- The same with the half-plane checked on finitely many points only: the
tree lies in the convex hull of `F`, and the points of `F` are in the
half-plane. The new tree lies in the convex hull of `F` and the new end. -/
theorem IsTreeSkeleton.attach_of_hull {S F : Set ℂ} (hS : IsTreeSkeleton S)
    (hSF : S ⊆ convexHull ℝ F) {a b : ℂ} (ha : a ∈ S) (α β : ℝ)
    (hF : ∀ p ∈ F, α * p.re + β * p.im ≤ α * a.re + β * a.im)
    (hab : α * a.re + β * a.im < α * b.re + β * b.im) :
    IsTreeSkeleton (S ∪ segment ℝ a b) ∧ S ∪ segment ℝ a b ⊆ convexHull ℝ (insert b F) := by
  have hconv : Convex ℝ {x : ℂ | α * x.re + β * x.im ≤ α * a.re + β * a.im} := by
    rw [convex_iff_segment_subset]
    intro x hx y hy z hz
    exact halfPlane_segment hx hy z hz
  have hhull : convexHull ℝ F ⊆ {x : ℂ | α * x.re + β * x.im ≤ α * a.re + β * a.im} :=
    convexHull_min hF hconv
  refine ⟨hS.attach_of_halfPlane ha α β (fun x hx => hhull (hSF hx)) hab, ?_⟩
  have hmono : convexHull ℝ F ⊆ convexHull ℝ (insert b F) :=
    convexHull_mono (subset_insert b F)
  apply union_subset (hSF.trans hmono)
  exact (convex_convexHull ℝ _).segment_subset (hmono (hSF ha))
    (subset_convexHull ℝ _ (mem_insert b F))

/-! ## The problem with trees -/

/-- The instance has a solution with trees: a valid split whose two skeletons
are trees made of straight segments. -/
def HasTreeSplit (P : Set E) (w g c r : ℝ) (pos : V → E) (R B : Set V) : Prop :=
  ∃ S₁ S₂, IsSplitOf P w g c r pos R B S₁ S₂ ∧ IsTreeSkeleton S₁ ∧ IsTreeSkeleton S₂

theorem HasTreeSplit.hasSplit {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V}
    (h : HasTreeSplit P w g c r pos R B) : HasSplit P w g c r pos R B := by
  obtain ⟨S₁, S₂, hs, h1, h2⟩ := h
  exact ⟨S₁, S₂, hs, h1.isSegmentUnion, h2.isSegmentUnion⟩

/-- The instance with round obstacles has a solution with trees. -/
def HasTreeSplitObst (P : Set ℂ) (w g c r : ℝ) (pos : V → ℂ) (R B : Set V) (O : Set ℂ)
    (ro : ℝ) : Prop :=
  ∃ S₁ S₂, IsSplitOf P w g c r pos R B S₁ S₂ ∧ IsTreeSkeleton S₁ ∧ IsTreeSkeleton S₂ ∧
    ∀ x ∈ S₁ ∪ S₂, ∀ o ∈ O, ∀ y ∈ closedBall o ro, w / 2 + c ≤ dist x y

theorem HasTreeSplitObst.hasSplitObst {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} (h : HasTreeSplitObst P w g c r pos R B O ro) :
    HasSplitObst P w g c r pos R B O ro := by
  obtain ⟨S₁, S₂, hs, h1, h2, hO⟩ := h
  exact ⟨S₁, S₂, hs, h1.isSegmentUnion, h2.isSegmentUnion, hO⟩

omit [NormedSpace ℝ E] in
/-- Parts of the skeletons of a split that are still connected and still reach
the pads are a split. -/
theorem IsSplitOf.mono_skeleton {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V}
    {S₁ S₂ T₁ T₂ : Set E} (h : IsSplitOf P w g c r pos R B S₁ S₂) (h₁ : T₁ ⊆ S₁) (h₂ : T₂ ⊆ S₂)
    (c₁ : IsConnected T₁) (c₂ : IsConnected T₂)
    (r₁ : ∀ v ∈ R, (T₁ ∩ closedBall (pos v) r).Nonempty)
    (r₂ : ∀ v ∈ B, (T₂ ∩ closedBall (pos v) r).Nonempty) :
    IsSplitOf P w g c r pos R B T₁ T₂ where
  conn₁ := c₁
  conn₂ := c₂
  inside₁ := fun x hx => h.inside₁ x (h₁ hx)
  inside₂ := fun x hx => h.inside₂ x (h₂ hx)
  reach₁ := r₁
  reach₂ := r₂
  sep := fun x hx y hy => h.sep x (h₁ hx) y (h₂ hy)
  clear₁ := fun x hx => h.clear₁ x (h₁ hx)
  clear₂ := fun x hx => h.clear₂ x (h₂ hx)

/-! ## Two segments from one point -/

/-- If the points at parameter `s` on `[p, a]` and at parameter `t ≥ s` on
`[p, b]` are the same and `t > 0`, then `b` is on `[p, a]`. -/
theorem mem_segment_of_smul_eq {p a b : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hst : s ≤ t)
    (h : (1 - t) • p + t • b = (1 - s) • p + s • a) : b ∈ segment ℝ p a := by
  refine ⟨1 - s / t, s / t, ?_, div_nonneg hs ht.le, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one ht]
    exact hst
  · apply smul_right_injective E ht.ne'
    change t • ((1 - s / t) • p + (s / t) • a) = t • b
    have e1 : t • b = (1 - s) • p + s • a - (1 - t) • p := eq_sub_of_add_eq' h
    have e2 : t * (1 - s / t) = t - s := by field_simp
    have e3 : t * (s / t) = s := by field_simp
    rw [e1, smul_add, smul_smul, smul_smul, e2, e3]
    module

/-- Two segments from the same point, neither of which contains the far end of
the other, meet in that point only. -/
theorem segment_inter_segment_eq_left {p a b : E} (ha : a ∉ segment ℝ p b)
    (hb : b ∉ segment ℝ p a) : segment ℝ p a ∩ segment ℝ p b = {p} := by
  ext x
  constructor
  · rintro ⟨⟨α, s, hα, hs, hαs, rfl⟩, ⟨β, t, hβ, ht, hβt, hx⟩⟩
    rw [mem_singleton_iff]
    have hα' : α = 1 - s := by linarith
    have hβ' : β = 1 - t := by linarith
    subst hα' hβ'
    rcases eq_or_lt_of_le hs with hs0 | hs0
    · rw [← hs0]
      simp
    rcases eq_or_lt_of_le ht with ht0 | ht0
    · rw [← hx, ← ht0]
      simp
    exfalso
    rcases le_total s t with hst | hst
    · exact hb (mem_segment_of_smul_eq hs ht0 hst hx)
    · exact ha (mem_segment_of_smul_eq ht hs0 hst hx.symm)
  · intro hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

/-! ## A spanning tree of a connected vertex set -/

/-- A walk inside `A` from a vertex in `U` to a vertex outside `U` has an edge
that leaves `U`. -/
theorem exists_adj_leaving {G : SimpleGraph V} {A U : Set V} {a b : V}
    (h : Relation.ReflTransGen (fun x y => G.Adj x y ∧ x ∈ A ∧ y ∈ A) a b) (ha : a ∈ U)
    (hb : b ∉ U) : ∃ x y, G.Adj x y ∧ x ∈ A ∧ y ∈ A ∧ x ∈ U ∧ y ∉ U := by
  induction h with
  | refl => exact absurd ha hb
  | @tail x y _ hxy ih =>
    by_cases hx : x ∈ U
    · exact ⟨x, y, hxy.1, hxy.2.1, hxy.2.2, hx, hb⟩
    · exact ih hx

theorem skel_mono {X : Type*} [MetricSpace X] {G : SimpleGraph V} (bd : Board G X)
    {A A' : Set V} (h : A ⊆ A') : skel bd A ⊆ skel bd A' := by
  rintro x (⟨v, hv, rfl⟩ | ⟨p, q, hp, hq, hpq, hx⟩)
  · exact Or.inl ⟨v, h hv, rfl⟩
  · exact Or.inr ⟨p, q, h hp, h hq, hpq, hx⟩

/-- The skeletons of two disjoint connected vertex sets are a split of the
corridor board (the statement of `exists_skel_split` with the two sets named). -/
theorem isSplit_skel {X : Type*} [MetricSpace X] {G : SimpleGraph V} (bd : Board G X)
    {R B R' B' : Set V} (hRR' : R ⊆ R') (hBB' : B ⊆ B') (hdisj : Disjoint R' B')
    (hcR : ConnIn G R') (hcB : ConnIn G B') : IsSplit bd R B (skel bd R') (skel bd B') := by
  have hne : ∀ a ∈ R', ∀ b ∈ B', a ≠ b := by
    rintro a ha b hb rfl
    exact Set.disjoint_left.mp hdisj ha hb
  refine
    { conn₁ := skel_connected bd hcR
      conn₂ := skel_connected bd hcB
      sub₁ := skel_allowed bd R'
      sub₂ := skel_allowed bd B'
      reach₁ := fun v hv => ⟨bd.center v, Or.inl ⟨v, hRR' hv, rfl⟩, bd.center_pad v⟩
      reach₂ := fun v hv => ⟨bd.center v, Or.inl ⟨v, hBB' hv, rfl⟩, bd.center_pad v⟩
      sep := ?_
      clear₁ := ?_
      clear₂ := ?_ }
  · rintro x (⟨v, hv, rfl⟩ | ⟨p, q, hp, hq, hpq, hx⟩) y (⟨u, hu, rfl⟩ | ⟨p', q', hp', hq', hpq', hy⟩)
    · exact bd.sep_cc v u (hne v hv u hu)
    · exact bd.sep_cl v p' q' hpq' (hne v hv p' hp') (hne v hv q' hq') y hy
    · rw [dist_comm]
      exact bd.sep_cl u p q hpq (hne p hp u hu).symm (hne q hq u hu).symm x hx
    · exact bd.sep_ll p q p' q' hpq hpq' (hne p hp p' hp') (hne p hp q' hq') (hne q hq p' hp')
        (hne q hq q' hq') x hx y hy
  · rintro x (⟨a, ha, rfl⟩ | ⟨p, q, hp, hq, hpq, hx⟩) v hv y hy
    · exact bd.clear_c v a (hne a ha v (hBB' hv)).symm y hy
    · exact bd.clear_l v p q hpq (hne p hp v (hBB' hv)).symm (hne q hq v (hBB' hv)).symm x hx y hy
  · rintro x (⟨b, hb, rfl⟩ | ⟨p, q, hp, hq, hpq, hx⟩) v hv y hy
    · exact bd.clear_c v b (hne v (hRR' hv) b hb) y hy
    · exact bd.clear_l v p q hpq (hne v (hRR' hv) p hp) (hne v (hRR' hv) q hq) x hx y hy

namespace Layout

variable {G : SimpleGraph V}

/-- The edge from a vertex `u` of `U` to a vertex `v` outside `U` meets the
skeleton of `U` in the point of `u` only. -/
theorem segment_inter_skel (l : Layout G E) {U : Set V} {u v : V} (hu : u ∈ U) (hv : v ∉ U)
    (huv : G.Adj u v) : segment ℝ (l.pos u) (l.pos v) ∩ skel l.board U = {l.pos u} := by
  have hD : 0 < l.D := by linarith [l.hD3, l.hh]
  ext x
  constructor
  · rintro ⟨hx, (⟨t, ht, rfl⟩ | ⟨p, q, hp, hq, hpq, hxpq⟩)⟩
    · -- a vertex of `U` on the edge
      rw [mem_singleton_iff]
      by_contra hne
      have htu : t ≠ u := fun h => hne (by rw [h]; rfl)
      have htv : t ≠ v := fun h => hv (h ▸ ht)
      have h1 := l.far_ve t u v huv htu htv _ hx
      change l.D ≤ dist (l.pos t) (l.pos t) at h1
      rw [dist_self] at h1
      linarith
    · -- a point of an edge inside `U`
      change x ∈ segment ℝ (l.pos p) (l.pos q) at hxpq
      have hpv : p ≠ v := fun h => hv (h ▸ hp)
      have hqv : q ≠ v := fun h => hv (h ▸ hq)
      -- two edges at the same vertex meet in that vertex only
      have common : ∀ q' : V, G.Adj u q' → q' ≠ v → x ∈ segment ℝ (l.pos u) (l.pos q') →
          x ∈ ({l.pos u} : Set E) := by
        intro q' huq' hq'v hxq'
        have h1 : l.pos v ∉ segment ℝ (l.pos u) (l.pos q') := by
          intro hmem
          have h2 := l.far_ve v u q' huq' huv.ne' (Ne.symm hq'v) _ hmem
          rw [dist_self] at h2
          linarith
        have h2 : l.pos q' ∉ segment ℝ (l.pos u) (l.pos v) := by
          intro hmem
          have h3 := l.far_ve q' u v huv huq'.ne' hq'v _ hmem
          rw [dist_self] at h3
          linarith
        rw [← segment_inter_segment_eq_left h1 h2]
        exact ⟨hx, hxq'⟩
      by_cases hup : u = p
      · subst hup
        exact common q hpq hqv hxpq
      · by_cases huq : u = q
        · subst huq
          rw [segment_symm] at hxpq
          exact common p hpq.symm hpv hxpq
        · have h1 := l.far_ee u v p q huv hpq hup huq (Ne.symm hpv) (Ne.symm hqv) x hx x hxpq
          rw [dist_self] at h1
          linarith
  · intro hx
    rw [mem_singleton_iff] at hx
    subst hx
    exact ⟨left_mem_segment ℝ _ _, Or.inl ⟨u, hu, rfl⟩⟩

/-- **A spanning tree.** For a connected vertex set `A` there is a tree of
straight segments inside the skeleton of `A` that passes through the point of
every vertex of `A`. -/
theorem exists_tree [Finite V] (l : Layout G E) {A : Set V} (hA : ConnIn G A) :
    ∃ T : Set E, IsTreeSkeleton T ∧ T ⊆ skel l.board A ∧ ∀ v ∈ A, l.pos v ∈ T := by
  obtain ⟨⟨r, hr⟩, hconn⟩ := hA
  -- a tree on a set `U` of at least `n` vertices, or on all of `A`
  have key : ∀ n : ℕ, ∃ U : Set V, U ⊆ A ∧ r ∈ U ∧ (n ≤ U.ncard ∨ U = A) ∧
      ∃ T : Set E, IsTreeSkeleton T ∧ T ⊆ skel l.board U ∧ ∀ v ∈ U, l.pos v ∈ T := by
    intro n
    induction n with
    | zero =>
      refine ⟨{r}, singleton_subset_iff.mpr hr, rfl, Or.inl (Nat.zero_le _), {l.pos r},
        IsTreeSkeleton.point _, ?_, ?_⟩
      · intro x hx
        rw [mem_singleton_iff] at hx
        subst hx
        exact Or.inl ⟨r, rfl, rfl⟩
      · intro v hv
        rw [mem_singleton_iff] at hv
        subst hv
        rfl
    | succ n ih =>
      obtain ⟨U, hUA, hrU, hn, T, hT, hTU, hpos⟩ := ih
      by_cases hUeq : U = A
      · exact ⟨U, hUA, hrU, Or.inr hUeq, T, hT, hTU, hpos⟩
      · have hn' : n ≤ U.ncard := hn.resolve_right hUeq
        obtain ⟨b, hbA, hbU⟩ : ∃ b ∈ A, b ∉ U := by
          by_contra hcon
          apply hUeq
          apply Subset.antisymm hUA
          intro b hb
          by_contra hbU
          exact hcon ⟨b, hb, hbU⟩
        -- an edge of `A` that leaves `U`
        obtain ⟨x, y, hxy, hxA, hyA, hxU, hyU⟩ := exists_adj_leaving (hconn r hr b hbA) hrU hbU
        refine ⟨insert y U, insert_subset hyA hUA, mem_insert_of_mem _ hrU, Or.inl ?_,
          T ∪ segment ℝ (l.pos x) (l.pos y), ?_, ?_, ?_⟩
        · rw [ncard_insert_of_notMem hyU (toFinite U)]
          omega
        · refine IsTreeSkeleton.attach _ _ hT (hpos x hxU) ?_
          apply Subset.antisymm
          · intro z hz
            rw [← l.segment_inter_skel hxU hyU hxy]
            exact ⟨hz.1, hTU hz.2⟩
          · intro z hz
            rw [mem_singleton_iff] at hz
            subst hz
            exact ⟨left_mem_segment ℝ _ _, hpos x hxU⟩
        · apply union_subset
          · exact hTU.trans (skel_mono _ (subset_insert _ _))
          · intro z hz
            exact Or.inr ⟨x, y, mem_insert_of_mem _ hxU, mem_insert _ _, hxy, hz⟩
        · intro v hv
          rcases mem_insert_iff.mp hv with hvy | hv
          · rw [hvy]
            exact Or.inr (right_mem_segment ℝ _ _)
          · exact Or.inl (hpos v hv)
  obtain ⟨U, hUA, -, hn, T, hT, hTU, hpos⟩ := key (A.ncard + 1)
  have hUeq : U = A := by
    rcases hn with hn | hn
    · have := ncard_le_ncard hUA (toFinite A)
      omega
    · exact hn
  subst hUeq
  exact ⟨T, hT, hTU, hpos⟩

/-- **A layout gives a reduction, with trees.** The region `P` of a layout of
`G` has a split whose skeletons are trees if and only if `G` has two disjoint
connected subgraphs through `R` and `B`. -/
theorem hasTreeSplit_iff [Finite V] (l : Layout G E) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplit l.P l.w l.g l.c l.r l.pos R B ↔ TwoDisjointConnected G R B := by
  constructor
  · intro h
    exact (l.hasSplit_iff hR hB).mp h.hasSplit
  · rintro ⟨R', B', hRR', hBB', hdisj, hcR, hcB⟩
    have hs := (l.isSplitOf_iff R B _ _).mpr (isSplit_skel l.board hRR' hBB' hdisj hcR hcB)
    obtain ⟨T₁, hT₁, hT₁s, hT₁p⟩ := l.exists_tree hcR
    obtain ⟨T₂, hT₂, hT₂s, hT₂p⟩ := l.exists_tree hcB
    exact ⟨T₁, T₂, hs.mono_skeleton hT₁s hT₂s hT₁.isConnected hT₂.isConnected
      (fun v hv => ⟨l.pos v, hT₁p v (hRR' hv), mem_closedBall_self l.hr0⟩)
      (fun v hv => ⟨l.pos v, hT₂p v (hBB' hv), mem_closedBall_self l.hr0⟩), hT₁, hT₂⟩

/-- On the region of a layout it makes no difference whether the skeletons
have to be trees or may be any connected finite unions of segments. -/
theorem hasTreeSplit_iff_hasSplit [Finite V] (l : Layout G E) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplit l.P l.w l.g l.c l.r l.pos R B ↔ HasSplit l.P l.w l.g l.c l.r l.pos R B :=
  (l.hasTreeSplit_iff hR hB).trans (l.hasSplit_iff hR hB).symm

end Layout

/-! ## The board with square holes -/

namespace GridEmbedding

variable {G : SimpleGraph V}

theorem hasTreeSplit_iff_of_gap [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {g c r L : ℝ} (hL : 3 / 2 ≤ L) (hg : 0 ≤ g) (hgL : 1 + g ≤ L) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (hc : 1 / 2 + c + r ≤ L) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplit (e.corridors L 1) 1 g c r (e.pos L) R B ↔ TwoDisjointConnected G R B :=
  (e.fineLayout hnbr hL hg hgL hr0 hr hc).hasTreeSplit_iff hR hB

theorem hasTreeSplit_iff_of_width [Finite V] (e : GridEmbedding G) (hnbr : ∀ v, ∃ u, G.Adj v u)
    {w g c r L : ℝ} (hL : 3 / 2 ≤ L) (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1)
    (hg : 0 ≤ g) (hgL : w + g ≤ L) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 4) (hc : w / 2 + c + r ≤ L)
    {R B : Set V} (hR : R.Nonempty) (hB : B.Nonempty) :
    HasTreeSplit (e.corridors L 1) w g c r (e.pos L) R B ↔ TwoDisjointConnected G R B := by
  obtain ⟨ρ, hρ, hρ2, hρw, hρr⟩ := exists_room hw0 hw
  exact (e.wideLayout hnbr hL hw0 hw hw1 hρ hρ2 hρw hg hgL hr0 (hr.trans hρr)
    hc).hasTreeSplit_iff hR hB

end GridEmbedding

/-- **The first theorem with trees.** On the `m × n` grid graph, drawn with
pitch 2 and corridors of width 1, for every gap `0 ≤ g ≤ 1`: the board has a
split whose skeletons are trees if and only if the partial two-colouring `A`,
`B` can be completed with both colours connected. -/
theorem rectGrid_hasTreeSplit_iff_of_gap (m n : ℕ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) 1 g 0 (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hG := rectGrid_preconnected m n
  rw [partitionCompletion_iff hG]
  exact (rectGridEmbedding _ _).hasTreeSplit_iff_of_gap (exists_adj_of_preconnected hG)
    (by norm_num) hg0 (by linarith) (by norm_num) (by norm_num) (by norm_num) hA hB

/-- **The general form with trees:** pitch `L ≥ 3/2`, width `1 / √2 < w ≤ 1`,
any gap `g ≥ 0` with `w + g ≤ L`, any clearance `c` with
`w / 2 + c + 1/4 ≤ L`. -/
theorem rectGrid_hasTreeSplit_iff_general (m n : ℕ) {w g c L : ℝ} (hL : 3 / 2 ≤ L)
    (hw0 : 0 < w) (hw : 1 < 2 * w ^ 2) (hw1 : w ≤ 1) (hg : 0 ≤ g) (hgL : w + g ≤ L)
    (hc : w / 2 + c + 1 / 4 ≤ L) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors L 1) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos L) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hG := rectGrid_preconnected m n
  rw [partitionCompletion_iff hG]
  exact (rectGridEmbedding _ _).hasTreeSplit_iff_of_width (exists_adj_of_preconnected hG) hL hw0
    hw hw1 hg hgL (by norm_num) (by norm_num) hc hA hB

/-- **The largest width, with trees.** If the colouring can be completed there
is a split of width 1 whose skeletons are trees. If it cannot, there is no
split with trees of any width `w > 1 / √2`. -/
theorem rectGrid_width_gap_tree (m n : ℕ) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasTreeSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) 1 g 0 (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B → ∀ w : ℝ, 0 < w → 1 < 2 * w ^ 2 →
        ¬HasTreeSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors 2 1) w g 0 (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B) :=
  ⟨(rectGrid_hasTreeSplit_iff_of_gap m n hg0 hg1 hA hB).mpr, fun hno w hw0 hw h =>
    (rectGrid_width_gap m n hg0 hg1 hA hB).2 hno w hw0 hw h.hasSplit⟩

/-! ## Round obstacles -/

/-- A split in `P` minus the open discs of radius `ro + c` is a split in `P`
that keeps `w / 2 + c` from the closed discs of radius `ro`. -/
theorem isSplitOf_punctured_iff {P O : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {S₁ S₂ : Set ℂ} (hw : 0 < w) (hc : 0 ≤ c) (hro : 0 ≤ ro) (hpos : 0 < ro + c) :
    IsSplitOf (P \ ⋃ o ∈ O, ball o (ro + c)) w g c r pos R B S₁ S₂ ↔
      IsSplitOf P w g c r pos R B S₁ S₂ ∧
        ∀ x ∈ S₁ ∪ S₂, ∀ o ∈ O, ∀ y ∈ closedBall o ro, w / 2 + c ≤ dist x y := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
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
  · rintro ⟨hs, hO⟩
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

/-- **Obstacles are holes, with trees.** -/
theorem hasTreeSplitObst_iff {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} (hw : 0 < w) (hc : 0 ≤ c) (hro : 0 ≤ ro) (hpos : 0 < ro + c) :
    HasTreeSplitObst P w g c r pos R B O ro ↔
      HasTreeSplit (P \ ⋃ o ∈ O, ball o (ro + c)) w g c r pos R B := by
  constructor
  · rintro ⟨S₁, S₂, hs, h1, h2, hO⟩
    exact ⟨S₁, S₂, (isSplitOf_punctured_iff hw hc hro hpos).mpr ⟨hs, hO⟩, h1, h2⟩
  · rintro ⟨S₁, S₂, hs, h1, h2⟩
    obtain ⟨hs', hO⟩ := (isSplitOf_punctured_iff hw hc hro hpos).mp hs
    exact ⟨S₁, S₂, hs', h1, h2, hO⟩

theorem discBoard_hasTreeSplit_iff (m n : ℕ) {g c : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hc : c ≤ 5 / 4) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    HasTreeSplit (discBoard ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [partitionCompletion_iff (rectGrid_preconnected m n)]
  exact (discLayout m n hg0 hg1 hc).hasTreeSplit_iff hA hB

/-- **A rectangle with round obstacles, with trees.** The board of
`rectGrid_hasSplitObst_iff`: it has a split whose skeletons are trees if and
only if the partial two-colouring can be completed with both colours
connected. -/
theorem rectGrid_hasTreeSplitObst_iff (m n : ℕ) {g c ro : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
        (discCentres ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasTreeSplitObst_iff (by norm_num) hc hro (by linarith), hsum]
  exact discBoard_hasTreeSplit_iff m n hg0 hg1 (by linarith) hA hB

theorem discBoard_hasTreeSplit_iff_of_width (m n : ℕ) {w g c : ℝ} (hw : 93 / 100 ≤ w)
    (hw1 : w ≤ 1) (hg0 : 0 ≤ g) (hg : w + g ≤ 2) (hc : c ≤ 5 / 4)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplit (discBoard ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [partitionCompletion_iff (rectGrid_preconnected m n)]
  exact (discLayoutW m n hw hw1 hg0 hg hc).hasTreeSplit_iff hA hB

/-- **Round obstacles, narrower nets, with trees:** every width
`93/100 ≤ w ≤ 1` and every gap `g ≥ 0` with `w + g ≤ 2`. -/
theorem rectGrid_hasTreeSplitObst_iff_of_width (m n : ℕ) {w g c ro : ℝ} (hw : 93 / 100 ≤ w)
    (hw1 : w ≤ 1) (hg0 : 0 ≤ g) (hg : w + g ≤ 2) (hc : 0 ≤ c) (hro : 0 ≤ ro)
    (hsum : ro + c = 1 / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
        (discCentres ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  rw [hasTreeSplitObst_iff (by linarith) hc hro (by linarith), hsum]
  exact discBoard_hasTreeSplit_iff_of_width m n hw hw1 hg0 hg (by linarith) hA hB

/-- **The largest width on the board with round obstacles, with trees.** -/
theorem rectGrid_width_gap_obst_tree (m n : ℕ) {g c ro : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = 1 / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    (PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) 1 g c (1 / 4)
          ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
          (discCentres ((m : ℤ) + 1) (n : ℤ)) ro) ∧
      (¬PartitionCompletion (rectGrid (m + 2) (n + 1)) A B →
        ∀ w : ℝ, 93 / 100 ≤ w →
          ¬HasTreeSplitObst (discRect ((m : ℤ) + 1) (n : ℤ)) w g c (1 / 4)
            ((rectGridEmbedding (m + 2) (n + 1)).pos 2) A B
            (discCentres ((m : ℤ) + 1) (n : ℤ)) ro) :=
  ⟨(rectGrid_hasTreeSplitObst_iff m n hg0 hg1 hc hro hsum hA hB).mpr, fun hno w hw h =>
    (rectGrid_width_gap_obst m n hg0 hg1 hc hro hsum hA hB).2 hno w hw h.hasSplitObst⟩

/-! ## Scaling -/

theorem HasTreeSplit.smul {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V}
    (h : HasTreeSplit P w g c r pos R B) {s : ℝ} (hs : 0 < s) :
    HasTreeSplit ((fun x => s • x) '' P) (s * w) (s * g) (s * c) (s * r) (fun v => s • pos v)
      R B := by
  obtain ⟨S₁, S₂, hsp, h1, h2⟩ := h
  exact ⟨_, _, hsp.smul hs, h1.smul hs.ne', h2.smul hs.ne'⟩

theorem hasTreeSplit_smul_iff {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V} {s : ℝ}
    (hs : 0 < s) :
    HasTreeSplit ((fun x => s • x) '' P) (s * w) (s * g) (s * c) (s * r) (fun v => s • pos v)
        R B ↔
      HasTreeSplit P w g c r pos R B := by
  refine ⟨fun h => ?_, fun h => h.smul hs⟩
  have h' := h.smul (inv_pos.mpr hs)
  simpa only [image_image, inv_smul_smul₀ hs.ne', image_id', inv_mul_cancel_left₀ hs.ne'] using h'

theorem HasTreeSplitObst.smul {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} (h : HasTreeSplitObst P w g c r pos R B O ro) {s : ℝ} (hs : 0 < s) :
    HasTreeSplitObst ((fun x : ℂ => s • x) '' P) (s * w) (s * g) (s * c) (s * r)
      (fun v => s • pos v) R B ((fun x : ℂ => s • x) '' O) (s * ro) := by
  obtain ⟨S₁, S₂, hsp, h1, h2, hO⟩ := h
  refine ⟨_, _, hsp.smul hs, h1.smul hs.ne', h2.smul hs.ne', ?_⟩
  rintro x' hx' _ ⟨o, ho, rfl⟩ y hy
  have hx : ∃ x ∈ S₁ ∪ S₂, s • x = x' := by
    rcases hx' with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hx
  have := le_dist_smul hs (hO x hx o ho _ (inv_smul_mem_closedBall hs hy))
  linarith

theorem hasTreeSplitObst_smul_iff {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} {s : ℝ} (hs : 0 < s) :
    HasTreeSplitObst ((fun x : ℂ => s • x) '' P) (s * w) (s * g) (s * c) (s * r)
        (fun v => s • pos v) R B ((fun x : ℂ => s • x) '' O) (s * ro) ↔
      HasTreeSplitObst P w g c r pos R B O ro := by
  refine ⟨fun h => ?_, fun h => h.smul hs⟩
  have h' := h.smul (inv_pos.mpr hs)
  simpa only [image_image, inv_smul_smul₀ hs.ne', image_id', inv_mul_cancel_left₀ hs.ne'] using h'

/-- **The first theorem for any width, with trees.** -/
theorem rectGrid_hasTreeSplit_iff_any_width (m n : ℕ) {w g : ℝ} (hw : 0 < w) (hg0 : 0 ≤ g)
    (hg1 : g ≤ w) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors (2 * w) w) w g 0 (w / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos (2 * w)) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have h := rectGrid_hasTreeSplit_iff_of_gap m n (g := g / w) (div_nonneg hg0 hw.le)
    ((div_le_one hw).mpr hg1) hA hB
  have key := (hasTreeSplit_smul_iff (P := (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (w := 1) (g := g / w) (c := 0) (r := 1 / 4)
    (pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2) (R := A) (B := B) hw).trans h
  have e2 : w * (g / w) = g := by field_simp
  have e3 : (fun v => w • (rectGridEmbedding (m + 2) (n + 1)).pos 2 v) =
      (rectGridEmbedding (m + 2) (n + 1)).pos (w * 2) :=
    funext fun v => (rectGridEmbedding (m + 2) (n + 1)).smul_pos_eq w 2 v
  rw [(rectGridEmbedding (m + 2) (n + 1)).smul_corridors hw, e3, mul_one, e2, mul_zero,
    show w * (1 / 4) = w / 4 by ring, mul_comm w 2] at key
  exact key

/-- **Round obstacles for any width, with trees.** -/
theorem rectGrid_hasTreeSplitObst_iff_any_width (m n : ℕ) {w g c ro : ℝ} (hw : 0 < w)
    (hg0 : 0 ≤ g) (hg1 : g ≤ w) (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = w / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasTreeSplitObst ((fun x : ℂ => w • x) '' discRect ((m : ℤ) + 1) (n : ℤ)) w g c (w / 4)
        (fun v => w • (rectGridEmbedding (m + 2) (n + 1)).pos 2 v) A B
        ((fun x : ℂ => w • x) '' discCentres ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hsum' : ro / w + c / w = 1 / 2 := by
    rw [← add_div, hsum]; field_simp
  have h := rectGrid_hasTreeSplitObst_iff m n (g := g / w) (c := c / w) (ro := ro / w)
    (div_nonneg hg0 hw.le) ((div_le_one hw).mpr hg1) (div_nonneg hc hw.le)
    (div_nonneg hro hw.le) hsum' hA hB
  have key := (hasTreeSplitObst_smul_iff (P := discRect ((m : ℤ) + 1) (n : ℤ)) (w := 1)
    (g := g / w) (c := c / w) (r := 1 / 4) (ro := ro / w)
    (pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2) (R := A) (B := B)
    (O := discCentres ((m : ℤ) + 1) (n : ℤ)) hw).trans h
  have e2 : w * (g / w) = g := by field_simp
  have e3 : w * (c / w) = c := by field_simp
  have e4 : w * (ro / w) = ro := by field_simp
  rw [mul_one, e2, e3, e4, show w * (1 / 4) = w / 4 by ring] at key
  exact key

end SplitPlane

#print axioms SplitPlane.IsTreeSkeleton.not_injective_of_circle
#print axioms SplitPlane.Layout.hasTreeSplit_iff
#print axioms SplitPlane.rectGrid_hasTreeSplit_iff_of_gap
#print axioms SplitPlane.rectGrid_hasTreeSplit_iff_general
#print axioms SplitPlane.rectGrid_width_gap_tree
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_iff
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_iff_of_width
#print axioms SplitPlane.rectGrid_width_gap_obst_tree
#print axioms SplitPlane.rectGrid_hasTreeSplit_iff_any_width
#print axioms SplitPlane.rectGrid_hasTreeSplitObst_iff_any_width
