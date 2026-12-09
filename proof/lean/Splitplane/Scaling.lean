import Mathlib
import Splitplane.DiscsWidth
import Splitplane.Instance

/-!
# Scaling, and the board with holes as a set

Two things the other files leave to the reader.

**Scaling.** The theorems are stated for width 1 (or corridors of width 1).
Multiplying every length by a factor `s > 0` does not change the answer:

* `hasSplit_smul_iff`, `hasSplitObst_smul_iff`: the scaled instance has a
  split if and only if the original one has.
* `rectGrid_hasSplit_iff_any_width`: the first theorem for corridors of any
  width `w > 0`, lattice pitch `2 w`, pads of radius `w / 4` and gap
  `0 ≤ g ≤ w`.
* `rectGrid_hasSplitObst_iff_any_width`: the theorem with round obstacles for
  any width `w > 0`, with `ro + c = w / 2`.

**The board with holes is a closed, connected set.**

* `GridEmbedding.isClosed_corridors`, `GridEmbedding.isPreconnected_corridors`,
  and for the grid graph `rectGrid_corridors_isClosed`,
  `rectGrid_corridors_isConnected`.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Scaling -/

theorem dist_smul_pos {s : ℝ} (hs : 0 < s) (x y : E) : dist (s • x) (s • y) = s * dist x y := by
  rw [dist_smul₀, Real.norm_of_nonneg hs.le]

theorem dist_smul_left {s : ℝ} (hs : 0 < s) (x y : E) :
    dist (s • x) y = s * dist x (s⁻¹ • y) := by
  rw [← dist_smul_pos hs, smul_inv_smul₀ hs.ne']

theorem image_smul_segment (s : ℝ) (a b : E) :
    (fun x => s • x) '' segment ℝ a b = segment ℝ (s • a) (s • b) := by
  ext z
  constructor
  · rintro ⟨p, ⟨α, β, hα, hβ, hαβ, rfl⟩, rfl⟩
    refine ⟨α, β, hα, hβ, hαβ, ?_⟩
    change α • s • a + β • s • b = s • (α • a + β • b)
    rw [smul_add, smul_comm s α a, smul_comm s β b]
  · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
    refine ⟨α • a + β • b, ⟨α, β, hα, hβ, hαβ, rfl⟩, ?_⟩
    change s • (α • a + β • b) = α • s • a + β • s • b
    rw [smul_add, smul_comm s α a, smul_comm s β b]

theorem IsSegmentUnion.smul {S : Set E} (h : IsSegmentUnion S) (s : ℝ) :
    IsSegmentUnion ((fun x => s • x) '' S) := by
  obtain ⟨F, hF, rfl⟩ := h
  refine ⟨(fun ab : E × E => (s • ab.1, s • ab.2)) '' F, hF.image _, ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ab, hab, hx⟩ := mem_iUnion₂.mp hx
    refine mem_iUnion₂.mpr ⟨(s • ab.1, s • ab.2), ⟨ab, hab, rfl⟩, ?_⟩
    change (fun x => s • x) x ∈ segment ℝ (s • ab.1) (s • ab.2)
    rw [← image_smul_segment]
    exact ⟨x, hx, rfl⟩
  · intro hz
    obtain ⟨ab', ⟨ab, hab, rfl⟩, hz⟩ := mem_iUnion₂.mp hz
    have hz' : z ∈ segment ℝ (s • ab.1) (s • ab.2) := hz
    rw [← image_smul_segment] at hz'
    obtain ⟨x, hx, rfl⟩ := hz'
    exact ⟨x, mem_iUnion₂.mpr ⟨ab, hab, hx⟩, rfl⟩

/-- The open ball of radius `s ρ / 2` around `s x` is in the scaled region. -/
theorem ball_smul_subset {P : Set E} {x : E} {ρ s : ℝ} (hs : 0 < s) (h : ball x (ρ / 2) ⊆ P) :
    ball (s • x) (s * ρ / 2) ⊆ (fun x => s • x) '' P := by
  intro y hy
  refine ⟨s⁻¹ • y, h ?_, smul_inv_smul₀ hs.ne' y⟩
  rw [mem_ball] at hy ⊢
  have e : dist y (s • x) = s * dist (s⁻¹ • y) x := by
    rw [← dist_smul_pos hs, smul_inv_smul₀ hs.ne']
  rw [e] at hy
  by_contra hc
  have hc := not_lt.mp hc
  have := mul_le_mul_of_nonneg_left hc hs.le
  linarith

/-- A point of the closed ball of radius `s r` around `s p`, scaled back. -/
theorem inv_smul_mem_closedBall {p y : E} {r s : ℝ} (hs : 0 < s)
    (hy : y ∈ closedBall (s • p) (s * r)) : s⁻¹ • y ∈ closedBall p r := by
  rw [mem_closedBall] at hy ⊢
  have e : dist y (s • p) = s * dist (s⁻¹ • y) p := by
    rw [← dist_smul_pos hs, smul_inv_smul₀ hs.ne']
  rw [e] at hy
  by_contra hc
  have hc := not_le.mp hc
  have := mul_lt_mul_of_pos_left hc hs
  linarith

/-- A lower bound for a distance survives scaling. -/
theorem le_dist_smul {x y : E} {d s : ℝ} (hs : 0 < s) (h : d ≤ dist x (s⁻¹ • y)) :
    s * d ≤ dist (s • x) y := by
  rw [dist_smul_left hs]
  exact mul_le_mul_of_nonneg_left h hs.le

theorem IsSplitOf.smul {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V} {S₁ S₂ : Set E}
    (h : IsSplitOf P w g c r pos R B S₁ S₂) {s : ℝ} (hs : 0 < s) :
    IsSplitOf ((fun x => s • x) '' P) (s * w) (s * g) (s * c) (s * r) (fun v => s • pos v) R B
      ((fun x => s • x) '' S₁) ((fun x => s • x) '' S₂) where
  conn₁ := h.conn₁.image _ (continuous_const_smul s).continuousOn
  conn₂ := h.conn₂.image _ (continuous_const_smul s).continuousOn
  inside₁ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ball_smul_subset hs (h.inside₁ x hx)
  inside₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ball_smul_subset hs (h.inside₂ x hx)
  reach₁ := by
    intro v hv
    obtain ⟨x, hx1, hx2⟩ := h.reach₁ v hv
    refine ⟨s • x, ⟨x, hx1, rfl⟩, ?_⟩
    rw [mem_closedBall, dist_smul_pos hs]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hx2) hs.le
  reach₂ := by
    intro v hv
    obtain ⟨x, hx1, hx2⟩ := h.reach₂ v hv
    refine ⟨s • x, ⟨x, hx1, rfl⟩, ?_⟩
    rw [mem_closedBall, dist_smul_pos hs]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hx2) hs.le
  sep := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change s * w + s * g ≤ dist (s • x) (s • y)
    rw [dist_smul_pos hs]
    have := mul_le_mul_of_nonneg_left (h.sep x hx y hy) hs.le
    linarith
  clear₁ := by
    rintro _ ⟨x, hx, rfl⟩ v hv y hy
    have := le_dist_smul hs (h.clear₁ x hx v hv _ (inv_smul_mem_closedBall hs hy))
    change s * w / 2 + s * c ≤ dist (s • x) y
    linarith
  clear₂ := by
    rintro _ ⟨x, hx, rfl⟩ v hv y hy
    have := le_dist_smul hs (h.clear₂ x hx v hv _ (inv_smul_mem_closedBall hs hy))
    change s * w / 2 + s * c ≤ dist (s • x) y
    linarith

theorem HasSplit.smul {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V}
    (h : HasSplit P w g c r pos R B) {s : ℝ} (hs : 0 < s) :
    HasSplit ((fun x => s • x) '' P) (s * w) (s * g) (s * c) (s * r) (fun v => s • pos v) R B := by
  obtain ⟨S₁, S₂, hsp, h1, h2⟩ := h
  exact ⟨_, _, hsp.smul hs, h1.smul s, h2.smul s⟩

/-- **Scaling.** Multiplying the region, the pad centres, the width, the gap,
the clearance and the pad radius by `s > 0` does not change the answer. -/
theorem hasSplit_smul_iff {P : Set E} {w g c r : ℝ} {pos : V → E} {R B : Set V} {s : ℝ}
    (hs : 0 < s) :
    HasSplit ((fun x => s • x) '' P) (s * w) (s * g) (s * c) (s * r) (fun v => s • pos v) R B ↔
      HasSplit P w g c r pos R B := by
  refine ⟨fun h => ?_, fun h => h.smul hs⟩
  have h' := h.smul (inv_pos.mpr hs)
  simpa only [image_image, inv_smul_smul₀ hs.ne', image_id', inv_mul_cancel_left₀ hs.ne'] using h'

theorem HasSplitObst.smul {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V} {O : Set ℂ}
    (h : HasSplitObst P w g c r pos R B O ro) {s : ℝ} (hs : 0 < s) :
    HasSplitObst ((fun x : ℂ => s • x) '' P) (s * w) (s * g) (s * c) (s * r)
      (fun v => s • pos v) R B ((fun x : ℂ => s • x) '' O) (s * ro) := by
  obtain ⟨S₁, S₂, hsp, h1, h2, hO⟩ := h
  refine ⟨_, _, hsp.smul hs, h1.smul s, h2.smul s, ?_⟩
  rintro x' hx' _ ⟨o, ho, rfl⟩ y hy
  have hx : ∃ x ∈ S₁ ∪ S₂, s • x = x' := by
    rcases hx' with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩
  obtain ⟨x, hx, rfl⟩ := hx
  have := le_dist_smul hs (hO x hx o ho _ (inv_smul_mem_closedBall hs hy))
  linarith

/-- **Scaling with obstacles.** The obstacle centres and their radius are
scaled as well. -/
theorem hasSplitObst_smul_iff {P : Set ℂ} {w g c r ro : ℝ} {pos : V → ℂ} {R B : Set V}
    {O : Set ℂ} {s : ℝ} (hs : 0 < s) :
    HasSplitObst ((fun x : ℂ => s • x) '' P) (s * w) (s * g) (s * c) (s * r)
        (fun v => s • pos v) R B ((fun x : ℂ => s • x) '' O) (s * ro) ↔
      HasSplitObst P w g c r pos R B O ro := by
  refine ⟨fun h => ?_, fun h => h.smul hs⟩
  have h' := h.smul (inv_pos.mpr hs)
  simpa only [image_image, inv_smul_smul₀ hs.ne', image_id', inv_mul_cancel_left₀ hs.ne'] using h'

/-! ## The scaled board with holes is the board with scaled numbers -/

namespace GridEmbedding

variable {G : SimpleGraph V}

theorem smul_pos_eq (e : GridEmbedding G) (s L : ℝ) (v : V) : s • e.pos L v = e.pos (s * L) v := by
  apply Complex.ext
  · change (s • latticePt L (e.coord v)).re = (latticePt (s * L) (e.coord v)).re
    rw [Complex.smul_re, latticePt_re, latticePt_re, smul_eq_mul, mul_assoc]
  · change (s • latticePt L (e.coord v)).im = (latticePt (s * L) (e.coord v)).im
    rw [Complex.smul_im, latticePt_im, latticePt_im, smul_eq_mul, mul_assoc]

theorem smul_corridors (e : GridEmbedding G) {s : ℝ} (hs : 0 < s) (L w : ℝ) :
    (fun x : ℂ => s • x) '' e.corridors L w = e.corridors (s * L) (s * w) := by
  ext z
  constructor
  · rintro ⟨x, ⟨u, v, huv, p, hp, h1, h2⟩, rfl⟩
    refine ⟨u, v, huv, s • p, ?_, ?_, ?_⟩
    · rw [← e.smul_pos_eq, ← e.smul_pos_eq, ← image_smul_segment]
      exact ⟨p, hp, rfl⟩
    · change |(s • x).re - (s • p).re| ≤ s * w / 2
      rw [Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos hs]
      have := mul_le_mul_of_nonneg_left h1 hs.le
      linarith
    · change |(s • x).im - (s • p).im| ≤ s * w / 2
      rw [Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos hs]
      have := mul_le_mul_of_nonneg_left h2 hs.le
      linarith
  · rintro ⟨u, v, huv, p, hp, h1, h2⟩
    rw [← e.smul_pos_eq, ← e.smul_pos_eq, ← image_smul_segment] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    change |z.re - (s • q).re| ≤ s * w / 2 at h1
    change |z.im - (s • q).im| ≤ s * w / 2 at h2
    rw [Complex.smul_re, smul_eq_mul] at h1
    rw [Complex.smul_im, smul_eq_mul] at h2
    have hi : (0 : ℝ) < s⁻¹ := inv_pos.mpr hs
    refine ⟨s⁻¹ • z, ⟨u, v, huv, q, hq, ?_, ?_⟩, smul_inv_smul₀ hs.ne' z⟩
    · rw [Complex.smul_re, smul_eq_mul]
      have e1 : s⁻¹ * z.re - q.re = s⁻¹ * (z.re - s * q.re) := by field_simp
      rw [e1, abs_mul, abs_of_pos hi]
      calc s⁻¹ * |z.re - s * q.re| ≤ s⁻¹ * (s * w / 2) := mul_le_mul_of_nonneg_left h1 hi.le
        _ = w / 2 := by field_simp
    · rw [Complex.smul_im, smul_eq_mul]
      have e1 : s⁻¹ * z.im - q.im = s⁻¹ * (z.im - s * q.im) := by field_simp
      rw [e1, abs_mul, abs_of_pos hi]
      calc s⁻¹ * |z.im - s * q.im| ≤ s⁻¹ * (s * w / 2) := mul_le_mul_of_nonneg_left h2 hi.le
        _ = w / 2 := by field_simp

end GridEmbedding

/-- **The first theorem for any width.** Corridors of width `w > 0` on the
lattice with pitch `2 w`, pads of radius `w / 4`, nets of width `w`, clearance
0 and any gap `0 ≤ g ≤ w`. -/
theorem rectGrid_hasSplit_iff_any_width (m n : ℕ) {w g : ℝ} (hw : 0 < w) (hg0 : 0 ≤ g)
    (hg1 : g ≤ w) {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplit ((rectGridEmbedding (m + 2) (n + 1)).corridors (2 * w) w) w g 0 (w / 4)
        ((rectGridEmbedding (m + 2) (n + 1)).pos (2 * w)) A B ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have h := rectGrid_hasSplit_iff_of_gap m n (g := g / w) (div_nonneg hg0 hw.le)
    ((div_le_one hw).mpr hg1) hA hB
  have key := (hasSplit_smul_iff (P := (rectGridEmbedding (m + 2) (n + 1)).corridors 2 1)
    (w := 1) (g := g / w) (c := 0) (r := 1 / 4)
    (pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2) (R := A) (B := B) hw).trans h
  have e2 : w * (g / w) = g := by field_simp
  have e3 : (fun v => w • (rectGridEmbedding (m + 2) (n + 1)).pos 2 v) =
      (rectGridEmbedding (m + 2) (n + 1)).pos (w * 2) :=
    funext fun v => (rectGridEmbedding (m + 2) (n + 1)).smul_pos_eq w 2 v
  rw [(rectGridEmbedding (m + 2) (n + 1)).smul_corridors hw, e3, mul_one, e2, mul_zero,
    show w * (1 / 4) = w / 4 by ring, mul_comm w 2] at key
  exact key

/-- **Round obstacles for any width.** The board of `rectGrid_hasSplitObst_iff`
with every length multiplied by `w > 0`: obstacles of radius `ro`, clearance
`c`, `ro + c = w / 2`, pads of radius `w / 4`, any gap `0 ≤ g ≤ w`. -/
theorem rectGrid_hasSplitObst_iff_any_width (m n : ℕ) {w g c ro : ℝ} (hw : 0 < w) (hg0 : 0 ≤ g)
    (hg1 : g ≤ w) (hc : 0 ≤ c) (hro : 0 ≤ ro) (hsum : ro + c = w / 2)
    {A B : Set (Fin (m + 2) × Fin (n + 1))} (hA : A.Nonempty) (hB : B.Nonempty) :
    HasSplitObst ((fun x : ℂ => w • x) '' discRect ((m : ℤ) + 1) (n : ℤ)) w g c (w / 4)
        (fun v => w • (rectGridEmbedding (m + 2) (n + 1)).pos 2 v) A B
        ((fun x : ℂ => w • x) '' discCentres ((m : ℤ) + 1) (n : ℤ)) ro ↔
      PartitionCompletion (rectGrid (m + 2) (n + 1)) A B := by
  have hsum' : ro / w + c / w = 1 / 2 := by
    rw [← add_div, hsum]; field_simp
  have h := rectGrid_hasSplitObst_iff m n (g := g / w) (c := c / w) (ro := ro / w)
    (div_nonneg hg0 hw.le) ((div_le_one hw).mpr hg1) (div_nonneg hc hw.le)
    (div_nonneg hro hw.le) hsum' hA hB
  have key := (hasSplitObst_smul_iff (P := discRect ((m : ℤ) + 1) (n : ℤ)) (w := 1)
    (g := g / w) (c := c / w) (r := 1 / 4) (ro := ro / w)
    (pos := (rectGridEmbedding (m + 2) (n + 1)).pos 2) (R := A) (B := B)
    (O := discCentres ((m : ℤ) + 1) (n : ℤ)) hw).trans h
  have e2 : w * (g / w) = g := by field_simp
  have e3 : w * (c / w) = c := by field_simp
  have e4 : w * (ro / w) = ro := by field_simp
  rw [mul_one, e2, e3, e4, show w * (1 / 4) = w / 4 by ring] at key
  exact key

/-! ## The board with holes is closed and connected -/

/-- The square of half-side `h` around `p` is convex. -/
theorem convex_box (p : ℂ) (h : ℝ) :
    Convex ℝ {x : ℂ | |x.re - p.re| ≤ h ∧ |x.im - p.im| ≤ h} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  rw [abs_le] at x1 x2 y1 y2
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_⟩
  · rw [abs_le]
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    constructor <;>
      nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ x.re - p.re + h),
        mul_nonneg ha (by linarith : (0 : ℝ) ≤ h - (x.re - p.re)),
        mul_nonneg hb (by linarith : (0 : ℝ) ≤ y.re - p.re + h),
        mul_nonneg hb (by linarith : (0 : ℝ) ≤ h - (y.re - p.re))]
  · rw [abs_le]
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    constructor <;>
      nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ x.im - p.im + h),
        mul_nonneg ha (by linarith : (0 : ℝ) ≤ h - (x.im - p.im)),
        mul_nonneg hb (by linarith : (0 : ℝ) ≤ y.im - p.im + h),
        mul_nonneg hb (by linarith : (0 : ℝ) ≤ h - (y.im - p.im))]

namespace GridEmbedding

variable {G : SimpleGraph V}

/-- The board with holes is closed: a finite union of closed rectangles. -/
theorem isClosed_corridors [Finite V] (e : GridEmbedding G) (L : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IsClosed (e.corridors L w) := by
  have h : e.corridors L w = ⋃ uv : {uv : V × V // G.Adj uv.1 uv.2},
      {x : ℂ | min (e.pos L uv.1.1).re (e.pos L uv.1.2).re - w / 2 ≤ x.re ∧
        x.re ≤ max (e.pos L uv.1.1).re (e.pos L uv.1.2).re + w / 2 ∧
        min (e.pos L uv.1.1).im (e.pos L uv.1.2).im - w / 2 ≤ x.im ∧
        x.im ≤ max (e.pos L uv.1.1).im (e.pos L uv.1.2).im + w / 2} := by
    ext x
    rw [e.mem_corridors_iff_rect L w hw, mem_iUnion]
    constructor
    · rintro ⟨u, v, huv, h⟩
      exact ⟨⟨(u, v), huv⟩, h⟩
    · rintro ⟨⟨⟨u, v⟩, huv⟩, h⟩
      exact ⟨u, v, huv, h⟩
  rw [h]
  apply isClosed_iUnion_of_finite
  intro uv
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

/-- The centre line of an edge is in the board. -/
theorem segment_subset_corridors (e : GridEmbedding G) (L : ℝ) {w : ℝ} (hw : 0 ≤ w) {u v : V}
    (huv : G.Adj u v) : segment ℝ (e.pos L u) (e.pos L v) ⊆ e.corridors L w := by
  intro p hp
  refine ⟨u, v, huv, p, hp, ?_, ?_⟩
  · rw [sub_self, abs_zero]; linarith
  · rw [sub_self, abs_zero]; linarith

/-- The board of a connected graph is connected as a set (or empty, if the
graph has no edge). -/
theorem isPreconnected_corridors (e : GridEmbedding G) (hG : G.Preconnected) (L : ℝ) {w : ℝ}
    (hw : 0 ≤ w) : IsPreconnected (e.corridors L w) := by
  rcases (e.corridors L w).eq_empty_or_nonempty with h0 | ⟨x0, u0, v0, huv0, p0, hp0, hx0⟩
  · rw [h0]; exact isPreconnected_empty
  -- from the vertex `u0` every vertex is reached inside the board, along centre lines
  have key : ∀ v, Relation.ReflTransGen G.Adj u0 v →
      ∃ t, t ⊆ e.corridors L w ∧ e.pos L u0 ∈ t ∧ e.pos L v ∈ t ∧ IsPreconnected t := by
    intro v hv
    induction hv with
    | refl =>
      exact ⟨segment ℝ (e.pos L u0) (e.pos L v0), e.segment_subset_corridors L hw huv0,
        left_mem_segment ℝ _ _, left_mem_segment ℝ _ _, (convex_segment _ _).isPreconnected⟩
    | @tail b c _ hbc ih =>
      obtain ⟨t, ht1, ht2, ht3, ht4⟩ := ih
      exact ⟨t ∪ segment ℝ (e.pos L b) (e.pos L c),
        union_subset ht1 (e.segment_subset_corridors L hw hbc), Or.inl ht2,
        Or.inr (right_mem_segment ℝ _ _),
        IsPreconnected.union (e.pos L b) ht3 (left_mem_segment ℝ _ _) ht4
          (convex_segment _ _).isPreconnected⟩
  apply isPreconnected_of_forall (e.pos L u0)
  rintro y ⟨u, v, huv, p, hp, hy⟩
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ :=
    key u ((SimpleGraph.reachable_iff_reflTransGen u0 u).mp (hG u0 u))
  refine ⟨t ∪ (segment ℝ (e.pos L u) (e.pos L v) ∪
    {x : ℂ | |x.re - p.re| ≤ w / 2 ∧ |x.im - p.im| ≤ w / 2}), ?_, Or.inl ht2,
    Or.inr (Or.inr hy), ?_⟩
  · exact union_subset ht1 (union_subset (e.segment_subset_corridors L hw huv)
      (fun x hx => ⟨u, v, huv, p, hp, hx⟩))
  · refine IsPreconnected.union (e.pos L u) ht3 (Or.inl (left_mem_segment ℝ _ _)) ht4 ?_
    refine IsPreconnected.union p hp ⟨?_, ?_⟩ (convex_segment _ _).isPreconnected
      (convex_box p (w / 2)).isPreconnected
    · rw [sub_self, abs_zero]; linarith
    · rw [sub_self, abs_zero]; linarith

end GridEmbedding

/-- The board with holes of the grid graph is closed. -/
theorem rectGrid_corridors_isClosed (m n : ℕ) (L : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IsClosed ((rectGridEmbedding (m + 2) (n + 1)).corridors L w) :=
  (rectGridEmbedding (m + 2) (n + 1)).isClosed_corridors L hw

/-- The board with holes of the grid graph is connected. -/
theorem rectGrid_corridors_isConnected (m n : ℕ) (L : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IsConnected ((rectGridEmbedding (m + 2) (n + 1)).corridors L w) := by
  refine ⟨?_, (rectGridEmbedding (m + 2) (n + 1)).isPreconnected_corridors
    (rectGrid_preconnected m n) L hw⟩
  obtain ⟨u, hu⟩ := exists_adj_of_preconnected (rectGrid_preconnected m n)
    ((0, 0) : Fin (m + 2) × Fin (n + 1))
  exact ⟨_, (rectGridEmbedding (m + 2) (n + 1)).segment_subset_corridors L hw hu
    (left_mem_segment ℝ _ _)⟩

end SplitPlane

#print axioms SplitPlane.hasSplit_smul_iff
#print axioms SplitPlane.hasSplitObst_smul_iff
#print axioms SplitPlane.rectGrid_hasSplit_iff_any_width
#print axioms SplitPlane.rectGrid_hasSplitObst_iff_any_width
#print axioms SplitPlane.rectGrid_corridors_isClosed
#print axioms SplitPlane.rectGrid_corridors_isConnected
