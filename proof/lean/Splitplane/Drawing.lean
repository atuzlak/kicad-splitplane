import Mathlib
import Splitplane.Layout

/-!
# Drawings with corridors of nearly constant width

The simplest layout: the copper region `P` is the union of the corridors, one
of half-width about `w / 2` around every edge of a straight-line drawing
(`Drawing.Fits`), and the cell of an edge is all of its corridor. `Drawing`
lists what the drawing has to satisfy, as distances between vertices and edges.

Main results, `Drawing.split_iff` and `Drawing.hasSplit_iff`:

  the region `P` has a split  ↔  the graph has two disjoint connected subgraphs.

`dist_lt_of_inner_nonpos` gives the one property of a drawing that is about
angles (`Drawing.corner`) whenever any two edges at a vertex make an angle of
90 degrees or more.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace SplitPlane

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A drawing of the graph `G` with straight edges, together with the numbers of
the construction and what they have to satisfy.

`w`, `g`, `c` are the width, the gap and the clearance. `h` is the half-width of a
corridor, `ρ` the radius of the room around a vertex, `r` the radius of a pad,
and `D` a distance that things which do not touch keep from each other. -/
structure Drawing (G : SimpleGraph V) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pos : V → E
  w : ℝ
  g : ℝ
  c : ℝ
  h : ℝ
  ρ : ℝ
  r : ℝ
  D : ℝ
  hw : 0 < w
  hh : w / 2 ≤ h
  hr0 : 0 ≤ r
  hrρ : r ≤ ρ
  /-- a room is too small for two nets -/
  hρg : 2 * ρ < w + g
  hD1 : w + g ≤ D
  hD2 : ρ + h < D
  hD3 : 2 * h < D
  hD5 : w / 2 + c + r ≤ D
  /-- every vertex has an edge -/
  nbr : ∀ v, ∃ u, G.Adj v u
  /-- different vertices are at least `D` apart -/
  far_vv : ∀ u v, u ≠ v → D ≤ dist (pos u) (pos v)
  /-- a vertex is at least `D` from every edge it is not an end of -/
  far_ve : ∀ t u v, G.Adj u v → t ≠ u → t ≠ v →
    ∀ q ∈ segment ℝ (pos u) (pos v), D ≤ dist (pos t) q
  /-- two edges without a common end are at least `D` apart -/
  far_ee : ∀ u v u' v', G.Adj u v → G.Adj u' v' → u ≠ u' → u ≠ v' → v ≠ u' → v ≠ v' →
    ∀ p ∈ segment ℝ (pos u) (pos v), ∀ q ∈ segment ℝ (pos u') (pos v'), D ≤ dist p q
  /-- a point within `h` of two edges at `v` is inside the room of `v` -/
  corner : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b →
    ∀ p ∈ segment ℝ (pos v) (pos a), ∀ q ∈ segment ℝ (pos v) (pos b), ∀ x,
      dist x p ≤ h → dist x q ≤ h → dist x (pos v) < ρ

namespace Drawing

variable {G : SimpleGraph V}

theorem h_nonneg (d : Drawing G E) : 0 ≤ d.h := by linarith [d.hw, d.hh]

/-- The copper region `P` is the union of the corridors of the drawing, up to
their exact shape: it contains the points within `w / 2` of every edge, and
every point of it is within `h` of some edge or within `ρ` of a vertex. -/
structure Fits (d : Drawing G E) (P : Set E) : Prop where
  lower : ∀ u v, G.Adj u v → tube (d.w / 2) (d.pos u) (d.pos v) ⊆ P
  upper : ∀ x ∈ P, (∃ v, dist x (d.pos v) ≤ d.ρ) ∨
    ∃ u v, G.Adj u v ∧ x ∈ tube d.h (d.pos u) (d.pos v)

/-- A drawing with a fitting region is a layout: the cell of an edge is its
whole corridor. -/
noncomputable def toLayout (d : Drawing G E) {P : Set E} (hP : d.Fits P) : Layout G E where
  pos := d.pos
  P := P
  cell := fun u v => tube d.h (d.pos u) (d.pos v)
  w := d.w
  g := d.g
  c := d.c
  h := d.h
  ρ := d.ρ
  r := d.r
  D := d.D
  hw := d.hw
  hh := d.h_nonneg
  hr0 := d.hr0
  hrρ := d.hrρ
  hρg := d.hρg
  hD1 := d.hD1
  hD2 := d.hD2
  hD3 := d.hD3
  hD5 := d.hD5
  nbr := d.nbr
  far_vv := d.far_vv
  far_ve := d.far_ve
  far_ee := d.far_ee
  lower := hP.lower
  cell_closed := fun _ _ => isClosed_tube d.h_nonneg _ _
  cell_symm := fun _ _ => tube_symm _ _ _
  cell_tube := fun _ _ _ _ _ hx => hx
  cover := fun x hx => hP.upper x (hx (mem_ball_self (by linarith [d.hw])))
  corner := by
    intro v a b hva hvb hab x _ hxa hxb
    obtain ⟨p, hp, hxp⟩ := hxa
    obtain ⟨q, hq, hxq⟩ := hxb
    exact d.corner v a b hva hvb hab p hp q hq x hxp hxq

/-- **A drawing gives a reduction.** If `P` is the union of the corridors of a
drawing of `G`, then `P` has a split for the terminal sets `R` and `B` if and
only if `G` has two disjoint connected subgraphs through `R` and `B`. -/
theorem split_iff [Finite V] (d : Drawing G E) {P : Set E} (hP : d.Fits P) {R B : Set V}
    (hR : R.Nonempty) (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplitOf P d.w d.g d.c d.r d.pos R B S₁ S₂) ↔ TwoDisjointConnected G R B :=
  (d.toLayout hP).split_iff hR hB

/-- The same with skeletons that are finite unions of straight segments. -/
theorem hasSplit_iff [Finite V] (d : Drawing G E) {P : Set E} (hP : d.Fits P) {R B : Set V}
    (hR : R.Nonempty) (hB : B.Nonempty) :
    HasSplit P d.w d.g d.c d.r d.pos R B ↔ TwoDisjointConnected G R B :=
  (d.toLayout hP).hasSplit_iff hR hB

end Drawing

/-! ## Edges that meet at 90 degrees or more -/

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- If the edges `v a` and `v b` make an angle of at least 90 degrees, a point
within `h` of both is within `√2 h` of `v`. -/
theorem dist_sq_le_of_inner_nonpos {v a b p q x : F} {h : ℝ} (hab : ⟪a - v, b - v⟫ ≤ 0)
    (hp : p ∈ segment ℝ v a) (hq : q ∈ segment ℝ v b) (hxp : dist x p ≤ h)
    (hxq : dist x q ≤ h) : dist x v ^ 2 ≤ 2 * h ^ 2 := by
  rw [segment_eq_image'] at hp hq
  obtain ⟨s, ⟨hs0, _⟩, rfl⟩ := hp
  obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := hq
  have hum : ⟪s • (a - v), t • (b - v)⟫ ≤ 0 := by
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hs0 (mul_nonpos_of_nonneg_of_nonpos ht0 hab)
  have h1 : ‖(x - v) - s • (a - v)‖ ≤ h := by
    have e : x - (v + s • (a - v)) = (x - v) - s • (a - v) := by abel
    rw [dist_eq_norm, e] at hxp
    exact hxp
  have h2 : ‖(x - v) - t • (b - v)‖ ≤ h := by
    have e : x - (v + t • (b - v)) = (x - v) - t • (b - v) := by abel
    rw [dist_eq_norm, e] at hxq
    exact hxq
  have e1 := norm_sub_sq_real (x - v) (s • (a - v))
  have e2 := norm_sub_sq_real (x - v) (t • (b - v))
  have e3 := norm_sub_sq_real (x - v) (s • (a - v) + t • (b - v))
  have e4 := norm_add_sq_real (s • (a - v)) (t • (b - v))
  rw [inner_add_right] at e3
  have hs1 : ‖(x - v) - s • (a - v)‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hs2 : ‖(x - v) - t • (b - v)‖ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hnn : 0 ≤ ‖(x - v) - (s • (a - v) + t • (b - v))‖ ^ 2 := sq_nonneg _
  rw [dist_eq_norm]
  linarith

/-- The property `Drawing.corner` for two edges that make an angle of at least
90 degrees: any room radius `ρ` with `2 h² < ρ²` works. -/
theorem dist_lt_of_inner_nonpos {v a b p q x : F} {h ρ : ℝ} (hρ : 0 ≤ ρ)
    (hhρ : 2 * h ^ 2 < ρ ^ 2) (hab : ⟪a - v, b - v⟫ ≤ 0) (hp : p ∈ segment ℝ v a)
    (hq : q ∈ segment ℝ v b) (hxp : dist x p ≤ h) (hxq : dist x q ≤ h) : dist x v < ρ := by
  have h1 := dist_sq_le_of_inner_nonpos hab hp hq hxp hxq
  by_contra hcon
  have h2 : ρ ≤ dist x v := not_lt.mp hcon
  have h3 : ρ ^ 2 ≤ dist x v ^ 2 := pow_le_pow_left₀ hρ h2 2
  linarith

end Inner

end SplitPlane

#print axioms SplitPlane.Drawing.split_iff
#print axioms SplitPlane.Drawing.hasSplit_iff
#print axioms SplitPlane.dist_lt_of_inner_nonpos
