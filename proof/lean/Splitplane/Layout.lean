import Mathlib
import Splitplane.Reduction

/-!
# From a layout in the plane to a corridor board

`Splitplane.Reduction` shows that an abstract corridor board has a split if and
only if the graph has two disjoint connected subgraphs. This file builds such a
board from geometry:

* `IsSplitOf P w g c r pos R B S₁ S₂` is the split-plane problem itself, for two
  nets, in a normed space: two connected skeletons that stay `w / 2` inside the
  copper region `P`, reach the pads (closed balls of radius `r` at the terminal
  vertices), keep `w + g` from each other and `w / 2 + c` from the pads of the
  other net. `HasSplit` asks in addition that the skeletons are finite unions of
  straight segments. The problem statement says "trees"; here a skeleton may
  contain a cycle. That makes no difference: `Splitplane/Tree.lean` proves the
  same results with skeletons that are trees (`HasTreeSplit`).
* `Layout` lists what a drawing of the graph with straight edges, a region `P`
  and one closed "cell" per edge have to satisfy.

Main results, `Layout.split_iff` and `Layout.hasSplit_iff`:

  the region `P` has a split  ↔  the graph has two disjoint connected subgraphs.
-/

open Set Metric

namespace SplitPlane

variable {V : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Corridors -/

/-- The points within distance `h` of the segment from `a` to `b`. -/
def tube (h : ℝ) (a b : E) : Set E := {x | ∃ p ∈ segment ℝ a b, dist x p ≤ h}

theorem isCompact_segment_real (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem tube_eq_cthickening {h : ℝ} (hh : 0 ≤ h) (a b : E) :
    tube h a b = cthickening h (segment ℝ a b) := by
  rw [(isCompact_segment_real a b).cthickening_eq_biUnion_closedBall hh]
  ext x
  simp only [tube, mem_ofPred_eq, mem_iUnion, mem_closedBall, exists_prop]

theorem isClosed_tube {h : ℝ} (hh : 0 ≤ h) (a b : E) : IsClosed (tube h a b) := by
  rw [tube_eq_cthickening hh]
  exact isClosed_cthickening

theorem tube_symm (h : ℝ) (a b : E) : tube h a b = tube h b a := by
  unfold tube
  rw [segment_symm]

/-! ## The split-plane problem for two nets -/

/-- `S₁`, `S₂` are a valid split of the copper region `P`:

* each skeleton is connected and every point of it has the open ball of radius
  `w / 2` inside `P` (so the copper around it, of width `w`, is on the board);
* skeleton 1 meets the pad of every vertex in `R`, skeleton 2 that of every
  vertex in `B`; a pad is the closed ball of radius `r` around the vertex;
* the skeletons are at least `w + g` apart;
* each skeleton is at least `w / 2 + c` from the pads of the other net. -/
structure IsSplitOf (P : Set E) (w g c r : ℝ) (pos : V → E) (R B : Set V) (S₁ S₂ : Set E) :
    Prop where
  conn₁ : IsConnected S₁
  conn₂ : IsConnected S₂
  inside₁ : ∀ x ∈ S₁, ball x (w / 2) ⊆ P
  inside₂ : ∀ x ∈ S₂, ball x (w / 2) ⊆ P
  reach₁ : ∀ v ∈ R, (S₁ ∩ closedBall (pos v) r).Nonempty
  reach₂ : ∀ v ∈ B, (S₂ ∩ closedBall (pos v) r).Nonempty
  sep : ∀ x ∈ S₁, ∀ y ∈ S₂, w + g ≤ dist x y
  clear₁ : ∀ x ∈ S₁, ∀ v ∈ B, ∀ y ∈ closedBall (pos v) r, w / 2 + c ≤ dist x y
  clear₂ : ∀ x ∈ S₂, ∀ v ∈ R, ∀ y ∈ closedBall (pos v) r, w / 2 + c ≤ dist x y

/-- A finite union of straight segments (a single point counts as a segment). -/
def IsSegmentUnion (S : Set E) : Prop :=
  ∃ F : Set (E × E), F.Finite ∧ S = ⋃ ab ∈ F, segment ℝ ab.1 ab.2

/-- The instance has a solution: a valid split whose two skeletons are finite
unions of straight segments (not necessarily trees, see the top of the file). -/
def HasSplit (P : Set E) (w g c r : ℝ) (pos : V → E) (R B : Set V) : Prop :=
  ∃ S₁ S₂, IsSplitOf P w g c r pos R B S₁ S₂ ∧ IsSegmentUnion S₁ ∧ IsSegmentUnion S₂

omit [NormedSpace ℝ E] in
/-- The places where a skeleton may be form a closed set, whatever `P` is. -/
theorem isClosed_allowed (P : Set E) (r : ℝ) : IsClosed {x : E | ball x r ⊆ P} := by
  have h : {x : E | ball x r ⊆ P} = ⋂ y ∈ Pᶜ, {x : E | r ≤ dist y x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    constructor
    · intro h y hy
      by_contra hlt
      exact hy (h (mem_ball.mpr (not_le.mp hlt)))
    · intro h y hy
      by_contra hyP
      exact absurd (h y hyP) (not_le.mpr (mem_ball.mp hy))
  rw [h]
  exact isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_const.dist continuous_id)

/-! ## Layouts -/

/-- A drawing of the graph `G` with straight edges, a copper region `P`, and for
every edge a closed set `cell u v`, with the numbers of the construction and
what they have to satisfy.

`w`, `g`, `c` are the width, the gap and the clearance. `h` is a bound for the
half-width of a corridor, `ρ` the radius of the room around a vertex, `r` the
radius of a pad, and `D` a distance that things which do not touch keep from
each other. A point `x` is *allowed* (a skeleton may pass through it) if the
open ball of radius `w / 2` around it is inside `P`. -/
structure Layout (G : SimpleGraph V) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  pos : V → E
  P : Set E
  cell : V → V → Set E
  w : ℝ
  g : ℝ
  c : ℝ
  h : ℝ
  ρ : ℝ
  r : ℝ
  D : ℝ
  hw : 0 < w
  hh : 0 ≤ h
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
  /-- the region contains a corridor of width `w` along every edge -/
  lower : ∀ u v, G.Adj u v → tube (w / 2) (pos u) (pos v) ⊆ P
  cell_closed : ∀ u v, IsClosed (cell u v)
  cell_symm : ∀ u v, cell u v = cell v u
  /-- an allowed point of the cell of an edge is within `h` of the edge -/
  cell_tube : ∀ u v, G.Adj u v → ∀ x, ball x (w / 2) ⊆ P → x ∈ cell u v →
    x ∈ tube h (pos u) (pos v)
  /-- every allowed point is within `ρ` of a vertex or in the cell of an edge -/
  cover : ∀ x, ball x (w / 2) ⊆ P →
    (∃ v, dist x (pos v) ≤ ρ) ∨ ∃ u v, G.Adj u v ∧ x ∈ cell u v
  /-- an allowed point in the cells of two edges at `v` is inside the room of `v` -/
  corner : ∀ v a b, G.Adj v a → G.Adj v b → a ≠ b → ∀ x, ball x (w / 2) ⊆ P →
    x ∈ cell v a → x ∈ cell v b → dist x (pos v) < ρ

namespace Layout

variable {G : SimpleGraph V}

/-- The corridor board of a layout. -/
noncomputable def board (l : Layout G E) : Board G E where
  w := l.w
  g := l.g
  c := l.c
  allowed := {x | ball x (l.w / 2) ⊆ l.P}
  pad := fun v => closedBall (l.pos v) l.r
  room := fun v => closedBall (l.pos v) l.ρ
  piece := fun u v =>
    ({x | ball x (l.w / 2) ⊆ l.P} ∩ l.cell u v) \ (ball (l.pos u) l.ρ ∪ ball (l.pos v) l.ρ)
  center := l.pos
  line := fun u v => segment ℝ (l.pos u) (l.pos v)
  room_closed := fun _ => isClosed_closedBall
  piece_closed := fun u v =>
    ((isClosed_allowed _ _).inter (l.cell_closed u v)).sdiff (isOpen_ball.union isOpen_ball)
  cover := by
    intro x hx
    rcases l.cover x hx with ⟨v, hv⟩ | ⟨u, v, huv, hxc⟩
    · exact Or.inl ⟨v, mem_closedBall.mpr hv⟩
    · by_cases hu : x ∈ ball (l.pos u) l.ρ
      · exact Or.inl ⟨u, ball_subset_closedBall hu⟩
      · by_cases hv : x ∈ ball (l.pos v) l.ρ
        · exact Or.inl ⟨v, ball_subset_closedBall hv⟩
        · exact Or.inr ⟨u, v, huv, ⟨hx, hxc⟩, fun h => h.elim hu hv⟩
  room_small := by
    intro v x hx y hy
    have h1 : dist x (l.pos v) ≤ l.ρ := mem_closedBall.mp hx
    have h2 : dist y (l.pos v) ≤ l.ρ := mem_closedBall.mp hy
    have h3 : dist x y ≤ dist x (l.pos v) + dist y (l.pos v) := dist_triangle_right _ _ _
    linarith [l.hρg]
  room_disjoint := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    have h1 : dist x (l.pos u) ≤ l.ρ := mem_closedBall.mp hxu
    have h2 : dist x (l.pos v) ≤ l.ρ := mem_closedBall.mp hxv
    have h3 : dist (l.pos u) (l.pos v) ≤ dist x (l.pos u) + dist x (l.pos v) :=
      dist_triangle_left _ _ _
    have h4 := l.far_vv u v huv
    linarith [l.hρg, l.hD1]
  piece_room := by
    intro u v t huv hne
    obtain ⟨x, ⟨⟨hxa, hxc⟩, _⟩, hxt⟩ := hne
    obtain ⟨q, hq, hxq⟩ := l.cell_tube u v huv x hxa hxc
    by_contra hcon
    obtain ⟨htu, htv⟩ := not_or.mp hcon
    have h1 := l.far_ve t u v huv htu htv q hq
    have h2 : dist x (l.pos t) ≤ l.ρ := mem_closedBall.mp hxt
    have h3 : dist (l.pos t) q ≤ dist x (l.pos t) + dist x q := dist_triangle_left _ _ _
    linarith [l.hD2]
  piece_disjoint := by
    intro u v u' v' huv huv' hne
    obtain ⟨x, ⟨⟨hxa, hx1⟩, hx1n⟩, ⟨⟨_, hx2⟩, hx2n⟩⟩ := hne
    have hxu : ¬dist x (l.pos u) < l.ρ := fun h => hx1n (Or.inl (mem_ball.mpr h))
    have hxv : ¬dist x (l.pos v) < l.ρ := fun h => hx1n (Or.inr (mem_ball.mpr h))
    have hx1s : x ∈ l.cell v u := by rw [l.cell_symm]; exact hx1
    have hx2s : x ∈ l.cell v' u' := by rw [l.cell_symm]; exact hx2
    by_cases h1 : u = u'
    · subst h1
      by_cases h2 : v = v'
      · exact Or.inl ⟨rfl, h2⟩
      · exact absurd (l.corner u v v' huv huv' h2 x hxa hx1 hx2) hxu
    · by_cases h2 : v = v'
      · subst h2
        exact absurd (l.corner v u u' huv.symm huv'.symm h1 x hxa hx1s hx2s) hxv
      · by_cases h3 : u = v'
        · subst h3
          by_cases h4 : v = u'
          · exact Or.inr ⟨rfl, h4⟩
          · exact absurd (l.corner u v u' huv huv'.symm h4 x hxa hx1 hx2s) hxu
        · by_cases h4 : v = u'
          · subst h4
            exact absurd (l.corner v u v' huv.symm huv' h3 x hxa hx1s hx2) hxv
          · obtain ⟨p, hp, hxp⟩ := l.cell_tube u v huv x hxa hx1
            obtain ⟨q, hq, hxq⟩ := l.cell_tube u' v' huv' x hxa hx2
            have hfar := l.far_ee u v u' v' huv huv' h1 h3 h4 h2 p hp q hq
            have htri : dist p q ≤ dist x p + dist x q := dist_triangle_left _ _ _
            linarith [l.hD3]
  pad_room := fun _ => closedBall_subset_closedBall l.hrρ
  center_pad := fun _ => mem_closedBall_self l.hr0
  center_allowed := by
    intro v
    change ball (l.pos v) (l.w / 2) ⊆ l.P
    intro y hy
    obtain ⟨u, hvu⟩ := l.nbr v
    exact l.lower v u hvu ⟨l.pos v, left_mem_segment ℝ _ _, (mem_ball.mp hy).le⟩
  line_conn := fun _ _ _ => (convex_segment _ _).isPreconnected
  line_left := fun _ _ _ => left_mem_segment ℝ _ _
  line_right := fun _ _ _ => right_mem_segment ℝ _ _
  line_allowed := by
    intro u v huv x hx
    change ball x (l.w / 2) ⊆ l.P
    intro y hy
    exact l.lower u v huv ⟨x, hx, (mem_ball.mp hy).le⟩
  sep_cc := fun u v huv => le_trans l.hD1 (l.far_vv u v huv)
  sep_cl := fun t u v huv htu htv y hy => le_trans l.hD1 (l.far_ve t u v huv htu htv y hy)
  sep_ll := fun u v u' v' huv huv' h1 h2 h3 h4 x hx y hy =>
    le_trans l.hD1 (l.far_ee u v u' v' huv huv' h1 h2 h3 h4 x hx y hy)
  clear_c := by
    intro t v htv y hy
    have h1 := l.far_vv v t (Ne.symm htv)
    have h2 : dist y (l.pos t) ≤ l.r := mem_closedBall.mp hy
    have h3 : dist (l.pos v) (l.pos t) ≤ dist (l.pos v) y + dist y (l.pos t) :=
      dist_triangle _ _ _
    linarith [l.hD5]
  clear_l := by
    intro t u v huv htu htv x hx y hy
    have h1 := l.far_ve t u v huv htu htv x hx
    have h2 : dist y (l.pos t) ≤ l.r := mem_closedBall.mp hy
    have h3 : dist (l.pos t) x ≤ dist y (l.pos t) + dist x y := by
      calc dist (l.pos t) x ≤ dist (l.pos t) y + dist y x := dist_triangle _ _ _
        _ = dist y (l.pos t) + dist x y := by rw [dist_comm (l.pos t) y, dist_comm y x]
    linarith [l.hD5]

/-- The split-plane problem on the region `P` is the split problem of the
corridor board. -/
theorem isSplitOf_iff (l : Layout G E) (R B : Set V) (S₁ S₂ : Set E) :
    IsSplitOf l.P l.w l.g l.c l.r l.pos R B S₁ S₂ ↔ IsSplit l.board R B S₁ S₂ :=
  ⟨fun h => ⟨h.conn₁, h.conn₂, h.inside₁, h.inside₂, h.reach₁, h.reach₂, h.sep, h.clear₁,
      h.clear₂⟩,
    fun h => ⟨h.conn₁, h.conn₂, h.sub₁, h.sub₂, h.reach₁, h.reach₂, h.sep, h.clear₁, h.clear₂⟩⟩

/-- **A layout gives a reduction.** The region `P` of a layout of `G` has a
split for the terminal sets `R` and `B` if and only if `G` has two disjoint
connected subgraphs through `R` and `B`. Here the skeletons may be arbitrary
connected sets. -/
theorem split_iff [Finite V] (l : Layout G E) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplitOf l.P l.w l.g l.c l.r l.pos R B S₁ S₂) ↔ TwoDisjointConnected G R B := by
  rw [← split_iff_twoDisjointConnected l.board hR hB]
  exact exists₂_congr fun S₁ S₂ => l.isSplitOf_iff R B S₁ S₂

/-- The skeleton that the proof builds is a finite union of straight segments:
the centre lines of the edges it uses. -/
theorem isSegmentUnion_skel [Finite V] (l : Layout G E) (A : Set V) :
    IsSegmentUnion (skel l.board A) := by
  refine ⟨(fun v => (l.pos v, l.pos v)) '' A ∪
      (fun pq : V × V => (l.pos pq.1, l.pos pq.2)) ''
        {pq | pq.1 ∈ A ∧ pq.2 ∈ A ∧ G.Adj pq.1 pq.2},
    ((Set.toFinite A).image _).union ((Set.toFinite _).image _), ?_⟩
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨p, q, hp, hq, hpq, hx⟩)
    · exact ⟨(l.pos v, l.pos v), Or.inl ⟨v, hv, rfl⟩, left_mem_segment ℝ _ _⟩
    · exact ⟨(l.pos p, l.pos q), Or.inr ⟨(p, q), ⟨hp, hq, hpq⟩, rfl⟩, hx⟩
  · rintro ⟨ab, (⟨v, hv, rfl⟩ | ⟨pq, ⟨hp, hq, hpq⟩, rfl⟩), hx⟩
    · rw [segment_same] at hx
      exact Or.inl ⟨v, hv, mem_singleton_iff.mp hx⟩
    · exact Or.inr ⟨pq.1, pq.2, hp, hq, hpq, hx⟩

/-- The same with skeletons that are finite unions of straight segments, as in
the problem statement. So it makes no difference to the result whether
skeletons have to be made of segments or may be arbitrary connected sets. -/
theorem hasSplit_iff [Finite V] (l : Layout G E) {R B : Set V} (hR : R.Nonempty)
    (hB : B.Nonempty) :
    HasSplit l.P l.w l.g l.c l.r l.pos R B ↔ TwoDisjointConnected G R B := by
  constructor
  · rintro ⟨S₁, S₂, h, _, _⟩
    exact (l.split_iff hR hB).mp ⟨S₁, S₂, h⟩
  · intro h
    obtain ⟨R', B', hs⟩ := exists_skel_split l.board h
    exact ⟨_, _, (l.isSplitOf_iff R B _ _).mpr hs, l.isSegmentUnion_skel R',
      l.isSegmentUnion_skel B'⟩

end Layout

end SplitPlane

#print axioms SplitPlane.Layout.split_iff
#print axioms SplitPlane.Layout.hasSplit_iff
