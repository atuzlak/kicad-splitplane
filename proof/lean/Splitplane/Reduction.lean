import Mathlib

/-!
# Split-plane with two nets and two disjoint connected subgraphs

This file checks the logical core of the reduction from the graph problem
*2-Disjoint Connected Subgraphs* to the split-plane problem with two nets.

* `TwoDisjointConnected G R B` is the graph problem: are there disjoint vertex
  sets `R' ⊇ R` and `B' ⊇ B` that each induce a connected subgraph of `G`?
* `Board G X` is a "corridor board" for the graph `G` in a metric space `X`: one
  small room per vertex, one corridor piece per edge, a centre line per edge, and
  the distances that the construction guarantees.
* `IsSplit bd R B S₁ S₂` says that the skeletons `S₁`, `S₂` are a valid split of the
  board `bd` for the terminal sets `R` (net 1) and `B` (net 2).

Main result, `split_iff_twoDisjointConnected`:

  a corridor board has a split  ↔  the graph has two disjoint connected subgraphs.

Not in this file: boards in the plane. `Splitplane.Layout` builds a board from a
drawing, a region and one cell per edge, and `Splitplane.Grid` and
`Splitplane.GridFine` do this for graphs drawn on the square grid.
-/

open Set

namespace SplitPlane

variable {V : Type*} {X : Type*} [MetricSpace X]

/-! ## The graph problem -/

/-- `A` induces a connected subgraph of `G`: it is non-empty and any two of its
vertices are joined by a walk of `G` that stays inside `A`. -/
def ConnIn (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ ∀ u ∈ A, ∀ v ∈ A,
    Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ A ∧ b ∈ A) u v

/-- `ConnIn` is the usual notion: the subgraph of `G` induced by `A` is connected. -/
theorem connIn_iff_induce_connected (G : SimpleGraph V) (A : Set V) :
    ConnIn G A ↔ (G.induce A).Connected := by
  constructor
  · rintro ⟨⟨r, hr⟩, hconn⟩
    have : Nonempty A := ⟨⟨r, hr⟩⟩
    refine ⟨fun u v => ?_⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ b, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ A ∧ b ∈ A) u.1 b →
        ∀ hb : b ∈ A, Relation.ReflTransGen (G.induce A).Adj u ⟨b, hb⟩ := by
      intro b hb
      induction hb with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        intro hc
        exact (ih hbc.2.1).tail (show (G.induce A).Adj ⟨_, hbc.2.1⟩ ⟨_, hc⟩ from hbc.1)
    exact key v.1 (hconn u.1 u.2 v.1 v.2) v.2
  · intro h
    obtain ⟨⟨r, hr⟩⟩ := h.nonempty
    refine ⟨⟨r, hr⟩, fun u hu v hv => ?_⟩
    have hreach := (SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (h.preconnected ⟨u, hu⟩ ⟨v, hv⟩)
    have key : ∀ b : A, Relation.ReflTransGen (G.induce A).Adj ⟨u, hu⟩ b →
        Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ A ∧ b ∈ A) u b.1 := by
      intro b hb
      induction hb with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact ih.tail ⟨hbc, b.2, c.2⟩
    exact key ⟨v, hv⟩ hreach

/-- 2-Disjoint Connected Subgraphs: disjoint supersets of `R` and `B` that each
induce a connected subgraph. -/
def TwoDisjointConnected (G : SimpleGraph V) (R B : Set V) : Prop :=
  ∃ R' B' : Set V, R ⊆ R' ∧ B ⊆ B' ∧ Disjoint R' B' ∧ ConnIn G R' ∧ ConnIn G B'

/-! ## The geometric side -/

/-- A corridor board for the graph `G`.

`allowed` is the set of points where a skeleton may lie (the board shrunk by half
the width). Every vertex `v` has a closed `room v`, a `pad v` inside it and a
`center v` on the pad. Every edge `u v` has a closed corridor `piece u v` and a
connected centre `line u v` through the centres of its two rooms. The remaining
fields are the facts about distances and incidences that the construction gives. -/
structure Board (G : SimpleGraph V) (X : Type*) [MetricSpace X] where
  /-- minimum width -/
  w : ℝ
  /-- gap between the zones of different nets -/
  g : ℝ
  /-- clearance between a zone and a pad of the other net -/
  c : ℝ
  allowed : Set X
  pad : V → Set X
  room : V → Set X
  piece : V → V → Set X
  center : V → X
  line : V → V → Set X
  room_closed : ∀ v, IsClosed (room v)
  piece_closed : ∀ u v, IsClosed (piece u v)
  /-- every allowed point is in a room or in the corridor piece of an edge -/
  cover : ∀ x ∈ allowed, (∃ v, x ∈ room v) ∨ ∃ u v, G.Adj u v ∧ x ∈ piece u v
  /-- a room is too small for two nets -/
  room_small : ∀ v, ∀ x ∈ room v, ∀ y ∈ room v, dist x y < w + g
  room_disjoint : ∀ u v, u ≠ v → Disjoint (room u) (room v)
  /-- a corridor piece touches only the rooms of its two ends -/
  piece_room : ∀ u v t, G.Adj u v → (piece u v ∩ room t).Nonempty → t = u ∨ t = v
  /-- corridor pieces of different edges do not meet -/
  piece_disjoint : ∀ u v u' v', G.Adj u v → G.Adj u' v' →
    (piece u v ∩ piece u' v').Nonempty → (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')
  pad_room : ∀ v, pad v ⊆ room v
  center_pad : ∀ v, center v ∈ pad v
  center_allowed : ∀ v, center v ∈ allowed
  line_conn : ∀ u v, G.Adj u v → IsPreconnected (line u v)
  line_left : ∀ u v, G.Adj u v → center u ∈ line u v
  line_right : ∀ u v, G.Adj u v → center v ∈ line u v
  line_allowed : ∀ u v, G.Adj u v → line u v ⊆ allowed
  /-- centres of different vertices are far apart -/
  sep_cc : ∀ u v, u ≠ v → w + g ≤ dist (center u) (center v)
  /-- a centre is far from the centre line of an edge it is not an end of -/
  sep_cl : ∀ t u v, G.Adj u v → t ≠ u → t ≠ v → ∀ y ∈ line u v, w + g ≤ dist (center t) y
  /-- centre lines of two edges without a common end are far apart -/
  sep_ll : ∀ u v u' v', G.Adj u v → G.Adj u' v' → u ≠ u' → u ≠ v' → v ≠ u' → v ≠ v' →
    ∀ x ∈ line u v, ∀ y ∈ line u' v', w + g ≤ dist x y
  /-- a centre keeps the clearance from the pad of every other vertex -/
  clear_c : ∀ t v, t ≠ v → ∀ y ∈ pad t, w / 2 + c ≤ dist (center v) y
  /-- a centre line keeps the clearance from the pad of every vertex that is not one of its ends -/
  clear_l : ∀ t u v, G.Adj u v → t ≠ u → t ≠ v →
    ∀ x ∈ line u v, ∀ y ∈ pad t, w / 2 + c ≤ dist x y

/-- `S₁`, `S₂` are a valid split of the board for the terminals `R` (net 1) and
`B` (net 2): connected skeletons in the allowed region that reach their own
pads, keep `w + g` from each other and `w / 2 + c` from the pads of the other net. -/
structure IsSplit {G : SimpleGraph V} (bd : Board G X) (R B : Set V) (S₁ S₂ : Set X) :
    Prop where
  conn₁ : IsConnected S₁
  conn₂ : IsConnected S₂
  sub₁ : S₁ ⊆ bd.allowed
  sub₂ : S₂ ⊆ bd.allowed
  reach₁ : ∀ v ∈ R, (S₁ ∩ bd.pad v).Nonempty
  reach₂ : ∀ v ∈ B, (S₂ ∩ bd.pad v).Nonempty
  sep : ∀ x ∈ S₁, ∀ y ∈ S₂, bd.w + bd.g ≤ dist x y
  clear₁ : ∀ x ∈ S₁, ∀ v ∈ B, ∀ y ∈ bd.pad v, bd.w / 2 + bd.c ≤ dist x y
  clear₂ : ∀ x ∈ S₂, ∀ v ∈ R, ∀ y ∈ bd.pad v, bd.w / 2 + bd.c ≤ dist x y

/-! ## From a split to the graph -/

/-- A connected skeleton that meets the rooms of `u` and `v` gives a walk from `u`
to `v` through vertices whose rooms it meets. -/
theorem reach_of_preconnected [Finite V] {G : SimpleGraph V} (bd : Board G X) {S : Set X}
    (hS : IsPreconnected S) (hsub : S ⊆ bd.allowed) {u v : V}
    (hu : (S ∩ bd.room u).Nonempty) (hv : (S ∩ bd.room v).Nonempty) :
    Relation.ReflTransGen
      (fun a b => G.Adj a b ∧ (S ∩ bd.room a).Nonempty ∧ (S ∩ bd.room b).Nonempty) u v := by
  classical
  -- `A`: the vertices that can be reached from `u`
  let rel : V → V → Prop :=
    fun a b => G.Adj a b ∧ (S ∩ bd.room a).Nonempty ∧ (S ∩ bd.room b).Nonempty
  let A : Set V := {a | Relation.ReflTransGen rel u a}
  have hAne : ∀ a ∈ A, (S ∩ bd.room a).Nonempty := by
    intro a ha
    rcases Relation.ReflTransGen.cases_tail ha with h | ⟨b, _, hb⟩
    · rw [h]; exact hu
    · exact hb.2.2
  -- two closed sets: rooms and pieces on the side of `A`, and all the others
  let P₁ : Set (V × V) := {pq | G.Adj pq.1 pq.2 ∧ (pq.1 ∈ A ∨ pq.2 ∈ A)}
  let P₂ : Set (V × V) := {pq | G.Adj pq.1 pq.2 ∧ pq.1 ∉ A ∧ pq.2 ∉ A}
  let F₁ : Set X := (⋃ a ∈ A, bd.room a) ∪ ⋃ pq ∈ P₁, bd.piece pq.1 pq.2
  let F₂ : Set X := (⋃ a ∈ Aᶜ, bd.room a) ∪ ⋃ pq ∈ P₂, bd.piece pq.1 pq.2
  have hF₁ : IsClosed F₁ :=
    ((Set.toFinite A).isClosed_biUnion fun a _ => bd.room_closed a).union
      ((Set.toFinite P₁).isClosed_biUnion fun pq _ => bd.piece_closed pq.1 pq.2)
  have hF₂ : IsClosed F₂ :=
    ((Set.toFinite Aᶜ).isClosed_biUnion fun a _ => bd.room_closed a).union
      ((Set.toFinite P₂).isClosed_biUnion fun pq _ => bd.piece_closed pq.1 pq.2)
  have hcov : S ⊆ F₁ ∪ F₂ := by
    intro x hx
    rcases bd.cover x (hsub hx) with ⟨a, ha⟩ | ⟨p, q, hpq, hx'⟩
    · by_cases haA : a ∈ A
      · exact Or.inl (Or.inl (Set.mem_biUnion haA ha))
      · exact Or.inr (Or.inl (Set.mem_biUnion (show a ∈ Aᶜ from haA) ha))
    · by_cases h : p ∈ A ∨ q ∈ A
      · exact Or.inl (Or.inr (Set.mem_biUnion (show (p, q) ∈ P₁ from ⟨hpq, h⟩) hx'))
      · have h' : p ∉ A ∧ q ∉ A := not_or.mp h
        exact Or.inr (Or.inr (Set.mem_biUnion (show (p, q) ∈ P₂ from ⟨hpq, h'⟩) hx'))
  have hne₁ : (S ∩ F₁).Nonempty := by
    obtain ⟨x, hxS, hxu⟩ := hu
    exact ⟨x, hxS, Or.inl (Set.mem_biUnion (show u ∈ A from Relation.ReflTransGen.refl) hxu)⟩
  -- no point of the skeleton lies in both
  have hdisj : ¬ (S ∩ (F₁ ∩ F₂)).Nonempty := by
    rintro ⟨x, hxS, hx₁, hx₂⟩
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · -- a room on each side
      obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨a', ha'A, hxa'⟩ := Set.mem_iUnion₂.mp hx₂
      have hne : a ≠ a' := by
        rintro rfl
        exact ha'A haA
      exact Set.disjoint_left.mp (bd.room_disjoint a a' hne) hxa hxa'
    · -- a room of `A` and a piece with no end in `A`
      obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨⟨p, q⟩, ⟨hpq, hp, hq⟩, hxp⟩ := Set.mem_iUnion₂.mp hx₂
      rcases bd.piece_room p q a hpq ⟨x, hxp, hxa⟩ with rfl | rfl
      · exact hp haA
      · exact hq haA
    · -- a piece with an end in `A` and a room outside `A`
      obtain ⟨⟨p, q⟩, ⟨hpq, hpA⟩, hxp⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨a', ha'A, hxa'⟩ := Set.mem_iUnion₂.mp hx₂
      have ha'S : (S ∩ bd.room a').Nonempty := ⟨x, hxS, hxa'⟩
      rcases bd.piece_room p q a' hpq ⟨x, hxp, hxa'⟩ with rfl | rfl
      · rcases hpA with hp | hq
        · exact ha'A hp
        · exact ha'A (Relation.ReflTransGen.tail hq ⟨hpq.symm, hAne q hq, ha'S⟩)
      · rcases hpA with hp | hq
        · exact ha'A (Relation.ReflTransGen.tail hp ⟨hpq, hAne p hp, ha'S⟩)
        · exact ha'A hq
    · -- two pieces: they would be the same edge
      obtain ⟨⟨p, q⟩, ⟨hpq, hpA⟩, hxp⟩ := Set.mem_iUnion₂.mp hx₁
      obtain ⟨⟨p', q'⟩, ⟨hpq', hp', hq'⟩, hxp'⟩ := Set.mem_iUnion₂.mp hx₂
      rcases bd.piece_disjoint p q p' q' hpq hpq' ⟨x, hxp, hxp'⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hpA with hp | hq
        · exact hp' hp
        · exact hq' hq
      · rcases hpA with hp | hq
        · exact hq' hp
        · exact hp' hq
  -- so, being connected, the skeleton lies on the side of `A` only
  have hF₂ne : ¬ (S ∩ F₂).Nonempty := fun h =>
    hdisj (isPreconnected_closed_iff.mp hS F₁ F₂ hF₁ hF₂ hcov hne₁ h)
  by_contra hvA
  obtain ⟨y, hyS, hyv⟩ := hv
  exact hF₂ne ⟨y, hyS, Or.inl (Set.mem_biUnion (show v ∈ Aᶜ from hvA) hyv)⟩

/-- A split of a corridor board gives two disjoint connected subgraphs: the
vertices whose rooms the two skeletons meet. -/
theorem twoDisjointConnected_of_split [Finite V] {G : SimpleGraph V} (bd : Board G X)
    {R B : Set V} (hR : R.Nonempty) (hB : B.Nonempty) {S₁ S₂ : Set X}
    (h : IsSplit bd R B S₁ S₂) : TwoDisjointConnected G R B := by
  refine ⟨{v | (S₁ ∩ bd.room v).Nonempty}, {v | (S₂ ∩ bd.room v).Nonempty}, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx₁, hx₂⟩ := h.reach₁ v hv
    exact ⟨x, hx₁, bd.pad_room v hx₂⟩
  · intro v hv
    obtain ⟨x, hx₁, hx₂⟩ := h.reach₂ v hv
    exact ⟨x, hx₁, bd.pad_room v hx₂⟩
  · rw [Set.disjoint_left]
    rintro v ⟨x, hxS, hxv⟩ ⟨y, hyS, hyv⟩
    have h1 := bd.room_small v x hxv y hyv
    have h2 := h.sep x hxS y hyS
    linarith
  · refine ⟨?_, fun u hu v hv => reach_of_preconnected bd h.conn₁.isPreconnected h.sub₁ hu hv⟩
    obtain ⟨r, hr⟩ := hR
    obtain ⟨x, hx₁, hx₂⟩ := h.reach₁ r hr
    exact ⟨r, x, hx₁, bd.pad_room r hx₂⟩
  · refine ⟨?_, fun u hu v hv => reach_of_preconnected bd h.conn₂.isPreconnected h.sub₂ hu hv⟩
    obtain ⟨b, hb⟩ := hB
    obtain ⟨x, hx₁, hx₂⟩ := h.reach₂ b hb
    exact ⟨b, x, hx₁, bd.pad_room b hx₂⟩

/-! ## From the graph to a split -/

/-- The skeleton of a vertex set: the centres of its vertices and the centre
lines of the edges between them. -/
def skel {G : SimpleGraph V} (bd : Board G X) (A : Set V) : Set X :=
  {x | (∃ v ∈ A, x = bd.center v) ∨ ∃ p q, p ∈ A ∧ q ∈ A ∧ G.Adj p q ∧ x ∈ bd.line p q}

theorem skel_allowed {G : SimpleGraph V} (bd : Board G X) (A : Set V) :
    skel bd A ⊆ bd.allowed := by
  rintro x (⟨v, _, rfl⟩ | ⟨p, q, _, _, hpq, hx⟩)
  · exact bd.center_allowed v
  · exact bd.line_allowed p q hpq hx

/-- The skeleton of a connected vertex set is connected. -/
theorem skel_connected {G : SimpleGraph V} (bd : Board G X) {A : Set V} (hA : ConnIn G A) :
    IsConnected (skel bd A) := by
  obtain ⟨⟨r, hr⟩, hconn⟩ := hA
  have hcenter : ∀ v ∈ A, bd.center v ∈ skel bd A := fun v hv => Or.inl ⟨v, hv, rfl⟩
  have hline : ∀ p q, p ∈ A → q ∈ A → G.Adj p q → bd.line p q ⊆ skel bd A :=
    fun p q hp hq hpq x hx => Or.inr ⟨p, q, hp, hq, hpq, hx⟩
  -- the centre of every vertex reached from `r` is joined to the centre of `r`
  have key : ∀ v, Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ A ∧ b ∈ A) r v →
      ∃ t, t ⊆ skel bd A ∧ bd.center r ∈ t ∧ bd.center v ∈ t ∧ IsPreconnected t := by
    intro v hv
    induction hv with
    | refl =>
      exact ⟨{bd.center r}, Set.singleton_subset_iff.mpr (hcenter r hr), rfl, rfl,
        isPreconnected_singleton⟩
    | tail _ hbc ih =>
      obtain ⟨t, ht, hrt, hbt, hpt⟩ := ih
      obtain ⟨hadj, hb, hc⟩ := hbc
      exact ⟨t ∪ bd.line _ _, Set.union_subset ht (hline _ _ hb hc hadj), Or.inl hrt,
        Or.inr (bd.line_right _ _ hadj),
        IsPreconnected.union (bd.center _) hbt (bd.line_left _ _ hadj) hpt
          (bd.line_conn _ _ hadj)⟩
  refine ⟨⟨bd.center r, hcenter r hr⟩, isPreconnected_of_forall (bd.center r) ?_⟩
  rintro y (⟨v, hv, rfl⟩ | ⟨p, q, hp, hq, hpq, hy⟩)
  · obtain ⟨t, ht, hrt, hvt, hpt⟩ := key v (hconn r hr v hv)
    exact ⟨t, ht, hrt, hvt, hpt⟩
  · obtain ⟨t, ht, hrt, hpt', hpre⟩ := key p (hconn r hr p hp)
    exact ⟨t ∪ bd.line p q, Set.union_subset ht (hline p q hp hq hpq), Or.inl hrt, Or.inr hy,
      IsPreconnected.union (bd.center p) hpt' (bd.line_left p q hpq) hpre
        (bd.line_conn p q hpq)⟩

/-- Two disjoint connected subgraphs give a split of the corridor board: the
skeletons of the two vertex sets. -/
theorem exists_skel_split {G : SimpleGraph V} (bd : Board G X) {R B : Set V}
    (h : TwoDisjointConnected G R B) :
    ∃ R' B' : Set V, IsSplit bd R B (skel bd R') (skel bd B') := by
  obtain ⟨R', B', hRR', hBB', hdisj, hcR, hcB⟩ := h
  have hne : ∀ a ∈ R', ∀ b ∈ B', a ≠ b := by
    rintro a ha b hb rfl
    exact Set.disjoint_left.mp hdisj ha hb
  refine ⟨R', B', ?_⟩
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

theorem split_of_twoDisjointConnected {G : SimpleGraph V} (bd : Board G X) {R B : Set V}
    (h : TwoDisjointConnected G R B) : ∃ S₁ S₂, IsSplit bd R B S₁ S₂ := by
  obtain ⟨R', B', hs⟩ := exists_skel_split bd h
  exact ⟨_, _, hs⟩

/-! ## The equivalence -/

/-- **Main result.** A corridor board for `G` has a split for the terminal sets
`R` and `B` if and only if `G` has two disjoint connected subgraphs through `R`
and `B`. -/
theorem split_iff_twoDisjointConnected [Finite V] {G : SimpleGraph V} (bd : Board G X)
    {R B : Set V} (hR : R.Nonempty) (hB : B.Nonempty) :
    (∃ S₁ S₂, IsSplit bd R B S₁ S₂) ↔ TwoDisjointConnected G R B :=
  ⟨fun ⟨_, _, h⟩ => twoDisjointConnected_of_split bd hR hB h,
    split_of_twoDisjointConnected bd⟩

/-! ## The properties of a board can be met

A sanity check that the fields of `Board` do not contradict each other: the graph
with two vertices and one edge, drawn on the real line. Vertex `false` has the
room `[0, 1]`, vertex `true` the room `[9, 10]`, the corridor between them is
`[1, 9]`, and the width and the gap are both `1`. -/

/-- Left end of the room of a vertex in the example. -/
noncomputable def exPos (v : Bool) : ℝ := if v then 9 else 0

/-- The example board: one edge on the real line. -/
noncomputable def exampleBoard : Board (⊤ : SimpleGraph Bool) ℝ where
  w := 1
  g := 1
  c := 0
  allowed := Set.Icc 0 10
  pad := fun v => {exPos v + 1 / 2}
  room := fun v => Set.Icc (exPos v) (exPos v + 1)
  piece := fun _ _ => Set.Icc 1 9
  center := fun v => exPos v + 1 / 2
  line := fun _ _ => Set.Icc (1 / 2) (19 / 2)
  room_closed := fun _ => isClosed_Icc
  piece_closed := fun _ _ => isClosed_Icc
  cover := by
    intro x hx
    by_cases h1 : x ≤ 1
    · exact Or.inl ⟨false, by simp [exPos, hx.1, h1]⟩
    · by_cases h9 : 9 ≤ x
      · exact Or.inl ⟨true, by
          simp only [exPos, ite_true, Set.mem_Icc]
          exact ⟨h9, by linarith [hx.2]⟩⟩
      · exact Or.inr ⟨false, true, by simp, by
          simp only [Set.mem_Icc]
          exact ⟨by linarith, by linarith⟩⟩
  room_small := by
    intro v x hx y hy
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  room_disjoint := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hx hy
    cases u <;> cases v <;> simp [exPos] at huv hx hy <;> linarith [hx.1, hx.2, hy.1, hy.2]
  piece_room := by
    intro u v t huv _
    cases u <;> cases v <;> cases t <;> simp at huv ⊢
  piece_disjoint := by
    intro u v u' v' huv huv' _
    cases u <;> cases v <;> cases u' <;> cases v' <;> simp at huv huv' ⊢
  pad_room := by
    intro v x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by linarith, by linarith⟩
  center_pad := fun _ => rfl
  center_allowed := by
    intro v
    cases v <;> simp [exPos] <;> norm_num
  line_conn := fun _ _ _ => isPreconnected_Icc
  line_left := by
    intro u v _
    cases u <;> simp [exPos] <;> norm_num
  line_right := by
    intro u v _
    cases v <;> simp [exPos] <;> norm_num
  line_allowed := fun _ _ _ => Set.Icc_subset_Icc (by norm_num) (by norm_num)
  sep_cc := by
    intro u v huv
    cases u <;> cases v <;> simp [exPos] at huv ⊢ <;> norm_num
  sep_cl := by
    intro t u v huv htu htv
    cases t <;> cases u <;> cases v <;> simp at huv htu htv
  sep_ll := by
    intro u v u' v' huv huv' h1 h2 h3 h4
    cases u <;> cases v <;> cases u' <;> cases v' <;> simp at huv huv' h1 h2 h3 h4
  clear_c := by
    intro t v htv y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    cases t <;> cases v <;> simp [exPos] at htv ⊢ <;> norm_num
  clear_l := by
    intro t u v huv htu htv
    cases t <;> cases u <;> cases v <;> simp at huv htu htv

/-- The main result applied to the example board: with `false` a terminal of
net 1 and `true` a terminal of net 2 there is a split, because the two single
vertices are disjoint connected subgraphs. -/
theorem exampleBoard_split :
    ∃ S₁ S₂, IsSplit exampleBoard {false} {true} S₁ S₂ := by
  refine (split_iff_twoDisjointConnected exampleBoard ⟨false, rfl⟩ ⟨true, rfl⟩).mpr ?_
  refine ⟨{false}, {true}, subset_rfl, subset_rfl, by simp, ?_, ?_⟩
  · refine ⟨⟨false, rfl⟩, ?_⟩
    rintro u rfl v rfl
    exact Relation.ReflTransGen.refl
  · refine ⟨⟨true, rfl⟩, ?_⟩
    rintro u rfl v rfl
    exact Relation.ReflTransGen.refl

end SplitPlane

#print axioms SplitPlane.split_iff_twoDisjointConnected
#print axioms SplitPlane.connIn_iff_induce_connected
#print axioms SplitPlane.exampleBoard_split
