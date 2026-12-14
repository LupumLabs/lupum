import Lupum.Order.Checkpoint
import Mathlib.Order.Preorder.Finite

/-!
# Critical roots of a maximal refusal

, Theorem 2, criterion (3.1). A minimal forbidden edge can be inserted
alone. Any new plan then splits at that edge into two paths in the original
graph. Conversely, on a finite chain, every proper legal extension admits
some minimal forbidden edge.
-/

namespace Lupum.Order.Checkpoint

variable {α : Type} [LinearOrder α]

/-- No proper legal shortening of this forbidden edge is forbidden. -/
structure MinimalForbidden (ordinary : α → Prop) (G : α → α → Prop) (s t : α) : Prop where
  lt : s < t
  forbidden : ¬ G s t
  minimal : ∀ ⦃i j⦄, i < j → Covers ordinary i j s t → ¬ G i j → i = s ∧ j = t

/-- A prefix and a suffix in the old graph leave room for the edge `(s,t)`. -/
def Critical (G : α → α → Prop) (x y : α) (b : ℕ) (s t : α) : Prop :=
  ∃ p q, Path G x s p ∧ Path G t y q ∧ p + 1 + q ≤ b

/-- Compare legal graphs only on increasing pairs. -/
structure MaximalRefusal (ordinary : α → Prop) (G : α → α → Prop)
    (x y : α) (b : ℕ) : Prop where
  legal : Legal ordinary G
  refuses : Refuses G x y b
  maximal : ∀ H, Legal ordinary H → Refuses H x y b →
    (∀ i j, i < j → G i j → H i j) → ∀ i j, i < j → H i j → G i j

/-- Add exactly one pair, leaving the other edge decisions unchanged. -/
def insertEdge (G : α → α → Prop) (s t i j : α) : Prop :=
  G i j ∨ i = s ∧ j = t

variable {ordinary : α → Prop} {G H : α → α → Prop} {x y s t i j : α} {b k : ℕ}

/-- The budget inequality excludes the unreachable sentinel on both sides. -/
theorem critical_iff_distance :
    Critical G x y b s t ↔ distance G x b s + 1 + distance G t b y ≤ b := by
  constructor
  · rintro ⟨p, q, pre, post, len⟩
    have := distance_le (b := b) (.inr pre)
    have := distance_le (b := b) (.inr post)
    omega
  · intro len
    rcases distance_spec G x b s with sentinel | pre
    · omega
    rcases distance_spec G t b y with sentinel | post
    · omega
    exact ⟨_, _, pre, post, len⟩

theorem MinimalForbidden.legal_insertEdge (root : MinimalForbidden ordinary G s t)
    (legal : Legal ordinary G) : Legal ordinary (insertEdge G s t) := by
  intro u v a c lt cov edge
  rcases edge with old | ⟨rfl, rfl⟩
  · exact Or.inl (legal lt cov old)
  · by_cases h : G u v
    · exact Or.inl h
    · exact Or.inr (root.minimal lt cov h)

/-- A strictly increasing path visits the inserted edge at most once. -/
theorem Path.split_insertEdge (path : Path (insertEdge G s t) x y k) :
    Path G x y k ∨ ∃ p q, Path G x s p ∧ Path G t y q ∧ p + 1 + q = k := by
  induction path with
  | nil a => exact Or.inl (.nil a)
  | @cons a c z n lt edge tail ih =>
    rcases edge with old | ⟨rfl, rfl⟩
    · rcases ih with rest | ⟨p, q, pre, post, len⟩
      · exact Or.inl (.cons lt old rest)
      · exact Or.inr ⟨p + 1, q, .cons lt old pre, post, by omega⟩
    · rcases ih with rest | ⟨p, q, pre, _, _⟩
      · exact Or.inr ⟨0, n, .nil a, rest, by omega⟩
      · exact absurd pre.le (not_le.mpr lt)

/-- Every extension admitting a critical increasing pair permits a short plan. -/
theorem Critical.not_refuses (h : Critical G x y b s t) (lt : s < t)
    (sub : ∀ i j, i < j → G i j → H i j) (edge : H s t) : ¬ Refuses H x y b := by
  obtain ⟨p, q, pre, post, len⟩ := h
  exact fun refuse => refuse (p + (q + 1)) (by omega)
    ((pre.mono sub).append (.cons lt edge (post.mono sub)))

/-- In a refusing graph, inserting one increasing pair succeeds exactly when it is critical. -/
theorem critical_iff_not_refuses_insertEdge (refuse : Refuses G x y b) (lt : s < t) :
    Critical G x y b s t ↔ ¬ Refuses (insertEdge G s t) x y b := by
  refine ⟨fun h => h.not_refuses lt (fun _ _ _ e => Or.inl e) (Or.inr ⟨rfl, rfl⟩), ?_⟩
  intro succeeds
  by_contra no
  apply succeeds
  intro k len path
  rcases path.split_insertEdge with old | ⟨p, q, pre, post, eq⟩
  · exact refuse k len old
  · exact no ⟨p, q, pre, post, eq.le.trans len⟩

/-- The forward implication needs no finiteness assumption. -/
theorem MaximalRefusal.critical (h : MaximalRefusal ordinary G x y b)
    (root : MinimalForbidden ordinary G s t) : Critical G x y b s t := by
  apply (critical_iff_not_refuses_insertEdge h.refuses root.lt).mpr
  intro still
  exact root.forbidden (h.maximal _ (root.legal_insertEdge h.legal) still
    (fun _ _ _ edge => Or.inl edge) s t root.lt (Or.inr ⟨rfl, rfl⟩))

/-- Choose the latest possible start of a forbidden shortening, then its earliest end. -/
theorem exists_minimalForbidden [Finite α] (ordinary : α → Prop) (lt : i < j)
    (forbidden : ¬ G i j) :
    ∃ s t, MinimalForbidden ordinary G s t ∧ Covers ordinary s t i j := by
  let bad (u v : α) := u < v ∧ Covers ordinary u v i j ∧ ¬ G u v
  let starts : Set α := {u | ∃ v, bad u v}
  obtain ⟨s, ⟨v, hv⟩, last⟩ := starts.toFinite.exists_maximal
    ⟨i, j, lt, Covers.refl ordinary i j, forbidden⟩
  obtain ⟨t, ⟨st, cov, reject⟩, first⟩ :=
    (Set.toFinite {t | bad s t}).exists_minimal ⟨v, hv⟩
  refine ⟨s, t, ⟨st, reject, ?_⟩, cov⟩
  intro u w uw sub fail
  have huw : bad u w := ⟨uw, sub.trans cov, fail⟩
  have su : s ≤ u := sub.1.elim (fun e => e.le) (fun h => h.1.le)
  have us : u = s := le_antisymm (last ⟨w, huw⟩ su) su
  subst u
  have wt : w ≤ t := sub.2.elim (fun e => e.ge) (fun h => h.1.le)
  exact ⟨rfl, le_antisymm wt (first huw wt)⟩

/-- Maximal legal refusal is equivalent to having a private plan at every root. -/
theorem maximalRefusal_iff_critical [Finite α] :
    MaximalRefusal ordinary G x y b ↔ Legal ordinary G ∧ Refuses G x y b ∧
      ∀ ⦃s t⦄, MinimalForbidden ordinary G s t → Critical G x y b s t := by
  constructor
  · exact fun h => ⟨h.legal, h.refuses, fun _ _ root => h.critical root⟩
  · rintro ⟨legal, refuse, critical⟩
    refine ⟨legal, refuse, ?_⟩
    intro H valid still sub i j lt edge
    by_contra fail
    obtain ⟨s, t, root, cov⟩ := exists_minimalForbidden ordinary lt fail
    exact (critical root).not_refuses root.lt sub (valid root.lt cov edge) still

/-- Criterion (3.1) with both shortest lengths capped at `b + 1`. -/
theorem maximalRefusal_iff_distance [Finite α] :
    MaximalRefusal ordinary G x y b ↔ Legal ordinary G ∧ Refuses G x y b ∧
      ∀ ⦃s t⦄, MinimalForbidden ordinary G s t →
        distance G x b s + 1 + distance G t b y ≤ b := by
  simp only [maximalRefusal_iff_critical, critical_iff_distance]

/-- In a maximal refusal every rejected block contains a jump of at least
two levels, even if its own endpoints differ by less. -/
theorem MaximalRefusal.saturated (h : MaximalRefusal ordinary G x y b) (lt : i < j) :
    G i j ↔ saturation ordinary (distance G x b) i j := by
  refine ⟨saturation_greatest h.legal (distance_compatible G x b), h.maximal _ (saturation_legal ..) ?_
    (fun _ _ _ => saturation_greatest h.legal (distance_compatible G x b)) i j lt⟩
  rw [refuses_iff_distance, distance_saturation h.legal]
  exact refuses_iff_distance.mp h.refuses

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.MinimalForbidden' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MinimalForbidden

/-- info: 'Lupum.Order.Checkpoint.Critical' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Critical

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal

/-- info: 'Lupum.Order.Checkpoint.insertEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.insertEdge

/-- info: 'Lupum.Order.Checkpoint.critical_iff_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.critical_iff_distance

/-- info: 'Lupum.Order.Checkpoint.MinimalForbidden.legal_insertEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MinimalForbidden.legal_insertEdge

/-- info: 'Lupum.Order.Checkpoint.Path.split_insertEdge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Path.split_insertEdge

/-- info: 'Lupum.Order.Checkpoint.Critical.not_refuses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Critical.not_refuses

/-- info: 'Lupum.Order.Checkpoint.critical_iff_not_refuses_insertEdge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.critical_iff_not_refuses_insertEdge

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.critical

/-- info: 'Lupum.Order.Checkpoint.exists_minimalForbidden' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.exists_minimalForbidden

/-- info: 'Lupum.Order.Checkpoint.maximalRefusal_iff_critical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.maximalRefusal_iff_critical

/-- info: 'Lupum.Order.Checkpoint.maximalRefusal_iff_distance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.maximalRefusal_iff_distance

/-- info: 'Lupum.Order.Checkpoint.MaximalRefusal.saturated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.MaximalRefusal.saturated
