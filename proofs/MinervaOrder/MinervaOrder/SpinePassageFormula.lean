import MinervaOrder.SpineObservationFormula

/-!
# Exact inverse images of passage observations

The handoff diamond becomes a terminal-value predicate whose receiver meaning
is fixed by the supplied graph and observer. Source terminals are never
composite terminals.
-/

namespace MinervaOrder.Spine.Passage

open ObservationFormula

variable {S A R B O P Q V : Type*}

def downstreamFormula (o : O) :
    ObservationFormula (Label A B) (P ⊕ (O × Q)) (Option (O × V)) →
      ObservationFormula B Q V
  | .tt => .tt
  | .state predicate => .state (fun q => predicate (.inr (o, q)))
  | .completed predicate => .completed (fun v => predicate (some (o, v)))
  | .neg φ => .neg (downstreamFormula o φ)
  | .and φ ψ => .and (downstreamFormula o φ) (downstreamFormula o ψ)
  | .dia (.upstream _) _ => .ff
  | .dia .handoff _ => .ff
  | .dia (.downstream b) φ => .dia b (downstreamFormula o φ)

variable {T : LTS S A} {U : LTS R B} {up : Observation S P O}
  {down : Observation R Q V} {receive : O → R}

theorem downstream_formula_sat (o : O) (r : R)
    (φ : ObservationFormula (Label A B) (P ⊕ (O × Q)) (Option (O × V))) :
    ObservationFormula.Sat (system T U up.result receive) (observation up down)
      (.downstream o r) φ ↔ ObservationFormula.Sat U down r (downstreamFormula o φ) := by
  induction φ generalizing r with
  | tt => exact Iff.rfl
  | state => exact Iff.rfl
  | completed predicate =>
    exact and_congr (downstream_terminal_iff o r) Iff.rfl
  | neg φ ih => exact not_congr (ih r)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ r) (ihψ r)
  | dia a φ ih =>
    cases a with
    | upstream a =>
      constructor
      · rintro ⟨_, h, _⟩; cases h
      · intro h; exact False.elim (h trivial)
    | handoff =>
      constructor
      · rintro ⟨_, h, _⟩; cases h
      · intro h; exact False.elim (h trivial)
    | downstream b =>
      constructor
      · rintro ⟨_, h, hp⟩
        cases h with
        | downstream hs => exact ⟨_, hs, (ih _).mp hp⟩
      · rintro ⟨r', hr, hp⟩
        exact ⟨.downstream o r', .downstream hr, (ih r').mpr hp⟩

def upstreamFormula (U : LTS R B) (down : Observation R Q V) (receive : O → R) :
    ObservationFormula (Label A B) (P ⊕ (O × Q)) (Option (O × V)) →
      ObservationFormula A P O
  | .tt => .tt
  | .state predicate => .state (fun p => predicate (.inl p))
  | .completed _ => .ff
  | .neg φ => .neg (upstreamFormula U down receive φ)
  | .and φ ψ => .and (upstreamFormula U down receive φ) (upstreamFormula U down receive ψ)
  | .dia (.upstream a) φ => .dia a (upstreamFormula U down receive φ)
  | .dia .handoff φ => .completed (fun o =>
      ObservationFormula.Sat U down (receive o) (downstreamFormula o φ))
  | .dia (.downstream _) _ => .ff

theorem handoff_formula_sat (s : S)
    (φ : ObservationFormula (Label A B) (P ⊕ (O × Q)) (Option (O × V))) :
    ObservationFormula.Sat (system T U up.result receive) (observation up down)
      (.upstream s) (.dia .handoff φ) ↔ T.Terminal s ∧
      ObservationFormula.Sat U down (receive (up.result s)) (downstreamFormula (up.result s) φ) := by
  constructor
  · rintro ⟨_, hs, hp⟩
    cases hs with
    | handoff ht => exact ⟨ht, (downstream_formula_sat _ _ φ).mp hp⟩
  · rintro ⟨ht, hp⟩
    exact ⟨_, .handoff ht, (downstream_formula_sat _ _ φ).mpr hp⟩

theorem upstream_formula_sat (s : S)
    (φ : ObservationFormula (Label A B) (P ⊕ (O × Q)) (Option (O × V))) :
    ObservationFormula.Sat (system T U up.result receive) (observation up down)
      (.upstream s) φ ↔ ObservationFormula.Sat T up s (upstreamFormula U down receive φ) := by
  induction φ generalizing s with
  | tt => exact Iff.rfl
  | state => exact Iff.rfl
  | completed predicate =>
    exact iff_of_false (fun h => upstream_not_terminal s h.1) (fun h => h trivial)
  | neg φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | dia a φ ih =>
    cases a with
    | upstream a =>
      constructor
      · rintro ⟨_, h, hp⟩
        cases h with
        | upstream hs => exact ⟨_, hs, (ih _).mp hp⟩
      · rintro ⟨s', hs, hp⟩
        exact ⟨.upstream s', .upstream hs, (ih s').mpr hp⟩
    | handoff => exact handoff_formula_sat s φ
    | downstream b =>
      constructor
      · rintro ⟨_, h, _⟩; cases h
      · intro h; exact False.elim (h trivial)

/-- An admitted inverse image transports fragment agreement through this context. -/
theorem fragment_preserves_context {S' : Type*} {T' : LTS S' A}
    {up' : Observation S' P O} {s : S} {t : S'}
    (source : Set (ObservationFormula A P O))
    (agree : ∀ ψ ∈ source, ObservationFormula.Sat T up s ψ ↔ ObservationFormula.Sat T' up' t ψ)
    (φ : ObservationFormula (Label A B) (P ⊕ (O × Q)) (Option (O × V)))
    (closed : upstreamFormula U down receive φ ∈ source) :
    ObservationFormula.Sat (system T U up.result receive) (observation up down) (.upstream s) φ ↔
      ObservationFormula.Sat (system T' U up'.result receive) (observation up' down) (.upstream t) φ := by
  rw [upstream_formula_sat, upstream_formula_sat]
  exact agree _ closed

end MinervaOrder.Spine.Passage

/-- info: 'MinervaOrder.Spine.Passage.downstream_formula_sat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.downstream_formula_sat

/-- info: 'MinervaOrder.Spine.Passage.handoff_formula_sat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.handoff_formula_sat

/-- info: 'MinervaOrder.Spine.Passage.upstream_formula_sat' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.upstream_formula_sat

/-- info: 'MinervaOrder.Spine.Passage.fragment_preserves_context' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Passage.fragment_preserves_context
