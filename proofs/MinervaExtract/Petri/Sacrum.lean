import Petri.Tokens
import MinervaOrder.PetriSacrum

/-! Pointwise source arithmetic in the ordinary P/T and coupled relations.
These laws do not establish the executor's row traversal or commit protocol.
-/

namespace Petri

open Aeneas Aeneas.Std Result
open minerva.metis.petri.tokens
open MinervaOrder.PetriNet

def ArcStep (tokens required produced next : Std.U64) : Prop :=
  ∃ remaining, Consumed.check tokens required = ok (some remaining) ∧
    Consumed.produce remaining produced = ok (some next)

theorem arc_step_iff (tokens required produced next : Std.U64) :
    ArcStep tokens required produced next ↔ required.val ≤ tokens.val ∧
      next.val = tokens.val - required.val + produced.val := by
  constructor
  · rintro ⟨remaining, consumed, producedEq⟩
    obtain ⟨enabled, remainingEq⟩ := (check_some_iff ..).mp consumed
    have nextEq := (produce_some_iff ..).mp producedEq
    exact ⟨enabled, by omega⟩
  · rintro ⟨enabled, nextEq⟩
    obtain ⟨result, consumed, specification⟩ := check_spec tokens required
    cases result with
    | none => omega
    | some remaining =>
      exact ⟨remaining, consumed, (produce_some_iff ..).mpr (by omega)⟩

theorem arc_step_exists_iff (tokens required produced : Std.U64) :
    (∃ next, ArcStep tokens required produced next) ↔
      required.val ≤ tokens.val ∧ tokens.val - required.val + produced.val ≤ U64.max := by
  constructor
  · rintro ⟨next, step⟩
    obtain ⟨enabled, nextEq⟩ := (arc_step_iff ..).mp step
    have bound := next.hBounds
    exact ⟨enabled, by scalar_tac⟩
  · rintro ⟨enabled, bound⟩
    obtain ⟨result, consumed, specification⟩ := check_spec tokens required
    cases result with
    | none => omega
    | some remaining =>
      obtain ⟨result, producedEq, nextSpec⟩ := produce_spec remaining produced
      cases result with
      | none => omega
      | some next => exact ⟨next, remaining, consumed, producedEq⟩

variable {P A X : Type*}

def marking (tokens : P → Std.U64) : P → ℕ := fun p => (tokens p).val

def net (initial : P → Std.U64) (pre post : P → A → Std.U64) : Net P A where
  initial := marking initial
  pre p a := (pre p a).val
  post p a := (post p a).val

theorem firing_iff (initial tokens next : P → Std.U64)
    (pre post : P → A → Std.U64) (action : A) :
    (∀ p, ArcStep (tokens p) (pre p action) (post p action) (next p)) ↔
      (system (net initial pre post)).step (marking tokens) action (marking next) := by
  constructor
  · intro steps
    have enabled : Enabled (net initial pre post) (marking tokens) action :=
      fun p => ((arc_step_iff ..).mp (steps p)).1
    refine ⟨enabled, funext fun p => ?_⟩
    exact ((arc_step_iff ..).mp (steps p)).2
  · rintro ⟨enabled, nextEq⟩ p
    apply (arc_step_iff ..).mpr
    exact ⟨enabled p, congrFun nextEq p⟩

/-- Reachable capacity removes overflow without redefining enabledness. -/
theorem bounded_firing (initial tokens : P → Std.U64)
    (pre post : P → A → Std.U64) (action : A) (bound : ℕ)
    (capacity : Bounded (net initial pre post) bound) (fits : bound ≤ U64.max)
    (reachable : Reachable (net initial pre post) (marking tokens))
    (enabled : Enabled (net initial pre post) (marking tokens) action) :
    ∃ next, (∀ p, ArcStep (tokens p) (pre p action) (post p action) (next p)) ∧
      (system (net initial pre post)).step (marking tokens) action (marking next) := by
  have successorReachable : Reachable (net initial pre post)
      (fire (net initial pre post) (marking tokens) action enabled) := by
    obtain ⟨word, run⟩ := reachable
    exact ⟨word ++ [action], run.append (.cons action enabled (.nil _))⟩
  have each : ∀ p, ∃ next, ArcStep (tokens p) (pre p action) (post p action) next := by
    intro p
    apply (arc_step_exists_iff ..).mpr
    exact ⟨enabled p, (capacity _ successorReachable p).trans fits⟩
  choose next steps using each
  exact ⟨next, steps, (firing_iff ..).mp steps⟩

/-- The provider agreement is an explicit premise on the pre-firing state. -/
theorem coupled_firing_iff (initial tokens next : P → Std.U64)
    (pre post : P → A → Std.U64) (action : A)
    (update : (P → ℕ) → X → A → X) (state nextState : X) :
    (coupled (net initial pre post) update).step
      (marking tokens, state) action (marking next, nextState) ↔
      (∀ p, ArcStep (tokens p) (pre p action) (post p action) (next p)) ∧
        nextState = update (marking tokens) state action := by
  constructor
  · rintro ⟨enabled, nextEq⟩
    exact ⟨(firing_iff ..).mpr ⟨enabled, congrArg Prod.fst nextEq⟩,
      congrArg Prod.snd nextEq⟩
  · rintro ⟨steps, localEq⟩
    obtain ⟨enabled, markingEq⟩ := (firing_iff ..).mp steps
    exact ⟨enabled, Prod.ext markingEq localEq⟩

end Petri

/-- info: 'Petri.arc_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.arc_step_iff
/-- info: 'Petri.arc_step_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.arc_step_exists_iff
/-- info: 'Petri.firing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.firing_iff
/-- info: 'Petri.bounded_firing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.bounded_firing
/-- info: 'Petri.coupled_firing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.coupled_firing_iff
