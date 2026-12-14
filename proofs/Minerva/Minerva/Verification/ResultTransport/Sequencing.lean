import Minerva.Verification.ResultTransport.Basic

/-! Local response equations compose through the existing actual-result adapter. -/

namespace Minerva.Verification.ResultTransport

open Aeneas Aeneas.Std Result
open MinervaExtract.ResultModel

variable {P P' A E F S : Type} {B D : A → Type}

private def runTail (C : A → S → Type)
    (runC : ∀ a state, C a state → State.Computation (B a) F S)
    (result : State.Computation A E S) (response : Tail C result) :
    State.Computation (Σ a, core.result.Result (B a) F) E S :=
  State.extendTail (T := Tail C) (B := fun _ _ => Σ a, core.result.Result (B a) F)
    (fun a state response => (do
      let (row, after) ← runC a state response
      ok (.Ok ⟨a, row⟩, after) : Result _)) result response

/-- Execute only the child response selected by the actual successful producer. -/
def run (runP : P → State.Computation A E S) (C : P → A → S → Type)
    (runC : ∀ p a state, C p a state → State.Computation (B a) F S)
    (schedule : Schedule runP C) : State.Computation (Σ a, core.result.Result (B a) F) E S :=
  runTail (C schedule.1) (runC schedule.1) (runP schedule.1) schedule.2

/-- Expose the selected evaluator's existing adapter for concrete branch equations. -/
theorem run_eq_extendTail (runP : P → State.Computation A E S) (C : P → A → S → Type)
    (runC : ∀ p a state, C p a state → State.Computation (B a) F S)
    (schedule : Schedule runP C) :
    run runP C runC schedule =
  State.extendTail (T := Tail (C schedule.1)) (B := fun _ _ => Σ a, core.result.Result (B a) F)
    (fun a state response => (do
      let (row, after) ← runC schedule.1 a state response
      ok (.Ok ⟨a, row⟩, after) : Result _)) (runP schedule.1) schedule.2 := rfl

private theorem runTail_eq_retain (C : A → S → Type)
    (runC : ∀ a state, C a state → State.Computation (B a) F S)
    (result : State.Computation A E S) (response : Tail C result)
    (next : ∀ a, S → State.Computation (B a) F S)
    (agrees : ∀ a state (returned : result = ok (.Ok a, state)),
      next a state = runC a state ((Equiv.cast (congrArg (Tail C) returned)) response)) :
    runTail C runC result response = State.retain result next := by
  cases result with
  | fail _ | div => rfl
  | ok pair =>
    rcases pair with ⟨row, state⟩
    cases row with
    | Err _ => rfl
    | Ok a =>
      simp only [runTail, State.extendTail, State.retain_return]
      rw [agrees a state rfl]
      rfl

/-- Off-path continuation values are irrelevant; agreement is owed only at actual success. -/
theorem run_eq_retain (runP : P → State.Computation A E S) (C : P → A → S → Type)
    (runC : ∀ p a state, C p a state → State.Computation (B a) F S)
    (schedule : Schedule runP C) (next : ∀ a, S → State.Computation (B a) F S)
    (agrees : ∀ a state (returned : runP schedule.1 = ok (.Ok a, state)),
      next a state = runC schedule.1 a state
        ((Equiv.cast (congrArg (Tail (C schedule.1)) returned)) schedule.2)) :
    run runP C runC schedule = State.retain (runP schedule.1) next :=
  runTail_eq_retain (C schedule.1) (runC schedule.1) (runP schedule.1) schedule.2 next agrees

private theorem runTail_cast (C : A → S → Type)
    (runC : ∀ a state, C a state → State.Computation (B a) F S)
    {source target : State.Computation A E S} (same : target = source)
    (response : Tail C source) :
    runTail C runC target ((Equiv.cast (congrArg (Tail C) same.symm)) response) =
      runTail C runC source response := by
  cases same
  rfl

private theorem runTail_transport {C C' : A → S → Type}
    (runC : ∀ a state, C a state → State.Computation (B a) F S)
    (runC' : ∀ a state, C' a state → State.Computation (D a) F S)
    (child : ∀ a state, C a state ≃ C' a state) (payload : ∀ a, B a ≃ D a)
    (child_run : ∀ a state response,
      runC' a state (child a state response) = State.mapValue (payload a) (runC a state response))
    (result : State.Computation A E S) (response : Tail C result) :
    runTail C' runC' result (tailEquiv child result response) =
      State.mapValue (State.Retained.mapPayload (fun a => payload a))
        (runTail C runC result response) := by
  cases result with
  | fail _ | div => rfl
  | ok pair =>
    rcases pair with ⟨row, state⟩
    cases row with
    | Err _ => rfl
    | Ok a =>
      change C a state at response
      change (do
        let (row, after) ← runC' a state (child a state response)
        ok (.Ok ⟨a, row⟩, after) : Result _) =
          State.mapValue (State.Retained.mapPayload (fun a => payload a)) (do
            let (row, after) ← runC a state response
            ok (.Ok ⟨a, row⟩, after) : Result _)
      rw [child_run a state response]
      cases called : runC a state response with
      | fail _ | div => rfl
      | ok pair => rcases pair with ⟨row, after⟩; cases row <;> rfl

/-- The complete retained outcome equation follows from local response equations. -/
theorem run_transport {runP : P → State.Computation A E S}
    {runP' : P' → State.Computation A E S}
    {C : P → A → S → Type} {C' : P' → A → S → Type}
    (transport : ResponseTransport runP runP' C C')
    (runC : ∀ p a state, C p a state → State.Computation (B a) F S)
    (runC' : ∀ p a state, C' p a state → State.Computation (D a) F S)
    (payload : ∀ a, B a ≃ D a)
    (child_run : ∀ p a state response,
      runC' (transport.producer p) a state (transport.child p a state response) =
        State.mapValue (payload a) (runC p a state response))
    (schedule : Schedule runP C) :
    run runP' C' runC' (transport.scheduleEquiv schedule) =
      State.mapValue (State.Retained.mapPayload (fun a => payload a))
        (run runP C runC schedule) := by
  rcases schedule with ⟨p, response⟩
  exact (runTail_cast (C' (transport.producer p)) (runC' (transport.producer p))
    (transport.producer_run p) (tailEquiv (transport.child p) (runP p) response)).trans
      (runTail_transport (runC p) (runC' (transport.producer p)) (transport.child p) payload
        (child_run p) (runP p) response)

private theorem payload_roundtrip (payload : ∀ a, B a ≃ D a)
    (result : State.Computation (Σ a, core.result.Result (B a) F) E S) :
    State.mapValue (State.Retained.mapPayload (fun a => (payload a).symm))
      (State.mapValue (State.Retained.mapPayload (fun a => payload a)) result) = result := by
  rw [State.mapValue_comp]
  have inverse : State.Retained.mapPayload (F := F) (fun a => (payload a).symm) ∘
      State.Retained.mapPayload (fun a => payload a) = id :=
    funext (State.Retained.mapPayload_leftInverse (fun a => payload a)
      (fun a => (payload a).symm) (fun a value => (payload a).symm_apply_apply value))
  rw [inverse]
  cases result with
  | fail _ | div => rfl
  | ok pair => rcases pair with ⟨row, after⟩; cases row <;> rfl

/-- Backward coverage recovers every target outcome through the inverse payload map. -/
theorem run_transport_symm {runP : P → State.Computation A E S}
    {runP' : P' → State.Computation A E S}
    {C : P → A → S → Type} {C' : P' → A → S → Type}
    (transport : ResponseTransport runP runP' C C')
    (runC : ∀ p a state, C p a state → State.Computation (B a) F S)
    (runC' : ∀ p a state, C' p a state → State.Computation (D a) F S)
    (payload : ∀ a, B a ≃ D a)
    (child_run : ∀ p a state response,
      runC' (transport.producer p) a state (transport.child p a state response) =
        State.mapValue (payload a) (runC p a state response))
    (schedule : Schedule runP' C') :
    run runP C runC (transport.scheduleEquiv.symm schedule) =
      State.mapValue (State.Retained.mapPayload (fun a => (payload a).symm))
        (run runP' C' runC' schedule) := by
  have forward := run_transport transport runC runC' payload child_run (transport.scheduleEquiv.symm schedule)
  rw [transport.schedule_apply_symm_apply] at forward
  have mapped := congrArg (State.mapValue (State.Retained.mapPayload (fun a => (payload a).symm))) forward
  rw [payload_roundtrip] at mapped
  exact mapped.symm

end Minerva.Verification.ResultTransport

/-- info: 'Minerva.Verification.ResultTransport.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.run

/-- info: 'Minerva.Verification.ResultTransport.run_eq_extendTail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.run_eq_extendTail

/-- info: 'Minerva.Verification.ResultTransport.run_eq_retain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.run_eq_retain

/-- info: 'Minerva.Verification.ResultTransport.run_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.run_transport

/-- info: 'Minerva.Verification.ResultTransport.run_transport_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.ResultTransport.run_transport_symm
