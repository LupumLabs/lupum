import Minerva.Verification.DependentPayload.Sequential.NativePacketPair
import ResultModel.StateRetained

/-! Recovery from the actual generated pair return. Source admission and native
chronology remain separate from the retained value and state equations. -/

namespace Minerva.Verification.DependentPayload.Sequential.NativePairReturns

universe u

open Aeneas Aeneas.Std Result
open dependent_payload.continuation
open MinervaExtract.ResultModel
open CategoryTheory Minerva.Affect.DependentCode
open MinervaOrder.FutureEvidence

private def tailRun (completed : Completion) (middle : Usize) :
    State.Computation Completion dependent_sequential.ExecutionError Usize :=
  let call := ActualPacketContext.nextCall completed middle
  dependent_sequential.Program.run call.program call.head call.before

/-- Product packaging changes no result channel or returned state. -/
theorem run_pair_retained_eq (call : ClosedContinuation.Call) :
    dependent_sequential.Program.run_pair call.program call.head call.before =
      State.mapValue (fun value => (value.1, value.2))
        (State.retain (B := fun _ => Completion)
          (dependent_sequential.Program.run call.program call.head call.before) tailRun) := by
  rw [NativePacketPair.run_pair_eq, ActualPacketContext.run]
  cases first : dependent_sequential.Program.run call.program call.head call.before with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨outcome, middle⟩
    cases outcome with
    | Err _ => rfl
    | Ok completed =>
      rw [State.retain_return]
      change ((do
        let (outcome, after) ← tailRun completed middle
        ok (.Ok (completed, outcome), after)) : Result ((core.result.Result
          (Completion × core.result.Result Completion dependent_sequential.ExecutionError)
          dependent_sequential.ExecutionError) × Usize)) =
        State.mapValue (fun value : (Σ _ : Completion,
            core.result.Result Completion dependent_sequential.ExecutionError) => (value.1, value.2)) ((do
          let (outcome, after) ← tailRun completed middle
          ok (.Ok ⟨completed, outcome⟩, after)) : Result ((core.result.Result
            (Σ _ : Completion, core.result.Result Completion dependent_sequential.ExecutionError)
            dependent_sequential.ExecutionError) × Usize))
      cases second : tailRun completed middle with
      | fail _ => simp [State.mapValue, State.chain_fail]
      | div => simp [State.mapValue, State.chain_div]
      | ok pair =>
        rcases pair with ⟨outcome, after⟩
        simp [State.mapValue, State.chain_return]

/-- Every normal tail outcome identifies its actual producer and intermediate state. -/
theorem run_pair_return_iff (call : ClosedContinuation.Call) (completed : Completion)
    (tail : core.result.Result Completion dependent_sequential.ExecutionError) (after : Usize) :
    dependent_sequential.Program.run_pair call.program call.head call.before =
        ok (.Ok (completed, tail), after) ↔
      ∃ middle,
        dependent_sequential.Program.run call.program call.head call.before =
          ok (.Ok completed, middle) ∧
        dependent_sequential.Program.run (ActualPacketContext.nextCall completed middle).program
          (ActualPacketContext.nextCall completed middle).head
          (ActualPacketContext.nextCall completed middle).before = ok (tail, after) := by
  rw [run_pair_retained_eq, State.mapValue_success]
  constructor
  · rintro ⟨⟨first, result⟩, returned, same⟩
    cases same
    exact (State.retain_result (B := fun _ => Completion)
      (dependent_sequential.Program.run call.program call.head call.before) tailRun first result after).mp returned
  · intro returned
    exact ⟨⟨completed, tail⟩, (State.retain_result (B := fun _ => Completion)
      (dependent_sequential.Program.run call.program call.head call.before) tailRun completed tail after).mpr returned, rfl⟩

/-- Outer typed refusal is exactly the producer's refusal, with its returned state. -/
theorem run_pair_refusal_iff (call : ClosedContinuation.Call)
    (error : dependent_sequential.ExecutionError) (after : Usize) :
    dependent_sequential.Program.run_pair call.program call.head call.before =
        ok (.Err error, after) ↔
      dependent_sequential.Program.run call.program call.head call.before =
        ok (.Err error, after) := by
  rw [run_pair_retained_eq, State.mapValue_refusal, State.retain_refused_iff]

private theorem mapValue_failed_iff {A B E S : Type} (f : A → B)
    (run : State.Computation A E S) (error : Aeneas.Std.Error) :
    State.mapValue f run = fail error ↔ run = fail error := by
  cases run with
  | fail _ => simp [State.mapValue, State.chain_fail]
  | div => simp [State.mapValue, State.chain_div]
  | ok pair =>
    rcases pair with ⟨outcome, after⟩
    cases outcome <;> simp [State.mapValue, State.chain_return, State.chain_refusal]

private theorem mapValue_diverged_iff {A B E S : Type} (f : A → B)
    (run : State.Computation A E S) : State.mapValue f run = div ↔ run = div := by
  cases run with
  | fail _ => simp [State.mapValue, State.chain_fail]
  | div => simp [State.mapValue, State.chain_div]
  | ok pair =>
    rcases pair with ⟨outcome, after⟩
    cases outcome <;> simp [State.mapValue, State.chain_return, State.chain_refusal]

/-- Outer failure identifies the failing stage without inventing a final state. -/
theorem run_pair_failed_iff (call : ClosedContinuation.Call) (error : Aeneas.Std.Error) :
    dependent_sequential.Program.run_pair call.program call.head call.before = fail error ↔
      dependent_sequential.Program.run call.program call.head call.before = fail error ∨
      ∃ completed middle,
        dependent_sequential.Program.run call.program call.head call.before =
          ok (.Ok completed, middle) ∧
        dependent_sequential.Program.run (ActualPacketContext.nextCall completed middle).program
          (ActualPacketContext.nextCall completed middle).head
          (ActualPacketContext.nextCall completed middle).before = fail error := by
  rw [run_pair_retained_eq, mapValue_failed_iff, State.retain_failed_iff]
  rfl

/-- Nonreturn identifies the stage while retaining no fabricated final state. -/
theorem run_pair_diverged_iff (call : ClosedContinuation.Call) :
    dependent_sequential.Program.run_pair call.program call.head call.before = div ↔
      dependent_sequential.Program.run call.program call.head call.before = div ∨
      ∃ completed middle,
        dependent_sequential.Program.run call.program call.head call.before =
          ok (.Ok completed, middle) ∧
        dependent_sequential.Program.run (ActualPacketContext.nextCall completed middle).program
          (ActualPacketContext.nextCall completed middle).head
          (ActualPacketContext.nextCall completed middle).before = div := by
  rw [run_pair_retained_eq, mapValue_diverged_iff, State.retain_diverged_iff]
  rfl

/-- Recover the complete first packet from the pair return, including tail refusal. -/
theorem run_pair_first_packet {call : ClosedContinuation.Call} {completed : Completion}
    {tail : core.result.Result Completion dependent_sequential.ExecutionError} {after : Usize}
    (returned : dependent_sequential.Program.run_pair call.program call.head call.before =
      ok (.Ok (completed, tail), after)) :
    ∃ first : ClosedContinuation.Packet,
      first.call = call ∧ first.completion = completed ∧
      dependent_sequential.Program.run (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before = ok (tail, after) := by
  obtain ⟨middle, firstReturned, tailReturned⟩ := (run_pair_return_iff call completed tail after).mp returned
  obtain ⟨success⟩ := (ActualReturn.program_success_iff call.input call.capacity call.guard
    call.left call.right call.head call.captures call.before completed middle).mp firstReturned
  exact ⟨⟨call, completed, middle, success⟩, rfl, rfl, tailReturned⟩

/-- Two successful returns recover both packets without an old-root agreement premise. -/
theorem run_pair_packets {call : ClosedContinuation.Call} {completed secondCompleted : Completion}
    {after : Usize}
    (returned : dependent_sequential.Program.run_pair call.program call.head call.before =
      ok (.Ok (completed, .Ok secondCompleted), after)) :
    ∃ first second : ClosedContinuation.Packet,
      first.call = call ∧ first.completion = completed ∧
      second.call = ActualPacketContext.nextCall first.completion first.after ∧
      second.completion = secondCompleted ∧ second.after = after := by
  obtain ⟨first, callEq, completedEq, tailReturned⟩ := run_pair_first_packet returned
  let next := ActualPacketContext.nextCall first.completion first.after
  obtain ⟨success⟩ := (ActualReturn.program_success_iff next.input next.capacity next.guard
    next.left next.right next.head next.captures next.before secondCompleted after).mp tailReturned
  exact ⟨first, ⟨next, secondCompleted, after, success⟩, callEq, completedEq, rfl, rfl, rfl⟩

/-- Stable child formation is recovered from the same actual first return. -/
theorem run_pair_formed_first {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
    {call : ClosedContinuation.Call} {completed : Completion}
    {tail : core.result.Result Completion dependent_sequential.ExecutionError} {after : Usize}
    (returned : dependent_sequential.Program.run_pair call.program call.head call.before =
      ok (.Ok (completed, tail), after)) (world : C) (profile : Behavior A world) :
    ∃ first : ClosedContinuation.Packet,
      first.call = call ∧ first.completion = completed ∧
      dependent_sequential.Program.run (ActualPacketContext.nextCall first.completion first.after).program
        (ActualPacketContext.nextCall first.completion first.after).head
        (ActualPacketContext.nextCall first.completion first.after).before = ok (tail, after) ∧
      (StableFormation.formedJoint (A := A) first.continuation_return world profile).1.down = first.parent ∧
      (StableFormation.formedJoint (A := A) first.continuation_return world profile).2.down.val =
        (_root_.DependentPayload.Continuation.decode completed.advanced).2.val := by
  obtain ⟨first, callEq, completedEq, tailReturned⟩ := run_pair_first_packet returned
  refine ⟨first, callEq, completedEq, tailReturned,
    (first.formedJoint_agreement world profile).1, ?_⟩
  rw [(first.formedJoint_agreement world profile).2]
  exact first.child_actual.1.trans (congrArg
    (fun value : Completion => (_root_.DependentPayload.Continuation.decode value.advanced).2.val) completedEq)

end Minerva.Verification.DependentPayload.Sequential.NativePairReturns

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_retained_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_retained_eq

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_return_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_return_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_refusal_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_failed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_failed_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_diverged_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_diverged_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_first_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_first_packet

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_packets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_packets

/-- info: 'Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_formed_first' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.NativePairReturns.run_pair_formed_first
