import Minerva.Verification.DependentPayload.Sequential.SequenceReturns
/-! Historical witnesses of actual generated calls, with exact slots and allowance handoffs. -/
namespace Minerva.Verification.DependentPayload.Sequential.ActualReturn
open Aeneas Aeneas.Std Result dependent_sequential
open dependent_payload.collection dependent_payload.continuation
open MinervaExtract.ResultModel.State

def source (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) : Source :=
  .Sequence (.Collect input capacity)
    (.Sequence (.Branch guard (.Select left) (.Select right)) .Advance)

def chosenIndex (decision : Bool) (left right : Usize) : Usize :=
  if decision then left else right
/-- Proof evidence of actual returns; this does not manufacture runtime ownership. -/

structure SuccessPrefix (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize)
    (completed : Completion) (after : Usize) where
  collected : dependent_payload.collection.Collection
  afterCollect : Usize
  decision : Bool
  selected : Selection
  collectedReturned : dependent_payload.continuation.collect input capacity before = ok (.Ok collected, afterCollect)
  guardReturned : dispatcher.core.evaluate guard head captures = ok decision
  selectedReturned : dependent_payload.continuation.select collected (chosenIndex decision left right) = ok (.Ok selected)
  completedReturned : dependent_payload.continuation.Selection.finish selected afterCollect = ok (.Ok completed, after)
/-- Each refusal retains exactly the successful calls that precede it. -/

inductive RefusalPrefix (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize) :
    dependent_payload.continuation.Error → Usize → Type where
  | collect (error : dependent_payload.continuation.Error) (after : Usize)
      (refused : dependent_payload.continuation.collect input capacity before = ok (.Err error, after)) :
      RefusalPrefix input capacity guard left right head captures before error after
  | select (collected : dependent_payload.collection.Collection) (afterCollect : Usize)
      (decision : Bool) (error : dependent_payload.continuation.Error)
      (collectedReturned : dependent_payload.continuation.collect input capacity before = ok (.Ok collected, afterCollect))
      (guardReturned : dispatcher.core.evaluate guard head captures = ok decision)
      (refused : dependent_payload.continuation.select collected (chosenIndex decision left right) = ok (.Err error)) :
      RefusalPrefix input capacity guard left right head captures before error afterCollect
  | finish (collected : dependent_payload.collection.Collection) (afterCollect : Usize)
      (decision : Bool) (selected : Selection) (error : dependent_payload.continuation.Error) (after : Usize)
      (collectedReturned : dependent_payload.continuation.collect input capacity before = ok (.Ok collected, afterCollect))
      (guardReturned : dispatcher.core.evaluate guard head captures = ok decision)
      (selectedReturned : dependent_payload.continuation.select collected (chosenIndex decision left right) = ok (.Ok selected))
      (refused : dependent_payload.continuation.Selection.finish selected afterCollect = ok (.Err error, after)) :
      RefusalPrefix input capacity guard left right head captures before error after

private theorem execute_equation (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize) :
    execute (source input capacity guard left right) .Start head captures before = (do
      let (first, middle) ← dependent_payload.continuation.collect input capacity before
      match first with
      | .Err error => ok (.Err (.Effect error), middle)
      | .Ok collected =>
        let decision ← dispatcher.core.evaluate guard head captures
        let second ← dependent_payload.continuation.select collected (chosenIndex decision left right)
        match second with
        | .Err error => ok (.Err (.Effect error), middle)
        | .Ok selected =>
          let (last, after) ← dependent_payload.continuation.Selection.finish selected middle
          match last with
          | .Err error => ok (.Err (.Effect error), after)
          | .Ok completed => ok (.Ok (.Advanced completed), after)) := by
  simp only [source, _root_.DependentPayload.Sequential.execute_sequence]
  rw [execute]
  simp only [continuation.collect]
  cases first : dependent_payload.continuation.collect input capacity before with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, middle⟩
    cases result with
    | Err _ => rfl
    | Ok collected =>
      simp [bind_tc_ok]

      rw [chain_return, execute]
      cases evaluated : dispatcher.core.evaluate guard head captures with
      | fail _ => rfl
      | div => rfl
      | ok decision =>
        cases decision <;>
          simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte, chosenIndex, execute,
            continuation.select]
        all_goals
          cases selectionEq : dependent_payload.continuation.select collected _ with
          | fail _ => rfl
          | div => rfl
          | ok result =>
            cases result with
            | Err _ => rfl
            | Ok selected =>
              simp [bind_tc_ok, chain_return]
              rw [execute]
              simp only [continuation.Selection.finish]
              cases last : dependent_payload.continuation.Selection.finish selected middle with
              | fail _ => rfl
              | div => rfl
              | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

theorem success_prefix_execution {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    execute (source input capacity guard left right) .Start head captures before =
      ok (.Ok (.Advanced completed), after) := by
  rw [execute_equation, witness.collectedReturned]
  simp [bind_tc_ok]
  rw [witness.guardReturned]
  simp [bind_tc_ok]
  rw [witness.selectedReturned]
  simp [bind_tc_ok]
  rw [witness.completedReturned]
  rfl

theorem refusal_prefix_execution {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {error : dependent_payload.continuation.Error}
    (witness : RefusalPrefix input capacity guard left right head captures before error after) :
    execute (source input capacity guard left right) .Start head captures before =
      ok (.Err (.Effect error), after) := by
  rw [execute_equation]
  cases witness with
  | collect error after refused => rw [refused]; rfl
  | select collected middle decision error first evaluated refused =>
    rw [first]; simp [bind_tc_ok]
    rw [evaluated]; simp [bind_tc_ok]
    rw [refused]; rfl
  | finish collected middle decision selected error after first evaluated second refused =>
    rw [first]; simp [bind_tc_ok]
    rw [evaluated]; simp [bind_tc_ok]
    rw [second]; simp [bind_tc_ok]
    rw [refused]; rfl

theorem execute_success_iff (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize)
    (completed : Completion) (after : Usize) :
    execute (source input capacity guard left right) .Start head captures before =
      ok (.Ok (.Advanced completed), after) ↔
      Nonempty (SuccessPrefix input capacity guard left right head captures before completed after) := by
  constructor
  · intro returned
    rw [execute_equation] at returned
    cases first : dependent_payload.continuation.collect input capacity before with
    | fail _ => simp [first] at returned
    | div => simp [first] at returned
    | ok pair =>
      rcases pair with ⟨result, middle⟩
      cases result with
      | Err _ => simp [first] at returned
      | Ok collected =>
        simp [first, bind_tc_ok] at returned
        cases evaluated : dispatcher.core.evaluate guard head captures with
        | fail _ => simp [evaluated] at returned
        | div => simp [evaluated] at returned
        | ok decision =>
          simp [evaluated, bind_tc_ok] at returned
          cases second : dependent_payload.continuation.select collected (chosenIndex decision left right) with
          | fail _ => simp [second] at returned
          | div => simp [second] at returned
          | ok result =>
            cases result with
            | Err _ => simp [second] at returned
            | Ok selected =>
              simp [second, bind_tc_ok] at returned
              cases last : dependent_payload.continuation.Selection.finish selected middle with
              | fail _ => simp [last] at returned
              | div => simp [last] at returned
              | ok pair =>
                rcases pair with ⟨result, final⟩
                cases result with
                | Err _ => simp [last] at returned
                | Ok completed' =>
                  simp [last, bind_tc_ok] at returned
                  rcases returned with ⟨rfl, rfl⟩
                  exact ⟨⟨collected, middle, decision, selected, first, evaluated, second, last⟩⟩
  · rintro ⟨witness⟩
    exact success_prefix_execution witness

theorem execute_refusal_iff (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize)
    (error : dependent_payload.continuation.Error) (after : Usize) :
    execute (source input capacity guard left right) .Start head captures before =
      ok (.Err (.Effect error), after) ↔
      Nonempty (RefusalPrefix input capacity guard left right head captures before error after) := by
  constructor
  · intro returned
    rw [execute_equation] at returned
    cases first : dependent_payload.continuation.collect input capacity before with
    | fail _ => simp [first] at returned
    | div => simp [first] at returned
    | ok pair =>
      rcases pair with ⟨result, middle⟩
      cases result with
      | Err error' =>
        simp [first, bind_tc_ok] at returned
        rcases returned with ⟨rfl, rfl⟩
        exact ⟨.collect _ _ first⟩
      | Ok collected =>
        simp [first, bind_tc_ok] at returned
        cases evaluated : dispatcher.core.evaluate guard head captures with
        | fail _ => simp [evaluated] at returned
        | div => simp [evaluated] at returned
        | ok decision =>
          simp [evaluated, bind_tc_ok] at returned
          cases second : dependent_payload.continuation.select collected (chosenIndex decision left right) with
          | fail _ => simp [second] at returned
          | div => simp [second] at returned
          | ok result =>
            cases result with
            | Err error' =>
              simp [second, bind_tc_ok] at returned
              rcases returned with ⟨rfl, rfl⟩
              exact ⟨.select collected _ decision _ first evaluated second⟩
            | Ok selected =>
              simp [second, bind_tc_ok] at returned
              cases last : dependent_payload.continuation.Selection.finish selected middle with
              | fail _ => simp [last] at returned
              | div => simp [last] at returned
              | ok pair =>
                rcases pair with ⟨result, final⟩
                cases result with
                | Ok _ => simp [last] at returned
                | Err error' =>
                  simp [last, bind_tc_ok] at returned
                  rcases returned with ⟨rfl, rfl⟩
                  exact ⟨.finish collected middle decision selected _ _ first evaluated second last⟩
  · rintro ⟨witness⟩
    exact refusal_prefix_execution witness

theorem SuccessPrefix.continuation_return {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    dependent_payload.continuation.run input capacity (chosenIndex witness.decision left right) before =
      ok (.Ok completed, after) := by
  rw [dependent_payload.continuation.run, witness.collectedReturned]
  simp [bind_tc_ok]
  rw [witness.selectedReturned]
  simp [bind_tc_ok]
  exact witness.completedReturned
/-- The exact chosen slot supplies the selected dependent value and successor. -/

theorem SuccessPrefix.checked {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    _root_.DependentPayload.Continuation.Checked input (chosenIndex witness.decision left right) completed :=
  _root_.DependentPayload.Continuation.formed witness.continuation_return

theorem SuccessPrefix.work {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    (_root_.DependentPayload.Collection.required input).val < before.val ∧
      after.val = before.val - (_root_.DependentPayload.Collection.required input).val - 1 :=
  _root_.DependentPayload.Continuation.success_work witness.continuation_return

theorem success_prefix_program {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    Program.run ⟨source input capacity guard left right, captures⟩ head before =
      ok (.Ok completed, after) := by
  rw [Program.run, success_prefix_execution witness]
  rfl

theorem refusal_prefix_program {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {error : dependent_payload.continuation.Error}
    (witness : RefusalPrefix input capacity guard left right head captures before error after) :
    Program.run ⟨source input capacity guard left right, captures⟩ head before =
      ok (.Err (.Effect error), after) := by
  rw [Program.run, refusal_prefix_execution witness]
  rfl


private theorem selection_retains {collected : dependent_payload.collection.Collection}
    {index : Usize} {selected : Selection}
    (returned : dependent_payload.continuation.select collected index = ok (.Ok selected)) :
    selected.collected = collected := by
  simp only [dependent_payload.continuation.select,
    dependent_payload.collection.Collection.impl.values, alloc.vec.Vec.deref,
    core.slice.Slice.get, core.slice.index.Usize.get, bind_tc_ok] at returned
  cases row : collected.values.val[index.val]? with
  | none => simp [row] at returned
  | some payload => simp [row] at returned; cases returned; rfl


private theorem completion_retains {selected : Selection} {before after : Usize}
    {completed : Completion}
    (returned : dependent_payload.continuation.Selection.finish selected before = ok (.Ok completed, after)) :
    completed.collected = selected.collected ∧ completed.selected = selected.selected := by
  rw [dependent_payload.continuation.Selection.finish,
    _root_.DependentPayload.Continuation.advance_exact] at returned
  by_cases zero : before.val = 0
  · simp [_root_.DependentPayload.Continuation.advanceModel, zero] at returned
  · simp [_root_.DependentPayload.Continuation.advanceModel, zero] at returned
    obtain ⟨same, _⟩ := returned
    cases same
    exact ⟨rfl, rfl⟩

/-- Intermediate packets and the final completion retain the same actual collection. -/

theorem SuccessPrefix.packet_association {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    witness.selected.collected = witness.collected ∧
      completed.collected = witness.collected ∧ completed.selected = witness.selected.selected := by
  have selected := selection_retains witness.selectedReturned
  have completed := completion_retains witness.completedReturned
  exact ⟨selected, completed.1.trans selected, completed.2⟩


theorem SuccessPrefix.collected_work {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after : Usize}
    {completed : Completion}
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    witness.afterCollect.val = before.val - (_root_.DependentPayload.Collection.required input).val := by
  have first := witness.collectedReturned
  rw [dependent_payload.continuation.collect, _root_.DependentPayload.Collection.collect_exact] at first
  cases model : _root_.DependentPayload.Collection.model input capacity before with
  | mk result middle =>
    cases result with
    | Err _ => simp [model] at first
    | Ok collected =>
      simp [model] at first
      rcases first with ⟨rfl, rfl⟩
      exact (_root_.DependentPayload.Collection.collect_success input capacity before _ _).mp
        ((_root_.DependentPayload.Collection.collect_exact input capacity before).trans (congrArg ok model)) |>.2.2.2

/-- The public Program result exposes the same generated success witness. -/

theorem program_success_iff (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize)
    (completed : Completion) (after : Usize) :
    Program.run ⟨source input capacity guard left right, captures⟩ head before = ok (.Ok completed, after) ↔
      Nonempty (SuccessPrefix input capacity guard left right head captures before completed after) := by
  rw [← execute_success_iff]
  cases executed : execute (source input capacity guard left right) .Start head captures before with
  | fail _ => simp [Program.run, executed]
  | div => simp [Program.run, executed]
  | ok pair =>
    rcases pair with ⟨result, final⟩
    cases result with
    | Err _ =>
      simp [Program.run, executed, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok history =>
      cases history <;>
        simp [Program.run, executed, History.stage, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Stage errors cannot be mistaken for effect refusals at the public return boundary. -/

theorem program_refusal_iff (input : Input) (capacity : Usize) (guard : dispatcher.core.Term)
    (left right : Usize) (head : Bool) (captures : Slice Bool) (before : Usize)
    (error : dependent_payload.continuation.Error) (after : Usize) :
    Program.run ⟨source input capacity guard left right, captures⟩ head before = ok (.Err (.Effect error), after) ↔
      Nonempty (RefusalPrefix input capacity guard left right head captures before error after) := by
  rw [← execute_refusal_iff]
  cases executed : execute (source input capacity guard left right) .Start head captures before with
  | fail _ => simp [Program.run, executed]
  | div => simp [Program.run, executed]
  | ok pair =>
    rcases pair with ⟨result, final⟩
    cases result with
    | Err _ =>
      simp [Program.run, executed, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok history =>
      cases history <;>
        simp [Program.run, executed, History.stage, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]


theorem success_prefix_run {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after validation afterValidation : Usize}
    {completed : Completion}
    (admitted : Program.new (source input capacity guard left right) captures validation =
      ok (.Ok ⟨source input capacity guard left right, captures⟩, afterValidation))
    (witness : SuccessPrefix input capacity guard left right head captures before completed after) :
    run (source input capacity guard left right) head captures validation before =
      ok (.Ok completed, afterValidation, after) := by
  rw [_root_.DependentPayload.Sequential.run_after_admission admitted, success_prefix_program witness]
  rfl


theorem refusal_prefix_run {input : Input} {capacity : Usize} {guard : dispatcher.core.Term}
    {left right : Usize} {head : Bool} {captures : Slice Bool} {before after validation afterValidation : Usize}
    {error : dependent_payload.continuation.Error}
    (admitted : Program.new (source input capacity guard left right) captures validation =
      ok (.Ok ⟨source input capacity guard left right, captures⟩, afterValidation))
    (witness : RefusalPrefix input capacity guard left right head captures before error after) :
    run (source input capacity guard left right) head captures validation before =
      ok (.Err (.Execution (.Effect error)), afterValidation, after) := by
  rw [_root_.DependentPayload.Sequential.run_after_admission admitted, refusal_prefix_program witness]
  rfl


end Minerva.Verification.DependentPayload.Sequential.ActualReturn

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.source' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.source

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.chosenIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.chosenIndex

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.RefusalPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.RefusalPrefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.success_prefix_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.success_prefix_execution

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.refusal_prefix_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.refusal_prefix_execution

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.execute_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.execute_success_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.execute_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.execute_refusal_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.continuation_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.continuation_return

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.checked

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.work

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.success_prefix_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.success_prefix_program

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.refusal_prefix_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.refusal_prefix_program

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.packet_association' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.packet_association

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.collected_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.SuccessPrefix.collected_work

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.program_success_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.program_success_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.program_refusal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.program_refusal_iff

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.success_prefix_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.success_prefix_run

/-- info: 'Minerva.Verification.DependentPayload.Sequential.ActualReturn.refusal_prefix_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.ActualReturn.refusal_prefix_run
