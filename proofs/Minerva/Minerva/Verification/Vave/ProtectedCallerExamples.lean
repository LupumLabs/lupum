import Minerva.Verification.Vave.ProtectedCaller
import Vav.RecordConstruction
import Vav.Checker.Canonical

/-! Actual constructor and generated-return controls. Protected tail retention
is conditional on the two supplied generated returns; this file constructs no
external provider laws and asserts no native invocation or protected success. -/

open Aeneas Aeneas.Std Result affectio vav_core
open Desc
open Desc.Vave.Continuation
open Desc.Vave.Protected
open Desc.Vave.Protected.Schedule

namespace Minerva.Verification.Vave.ProtectedCaller.Examples

open Vav Vav.Indexed Vav.Observation

private def term : term.Term := ⟨2#usize, .Parameter 0#usize⟩

private def bytes : alloc.vec.Vec U8 :=
  ⟨targetCanonicalBytes term.body, by change 13 ≤ Usize.max; scalar_tac⟩

private def quotation : encoding.Quotation := ⟨⟨2#usize, .Parameter 0#usize⟩, term, bytes⟩

private def lengths : assignment.Lengths := ⟨0#usize, 2#usize⟩

private def declaration : assignment.Declaration :=
  ⟨⟨term, alloc.vec.Vec.deref bytes⟩, 1#usize, lengths⟩

private def assignment : assignment.Quotation := ⟨quotation, 1#usize, lengths⟩

private theorem quoted : quote_encoding term bytes = ok (.Ok quotation) :=
  (Vav.Quotation.construct_iff term bytes quotation).mpr
    ⟨Vav.Checker.validate_canonical _ _ _ rfl (by decide), rfl⟩

private theorem declared : admit_assignment declaration.condition lengths = ok (.Ok declaration) :=
  (Vav.AssignmentAdmission.admit_iff _ _ _).mpr ⟨rfl, rfl, rfl, by decide⟩

private theorem realized :
    Vav.AssignmentRealization.Realizes quotation.source.body ⟨2, by decide⟩ declaration :=
  Vav.Quotation.realizes term bytes quotation ⟨2, by decide⟩ rfl
    (by simp [term, targetScoped]) quoted _ rfl lengths declaration declared

private def captures (bit : Bool) : alloc.vec.Vec Bool := ⟨[bit], by scalar_tac⟩

private def request (body : record.Body) (empty : Bool) (argument : owned.Pure)
    (capture : Bool) : vave.continuation.caller.Request :=
  ⟨⟨assignment, body⟩, empty, quotation, .Append, argument, .RefuseAfterAppend, captures capture⟩

private def inputs (body : record.Body) (bodyChecked : Vav.RecordSource.Checked body (.first : Entry 2))
    (empty : Bool) (argument : owned.Pure) (capture : Bool)
    (scope : Vav.Owned.PureScoped 1 argument) : Caller.Inputs (request body empty argument capture) where
  declaration := declaration
  view := rfl
  scope := ⟨2, by decide⟩
  realized := realized
  entry := .first
  body := bodyChecked
  code := .param 0
  arity := rfl
  encoded := .parameter 0#usize (by decide)
  quoted := quoted
  argumentScope := scope
  values := (capture, ())
  agree := ⟨rfl, fun slot => by fin_cases slot; rfl⟩

private theorem parameter_first (body : record.Body) (empty capture : Bool) :
    first_captured_record (source (request body empty (.Parameter 0#u8) capture)) = ok (.Append, capture) := by
  have bound : (core.convert.num.FromUsizeU8.from 0#u8).val < (captures capture).val.length := by
    simp [captures]
  obtain ⟨bit, fetched, value⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.index_usize_spec (captures capture) (core.convert.num.FromUsizeU8.from 0#u8) bound)
  have same : bit = capture := by simpa [captures] using value
  simpa [first_captured_record, owned.continuation.Captured.first, source, request, lift, same] using
    congrArg (fun returned => returned >>= fun value => ok (owned.Operation.Append, value)) fetched

/-- Constant selection uses the argument; parameter selection uses the retained vector. -/
theorem first_argument_provenance (body : record.Body) (capture : Bool) :
    (source (request body false (.Constant false) capture)).program.argument = .Constant false ∧
    (source (request body true (.Parameter 0#u8) capture)).captures.val = [capture] ∧
    first_captured_record (source (request body false (.Constant false) capture)) = ok (.Append, false) ∧
    first_captured_record (source (request body true (.Parameter 0#u8) capture)) = ok (.Append, capture) := by
  exact ⟨rfl, rfl, rfl, parameter_first body true capture⟩

/-- Both request branches have actual consumer, program and capture admission returns. -/
theorem two_admitted_requests :
    ∃ body, first_record 2#usize = ok (.Ok body) ∧
      ∃ constant : Caller.Inputs (request body false (.Constant false) true),
      ∃ parameter : Caller.Inputs (request body true (.Parameter 0#u8) true),
        Admitted (request body false (.Constant false) true) ∧
        Admitted (request body true (.Parameter 0#u8) true) ∧
        request body false (.Constant false) true ≠ request body true (.Parameter 0#u8) true ∧
        first_captured_record (source (request body false (.Constant false) true)) = ok (.Append, false) ∧
        first_captured_record (source (request body true (.Parameter 0#u8) true)) = ok (.Append, true) ∧
        constant.code = .param 0 ∧ parameter.code = .param 0 := by
  obtain ⟨body, constructed, checked⟩ := Vav.RecordConstruction.first 2#usize (by decide)
  let constant := inputs body checked false (.Constant false) true trivial
  let parameter := inputs body checked true (.Parameter 0#u8) true (by change 0 < 1; decide)
  refine ⟨body, constructed, constant, parameter,
    (inputs_admit constant).1, (inputs_admit parameter).1, ?_, rfl, parameter_first body true true, rfl, rfl⟩
  intro same
  have empty := congrArg vave.continuation.caller.Request.empty same
  cases empty

theorem wrong_captured_bit_rejected (body : record.Body) (capture : Bool) :
    first_captured_record (source (request body true (.Parameter 0#u8) capture)) ≠
      ok (.Append, !capture) := by
  rw [parameter_first]
  cases capture <;> simp

theorem unavailable_parameter_has_no_inputs (body : record.Body) (capture : Bool) :
    ¬ Nonempty (Caller.Inputs (request body true (.Parameter 1#u8) capture)) := by
  rintro ⟨impossible⟩
  have bound := impossible.argumentScope
  change (1#u8).val < (1#usize).val at bound
  norm_num at bound

/-- The historical first receipt and its exact source remain when tail preparation denies. -/
theorem inputs_tail_denial_retains {actual : vave.continuation.caller.Request}
    (actualInputs : Caller.Inputs actual) :
    ∃ checked : Checked (source actual), ∃ bit,
      checked.record.cases = ⟨actual.empty, actualInputs.code⟩ ∧
      first_captured_record (source actual) = ok (actual.first, bit) ∧
      vave.continuation.Prepared.new (source actual) = ok (prepare (source actual) bit) ∧
      ∀ (R E : Type) (reserve : desc.prepared.Reservation R E)
        (before middle : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
        (initial second final : R) (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
        (_rep : Represents receipt (.Returned endpoint)) (error : desc.prepared.PrepareError E)
        (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store),
        (factory reserve).invoke initial before (Source.primitive actual.first bit) owner limits =
          ok (.Ok receipt, second, middle) →
        desc.prepared.prepared_factory_extraction_root reserve middle
            (Source.primitive actual.«then» (checked.binding endpoint).bit) endpoint.owner
            (Slice.new Bool) limits second = ok (.Err error, back, final) →
        vave.continuation.protected.run (factory reserve) (prepare (source actual) bit)
            before owner limits initial =
          ok (⟨source actual, .Continued ⟨receipt⟩ (.Err error)⟩, middle, final) ∧
        vave.continuation.protected.Execution.retained
            (E := E) ⟨source actual, .Continued ⟨receipt⟩ (.Err error)⟩ =
          ok (some ⟨source actual, ⟨receipt⟩⟩) ∧
        vave.continuation.protected.protected_result_extraction_root
            (vave.continuation.protected.Execution.mk (source actual) (.Continued ⟨receipt⟩ (.Err error))) =
          ok (some ⟨source actual, ⟨receipt⟩⟩, .Then, .NotStarted error endpoint.owner) ∧
        vave.continuation.protected.Retained.record ⟨source actual, ⟨receipt⟩⟩ =
          ok (rewitness (vave.continuation.protected.Endpoint.mk receipt) (checked.binding endpoint).record) := by
  obtain ⟨_, checked, bit, cases, _, first, prepared, _⟩ := inputs_contract actualInputs
  refine ⟨checked, bit, cases, first, prepared, ?_⟩
  intro R E reserve before middle owner limits initial second final receipt endpoint rep error back firstCall tailCall
  obtain ⟨ran, result, record⟩ := tail_denied reserve (source actual) bit checked receipt endpoint rep
    before middle owner limits initial second final error back firstCall tailCall
  exact ⟨ran, rfl, result, record⟩

/-- All seven returning start/tail tags keep their existing request bound. -/
theorem all_outcome_bounds {E : Type} (error : desc.prepared.PrepareError E)
    (owner : desc.Handle) (first last : vave.continuation.protected.Endpoint)
    (fault : desc.prepared.Receipt) :
    requestBound (.NotStarted error owner) = 6 ∧
    requestBound (E := E) (.Refused first) = 6 ∧
    requestBound (E := E) (.Faulted fault) = 3 ∧
    requestBound (.Continued first (.Err error)) = 12 ∧
    requestBound (E := E) (.Continued first (.Ok (.Returned last))) = 12 ∧
    requestBound (E := E) (.Continued first (.Ok (.Refused last))) = 12 ∧
    requestBound (E := E) (.Continued first (.Ok (.Faulted fault))) = 9 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem plain_profile {actual : vave.continuation.caller.Request}
    (actualInputs : Caller.Inputs actual) (selected : Bool)
    (first : first_captured_record (source actual) = ok (actual.first, selected)) :
    ∃ checked : Checked (source actual),
      checked.record.cases = ⟨actual.empty, actualInputs.code⟩ ∧
      ∀ (slot returnedSlot : Option vave.continuation.Prepared)
        (before after : desc.Store) (origin : Claim) (frame : List Claim)
        (result : core.result.Result vave.continuation.Execution vave.continuation.caller.Error),
        Ready checked selected before origin frame →
        vave.continuation.caller.run actual slot before origin.handle =
          ok (result, returnedSlot, after) →
        CallerReturnContract checked selected before after origin frame result returnedSlot := by
  obtain ⟨_, checked, bit, cases, _, issued, _, plain, _⟩ := inputs_entrypoint_contract actualInputs
  have sameBit : bit = selected := congrArg Prod.snd (Result.ok.inj (issued.symm.trans first))
  subst bit
  exact ⟨checked, cases, plain⟩

/-- Constant and captured-parameter requests keep their distinct derived bits through actual caller returns. -/
theorem two_plain_caller_profiles :
    ∃ body, first_record 2#usize = ok (.Ok body) ∧
      ∃ constant : Checked (source (request body false (.Constant false) true)),
      ∃ parameter : Checked (source (request body true (.Parameter 0#u8) true)),
        constant.record.cases = ⟨false, .param 0⟩ ∧ parameter.record.cases = ⟨true, .param 0⟩ ∧
        (∀ (slot returnedSlot : Option vave.continuation.Prepared)
          (before after : desc.Store) (origin : Claim) (frame : List Claim)
          (result : core.result.Result vave.continuation.Execution vave.continuation.caller.Error),
          Ready constant false before origin frame →
          vave.continuation.caller.run (request body false (.Constant false) true)
              slot before origin.handle = ok (result, returnedSlot, after) →
          CallerReturnContract constant false before after origin frame result returnedSlot) ∧
        ∀ (slot returnedSlot : Option vave.continuation.Prepared)
          (before after : desc.Store) (origin : Claim) (frame : List Claim)
          (result : core.result.Result vave.continuation.Execution vave.continuation.caller.Error),
          Ready parameter true before origin frame →
          vave.continuation.caller.run (request body true (.Parameter 0#u8) true)
              slot before origin.handle = ok (result, returnedSlot, after) →
          CallerReturnContract parameter true before after origin frame result returnedSlot := by
  obtain ⟨body, constructed, checkedBody⟩ := Vav.RecordConstruction.first 2#usize (by decide)
  let constant := inputs body checkedBody false (.Constant false) true trivial
  let parameter := inputs body checkedBody true (.Parameter 0#u8) true (by change 0 < 1; decide)
  obtain ⟨constantChecked, constantCases, constantReturns⟩ := plain_profile constant false rfl
  obtain ⟨parameterChecked, parameterCases, parameterReturns⟩ :=
    plain_profile parameter true (parameter_first body true true)
  exact ⟨body, constructed, constantChecked, parameterChecked, constantCases, parameterCases,
    constantReturns, parameterReturns⟩

/-- A mismatched complete source or prepared slot cannot be an admitted, ready caller's actual return. -/
theorem wrong_source_or_slot_rejected {actual : vave.continuation.caller.Request}
    (actualInputs : Caller.Inputs actual) :
    ∃ checked : Checked (source actual), ∃ bit,
      first_captured_record (source actual) = ok (actual.first, bit) ∧
      ∀ (slot returnedSlot : Option vave.continuation.Prepared)
        (before after : desc.Store) (origin : Claim) (frame : List Claim)
        (execution : vave.continuation.Execution),
        Ready checked bit before origin frame →
        (execution.source ≠ source actual →
          vave.continuation.caller.run actual slot before origin.handle ≠
            ok (.Ok execution, returnedSlot, after)) ∧
        (returnedSlot ≠ some (prepare (source actual) bit) →
          vave.continuation.caller.run actual slot before origin.handle ≠
            ok (.Ok execution, returnedSlot, after)) := by
  obtain ⟨_, checked, bit, _, _, first, _, plain, _⟩ := inputs_entrypoint_contract actualInputs
  refine ⟨checked, bit, first, ?_⟩
  intro slot returnedSlot before after origin frame execution ready
  constructor
  · intro wrong returned
    exact wrong (CallerReturnContract.source_eq
      (plain slot returnedSlot before after origin frame (.Ok execution) ready returned))
  · intro wrong returned
    exact wrong (CallerReturnContract.prepared_eq
      (plain slot returnedSlot before after origin frame (.Ok execution) ready returned))

/-- Completion preserves the actual execution index and public record getter across every plain state. -/
theorem caller_completed_cut_retains {actual : vave.continuation.caller.Request}
    (actualInputs : Caller.Inputs actual) :
    ∃ checked : Checked (source actual), ∃ bit,
      first_captured_record (source actual) = ok (actual.first, bit) ∧
      ∀ (slot returnedSlot : Option vave.continuation.Prepared)
        (before after : desc.Store) (origin : Claim) (frame : List Claim)
        (state : vave.continuation.State),
        Ready checked bit before origin frame →
        vave.continuation.caller.run actual slot before origin.handle =
          ok (.Ok ⟨source actual, state⟩, returnedSlot, after) →
        ∃ cut : Desc.Vave.ContinuationCuts.Cut (source actual),
          cut.completed = some ⟨source actual, state⟩ ∧
          Desc.Vave.ContinuationCuts.Reached checked bit before origin frame cut after ∧
          (do
            let retained ← vave.continuation.Execution.retained ⟨source actual, state⟩
            match retained with
            | none => ok none
            | some retained => do
              let value ← vave.continuation.Retained.record retained
              ok (some value)) = ok cut.record ∧
          vave.continuation.Execution.retained ⟨source actual, state⟩ =
            ok (match state with
              | .Continued endpoint _ => some ⟨source actual, endpoint⟩
              | _ => none) := by
  obtain ⟨_, checked, bit, _, _, first, _, plain, _⟩ := inputs_entrypoint_contract actualInputs
  refine ⟨checked, bit, first, ?_⟩
  intro slot returnedSlot before after origin frame state ready returned
  obtain ⟨cut, completed, reached, _, _⟩ := CallerReturnContract.completed_cut
    (plain slot returnedSlot before after origin frame (.Ok ⟨source actual, state⟩) ready returned)
  exact ⟨cut, completed, reached,
    Desc.Vave.ContinuationCuts.completed_record checked cut ⟨source actual, state⟩ completed,
    retained_eq ⟨source actual, state⟩⟩

end Minerva.Verification.Vave.ProtectedCaller.Examples

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.first_argument_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.first_argument_provenance

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.two_admitted_requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.two_admitted_requests

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.wrong_captured_bit_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.wrong_captured_bit_rejected

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.unavailable_parameter_has_no_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.unavailable_parameter_has_no_inputs

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.inputs_tail_denial_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.inputs_tail_denial_retains

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.all_outcome_bounds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.all_outcome_bounds

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.two_plain_caller_profiles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.two_plain_caller_profiles

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.wrong_source_or_slot_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.wrong_source_or_slot_rejected

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Examples.caller_completed_cut_retains' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Examples.caller_completed_cut_retains
