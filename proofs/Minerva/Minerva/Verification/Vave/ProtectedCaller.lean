import Desc.Vave.Caller
import Desc.Vave.ProtectedSchedule

/-! Request provenance for the extracted plain caller and separately extracted
protected dispatcher. Their contracts share admitted input evidence without
identifying the entry points or supplying native invocation, provider,
readiness, or heap adequacy. -/

open Aeneas Aeneas.Std Result affectio vav_core
open Desc
open Desc.Vave.Continuation
open Desc.Vave.Protected
open Desc.Vave.Protected.Schedule

namespace Minerva.Verification.Vave.ProtectedCaller

/-- The existing captured carrier with every field fixed by the caller request. -/
def source (request : vave.continuation.caller.Request) : owned.continuation.Captured :=
  ⟨⟨request.first, request.argument, request.template,
    ⟨request.empty, request.nonempty⟩, request.«then»⟩, request.captures⟩

/-- The three generated admission returns refer to the same request-derived data. -/
def Admitted (request : vave.continuation.caller.Request) : Prop :=
  admit_record_continuation request.empty request.nonempty =
      ok (.Ok (source request).program.consumer) ∧
    admit_owned_record request.first request.argument request.template
        (source request).program.consumer request.«then» = ok (.Ok (source request).program) ∧
    capture_owned_record (source request).program request.captures = ok (.Ok (source request))

theorem formation_source {request : vave.continuation.caller.Request}
    (formation : Caller.Formation request) : formation.source = source request := by
  have consumer := (Vav.RecordContinuation.admit_iff _ _ _).mp formation.consumerCall
  have program := (Vav.OwnedContinuation.admit_iff _ _ _ _ _ _).mp formation.programCall
  have captures := (Vav.OwnedContinuation.capture_iff _ _ _).mp formation.captureCall
  rw [captures.2, program.2, consumer.2]
  rfl

theorem formation_admitted {request : vave.continuation.caller.Request}
    (formation : Caller.Formation request) : Admitted request := by
  have consumer := (Vav.RecordContinuation.admit_iff _ _ _).mp formation.consumerCall
  have program := (Vav.OwnedContinuation.admit_iff _ _ _ _ _ _).mp formation.programCall
  have captures := (Vav.OwnedContinuation.capture_iff _ _ _).mp formation.captureCall
  refine ⟨?_, ?_, ?_⟩
  · simpa only [consumer.2, source] using formation.consumerCall
  · simpa only [consumer.2, program.2, source] using formation.programCall
  · simpa only [captures.2, program.2, consumer.2, source] using formation.captureCall

/-- Checking evidence is transported in Prop; no admitted owner is selected into data. -/
theorem inputs_admit {request : vave.continuation.caller.Request}
    (inputs : Caller.Inputs request) :
    Admitted request ∧ ∃ checked : Checked (source request),
      checked.record.cases = ⟨request.empty, inputs.code⟩ := by
  obtain ⟨formation, cases⟩ := inputs.construct
  refine ⟨formation_admitted formation, ?_⟩
  rw [← formation_source formation]
  exact ⟨formation.checked, cases⟩

/-- Source cuts, custody exports and ordered accounting for one actual return. -/
def RunContract {R E : Type} {captured : owned.continuation.Captured}
    (checked : Checked captured) (bit : Bool) (before after : desc.Store)
    (origin : Claim) (frame : List Claim) (log : R → List Desc.Prepared.Schedule.Attempt)
    (initial final : R) (execution : vave.continuation.protected.Execution E) : Prop :=
  ∃ cut added, AtCut origin.handle execution cut ∧
    Desc.Vave.ContinuationCuts.Reached checked bit before origin frame cut after ∧
    Desc.Vave.ContinuationCuts.Exports after origin frame (cut.current origin) ∧
    after.trace.val = before.trace.val ++ cut.events ∧
    log final = log initial ++ added ∧ DispatchProfile execution.state added ∧
    added.length ≤ requestBound execution.state

theorem RunContract.source_eq {R E : Type} {captured : owned.continuation.Captured}
    {checked : Checked captured} {bit : Bool} {before after : desc.Store}
    {origin : Claim} {frame : List Claim} {log : R → List Desc.Prepared.Schedule.Attempt}
    {initial final : R} {execution : vave.continuation.protected.Execution E}
    (contract : RunContract checked bit before after origin frame log initial final execution) :
    execution.source = captured := by
  obtain ⟨_, _, aligned, _⟩ := contract
  cases aligned <;> rfl

/-- The first bit and prepared plan are derived from the supplied request.
Readiness, reservation contents, attempt tracking and the actual protected return
remain independent premises. Every returning start/tail outcome is retained. -/
theorem inputs_contract {request : vave.continuation.caller.Request}
    (inputs : Caller.Inputs request) :
    Admitted request ∧ ∃ checked : Checked (source request), ∃ bit,
      checked.record.cases = ⟨request.empty, inputs.code⟩ ∧
      request.captures.val.length = request.template.assignment.«parameters».val ∧
      first_captured_record (source request) = ok (request.first, bit) ∧
      vave.continuation.Prepared.new (source request) = ok (prepare (source request) bit) ∧
      ∀ (R E : Type) (reserve : desc.prepared.Reservation R E)
        (log : R → List Desc.Prepared.Schedule.Attempt)
        (_tracks : Desc.Prepared.Schedule.Tracks reserve log)
        (_contents : Desc.Prepared.ReservationContents reserve)
        (before after : desc.Store) (origin : Claim) (frame : List Claim)
        (limits : desc.prepared.Limits) (initial final : R)
        (execution : vave.continuation.protected.Execution E),
        Ready checked bit before origin frame →
        vave.continuation.protected.run (factory reserve) (prepare (source request) bit)
            before origin.handle limits initial = ok (execution, after, final) →
        RunContract checked bit before after origin frame log initial final execution := by
  obtain ⟨admitted, checked, cases⟩ := inputs_admit inputs
  obtain ⟨bit, first⟩ := Vav.OwnedContinuation.first_total (source request) checked.scope checked.count
  have prepared := prepare_eq (source request) bit first
  refine ⟨admitted, checked, bit, cases, checked.count, first, prepared, ?_⟩
  intro R E reserve log tracks contents before after origin frame limits initial final execution ready returned
  exact Desc.Vave.Protected.Schedule.prepared_run_contract reserve log tracks contents
    (source request) checked bit before after origin frame ready (prepare (source request) bit)
    limits initial final execution prepared returned

/-- One actual plain caller return retains its exact prepared slot and completed source cut. -/
def CallerReturnContract {request : vave.continuation.caller.Request}
    (checked : Checked (source request)) (bit : Bool) (before after : desc.Store)
    (origin : Claim) (frame : List Claim)
    (result : core.result.Result vave.continuation.Execution vave.continuation.caller.Error)
    (returnedSlot : Option vave.continuation.Prepared) : Prop :=
  ∃ (execution : vave.continuation.Execution)
    (cut : Desc.Vave.ContinuationCuts.Cut (source request)),
    result = .Ok execution ∧ execution.source = source request ∧
    returnedSlot = some (prepare (source request) bit) ∧
    cut.completed = some execution ∧
    Desc.Vave.ContinuationCuts.Reached checked bit before origin frame cut after ∧
    Desc.Vave.ContinuationCuts.Exports after origin frame (cut.current origin) ∧
    after.trace.val = before.trace.val ++ cut.events

/-- The supplied caller execution retains the complete request-derived source. -/
theorem CallerReturnContract.source_eq {request : vave.continuation.caller.Request}
    {checked : Checked (source request)} {bit : Bool} {before after : desc.Store}
    {origin : Claim} {frame : List Claim} {execution : vave.continuation.Execution}
    {returnedSlot : Option vave.continuation.Prepared}
    (contract : CallerReturnContract checked bit before after origin frame (.Ok execution) returnedSlot) :
    execution.source = source request := by
  obtain ⟨actualExecution, _, sameResult, sameSource, _⟩ := contract
  have same : execution = actualExecution := core.result.Result.Ok.inj sameResult
  exact (congrArg vave.continuation.Execution.source same).trans sameSource

/-- Every contracted caller result retains the exact request-derived prepared slot. -/
theorem CallerReturnContract.prepared_eq {request : vave.continuation.caller.Request}
    {checked : Checked (source request)} {bit : Bool} {before after : desc.Store}
    {origin : Claim} {frame : List Claim}
    {result : core.result.Result vave.continuation.Execution vave.continuation.caller.Error}
    {returnedSlot : Option vave.continuation.Prepared}
    (contract : CallerReturnContract checked bit before after origin frame result returnedSlot) :
    returnedSlot = some (prepare (source request) bit) := by
  obtain ⟨_, _, _, _, stored, _⟩ := contract
  exact stored

/-- Completion, exports and trace accounting stay together at the supplied execution's cut. -/
theorem CallerReturnContract.completed_cut {request : vave.continuation.caller.Request}
    {checked : Checked (source request)} {bit : Bool} {before after : desc.Store}
    {origin : Claim} {frame : List Claim} {execution : vave.continuation.Execution}
    {returnedSlot : Option vave.continuation.Prepared}
    (contract : CallerReturnContract checked bit before after origin frame (.Ok execution) returnedSlot) :
    ∃ cut : Desc.Vave.ContinuationCuts.Cut (source request),
      cut.completed = some execution ∧
      Desc.Vave.ContinuationCuts.Reached checked bit before origin frame cut after ∧
      Desc.Vave.ContinuationCuts.Exports after origin frame (cut.current origin) ∧
      after.trace.val = before.trace.val ++ cut.events := by
  obtain ⟨actualExecution, cut, sameResult, _, _, completed, reached, exports, trace⟩ := contract
  have same : execution = actualExecution := core.result.Result.Ok.inj sameResult
  subst actualExecution
  exact ⟨cut, completed, reached, exports, trace⟩

/-- Both entry-point contracts use the same request-derived checking evidence and first bit.
The plain conclusion inverts a supplied caller return; the protected conclusion
keeps its independent provider and returning-dispatch premises. -/
theorem inputs_entrypoint_contract {request : vave.continuation.caller.Request}
    (inputs : Caller.Inputs request) :
    Admitted request ∧ ∃ checked : Checked (source request), ∃ bit,
      checked.record.cases = ⟨request.empty, inputs.code⟩ ∧
      request.captures.val.length = request.template.assignment.«parameters».val ∧
      first_captured_record (source request) = ok (request.first, bit) ∧
      vave.continuation.Prepared.new (source request) = ok (prepare (source request) bit) ∧
      (∀ (slot returnedSlot : Option vave.continuation.Prepared)
        (before after : desc.Store) (origin : Claim) (frame : List Claim)
        (result : core.result.Result vave.continuation.Execution vave.continuation.caller.Error),
        Ready checked bit before origin frame →
        vave.continuation.caller.run request slot before origin.handle =
          ok (result, returnedSlot, after) →
        CallerReturnContract checked bit before after origin frame result returnedSlot) ∧
      ∀ (R E : Type) (reserve : desc.prepared.Reservation R E)
        (log : R → List Desc.Prepared.Schedule.Attempt)
        (_tracks : Desc.Prepared.Schedule.Tracks reserve log)
        (_contents : Desc.Prepared.ReservationContents reserve)
        (before after : desc.Store) (origin : Claim) (frame : List Claim)
        (limits : desc.prepared.Limits) (initial final : R)
        (execution : vave.continuation.protected.Execution E),
        Ready checked bit before origin frame →
        vave.continuation.protected.run (factory reserve) (prepare (source request) bit)
            before origin.handle limits initial = ok (execution, after, final) →
        RunContract checked bit before after origin frame log initial final execution := by
  obtain ⟨admitted, checked, bit, cases, count, first, prepared, protectedReturns⟩ := inputs_contract inputs
  refine ⟨admitted, checked, bit, cases, count, first, prepared, ?_, protectedReturns⟩
  intro slot returnedSlot before after origin frame result ready returned
  let formation : Caller.Formation request :=
    { consumer := (source request).program.consumer
      program := (source request).program
      source := source request
      checked := checked
      consumerCall := admitted.1
      programCall := admitted.2.1
      captureCall := admitted.2.2 }
  obtain ⟨execution, actualAfter, run, derivation⟩ := run_spec checked bit ready
  have actual := formation.run_of_prepared slot before actualAfter origin.handle
    (prepare (source request) bit) execution prepared run
  have same := Result.ok.inj (returned.symm.trans actual)
  obtain ⟨sameResult, sameRest⟩ := Prod.mk.inj same
  obtain ⟨sameSlot, sameAfter⟩ := Prod.mk.inj sameRest
  subst after
  have sameSource : execution.source = source request := by cases derivation <;> rfl
  obtain ⟨cut, reached, completed⟩ := Desc.Vave.ContinuationCuts.derivation_reached derivation
  exact ⟨execution, cut, sameResult, sameSource, sameSlot, completed, reached,
    reached.exports ready.owns, reached.trace⟩

end Minerva.Verification.Vave.ProtectedCaller

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.source

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.Admitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.Admitted

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.formation_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.formation_source

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.formation_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.formation_admitted

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.inputs_admit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.inputs_admit

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.RunContract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.RunContract

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.RunContract.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.RunContract.source_eq

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.inputs_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.inputs_contract

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract.source_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract.source_eq

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract.prepared_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract.prepared_eq

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract.completed_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.CallerReturnContract.completed_cut

/-- info: 'Minerva.Verification.Vave.ProtectedCaller.inputs_entrypoint_contract' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.ProtectedCaller.inputs_entrypoint_contract
