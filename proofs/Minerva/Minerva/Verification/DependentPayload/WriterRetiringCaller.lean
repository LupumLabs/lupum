import Minerva.Verification.DependentPayload.WriterCorrespondence
import Minerva.Verification.Issy.LifecycleRuntime

/-! Exact normal returns of the generated retiring-owner writer caller.
The two restoration functions retain their distinct generated arguments.
These equations use the established extraction and lifecycle restoration boundary.
They supply no native custody, cancellation or unwind theorem. -/

namespace Minerva.Verification.DependentPayload.WriterRetiringCaller

open Aeneas Aeneas.Std Result
open dependent_writer (Packet Written WriteOutcome)
open dependent_payload.collection (Input)
open dependent_payload.continuation (Completion)
open issy_lifecycle.runtime (Retiring)
open issy_lifecycle.release.borrowed (Borrowed)
open Minerva.Verification.Issy

/-- Replace only the scalar in the original canonical retirement frame. -/
def restoreResource {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (resource : U32) : Retiring S (Borrowed U32 X) :=
  { owner with release := { owner.release with resource } }

/-- The owner callback accepts the latest scalar, keeping the original frame. -/
def resourceBack {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (incoming : Retiring S (Borrowed U32 X)) : Retiring S (Borrowed U32 X) :=
  restoreResource owner incoming.release.resource

/-- The result callback composes write, production and accessor restoration.
Only a supplied Written result replaces the scalar produced by the actual write. -/
def successViewBack {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (packet : Packet) (result : core.result.Result WriteOutcome dependent_payload.continuation.Error) :
    Retiring S (Borrowed U32 X) :=
  restoreResource owner (match result with
    | .Ok (.Written next) => next.writer.resource
    | _ => WriterModel.numeral packet.completion)

theorem restore_fields {S X : Type} (owner : Retiring S (Borrowed U32 X)) (latest : U32) :
    (restoreResource owner latest).incarnation = owner.incarnation ∧
    (restoreResource owner latest).state = owner.state ∧
    (restoreResource owner latest).release.capability = owner.release.capability ∧
    (restoreResource owner latest).brand = owner.brand ∧
    (restoreResource owner latest).release.resource = latest :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two callbacks preserve the original owner even when their arguments do not. -/
theorem restoration_preserves {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (packet : Packet) (result : core.result.Result WriteOutcome dependent_payload.continuation.Error)
    (incoming : Retiring S (Borrowed U32 X)) :
    (successViewBack owner packet result).incarnation = owner.incarnation ∧
    (successViewBack owner packet result).state = owner.state ∧
    (successViewBack owner packet result).release.capability = owner.release.capability ∧
    (successViewBack owner packet result).brand = owner.brand ∧
    (resourceBack owner incoming).incarnation = owner.incarnation ∧
    (resourceBack owner incoming).state = owner.state ∧
    (resourceBack owner incoming).release.capability = owner.release.capability ∧
    (resourceBack owner incoming).brand = owner.brand ∧
    (resourceBack owner incoming).release.resource = incoming.release.resource :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem success_view_written {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (packet : Packet) (next : Written) :
    successViewBack owner packet (.Ok (.Written next)) =
      restoreResource owner next.writer.resource := rfl

theorem success_view_fallback {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (packet : Packet) (error : dependent_payload.continuation.Error) :
    successViewBack owner packet (.Err error) =
      restoreResource owner (WriterModel.numeral packet.completion) ∧
    successViewBack owner packet (.Ok (.ReleasedEarly packet)) =
      restoreResource owner (WriterModel.numeral packet.completion) := ⟨rfl, rfl⟩

/-- Sequential restoration accepts a later scalar without changing either callback's frame. -/
theorem callbacks_restore_latest {S X : Type} (owner : Retiring S (Borrowed U32 X))
    (packet : Packet) (next : Written) (latest : U32) :
    successViewBack owner packet
        (.Ok (.Written { next with writer := { next.writer with resource := latest } })) =
      restoreResource owner latest ∧
    resourceBack owner (successViewBack owner packet
        (.Ok (.Written { next with writer := { next.writer with resource := latest } }))) =
      restoreResource owner latest := ⟨rfl, rfl⟩

/-- The actual generated caller retains the complete producer return and both callbacks. -/
theorem success_exact {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {completion : Completion}
    (owner : Retiring S (Borrowed U32 X))
    (returned : dependent_payload.continuation.run input capacity index remaining =
      ok (.Ok completion, after)) :
    dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Ok (.Written (WriterCorrespondence.written ⟨index, completion⟩)),
        successViewBack owner ⟨index, completion⟩, resourceBack owner, after) := by
  rcases owner with ⟨incarnation, state, ⟨before, capability⟩, brand⟩
  cases brand
  have produced := WriterCorrespondence.produce_exact before returned
  have written := WriterCorrespondence.write_exact (⟨index, completion⟩ : Packet) before
  simp [dependent_writer.write_from_retiring,
    dependent_writer.runtime.Retiring0SBorrowed.resource_mut,
    LifecycleRuntime.resource_mut_exact, produced, written]
  constructor
  · funext result
    cases result with
    | Err error => rfl
    | Ok outcome => cases outcome <;> rfl
  · rfl

/-- Refusal ignores every proposed result, retaining its exact prefix and allowance. -/
theorem refusal_exact {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {error : dependent_payload.continuation.Error}
    (owner : Retiring S (Borrowed U32 X))
    (returned : dependent_payload.continuation.run input capacity index remaining =
      ok (.Err error, after)) :
    dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Err error, (fun _ => owner), resourceBack owner, after) := by
  rcases owner with ⟨incarnation, state, ⟨before, capability⟩, brand⟩
  cases brand
  have produced := WriterExecution.produce_refusal before returned
  simp [dependent_writer.write_from_retiring,
    dependent_writer.runtime.Retiring0SBorrowed.resource_mut,
    LifecycleRuntime.resource_mut_exact, produced]
  rfl

/-- Every normal success comes from its actual selected completion and requested slot. -/
theorem success_actual {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {owner : Retiring S (Borrowed U32 X)}
    {outcome : WriteOutcome}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (returned : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Ok outcome, viewBack, ownerBack, after)) :
    ∃ completion,
      dependent_payload.continuation.run input capacity index remaining =
        ok (.Ok completion, after) ∧
      outcome = .Written (WriterCorrespondence.written ⟨index, completion⟩) ∧
      viewBack = successViewBack owner ⟨index, completion⟩ ∧
      ownerBack = resourceBack owner ∧
      WriterModel.Checked input ⟨index, completion⟩ ∧
      (_root_.DependentPayload.Collection.required input).val < remaining.val ∧
      after.val = remaining.val - (_root_.DependentPayload.Collection.required input).val - 1 := by
  rcases modelEquation : _root_.DependentPayload.Continuation.model input capacity index remaining with
    ⟨result, actualAfter⟩
  have actual : dependent_payload.continuation.run input capacity index remaining =
      ok (result, actualAfter) := by
    rw [_root_.DependentPayload.Continuation.run_exact, modelEquation]
  cases result with
  | Err error =>
      have exactReturn := refusal_exact owner actual
      cases Result.ok.inj (returned.symm.trans exactReturn)
  | Ok completion =>
      have exactReturn := success_exact owner actual
      cases Result.ok.inj (returned.symm.trans exactReturn)
      obtain ⟨enough, work⟩ := _root_.DependentPayload.Continuation.success_work actual
      exact ⟨completion, actual, rfl, rfl, rfl,
        _root_.DependentPayload.Continuation.formed actual, enough, work⟩

/-- Normal refusal recovers the actual producer error, complete callbacks and allowance. -/
theorem refusal_actual {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {owner : Retiring S (Borrowed U32 X)}
    {error : dependent_payload.continuation.Error}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (returned : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Err error, viewBack, ownerBack, after)) :
    dependent_payload.continuation.run input capacity index remaining =
        ok (.Err error, after) ∧
      viewBack = (fun _ => owner) ∧ ownerBack = resourceBack owner ∧
      _root_.DependentPayload.Continuation.OutcomeChecked input index (.Err error) := by
  rcases modelEquation : _root_.DependentPayload.Continuation.model input capacity index remaining with
    ⟨result, actualAfter⟩
  have actual : dependent_payload.continuation.run input capacity index remaining =
      ok (result, actualAfter) := by
    rw [_root_.DependentPayload.Continuation.run_exact, modelEquation]
  cases result with
  | Err error =>
      have exactReturn := refusal_exact owner actual
      cases Result.ok.inj (returned.symm.trans exactReturn)
      exact ⟨actual, rfl, rfl, _root_.DependentPayload.Continuation.returned_checked actual⟩
  | Ok completion =>
      have exactReturn := success_exact owner actual
      cases Result.ok.inj (returned.symm.trans exactReturn)

theorem total {S X : Type} (input : Input) (capacity index remaining : Usize)
    (owner : Retiring S (Borrowed U32 X)) :
    ∃ result viewBack ownerBack after,
      dependent_writer.write_from_retiring input capacity index remaining owner =
        ok (result, viewBack, ownerBack, after) := by
  rcases modelEquation : _root_.DependentPayload.Continuation.model input capacity index remaining with
    ⟨result, after⟩
  have actual : dependent_payload.continuation.run input capacity index remaining =
      ok (result, after) := by
    rw [_root_.DependentPayload.Continuation.run_exact, modelEquation]
  cases result with
  | Err error => exact ⟨_, _, _, _, refusal_exact owner actual⟩
  | Ok completion => exact ⟨_, _, _, _, success_exact owner actual⟩

/-- The caller performs the write but retains the existing explicit release obligation. -/
theorem success_obligation {S X : Type} {input : Input}
    {capacity index remaining after : Usize} {owner : Retiring S (Borrowed U32 X)}
    {outcome : WriteOutcome}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (returned : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Ok outcome, viewBack, ownerBack, after)) :
    ∃ next : Written,
      outcome = .Written next ∧ next.packet.index = index ∧
      WriterModel.Checked input next.packet ∧ WriterCorrespondence.WrittenValid next ∧
      next.writer.resource = WriterModel.numeral next.packet.completion ∧
      WriterModel.Step (.pending next.packet owner.release.resource)
        (.write next.packet) (.written next.packet) ∧
      (WriterModel.State.written next.packet).obligation = some (.release next.packet) ∧
      ¬ WriterModel.Terminal (.written next.packet) ∧
      dependent_writer.Written.release next = ok (.Released next.packet, fun _ => next) ∧
      viewBack (.Ok (.Written next)) = restoreResource owner next.writer.resource ∧
      ownerBack (viewBack (.Ok (.Written next))) = restoreResource owner next.writer.resource := by
  obtain ⟨completion, _, result, view, resource, checked, _, _⟩ := success_actual returned
  subst viewBack
  subst ownerBack
  exact ⟨WriterCorrespondence.written ⟨index, completion⟩, result, rfl, checked,
    WriterCorrespondence.written_valid _, rfl, .write _ _, rfl,
    WriterModel.written_not_terminal _, WriterCorrespondence.release_exact _, rfl, rfl⟩

end Minerva.Verification.DependentPayload.WriterRetiringCaller

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.restoreResource' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.restoreResource

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.resourceBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.resourceBack

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.successViewBack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.successViewBack

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.restore_fields' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.restore_fields

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.restoration_preserves' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.restoration_preserves

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.success_view_written' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.success_view_written

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.success_view_fallback' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.success_view_fallback

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.callbacks_restore_latest' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.callbacks_restore_latest

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.success_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.success_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.refusal_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.refusal_exact

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.success_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.success_actual

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.refusal_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.refusal_actual

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.total

/-- info: 'Minerva.Verification.DependentPayload.WriterRetiringCaller.success_obligation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterRetiringCaller.success_obligation
