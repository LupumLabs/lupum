import Desc.PreparedFactory

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.FactoryExamples

private def denied : desc.prepared.Reservation Nat Unit := {
  booleans := fun attempts _ => ok (.Err (), attempts + 1)
  events := fun attempts _ => ok (.Err (), attempts + 1)
  packets := fun attempts _ => ok (.Err (), attempts + 1) }

theorem denied_contents : ReservationContents denied := by
  constructor <;> intros <;> simp [denied] at *

/-- A rejected reservation preserves the store without resetting provider state. -/
theorem first_denial_retains_attempt (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (admission : desc.prepared.Admission) (attempts : Nat)
    (admitted : desc.prepared.admit Unit store program handle env limits = ok (.Ok admission)) :
    desc.prepared.prepared_factory_extraction_root denied store program handle env limits attempts =
      ok (.Err (.Storage ()), (fun _ => store), attempts + 1) := by
  obtain ⟨before, checked⟩ := admit_success Unit store program handle env limits admission admitted
  obtain ⟨current, original, _⟩ := view_ok wf checked.view
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.State)
      store.resources handle.key = ok before := by
    rw [vec_index _ _ (current.slot_lt wf), original]
    rfl
  simp [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare,
    desc.prepared.materialize, admitted, index, denied, desc.prepared.reservation_result,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

private def occupied : desc.prepared.Reservation Unit Unit := {
  booleans := fun _ _ => ok (.Ok ⟨[true], by scalar_tac⟩, ())
  events := fun _ _ => ok (.Ok (alloc.vec.Vec.new desc.Event), ())
  packets := fun _ _ => ok (.Ok (alloc.vec.Vec.new desc.Packet), ()) }

/-- A provider cannot prepend unrequested contents to a successful reservation. -/
theorem occupied_rejected : ¬ ReservationContents occupied := by
  intro law
  have empty := law.booleans () 1#usize ⟨[true], by scalar_tac⟩ () rfl
  simp at empty

/-- Fault correspondence applies to the actual factory and both receipt projections. -/
theorem factory_fault_handoff {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program handle
      request.env limits storage = ok (.Ok prepared, back, next))
    (fault : prepared.outcome.resource = none) :
    ∃ before receipt after,
      desc.prepared.prepared_commit_extraction_root prepared = ok (receipt, { prepared with store := after }) ∧
      desc.Store.run store request.program handle request.env = ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      desc.prepared.receipt_outcome_extraction_root receipt = ok prepared.outcome ∧
      desc.prepared.receipt_owner_extraction_root receipt = ok none ∧
      FaultReplay before prepared.state prepared.outcome.trace.val ∧
      receipt.retired_state = before ∧ receipt.retired_trace = store.trace ∧
      desc.Store.view after handle = ok (.Err .Stale) := by
  obtain ⟨before, same, ready, _⟩ :=
    factory_ready reserve law store wf request handle limits storage next prepared back call
  obtain ⟨receipt, after, commit, run, outcome, owner, retired, trace, _, stale⟩ := ready.handoff
  have replay := ready.fault fault
  exact ⟨before, receipt, after, commit, by simpa [same] using run,
    outcome, by simpa [fault] using owner, replay.2.1, retired, by simpa [same] using trace, stale⟩

end Desc.Prepared.FactoryExamples

/-- info: 'Desc.Prepared.FactoryExamples.denied_contents' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Prepared.FactoryExamples.denied_contents

/-- info: 'Desc.Prepared.FactoryExamples.first_denial_retains_attempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.FactoryExamples.first_denial_retains_attempt

/-- info: 'Desc.Prepared.FactoryExamples.occupied_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.FactoryExamples.occupied_rejected

/-- info: 'Desc.Prepared.FactoryExamples.factory_fault_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.FactoryExamples.factory_fault_handoff
