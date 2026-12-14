import Minerva.Verification.Desc.PreparedDenial

/-! Positive generated-branch controls and refusal/custody countercontrols.
The counter trace counts semantic retirements, not native destructor calls. -/

namespace Minerva.Verification.Desc.PreparedDenial.Examples

open Aeneas Aeneas.Std Result affectio
open _root_.Desc.Prepared PreparedCustody

/-- Two actual successful reservation responses and their helper returns precede
the packet denial. The whole factory refusal is derived, not a premise. -/
theorem packet_denial_has_live_initialized_locals {R E : Type}
    {reserve : desc.prepared.Reservation R E} {input : Input R}
    (frame : Traced reserve input) (nonfault : Schedule.faulted frame.tag = false)
    (error : E) (next : R) (denied : reserve.packets frame.next 1#usize = ok (.Err error, next)) :
    ∃ cut : Cut reserve input (.Storage error) next,
      cut.phase = .packets ∧ cut.payloads = [.booleans frame.bits, .events frame.trace] ∧
      cut.phase.cleanup = [.trace, .statePrefix] ∧
      desc.prepared.prepared_factory_extraction_root reserve input.store input.program input.owner
        input.env input.limits input.storage = ok (.Err (.Storage error), (fun _ => input.store), next) := by
  let cut := Cut.packets frame nonfault error next denied
  exact ⟨cut, rfl, rfl, rfl, cut.factory_returns⟩

/-- The latest denial retains all five actual supplied fields. The resource
retires before the nested packet view, then the outer packet backing. -/
theorem cumulative_denial_has_five_initialized_fields {R E : Type}
    {reserve : desc.prepared.Reservation R E} {input : Input R}
    (frame : Resourced reserve input) (error : E) (next : R)
    (denied : desc.prepared.fill_cumulative reserve frame.resourceStorage frame.admission.trace_length
      input.store.trace.deref frame.trace.deref = ok (.Err (.Storage error), next)) :
    ∃ cut : Cut reserve input (.Storage error) next,
      cut.payloads = [.booleans frame.bits, .events frame.trace, .packets frame.history,
        .booleans frame.packetView.prefix, .booleans frame.resource.prefix] ∧
      cut.phase.cleanup = [.resourcePrefix, .packetView, .history, .trace, .statePrefix] ∧
      desc.prepared.materialize reserve input.store input.program input.owner input.env input.limits
        input.storage = ok (.Err (.Storage error), next) := by
  let cut := Cut.cumulative frame error next denied
  exact ⟨cut, rfl, rfl, cut.returns⟩

theorem wrong_allocation_birth_rejected (observed : Native.Observation) (actual wrong : Cell)
    (attached : observed.Matches actual) (different : actual.token ≠ wrong.token) :
    ¬ observed.Matches wrong :=
  fun other => different (Native.Observation.matches_same_lifetime attached other)

theorem nested_history_cleanup_order_checked :
    Phase.resource.cleanup = [.tuplePacketView, .tupleHistory, .trace, .statePrefix] ∧
      Phase.resource.cleanup ≠ [.tupleHistory, .tuplePacketView, .trace, .statePrefix] := by
  exact ⟨rfl, by decide⟩

private def counterRelease (before : Nat) (_cell : Cell) (after : Nat) : Prop := after = before + 1

/-- The declared two-field sequence has two distinct executed retirement units. -/
theorem two_retirements_construct (trace state : Cell) :
    Cleanup.Steps counterRelease 0 [trace, state] [trace, state] 2 [] :=
  .cons rfl (.cons rfl (.nil _ _))

theorem incomplete_cleanup_rejected {W : Type} {release : W → Cell → W → Prop}
    {before pending actions after remaining} (actual : Cleanup.Steps release before pending actions after remaining)
    (debt : remaining ≠ []) : actions ≠ pending :=
  fun completed => debt (actual.complete_iff.mpr completed)

theorem duplicate_cleanup_rejected {W : Type} (release : W → Cell → W → Prop)
    (before after : W) (cell : Cell) (remaining : List Cell) :
    ¬ Cleanup.Steps release before [cell] [cell, cell] after remaining := by
  intro actual
  have lengths := congrArg List.length actual.partition
  simp at lengths

theorem nonreturning_cleanup_has_no_completed_cut {W : Type} (release : W → Cell → W → Prop)
    (before : W) (cell : Cell) (tail : List Cell)
    (blocked : ∀ after, ¬ release before cell after) :
    ∀ after, ¬ Cleanup.Steps release before (cell :: tail) (cell :: tail) after [] := by
  intro after actual
  cases actual with
  | cons head _ => exact blocked _ head

/-- A provider that leaves its state unchanged on denial cannot implement the
counted pool policy. This applies to the concrete Bank's Sequence denial. -/
theorem unchanged_denial_rejects_counted_policy {R E : Type}
    (reserve : desc.prepared.Reservation R E) (snapshot : R → Pool.Snapshot)
    (native : Pool.NativeBacking R) (storage : R) (length : Usize) (error : E)
    (denied : reserve.events storage length = ok (.Err error, storage)) :
    ¬ Pool.Law reserve snapshot native := by
  intro law
  have response := law.events storage length (.Err error) storage denied
  change snapshot storage = Pool.denied (snapshot storage) at response
  have attempts := congrArg Pool.Snapshot.attempts response
  simp only [Pool.denied] at attempts
  omega

theorem outer_failure_has_no_return_cut {R E : Type} (reserve : desc.prepared.Reservation R E)
    (input : Input R) (failure : Error)
    (failed : desc.prepared.materialize reserve input.store input.program input.owner input.env
      input.limits input.storage = .fail failure) :
    ∀ error next, ¬ Nonempty (Cut reserve input error next) := by
  intro error next ⟨cut⟩
  have returned := cut.returns
  rw [failed] at returned
  cases returned

/-- A returned error's own resources survive actual completed construction
cleanup. They are distinct from construction debt and cannot be discarded. -/
theorem owned_error_survives_cleanup {E W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (effects : Cleanup.Effects platform owns release spent) (interpret : E → List Cell)
    (error : desc.prepared.PrepareError E) {before after : W} {pending actions : List Cell}
    (custody : Custody platform (owns before) (pending ++ errorFootprint interpret error))
    (actual : Cleanup.Steps release before pending actions after []) :
    Custody platform (owns after) (errorFootprint interpret error) := by
  simpa using actual.preserves effects (errorFootprint interpret error) custody

theorem zero_capacity_supplied_field_is_charged {W : Type} {platform : Platform}
    {owns : W → Token → Backing.Storage → Prop} {release : W → Cell → W → Prop} {spent : W → Nat}
    (effects : Cleanup.Effects platform owns release spent) {before after : W} {cell : Cell}
    (valid : cell.Valid platform (owns before)) (zero : cell.buffer.storage.capacity = 0)
    (actual : release before cell after) : cell.token = none ∧ spent after = spent before + 1 :=
  ⟨Cell.zero_capacity valid zero, effects.charged _ _ _ actual⟩

end Minerva.Verification.Desc.PreparedDenial.Examples

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.packet_denial_has_live_initialized_locals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.packet_denial_has_live_initialized_locals

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.cumulative_denial_has_five_initialized_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.cumulative_denial_has_five_initialized_fields

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.wrong_allocation_birth_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.wrong_allocation_birth_rejected

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.nested_history_cleanup_order_checked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.nested_history_cleanup_order_checked

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.two_retirements_construct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.two_retirements_construct

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.incomplete_cleanup_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.incomplete_cleanup_rejected

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.duplicate_cleanup_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.duplicate_cleanup_rejected

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.nonreturning_cleanup_has_no_completed_cut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.nonreturning_cleanup_has_no_completed_cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.unchanged_denial_rejects_counted_policy' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.unchanged_denial_rejects_counted_policy

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.outer_failure_has_no_return_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.outer_failure_has_no_return_cut

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.owned_error_survives_cleanup' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.owned_error_survives_cleanup

/-- info: 'Minerva.Verification.Desc.PreparedDenial.Examples.zero_capacity_supplied_field_is_charged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.PreparedDenial.Examples.zero_capacity_supplied_field_is_charged
