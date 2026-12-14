import Minerva.Verification.Desc.ResourceRealization

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.ResourceRealization.Examples

open _root_.Desc _root_.Desc.FrameSchedule

private def fault (bit : Bool) : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := .FaultAfterAppend, term := .Constant bit, tag := false }], by scalar_tac⟩ }

private theorem fault_scoped (bit : Bool) : Scoped (fault bit) := by
  simp [Scoped, fault, ScopedTerm]

private theorem fault_returns (bit : Bool) (env : Slice Bool) (state : desc.State)
    (allowance : state.allowance ≠ 0#u64) (epoch : state.epoch ≠ core.num.U64.MAX)
    (room : state.prefix.val.length < Usize.max) :
    ∃ outcome, desc.run_admitted (fault bit) env state = ok outcome ∧
      outcome.tag = .Fault ∧ outcome.resource = none ∧
      outcome.trace.val = [.Write state.key bit, .Fault] := by
  obtain ⟨result, primitive, _, provenance⟩ := primitive_total
    { kind := .FaultAfterAppend, term := .Constant bit, tag := false }
    env (initialPacket state) state (by simp [ScopedTerm]) room
  obtain ⟨read, evaluated, trace⟩ := provenance
  obtain rfl : read = bit := by simpa [desc.read] using evaluated.symm
  simp only [allowance, epoch, ↓reduceIte] at trace
  obtain ⟨after, _, outcome, rfl, tag, _, resource, events⟩ := trace
  exact ⟨outcome, run_single_stopped (fault read) env state _ outcome rfl primitive, tag, resource, events⟩

private theorem first_live :
    Realizes (Frame.pairStore 0#u64) (.handle (Frame.first 0#u64).handle)
      (.live (Frame.first 0#u64).state) [Frame.second] := Frame.pair_owns 0#u64

/-- An actual fault commits its write, preserves the other claim, and leaves the
retained schedule handle consumed rather than live. -/
theorem committed_fault_control :
    ∃ outcome after,
      desc.Store.run (Frame.pairStore 0#u64) (fault true) (Frame.first 0#u64).handle Frame.noArgs =
        ok (.Ok (outcome, none), after) ∧
      outcome.tag = .Fault ∧ after.trace.val = [.Write 0#usize true, .Fault] ∧
      after.resources.val[0]?.map (fun state => state.prefix.val) = some [true] ∧
      Realizes after (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] := by
  obtain ⟨outcome, stored, next, trace, evaluation, _, _, _, appended, _, runState, call⟩ :=
    Frame.accepted (Frame.pair_owns 0#u64) (fault true) Frame.noArgs (fault_scoped true) rfl
      (by simp [Frame.first]; scalar_tac)
      ⟨by simp [fault, Frame.first, Frame.cell]; scalar_tac,
       by simp [fault, Frame.pairStore]; scalar_tac⟩
  obtain ⟨outcome', evaluation', tag, resource, events⟩ :=
    fault_returns true Frame.noArgs (Frame.first 0#u64).state (by decide) (by decide)
      (by simp [Frame.first, Frame.cell]; scalar_tac)
  rw [evaluation] at evaluation'
  cases evaluation'
  have executed := call
  simp only [resource, Option.map_none] at executed
  have realization := run_realizes first_live (fault true) Frame.noArgs (fault_scoped true)
    ⟨by simp [fault, Frame.first, Frame.cell]; scalar_tac,
     by simp [fault, Frame.pairStore]; scalar_tac⟩ executed
  have writtenPrefix := runState.replay.prefix_eq
  simp only [events, writeBits, Frame.first, Frame.cell, List.nil_append] at writtenPrefix
  refine ⟨outcome, _, executed, tag, ?_, ?_, ?_⟩
  · simpa [Frame.pairStore, ResourceRealization.events, events, Frame.first, Frame.cell] using realization.2
  · simp [Frame.pairStore, Frame.first, writtenPrefix]
  · simpa [nextStatus, resource, Holding.ofRun] using realization.1

/-- Both the consumed old generation and a current generation of a closed key fail
to realize live authority; the close's event remains visible. -/
theorem closed_control :
    ∃ after, desc.Store.close (Frame.pairStore 0#u64) (Frame.first 0#u64).handle = ok (.Ok (), after) ∧
      after.trace.val = [.Close 0#usize 0#usize] ∧
      Realizes after (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] ∧
      ∀ current, current.key = 0#usize → Current after current →
        desc.Store.view after current = ok (.Err .Closed) ∧
          ¬ Realizes after (.handle current) (.live (Frame.first 0#u64).state) [Frame.second] := by
  obtain ⟨next, trace, _, _, _, call⟩ := Frame.closed (Frame.pair_owns 0#u64)
    (by simp [Frame.first]; scalar_tac) (by simp [Frame.pairStore]; scalar_tac)
  have realization := close_realizes first_live (by simp [Frame.pairStore]; scalar_tac) call
  obtain ⟨result, after, checked, post⟩ := first_live.close (by simp [Frame.pairStore]; scalar_tac)
  dsimp only [owner] at checked post
  rw [call] at checked
  cases checked
  refine ⟨_, call, ?_, realization.1, ?_⟩
  · have traced := realization.2
    have zero : alloc.vec.Vec.len (Frame.first 0#u64).state.prefix = 0#usize :=
      UScalar.eq_of_val_eq rfl
    change trace.val = [] ++ [.Close 0#usize (alloc.vec.Vec.len (Frame.first 0#u64).state.prefix)] at traced
    simpa [zero] using traced
  · intro current key isCurrent
    have closed := post.2.2.2 current key isCurrent
    exact ⟨closed, refused_not_live closed⟩

/-- A foreign incoming handle is refused unchanged and is not a terminal event or
a live input. No consumed certificate is manufactured by this refusal. -/
theorem foreign_metadata_control :
    let foreign : desc.Handle := { (Frame.first 0#u64).handle with store := 8#u32 }
    desc.Store.run (Frame.pairStore 0#u64) (Frame.write true) foreign Frame.noArgs =
      ok (.Err .Foreign, Frame.pairStore 0#u64) ∧
    ¬ Realizes (Frame.pairStore 0#u64) (.handle foreign) (.live (Frame.first 0#u64).state) [Frame.second] ∧
    ¬ Terminal (.run (.Err .Foreign)) := by
  dsimp only
  have foreign := view_foreign (store := Frame.pairStore 0#u64)
    (handle := { (Frame.first 0#u64).handle with store := 8#u32 }) (by decide)
  exact ⟨run_refused _ _ foreign, refused_not_live foreign, False.elim⟩

/-- Exhaustion is a startup refusal: the supplied current claim is retained. -/
theorem exhausted_live_control :
    desc.Store.advance (Frame.pairStore 18446744073709551615#u64) (Frame.first 18446744073709551615#u64).handle =
      ok (.Err .Exhausted, Frame.pairStore 18446744073709551615#u64) ∧
    Realizes (Frame.pairStore 18446744073709551615#u64) (.handle (Frame.first 18446744073709551615#u64).handle)
      (nextStatus (.live (Frame.first 18446744073709551615#u64).state) (.advance (.Err .Exhausted))) [Frame.second] := by
  have owned : Realizes (Frame.pairStore 18446744073709551615#u64)
      (.handle (Frame.first 18446744073709551615#u64).handle) (.live (Frame.first 18446744073709551615#u64).state)
      [Frame.second] := Frame.pair_owns 18446744073709551615#u64
  exact ⟨advance_exhausted owned.head (by simp [Frame.first]; scalar_tac), owned⟩

/-- A successful generated write returns a current owner of the same resource and
the exact endpoint; its complete ordered event is retained. -/
theorem renewed_success_control :
    ∃ outcome after current endpoint,
      desc.Store.run (Frame.pairStore 0#u64) (Frame.write true) (Frame.first 0#u64).handle Frame.noArgs =
        ok (.Ok (outcome, some current), after) ∧
      outcome.trace.val = [.Write 0#usize true] ∧
      Realizes after (.handle current) (.live endpoint) [Frame.second] ∧
      resourceId current = resourceId (Frame.first 0#u64).handle := by
  obtain ⟨outcome, endpoint, next, trace, events, _, _, _, call, endpointOwned⟩ :=
    Frame.write_accepted (Frame.pair_owns 0#u64) true Frame.noArgs rfl (by decide) (by decide)
      (by simp [Frame.first, Frame.cell]; scalar_tac) (by simp [Frame.first]; scalar_tac)
      (by simp [Frame.pairStore]; scalar_tac)
  let current : desc.Handle :=
    { store := (Frame.pairStore 0#u64).identity, key := (Frame.first 0#u64).handle.key, lease := next }
  let after : desc.Store := { Frame.pairStore 0#u64 with
    resources := (Frame.pairStore 0#u64).resources.set (Frame.first 0#u64).handle.key endpoint,
    leases := (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key next, trace }
  have executed : step (.run (Frame.write true) Frame.noArgs) (.handle (Frame.first 0#u64).handle)
      (Frame.pairStore 0#u64) = ok ((.run (.Ok (outcome, some current)), .handle current), after) := by
    simp [step, call, Holding.ofRun, current, after]
  have active : Realizes after (.handle current) (.live endpoint) [Frame.second] := endpointOwned
  refine ⟨outcome, after, current, endpoint, call, events, endpointOwned, ?_⟩
  exact step_same_resource first_live active executed

/-- A stale suspension-shaped metadata value cannot be re-entered or discarded.
The actual generated refusals return that same value and grant no live authority. -/
theorem stale_saved_once_control :
    ∃ after, Realizes after (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] ∧
      ∀ once : desc.Once, once.handle = (Frame.first 0#u64).handle →
        desc.Once.force once after = ok (.Err (.Stale, once), after) ∧
        desc.Once.discard once after = ok (.Err (.Stale, once), after) ∧
        ¬ Realizes after (.suspended once) (.live (Frame.first 0#u64).state) [Frame.second] := by
  obtain ⟨_, after, _, _, _, _, consumed⟩ := committed_fault_control
  refine ⟨after, consumed, ?_⟩
  intro once handle
  have stale : desc.Store.view after once.handle = ok (.Err .Stale) := by
    simpa [owner, handle] using consumed.2.stale
  exact ⟨force_refused stale, discard_refused stale, refused_not_live stale⟩

/-- A generated operation on the other owned key preserves the fault's consumed
certificate. It is an actual subsequent step, not only equality of refused views. -/
theorem fault_then_other_key_control :
    ∃ before after reply output,
      Realizes before (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] ∧
      step .advance (.handle Frame.second.handle) before = ok ((reply, output), after) ∧
      Consumed after (.handle (Frame.first 0#u64).handle) := by
  obtain ⟨_, before, _, _, _, _, consumed⟩ := committed_fault_control
  obtain ⟨result, after, call, _⟩ := consumed.1.advance (claim := Frame.second) (frame := [])
  have executed : step .advance (.handle Frame.second.handle) before =
      ok ((.advance result, Holding.ofAdvance Frame.second.handle result), after) := by simp [step, call]
  exact ⟨before, after, _, _, consumed, executed,
    consumed_frame_step consumed.2 consumed.1.invariant.shape (by decide) executed⟩

/-- Pure returns of distinct Booleans retain this same realized nonempty owner.
The empty-component collapse has no decoder for their observable result. -/
theorem retained_boolean_control :
    (footprint [Frame.first 0#u64]).Nonempty ∧
      ¬ ∃ observe : Unit → Bool, ∀ bit,
        observe ((fun _ : Bool × Holding => ()) (bit, .handle (Frame.first 0#u64).handle)) = bit := by
  have separated := retained_boolean_separates first_live (fun _ : Bool × Holding => ()) rfl
  exact ⟨separated.2.2.1, separated.2.2.2⟩

end Minerva.Verification.Desc.ResourceRealization.Examples

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.committed_fault_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.committed_fault_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.closed_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.closed_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.foreign_metadata_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.foreign_metadata_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.exhausted_live_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.exhausted_live_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.renewed_success_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.renewed_success_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.stale_saved_once_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.stale_saved_once_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.fault_then_other_key_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.fault_then_other_key_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.Examples.retained_boolean_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.Examples.retained_boolean_control
