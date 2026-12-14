import Desc.Prepared
import Desc.JudgmentExamples
import Desc.Source

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc.Prepared.Examples

private def faultState : desc.State := freshState 0#usize 1#u64

private def faultInput : desc.prepared.Prepared := {
  store := {
    identity := 0#u32, resources := ⟨[faultState], by scalar_tac⟩,
    leases := ⟨[0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event },
  renewed := { store := 0#u32, key := 0#usize, lease := 1#u64 },
  state := { faultState with epoch := 1#u64, allowance := 0#u64, «prefix» := ⟨[true], by scalar_tac⟩ },
  trace := ⟨[.Write 0#usize true, .Fault], by scalar_tac⟩,
  outcome := {
    tag := .Fault, history := alloc.vec.Vec.new desc.Packet, resource := none,
    trace := ⟨[.Write 0#usize true, .Fault], by scalar_tac⟩ } }

private theorem fault_evaluation :
    desc.run_admitted (Source.primitive .FaultAfterAppend true) (Slice.new Bool) faultState =
      ok faultInput.outcome := by
  have he : 0#u64 ≠ core.num.U64.MAX := by decide
  have ha : 0#u64 + 1#u64 = ok 1#u64 := by
    obtain ⟨next, hn, hv⟩ := spec_imp_exists
      (U64.add_spec (x := 0#u64) (y := 1#u64) (by scalar_tac))
    have hn' : next = 1#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [hn'] using hn
  have hs : 1#u64 - 1#u64 = ok 0#u64 := by
    obtain ⟨next, hn, hv⟩ := spec_imp_exists
      (U64.sub_spec (x := 1#u64) (y := 1#u64) (by scalar_tac))
    have hn' : next = 0#u64 := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [hn'] using hn
  have hi : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨next, hn, hv⟩ := spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have hn' : next = 1#usize := UScalar.eq_of_val_eq (by simpa using hv)
    simpa [hn'] using hn
  obtain ⟨trace, ht, htv⟩ := append_all_spec (alloc.vec.Vec.new desc.Event)
    faultInput.outcome.trace.deref (by simp [faultInput]; scalar_tac)
  have ht' : trace = faultInput.outcome.trace := Subtype.ext (by simpa [deref_val] using htv)
  subst trace
  obtain ⟨history, hh, hhv⟩ := append_packets_spec (alloc.vec.Vec.new desc.Packet)
    (alloc.vec.Vec.new desc.Packet).deref (by scalar_tac)
  have hh' : history = alloc.vec.Vec.new desc.Packet := Subtype.ext (by simpa [deref_val] using hhv)
  subst history
  simp only [faultInput] at ht
  simp only [desc.run_admitted, state_clone, bind_tc_ok]
  unfold desc.run_admitted_loop
  rw [loop.eq_1]
  simp [desc.run_admitted_loop.body, Source.primitive, Source.kind, faultState,
    freshState, faultInput, core.option.Option.is_none, state_clone,
    desc.primitive, desc.read, desc.pair, desc.single, alloc.vec.Vec.push,
    alloc.vec.Vec.index_usize, Slice.index_usize, U32.max, U32.numBits, he, ha, hs, hi, ht, hh]
  rw [loop.eq_1]
  simp

private def faultOrigin : Claim :=
  ⟨{ store := 0#u32, key := 0#usize, lease := 0#u64 }, faultState⟩

private theorem fault_ready : Ready faultInput faultOrigin (Source.request .FaultAfterAppend true) := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, fault_evaluation, ?_, rfl⟩
  · exact view_live (show Wf faultInput.store from rfl)
      (show Current faultInput.store faultOrigin.handle from ⟨rfl, rfl⟩) rfl
  · have appended : AppendTransition faultOrigin.state true faultInput.state :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact appended.replay rfl

/-- The selected faulting step commits its write and retains the pre-write buffers. -/
theorem fault_after_write_handoff :
    ∃ receipt after,
      desc.prepared.prepared_commit_extraction_root faultInput =
        ok (receipt, { faultInput with store := after }) ∧
      desc.Store.run faultInput.store (Source.primitive .FaultAfterAppend true)
        faultOrigin.handle (Slice.new Bool) = ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      receipt.outcome.tag = .Fault ∧ receipt.outcome.history.val = [] ∧ receipt.owner = none ∧
      after.resources.val = [faultInput.state] ∧ after.leases.val = [1#u64] ∧
      after.trace.val = [.Write 0#usize true, .Fault] ∧
      receipt.retired_state = faultState ∧ receipt.retired_trace.val = [] ∧
      desc.Store.view after faultOrigin.handle = ok (.Err .Stale) := by
  refine ⟨retained faultInput fault_ready.bounds, committed faultInput,
    root_eq faultInput fault_ready.bounds, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
    fault_ready.retired_state, rfl, fault_ready.stale⟩
  have call := fault_ready.correspondence
  rw [commit_eq faultInput fault_ready.bounds] at call
  exact call.symm

/-- In-range storage alone permits reissuing the consumed generation. -/
theorem bounds_do_not_establish_ready :
    ∃ p : desc.prepared.Prepared, Bounds p ∧
      ∀ request : Request, ¬ Ready p ⟨p.renewed, p.state⟩ request := by
  let state := freshState 0#usize 1#u64
  let store : desc.Store := {
    identity := 0#u32, resources := ⟨[state], by scalar_tac⟩,
    leases := ⟨[0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event }
  let p : desc.prepared.Prepared := {
    store, renewed := { store := 0#u32, key := 0#usize, lease := 0#u64 }, state,
    trace := alloc.vec.Vec.new desc.Event,
    outcome := {
      tag := .Ok, history := alloc.vec.Vec.new desc.Packet,
      resource := some state, trace := alloc.vec.Vec.new desc.Event } }
  refine ⟨p, ⟨by simp [p, store], by simp [p, store]⟩, ?_⟩
  intro request ready
  have invalid := ready.generation
  change (0 : Nat) = 0 + 1 at invalid
  omega

theorem missing_trace_rejected {p : desc.prepared.Prepared} {origin : Claim} {request : Request}
    (missing : p.trace.val ≠ p.store.trace.val ++ p.outcome.trace.val) : ¬ Ready p origin request :=
  fun h => missing h.trace

theorem wrong_returned_state_rejected {p : desc.prepared.Prepared} {origin : Claim}
    {request : Request} {state : desc.State}
    (returned : p.outcome.resource = some state) (wrong : p.state ≠ state) :
    ¬ Ready p origin request := by
  intro h
  exact wrong (by simpa [StoredOutcome, returned] using h.stored)

/-- An inhabited source contract produces a complete logical handoff. -/
theorem admitted_append_handoff (store : desc.Store) (origin : Claim) (bit tag : Bool)
    (hwf : Wf store) (hv : desc.Store.view store origin.handle = ok (.Ok origin.state))
    (hlt : origin.handle.lease.val < U64.max)
    (room : StoreRunRoom store (JudgmentExamples.appendProgram bit tag) origin.state) :
    ∃ p receipt after,
      p.store = store ∧
      desc.prepared.prepared_commit_extraction_root p = ok (receipt, { p with store := after }) ∧
      desc.Store.run store (JudgmentExamples.appendProgram bit tag) origin.handle (Slice.new Bool) =
        ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      receipt.retired_state = origin.state ∧ receipt.retired_trace = store.trace ∧
      desc.Store.view after origin.handle = ok (.Err .Stale) := by
  let request : Request := ⟨JudgmentExamples.appendProgram bit tag, Slice.new Bool,
    JudgmentExamples.append_admitted bit tag, rfl⟩
  obtain ⟨p, hp, ready⟩ := realizable store origin request hwf hv hlt room
  obtain ⟨receipt, after, committed, run, _, _, retired, trace, _, stale⟩ := ready.handoff
  exact ⟨p, receipt, after, hp, committed, hp ▸ run, retired, hp ▸ trace, stale⟩

/-- A later accepted call makes the retained first owner stale even if it faults. -/
theorem later_commit_does_not_restore_first_owner
    {first second : desc.prepared.Prepared} {firstOrigin secondOrigin : Claim}
    {firstRequest secondRequest : Request}
    (firstReady : Ready first firstOrigin firstRequest)
    (secondReady : Ready second secondOrigin secondRequest)
    (entered : (retained first firstReady.bounds).owner = some secondOrigin.handle) :
    ∃ handle,
      desc.prepared.Receipt.impl.owner (retained first firstReady.bounds) = ok (some handle) ∧
      desc.Store.view (committed second) handle = ok (.Err .Stale) ∧
      desc.prepared.Receipt.impl.outcome (retained first firstReady.bounds) = ok first.outcome := by
  exact ⟨secondOrigin.handle, congrArg ok entered, secondReady.stale,
    retained_outcome first firstReady.bounds⟩

end Desc.Prepared.Examples

/-- info: 'Desc.Prepared.Examples.fault_after_write_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Examples.fault_after_write_handoff

/-- info: 'Desc.Prepared.Examples.bounds_do_not_establish_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Examples.bounds_do_not_establish_ready

/-- info: 'Desc.Prepared.Examples.missing_trace_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Examples.missing_trace_rejected

/-- info: 'Desc.Prepared.Examples.wrong_returned_state_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Examples.wrong_returned_state_rejected

/-- info: 'Desc.Prepared.Examples.admitted_append_handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Examples.admitted_append_handoff

/-- info: 'Desc.Prepared.Examples.later_commit_does_not_restore_first_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Examples.later_commit_does_not_restore_first_owner
