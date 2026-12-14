import Minerva.Verification.Desc.ResourceRealization.Forwarding
import Minerva.Verification.Desc.ResourceRealization.SequenceExamples

/-! Concrete model controls. A neutral shell is a ghost descriptor; these proofs
do not implement an allocating public wrapper or a native custody registry. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Minerva.Verification.Desc.ResourceRealization.ForwardingExamples

open _root_.Desc _root_.Desc.FrameSchedule ResourceRealization.Forwarding

private def nested (n : ℕ) (once : desc.Once) : Descriptor := rebuild n (.leaf once)

private theorem nested_erase (n : ℕ) (once : desc.Once) : erase (nested n once) = once :=
  erase_rebuild _ _

private def stopping (fault : Bool) : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := if fault then .FaultAfterAppend else .RefuseAfterAppend, term := .Constant true, tag := false }],
      by scalar_tac⟩ }

private def stopOnce (fault : Bool) : desc.Once :=
  { program := stopping fault, handle := (Frame.first 0#u64).handle, env := noEnv }

private theorem stop_ready (fault : Bool) :
    Admissible (Frame.pairStore 0#u64) (command .force) (.suspended (stopOnce fault))
      (.live (Frame.first 0#u64).state) := by
  constructor
  · simp [stopOnce, stopping, Scoped, ScopedTerm]
  · constructor <;> simp [stopOnce, stopping, Frame.first, Frame.cell, Frame.pairStore] <;> scalar_tac

private theorem force_of_run {once : desc.Once} {store after : desc.Store}
    {payload : desc.Outcome × Option desc.Handle}
    (called : desc.Store.run store once.program once.handle once.env.deref = ok (.Ok payload, after)) :
    nativeCall .force once store = ok (.Ok payload, after) := by
  change desc.Once.force once store = ok (.Ok payload, after)
  dsimp only [desc.Once.force]
  rw [called]
  rfl

private theorem discard_of_close {once : desc.Once} {store after : desc.Store}
    (called : desc.Store.close store once.handle = ok (.Ok (), after)) :
    nativeCall .discard once store = ok (.Ok (), after) := by
  change desc.Once.discard once store = ok (.Ok (), after)
  dsimp only [desc.Once.discard]
  rw [called]
  rfl

private theorem write_ready (lease : Std.U64) (selector : Selector) :
    Admissible (Frame.pairStore lease) (command selector) (.suspended (suspendedWrite lease))
      (.live (Frame.first lease).state) := by
  cases selector with
  | force =>
      refine ⟨Frame.write_scoped true, ?_⟩
      constructor <;> simp [suspendedWrite, Frame.write, Frame.first, Frame.cell, Frame.pairStore] <;> scalar_tac
  | discard => simp [Admissible, Ready, command, Frame.pairStore]; scalar_tac

private theorem exhausted_calls :
    let once := suspendedWrite 18446744073709551615#u64
    let store := Frame.pairStore 18446744073709551615#u64
    nativeCall .force once store = ok (.Err (.Exhausted, once), store) ∧
      nativeCall .discard once store = ok (.Err (.Exhausted, once), store) := by
  dsimp only
  let once := suspendedWrite 18446744073709551615#u64
  let store := Frame.pairStore 18446744073709551615#u64
  have owned : Realizes store (.suspended once) (.live (Frame.first 18446744073709551615#u64).state)
      [Frame.second] := Frame.pair_owns _
  have force : desc.Store.run store once.program once.handle once.env.deref = ok (.Err .Exhausted, store) :=
    run_exhausted owned.head rfl (by simp [once, suspendedWrite]; scalar_tac)
  have discard : desc.Store.close store once.handle = ok (.Err .Exhausted, store) :=
    close_exhausted owned.head (by simp [once, suspendedWrite]; scalar_tac)
  constructor
  · change desc.Once.force once store = ok (.Err (.Exhausted, once), store)
    simp [desc.Once.force, force]
  · change desc.Once.discard once store = ok (.Err (.Exhausted, once), store)
    simp [desc.Once.discard, discard]

private theorem built_leaf :
    desc.Once.suspend (Frame.pairStore 0#u64) (Frame.write true) (Frame.first 0#u64).handle noEnv =
      ok (.Ok (suspendedWrite 1#u64), Frame.pairStore 1#u64) := by
  obtain ⟨next, number, called⟩ := suspend_ok (program := Frame.write true) (env := noEnv)
    (Frame.pair_owns 0#u64).invariant.shape
    (view_ok (Frame.pair_owns 0#u64).invariant.shape (Frame.pair_owns 0#u64).head).1 rfl
    (by simp [Frame.first]; scalar_tac) rfl
  have one : next = 1#u64 := UScalar.eq_of_val_eq (by simpa [Frame.first] using number)
  subst next
  have leases : (Frame.pairStore 0#u64).leases.set (Frame.first 0#u64).handle.key 1#u64 =
      (Frame.pairStore 1#u64).leases := by
    apply Subtype.ext
    simp [Frame.pairStore, Frame.first]
  rw [leases] at called
  exact called

/-- Neutral shell construction does not call suspend again. Its single native
leaf was actually built once; every shell depth keeps that exact leaf. -/
theorem neutral_construction_control (n : ℕ) :
    desc.Once.suspend (Frame.pairStore 0#u64) (Frame.write true) (Frame.first 0#u64).handle noEnv =
      ok (.Ok (suspendedWrite 1#u64), Frame.pairStore 1#u64) ∧
      erase (nested n (suspendedWrite 1#u64)) = suspendedWrite 1#u64 ∧
      depth (nested n (suspendedWrite 1#u64)) = n := by
  exact ⟨built_leaf, nested_erase _ _, by simp [nested, depth_rebuild, depth]⟩

/-- A genuinely constructed leaf accepts at lease one. Every shell depth uses
that same call, returns its live lease-two owner, and spends the old entry. -/
theorem nested_force_live_control (n : ℕ) :
    ∃ outcome endpoint current after,
      nativeCall .force (suspendedWrite 1#u64) (Frame.pairStore 1#u64) =
        ok (.Ok (outcome, some current), after) ∧ current.lease = 2#u64 ∧
      Run .force (.descend (nested n (suspendedWrite 1#u64)) 0 (Frame.pairStore 1#u64))
        (labels (nested n (suspendedWrite 1#u64))) (.done (.Ok (outcome, some current)) after) ∧
      EntryOrigin .force (suspendedWrite 1#u64) (Frame.pairStore 1#u64) after
        (outcome, some current) (Frame.first 1#u64).state [Frame.second] ∧
      Realizes after (.handle current) (.live endpoint) [Frame.second] ∧
      desc.Once.force (suspendedWrite 1#u64) after = ok (.Err (.Stale, suspendedWrite 1#u64), after) ∧
      desc.Once.discard (suspendedWrite 1#u64) after = ok (.Err (.Stale, suspendedWrite 1#u64), after) ∧
      after.trace.val = [.Write 0#usize true] := by
  obtain ⟨outcome, endpoint, next, trace, events, _, number, appended, native, live⟩ :=
    Frame.write_accepted (Frame.pair_owns 1#u64) true Frame.noArgs rfl (by decide) (by decide)
      (by simp [Frame.first, Frame.cell]; scalar_tac)
      (by simp [Frame.first]; scalar_tac) (by simp [Frame.pairStore]; scalar_tac)
  let current : desc.Handle := { store := 7#u32, key := 0#usize, lease := next }
  let after : desc.Store :=
    { Frame.pairStore 1#u64 with
      resources := (Frame.pairStore 1#u64).resources.set 0#usize endpoint,
      leases := (Frame.pairStore 1#u64).leases.set 0#usize next, trace }
  change desc.Store.run (Frame.pairStore 1#u64) (suspendedWrite 1#u64).program
    (suspendedWrite 1#u64).handle (suspendedWrite 1#u64).env.deref =
      ok (.Ok (outcome, some current), after) at native
  have called : nativeCall .force (suspendedWrite 1#u64) (Frame.pairStore 1#u64) =
      ok (.Ok (outcome, some current), after) := force_of_run native
  let origin : EntryOrigin .force (suspendedWrite 1#u64) (Frame.pairStore 1#u64) after
      (outcome, some current) (Frame.first 1#u64).state [Frame.second] :=
    ⟨Frame.pair_owns _, write_ready _ _, called⟩
  refine ⟨outcome, endpoint, current, after, called,
    UScalar.eq_of_val_eq (by simpa [Frame.first, current] using number), ?_, origin, live,
    origin.old_refused.1, origin.old_refused.2, ?_⟩
  · simpa [liftResult] using normalize_of_call (nested n (suspendedWrite 1#u64))
      (by simpa [nested_erase] using called)
  · simpa [after, Frame.pairStore, Frame.first] using appended

/-- Native discard stays fixed close, with one exact Close at every depth.
Old entry metadata is stale; current-generation metadata sees Closed. -/
theorem nested_discard_close_control (n : ℕ) :
    ∃ after,
      nativeCall .discard (suspendedWrite 1#u64) (Frame.pairStore 1#u64) = ok (.Ok (), after) ∧
      Run .discard (.descend (nested n (suspendedWrite 1#u64)) 0 (Frame.pairStore 1#u64))
        (labels (nested n (suspendedWrite 1#u64))) (.done (.Ok ()) after) ∧
      EntryOrigin .discard (suspendedWrite 1#u64) (Frame.pairStore 1#u64) after ()
        (Frame.first 1#u64).state [Frame.second] ∧
      Realizes after (.handle (Frame.first 1#u64).handle) .consumed [Frame.second] ∧
      after.trace.val = [.Close 0#usize 0#usize] ∧
      desc.Once.force (suspendedWrite 1#u64) after = ok (.Err (.Stale, suspendedWrite 1#u64), after) ∧
      desc.Once.discard (suspendedWrite 1#u64) after = ok (.Err (.Stale, suspendedWrite 1#u64), after) ∧
      ∀ handle, handle.key = 0#usize → Current after handle → desc.Store.view after handle = ok (.Err .Closed) := by
  obtain ⟨next, trace, _, appended, _, native⟩ := Frame.closed (Frame.pair_owns 1#u64)
    (by simp [Frame.first]; scalar_tac) (by simp [Frame.pairStore]; scalar_tac)
  let after : desc.Store :=
    { Frame.pairStore 1#u64 with
      resources := (Frame.pairStore 1#u64).resources.set 0#usize { (Frame.first 1#u64).state with live := false },
      leases := (Frame.pairStore 1#u64).leases.set 0#usize next, trace }
  change desc.Store.close (Frame.pairStore 1#u64) (suspendedWrite 1#u64).handle = ok (.Ok (), after) at native
  have called : nativeCall .discard (suspendedWrite 1#u64) (Frame.pairStore 1#u64) = ok (.Ok (), after) :=
    discard_of_close native
  let origin : EntryOrigin .discard (suspendedWrite 1#u64) (Frame.pairStore 1#u64) after ()
      (Frame.first 1#u64).state [Frame.second] := ⟨Frame.pair_owns _, write_ready _ _, called⟩
  have zero : alloc.vec.Vec.len (Frame.cell 0#usize).prefix = 0#usize := UScalar.eq_of_val_eq rfl
  refine ⟨after, called, ?_, origin, origin.public_endpoint.1,
    by simpa [after, Frame.pairStore, Frame.first, zero] using appended,
    origin.old_refused.1, origin.old_refused.2, ?_⟩
  · simpa [liftResult] using normalize_of_call (nested n (suspendedWrite 1#u64))
      (by simpa [nested_erase] using called)
  · obtain ⟨result, target, check, post⟩ := origin.owned.discard origin.admitted
    have actual := called
    change desc.Once.discard (suspendedWrite 1#u64) (Frame.pairStore 1#u64) = ok (.Ok (), after) at actual
    rw [actual] at check
    cases check
    exact post.2.2.2

/-- An accepted domain refusal terminates the old offer, while its actual live
returned owner is used by a subsequent existing one-slot native schedule. -/
theorem domain_refusal_owner_control (n : ℕ) :
    ∃ outcome endpoint current middle renewed after,
      outcome.tag = .Refusal ∧ outcome.resource = some endpoint ∧ current.lease = 1#u64 ∧
      EntryOrigin .force (stopOnce false) (Frame.pairStore 0#u64) middle (outcome, some current)
        (Frame.first 0#u64).state [Frame.second] ∧
      Run .force (.descend (nested n (stopOnce false)) 0 (Frame.pairStore 0#u64))
        (labels (nested n (stopOnce false))) (.done (.Ok (outcome, some current)) middle) ∧
      History (nested n (stopOnce false)) (Frame.pairStore 0#u64) [⟨.force, .Ok (outcome, some current)⟩]
        (.entered .force (stopOnce false) (outcome, some current) middle) ∧
      renewed.lease = 2#u64 ∧
      exec [(0, .advance)] (fun _ : Fin 1 => .handle current) middle =
        ok (([(0, .advance (.Ok renewed))], [(current.key, [])], fun _ => .handle renewed), after) ∧
      Realizes after (.handle renewed) (.live endpoint) [Frame.second] ∧
      middle.trace.val = [.Write 0#usize true, .RefuseDomain] ∧ after.trace = middle.trace := by
  obtain ⟨outcome, endpoint, current, middle, _, oldAfter, native, tag, resource, number,
      oldAdvance, _, _, oldTrace⟩ :=
    ResourceRealization.SequenceExamples.domain_refusal_renewed_control
  change desc.Store.run (Frame.pairStore 0#u64) (stopOnce false).program (stopOnce false).handle
    (stopOnce false).env.deref = ok (.Ok (outcome, some current), middle) at native
  have called : nativeCall .force (stopOnce false) (Frame.pairStore 0#u64) =
      ok (.Ok (outcome, some current), middle) := force_of_run native
  let origin : EntryOrigin .force (stopOnce false) (Frame.pairStore 0#u64) middle
      (outcome, some current) (Frame.first 0#u64).state [Frame.second] :=
    ⟨Frame.pair_owns _, stop_ready false, called⟩
  have live : Realizes middle (.handle current) (.live endpoint) [Frame.second] := by
    simpa [nativeHolding, nativeReply, nextStatus, Holding.ofForce, resource] using origin.public_endpoint.1
  simp only [step] at oldAdvance
  obtain ⟨oldResult, oldCalled, _⟩ := post_ok oldAdvance
  have middleTrace : middle.trace.val = [.Write 0#usize true, .RefuseDomain] := by
    have unchanged := (advance_realizes live oldCalled).2
    simpa [unchanged] using oldTrace
  obtain ⟨next, nextNumber, _, advanced⟩ := Frame.advanced live (by simp [owner, number]; scalar_tac)
  dsimp only [owner] at advanced nextNumber
  let renewed : desc.Handle := { store := middle.identity, key := current.key, lease := next }
  let after : desc.Store :=
    { middle with
      resources := middle.resources.set current.key endpoint,
      leases := middle.leases.set current.key next }
  change desc.Store.advance middle current = ok (.Ok renewed, after) at advanced
  have post := advance_realizes live advanced
  have stepCall : step .advance (.handle current) middle =
      ok ((.advance (.Ok renewed), .handle renewed), after) := by simp [step, advanced, Holding.ofAdvance]
  have continuation : Sequence.Along [Frame.second] [(0, .advance)] (.handle current) (.live endpoint) middle
      [(0, .advance (.Ok renewed))] [(current.key, [])] (.handle renewed) after := by
    refine .cons live trivial stepCall ?_ trivial False.elim (.nil post.1)
    simp [emitted, events, post.2]
  have normalized : Run .force (.descend (nested n (stopOnce false)) 0 (Frame.pairStore 0#u64))
      (labels (nested n (stopOnce false))) (.done (.Ok (outcome, some current)) middle) := by
    simpa [liftResult] using normalize_of_call (nested n (stopOnce false))
      (by simpa [nested_erase] using called)
  refine ⟨outcome, endpoint, current, middle, renewed, after, tag, resource, number, origin, normalized,
    ?_, UScalar.eq_of_val_eq (by simpa [renewed, number] using nextNumber), continuation.exec_eq,
    post.1, middleTrace, post.2⟩
  · simpa only [nested_erase] using History.entered normalized

/-- Fault keeps its actual write prefix and Fault event, returns no owner and
has both accepted-entry origin and terminal public consumption evidence. -/
theorem nested_fault_control (n : ℕ) :
    ∃ outcome after,
      outcome.tag = .Fault ∧
      Run .force (.descend (nested n (stopOnce true)) 0 (Frame.pairStore 0#u64))
        (labels (nested n (stopOnce true))) (.done (.Ok (outcome, none)) after) ∧
      EntryOrigin .force (stopOnce true) (Frame.pairStore 0#u64) after (outcome, none)
        (Frame.first 0#u64).state [Frame.second] ∧
      after.trace.val = [.Write 0#usize true, .Fault] ∧
      after.resources.val[0]?.map (fun state => state.prefix.val) = some [true] ∧
      Realizes after (.handle (Frame.first 0#u64).handle) .consumed [Frame.second] ∧
      desc.Once.force (stopOnce true) after = ok (.Err (.Stale, stopOnce true), after) ∧
      desc.Once.discard (stopOnce true) after = ok (.Err (.Stale, stopOnce true), after) := by
  obtain ⟨outcome, after, native, tag, trace, stored, consumed⟩ :=
    ResourceRealization.Examples.committed_fault_control
  change desc.Store.run (Frame.pairStore 0#u64) (stopOnce true).program (stopOnce true).handle
    (stopOnce true).env.deref = ok (.Ok (outcome, none), after) at native
  have called : nativeCall .force (stopOnce true) (Frame.pairStore 0#u64) =
      ok (.Ok (outcome, none), after) := force_of_run native
  let origin : EntryOrigin .force (stopOnce true) (Frame.pairStore 0#u64) after (outcome, none)
      (Frame.first 0#u64).state [Frame.second] := ⟨Frame.pair_owns _, stop_ready true, called⟩
  refine ⟨outcome, after, tag, ?_, origin, trace, stored, consumed, origin.old_refused.1, origin.old_refused.2⟩
  simpa [liftResult] using normalize_of_call (nested n (stopOnce true)) (by simpa [nested_erase] using called)

/-- Every finite depth restores the exact outer value from the actual saved leaf.
Both selectors still refuse at maximum and neither manufactures a close event. -/
theorem exhausted_outer_restore_control (n : ℕ) :
    let once := suspendedWrite 18446744073709551615#u64
    let store := Frame.pairStore 18446744073709551615#u64
    let outer := nested n once
    Run .force (.descend outer 0 store) (labels outer) (.done (.Err (.Exhausted, outer)) store) ∧
      Run .discard (.descend outer 0 store) (labels outer) (.done (.Err (.Exhausted, outer)) store) ∧
      store.trace.val = [] := by
  dsimp only
  let once := suspendedWrite 18446744073709551615#u64
  let store := Frame.pairStore 18446744073709551615#u64
  have first := normalize_of_call (nested n once) (store := store) (after := store)
    (result := .Err (.Exhausted, once)) (by simpa only [nested_erase, once, store] using exhausted_calls.1)
  have second := normalize_of_call (nested n once) (store := store) (after := store)
    (result := .Err (.Exhausted, once)) (by simpa only [nested_erase, once, store] using exhausted_calls.2)
  exact ⟨by simpa [liftResult, nested, depth_rebuild, depth] using first,
    by simpa [liftResult, nested, depth_rebuild, depth] using second, rfl⟩

/-- A finite client can force, receive the same unentered outer offer, then
discard and receive it again; the old offer never accepts at exhaustion. -/
theorem retry_opposite_history_control (n : ℕ) :
    let once := suspendedWrite 18446744073709551615#u64
    let store := Frame.pairStore 18446744073709551615#u64
    let outer := nested n once
    History outer store [⟨.force, .Err (.Exhausted, outer)⟩, ⟨.discard, .Err (.Exhausted, outer)⟩]
      (.available outer store) ∧
      Follows [.force, .discard]
        [⟨.force, .Err (.Exhausted, outer)⟩, ⟨.discard, .Err (.Exhausted, outer)⟩] (.available outer store) := by
  exact ⟨.refused (exhausted_outer_restore_control n).1
    (.refused (exhausted_outer_restore_control n).2.1 .stop), rfl⟩

/-- The reference retry history has a genuine existing native schedule, both
complete saved replies, an unchanged live claim and no emitted public events. -/
theorem retry_native_schedule_control (n : ℕ) :
    let maximum := 18446744073709551615#u64
    let once := suspendedWrite maximum
    ∃ log, exec [(0, .force), (0, .discard)] (fun _ : Fin 1 => .suspended once) (Frame.pairStore maximum) =
        ok (([(0, .force (.Err (.Exhausted, once))), (0, .discard (.Err (.Exhausted, once)))],
          log, fun _ => .suspended once), Frame.pairStore maximum) ∧
      Realizes (Frame.pairStore maximum) (.suspended once) (.live (Frame.first maximum).state) [Frame.second] ∧
      flatten log = [] := by
  dsimp only
  let maximum := 18446744073709551615#u64
  let outer := nested n (suspendedWrite maximum)
  have owned : Realizes (Frame.pairStore maximum) (.suspended (erase outer))
      (.live (Frame.first maximum).state) [Frame.second] := by
    have base : Realizes (Frame.pairStore maximum) (.suspended (suspendedWrite maximum))
        (.live (Frame.first maximum).state) [Frame.second] := Frame.pair_owns maximum
    simpa only [outer, nested_erase] using base
  have ready : ∀ selector, Admissible (Frame.pairStore maximum) (command selector) (.suspended (erase outer))
      (.live (Frame.first maximum).state) := by
    intro selector
    simpa [outer, nested_erase] using write_ready maximum selector
  obtain ⟨log, call, live, trace⟩ := (retry_opposite_history_control n).1.native_run owned ready
  refine ⟨log, ?_, ?_, ?_⟩
  · simp only [historySchedule, historyReplies, List.map_cons, List.map_nil, nativeReply, eraseResult,
      endpointHolding, endpointStore, command, nested_erase] at call
    exact call
  · simpa [Sequence.statusAfter, nativeReply, historyReplies, eraseResult, endpointHolding,
      endpointStore, outer, nested_erase, nextStatus] using live
  · simpa [endpointStore, Frame.pairStore] using trace.symm

private def foreignOnce : desc.Once :=
  { suspendedWrite 0#u64 with handle := { (Frame.first 0#u64).handle with store := 8#u32 } }

/-- Raw foreign metadata is returned exactly at both selectors, but grants no
live realization. No private-spent or terminal certificate is inferred. -/
theorem foreign_metadata_control (n : ℕ) :
    let outer := nested n foreignOnce
    Run .force (.descend outer 0 (Frame.pairStore 0#u64)) (labels outer)
        (.done (.Err (.Foreign, outer)) (Frame.pairStore 0#u64)) ∧
      Run .discard (.descend outer 0 (Frame.pairStore 0#u64)) (labels outer)
        (.done (.Err (.Foreign, outer)) (Frame.pairStore 0#u64)) ∧
      ¬ Realizes (Frame.pairStore 0#u64) (.suspended foreignOnce)
        (.live (Frame.first 0#u64).state) [Frame.second] := by
  have view : desc.Store.view (Frame.pairStore 0#u64) foreignOnce.handle = ok (.Err .Foreign) :=
    view_foreign (by decide)
  have force : nativeCall .force foreignOnce (Frame.pairStore 0#u64) =
      ok (.Err (.Foreign, foreignOnce), Frame.pairStore 0#u64) := force_refused view
  have discard : nativeCall .discard foreignOnce (Frame.pairStore 0#u64) =
      ok (.Err (.Foreign, foreignOnce), Frame.pairStore 0#u64) := discard_refused view
  refine ⟨?_, ?_, refused_not_live view⟩
  · simpa [liftResult, nested, depth_rebuild, depth] using normalize_of_call (nested n foreignOnce)
      (by simpa [nested_erase] using force)
  · simpa [liftResult, nested, depth_rebuild, depth] using normalize_of_call (nested n foreignOnce)
      (by simpa [nested_erase] using discard)

/-- Stale metadata after an actual ordinary advance is an admission negative,
not an assumed realized input to a successful or consumed transition. -/
theorem stale_metadata_control (n : ℕ) :
    ∃ current after,
      desc.Store.advance (Frame.pairStore 0#u64) (Frame.first 0#u64).handle = ok (.Ok current, after) ∧
      current.lease = 1#u64 ∧
      Run .force (.descend (nested n (suspendedWrite 0#u64)) 0 after)
        (labels (nested n (suspendedWrite 0#u64))) (.done (.Err (.Stale, nested n (suspendedWrite 0#u64))) after) ∧
      Run .discard (.descend (nested n (suspendedWrite 0#u64)) 0 after)
        (labels (nested n (suspendedWrite 0#u64))) (.done (.Err (.Stale, nested n (suspendedWrite 0#u64))) after) ∧
      ¬ Realizes after (.suspended (suspendedWrite 0#u64)) (.live (Frame.first 0#u64).state) [Frame.second] := by
  obtain ⟨current, after, advanced, number, force, discard, notLive⟩ :=
    ResourceRealization.SequenceExamples.stale_admission_control
  refine ⟨current, after, advanced, number, ?_, ?_, notLive⟩
  · simpa [liftResult, nested, depth_rebuild, depth] using normalize_of_call (selector := .force)
      (nested n (suspendedWrite 0#u64)) (store := after) (after := after)
      (result := .Err (.Stale, suspendedWrite 0#u64))
      (by
        simp only [nested_erase]
        change desc.Once.force (suspendedWrite 0#u64) after = ok (.Err (.Stale, suspendedWrite 0#u64), after)
        exact force)
  · simpa [liftResult, nested, depth_rebuild, depth] using normalize_of_call (selector := .discard)
      (nested n (suspendedWrite 0#u64)) (store := after) (after := after)
      (result := .Err (.Stale, suspendedWrite 0#u64))
      (by
        simp only [nested_erase]
        change desc.Once.discard (suspendedWrite 0#u64) after = ok (.Err (.Stale, suspendedWrite 0#u64), after)
        exact discard)

/-- A real nonempty owner remains available under neutral shells; a collapse
of the two ordinary Boolean returns still has no correct Boolean decoder. -/
theorem retained_boolean_control (n : ℕ) :
    Realizes (Frame.pairStore 1#u64) (.suspended (erase (nested n (suspendedWrite 1#u64))))
      (.live (Frame.first 1#u64).state) [Frame.second] ∧
      (footprint [Frame.first 1#u64]).Nonempty ∧
      ¬ ∃ observe : Unit → Bool, ∀ bit,
        observe ((fun _ : Bool × Holding => ()) (bit, .suspended (suspendedWrite 1#u64))) = bit := by
  have owned : Realizes (Frame.pairStore 1#u64) (.suspended (suspendedWrite 1#u64))
      (.live (Frame.first 1#u64).state) [Frame.second] := Frame.pair_owns _
  have separated := retained_boolean_separates owned (fun _ : Bool × Holding => ()) rfl
  exact ⟨by simpa [nested_erase] using owned,
    by simpa [owner, suspendedWrite, Frame.first] using separated.2.2.1, separated.2.2.2⟩

/-- Reference normalization adds no native invocation, at every finite shell depth. -/
theorem every_depth_single_call_control (n : ℕ) (once : desc.Once) :
    (labels (nested n once)).count .invoke = 1 ∧
      (labels (nested n once)).count .admin = 2 * n + 1 ∧
      (labels (nested n once)).length = 2 * n + 2 := by
  simpa [nested, depth_rebuild, depth] using labels_counts (nested n once)

/-- An explicit self-loop is a weakened machine, not a timeout experiment. -/
private inductive LoopStep (selector : Selector) : Phase selector → Label → Phase selector → Prop where
  | actual {first label last} : Step selector first label last → LoopStep selector first label last
  | spin (phase) : LoopStep selector phase .admin phase

theorem administrative_loop_control (selector : Selector) (once : desc.Once) (store : desc.Store) :
    let phase : Phase selector := .descend (.forward (.leaf once)) 0 store
    (∀ n : ℕ, LoopStep selector ((fun _ : ℕ => phase) n) .admin ((fun _ : ℕ => phase) (n + 1))) ∧
      ¬ ∃ measure : Phase selector → ℕ, ∀ first label last,
        LoopStep selector first label last → measure last < measure first := by
  refine ⟨fun _ => .spin _, ?_⟩
  rintro ⟨measure, decreases⟩
  let phase : Phase selector := .descend (.forward (.leaf once)) 0 store
  exact Nat.lt_irrefl (measure phase) (decreases phase .admin phase (.spin phase))

end Minerva.Verification.Desc.ResourceRealization.ForwardingExamples

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.neutral_construction_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.neutral_construction_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.nested_force_live_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.nested_force_live_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.nested_discard_close_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.nested_discard_close_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.domain_refusal_owner_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.domain_refusal_owner_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.nested_fault_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.nested_fault_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.exhausted_outer_restore_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.exhausted_outer_restore_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.retry_opposite_history_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.retry_opposite_history_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.retry_native_schedule_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.retry_native_schedule_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.foreign_metadata_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.foreign_metadata_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.stale_metadata_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.stale_metadata_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.retained_boolean_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.retained_boolean_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.every_depth_single_call_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.every_depth_single_call_control

/-- info: 'Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.administrative_loop_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.ResourceRealization.ForwardingExamples.administrative_loop_control
