import Desc.PreparedAcceptance

/-! Actual owned-bank calls. Logical emptiness is established at admission and
preserved by transfer. Bank checkout, capacity validation, and consuming retirement
remain native boundaries. -/

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Prepared.Bank

abbrev Storage := desc.prepared.bank.Reservations
abbrev Buffers := desc.prepared.bank.Buffers
abbrev reserve := desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError

def emptyBuffers : Buffers :=
  ⟨alloc.vec.Vec.new Bool, alloc.vec.Vec.new desc.Event, alloc.vec.Vec.new desc.Packet,
    alloc.vec.Vec.new Bool, alloc.vec.Vec.new Bool, alloc.vec.Vec.new desc.Event⟩

/-- Logical erasure of checked empty backing; this says nothing about physical capacity. -/
def Empty (storage : Storage) : Prop := storage.buffers = emptyBuffers

theorem contents : ReservationInvariant reserve Empty := by
  constructor
  · intro storage length values next valid call
    rcases storage with ⟨buffers, stage, prefixLength, events, traceLength, fault⟩
    change buffers = emptyBuffers at valid
    subst buffers
    by_cases same : length = prefixLength
    · cases stage <;>
        simp_all [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
          core.mem.replace, Empty]
      all_goals obtain ⟨rfl, rfl⟩ := call; exact ⟨rfl, rfl⟩
    · simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
        same] at call
  · intro storage length values next valid call
    rcases storage with ⟨buffers, stage, prefixLength, events, traceLength, fault⟩
    change buffers = emptyBuffers at valid
    subst buffers
    cases stage <;> cases fault <;>
      simp_all [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
        core.mem.replace, Empty]
    all_goals split at call <;> simp_all [emptyBuffers]
    all_goals obtain ⟨rfl, rfl⟩ := call; exact ⟨rfl, rfl⟩
  · intro storage length values next valid call
    rcases storage with ⟨buffers, stage, prefixLength, events, traceLength, fault⟩
    change buffers = emptyBuffers at valid
    subst buffers
    by_cases same : length = 1#usize
    · cases stage <;>
        simp_all [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.packets,
          core.mem.replace, Empty]
      all_goals obtain ⟨rfl, rfl⟩ := call; exact ⟨rfl, rfl⟩
    · simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.packets,
        same] at call

def atStage (admission : desc.prepared.Admission) (stage : desc.prepared.bank.Stage) : Storage :=
  ⟨emptyBuffers, stage, admission.prefix_length, admission.event_count, admission.trace_length,
    Lengths.fault admission⟩

theorem checked_entry (admission : desc.prepared.Admission) (buffers : Buffers)
    (empty : buffers = emptyBuffers) :
    desc.prepared.bank.bank_reservations_extraction_root admission buffers =
      ok (atStage admission .Prefix) := by
  subst buffers
  cases refusal : admission.refusal <;> cases kind : admission.step.kind <;>
    simp [desc.prepared.bank.bank_reservations_extraction_root, desc.prepared.bank.Reservations.new,
      core.option.Option.is_none, desc.Kind.Insts.CoreCmpPartialEqKind.eq, desc.Kind.read_discriminant,
      refusal, kind, atStage, Lengths.fault]

/-- Each actual matching call is accepting, including requests of length zero. -/
theorem calls (admission : desc.prepared.Admission) :
    Schedule.Calls reserve (atStage admission .Prefix)
      (Schedule.accepted (Lengths.requests admission)) (atStage admission .Done) := by
  have prefixCall : reserve.booleans (atStage admission .Prefix) admission.prefix_length =
      ok (.Ok (alloc.vec.Vec.new Bool), atStage admission .Trace) := by
    simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
      atStage, emptyBuffers, core.mem.replace]
  have cumulativeCall : reserve.events (atStage admission .Cumulative) admission.trace_length =
      ok (.Ok (alloc.vec.Vec.new desc.Event), atStage admission .Done) := by
    simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
      atStage, emptyBuffers, core.mem.replace]
  cases fault : Lengths.fault admission with
  | true =>
    have traceCall : reserve.events (atStage admission .Trace) admission.event_count =
        ok (.Ok (alloc.vec.Vec.new desc.Event), atStage admission .Cumulative) := by
      simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
        atStage, emptyBuffers, core.mem.replace, fault]
    simpa [Lengths.requests, Schedule.requests, Schedule.accepted, fault, Schedule.attempt] using
      Schedule.Calls.cons (.booleans prefixCall)
        (.cons (.events traceCall) (.cons (.events cumulativeCall) (.nil _)))
  | false =>
    have traceCall : reserve.events (atStage admission .Trace) admission.event_count =
        ok (.Ok (alloc.vec.Vec.new desc.Event), atStage admission .History) := by
      simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
        atStage, emptyBuffers, core.mem.replace, fault]
    have historyCall : reserve.packets (atStage admission .History) 1#usize =
        ok (.Ok (alloc.vec.Vec.new desc.Packet), atStage admission .View) := by
      simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.packets,
        atStage, emptyBuffers, core.mem.replace]
    have viewCall : reserve.booleans (atStage admission .View) admission.prefix_length =
        ok (.Ok (alloc.vec.Vec.new Bool), atStage admission .Resource) := by
      simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
        atStage, emptyBuffers, core.mem.replace]
    have resourceCall : reserve.booleans (atStage admission .Resource) admission.prefix_length =
        ok (.Ok (alloc.vec.Vec.new Bool), atStage admission .Cumulative) := by
      simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
        atStage, emptyBuffers, core.mem.replace]
    simpa [Lengths.requests, Schedule.requests, Schedule.accepted, fault, Schedule.attempt] using
      Schedule.Calls.cons (.booleans prefixCall) (.cons (.events traceCall)
        (.cons (.packets historyCall) (.cons (.booleans viewCall)
          (.cons (.booleans resourceCall) (.cons (.events cumulativeCall) (.nil _))))))

/-- Admission and checked contents suffice, without assuming whole-factory success. -/
theorem factory (store : desc.Store) (wf : Wf store) (request : Request)
    (handle : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (buffers : Buffers) (empty : buffers = emptyBuffers)
    (admitted : desc.prepared.admit desc.prepared.bank.Error store request.program handle request.env limits =
      ok (.Ok admission)) :
    ∃ storage before prepared,
      desc.prepared.bank.bank_reservations_extraction_root admission buffers = ok storage ∧
      desc.prepared.bank.bank_factory_extraction_root store request.program handle request.env limits storage =
        ok (.Ok prepared, factoryWriteback store, atStage admission .Done) ∧
      prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request := by
  obtain ⟨before, prepared, built, same, ready⟩ := Acceptance.factory_invariant reserve contents
    store wf request handle limits admission (atStage admission .Prefix) (atStage admission .Done)
    rfl admitted (calls admission)
  exact ⟨_, before, prepared, checked_entry admission buffers empty,
    by simpa [desc.prepared.bank.bank_factory_extraction_root,
      desc.prepared.prepared_factory_extraction_root] using built, same, ready⟩

/-- The returned vector is the actual owned field; only its vacant placeholder is installed. -/
theorem prefix_transfer (storage : Storage) (stage : storage.stage = .Prefix) :
    reserve.booleans storage storage.prefix_length =
      ok (.Ok storage.buffers.prefix, { storage with
        buffers := { storage.buffers with «prefix» := alloc.vec.Vec.new Bool }, stage := .Trace }) := by
  simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
    stage, core.mem.replace]

theorem booleans_denial_preserves (storage next : Storage) (length : Usize)
    (call : reserve.booleans storage length = ok (.Err .Sequence, next)) : next = storage := by
  cases stage : storage.stage <;>
    simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.booleans,
      stage, core.mem.replace] at call
  all_goals first | exact call.symm | (split at call <;> simp_all)

theorem events_denial_preserves (storage next : Storage) (length : Usize)
    (call : reserve.events storage length = ok (.Err .Sequence, next)) : next = storage := by
  cases stage : storage.stage <;> cases fault : storage.fault <;>
    simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.events,
      stage, fault, core.mem.replace] at call
  all_goals first | exact call.symm | (split at call <;> simp_all)

theorem packets_denial_preserves (storage next : Storage) (length : Usize)
    (call : reserve.packets storage length = ok (.Err .Sequence, next)) : next = storage := by
  cases stage : storage.stage <;>
    simp [desc.prepared.bank.Reservations.Insts.AffectioDescPreparedReservationError.packets,
      stage, core.mem.replace] at call
  all_goals first | exact call.symm | (split at call <;> simp_all)

/-- Checked entry cannot be replaced by a false global emptiness law. -/
theorem occupied_rejects_global_law (storage : Storage) (stage : storage.stage = .Prefix)
    (occupied : storage.buffers.prefix.val ≠ []) : ¬ ReservationContents reserve := by
  intro law
  exact occupied (law.booleans _ _ _ _ (prefix_transfer storage stage))

theorem handoff (store : desc.Store) (wf : Wf store) (request : Request)
    (handle : desc.Handle) (limits : desc.prepared.Limits) (admission : desc.prepared.Admission)
    (buffers : Buffers) (empty : buffers = emptyBuffers)
    (admitted : desc.prepared.admit desc.prepared.bank.Error store request.program handle request.env limits =
      ok (.Ok admission)) :
    ∃ storage before prepared receipt after,
      desc.prepared.bank.bank_reservations_extraction_root admission buffers = ok storage ∧
      desc.prepared.bank.bank_factory_extraction_root store request.program handle request.env limits storage =
        ok (.Ok prepared, factoryWriteback store, atStage admission .Done) ∧
      prepared.store = store ∧ after = committed prepared ∧
      desc.prepared.prepared_commit_extraction_root prepared = ok (receipt, { prepared with store := after }) ∧
      desc.Store.run store request.program handle request.env = ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      receipt.retired_state = before ∧ receipt.retired_trace = store.trace ∧
      desc.Store.view after handle = ok (.Err .Stale) := by
  obtain ⟨storage, before, prepared, checked, built, same, ready⟩ :=
    factory store wf request handle limits admission buffers empty admitted
  obtain ⟨receipt, after, commit, run, _, _, retiredState, retiredTrace, installed, stale⟩ := ready.handoff
  exact ⟨storage, before, prepared, receipt, after, checked, built, same, installed, commit,
    by simpa [same] using run, retiredState, by simpa [same] using retiredTrace, stale⟩

end Desc.Prepared.Bank

/-- info: 'Desc.Prepared.Bank.contents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.contents

/-- info: 'Desc.Prepared.Bank.checked_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.checked_entry

/-- info: 'Desc.Prepared.Bank.calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.calls

/-- info: 'Desc.Prepared.Bank.factory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.factory

/-- info: 'Desc.Prepared.Bank.prefix_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.prefix_transfer

/-- info: 'Desc.Prepared.Bank.booleans_denial_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.booleans_denial_preserves

/-- info: 'Desc.Prepared.Bank.events_denial_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.events_denial_preserves

/-- info: 'Desc.Prepared.Bank.packets_denial_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.packets_denial_preserves

/-- info: 'Desc.Prepared.Bank.occupied_rejects_global_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.occupied_rejects_global_law

/-- info: 'Desc.Prepared.Bank.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Bank.handoff
