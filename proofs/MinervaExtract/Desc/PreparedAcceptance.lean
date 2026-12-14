import Desc.PreparedLengths

/-! Constructive completion from admission and local accepting provider calls.
Native backing, provider acceptance, and charged lifecycle behavior remain separate obligations. -/

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio

namespace Desc.Prepared.Acceptance

private theorem call_booleans {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage next : R} {step : Schedule.Attempt} {length : Usize}
    (call : Schedule.Call reserve storage step next) (same : step = ⟨.booleans length, true⟩) :
    ∃ values, reserve.booleans storage length = ok (.Ok values, next) := by
  cases call with
  | booleans reserved =>
    rename_i amount result
    cases result with
    | Err error => simp [Schedule.attempt] at same
    | Ok values =>
      simp [Schedule.attempt] at same
      subst amount
      exact ⟨values, reserved⟩
  | events reserved => simp [Schedule.attempt] at same
  | packets reserved => simp [Schedule.attempt] at same

private theorem booleans {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage next : R} {length : Usize} {rest : List Schedule.Attempt}
    (calls : Schedule.Calls reserve storage (⟨.booleans length, true⟩ :: rest) next) :
    ∃ values middle, reserve.booleans storage length = ok (.Ok values, middle) ∧
      Schedule.Calls reserve middle rest next := by
  cases calls with
  | cons first tail =>
    obtain ⟨values, reserved⟩ := call_booleans first rfl
    exact ⟨values, _, reserved, tail⟩

private theorem call_events {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage next : R} {step : Schedule.Attempt} {length : Usize}
    (call : Schedule.Call reserve storage step next) (same : step = ⟨.events length, true⟩) :
    ∃ values, reserve.events storage length = ok (.Ok values, next) := by
  cases call with
  | events reserved =>
    rename_i amount result
    cases result with
    | Err error => simp [Schedule.attempt] at same
    | Ok values =>
      simp [Schedule.attempt] at same
      subst amount
      exact ⟨values, reserved⟩
  | booleans reserved => simp [Schedule.attempt] at same
  | packets reserved => simp [Schedule.attempt] at same

private theorem events {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage next : R} {length : Usize} {rest : List Schedule.Attempt}
    (calls : Schedule.Calls reserve storage (⟨.events length, true⟩ :: rest) next) :
    ∃ values middle, reserve.events storage length = ok (.Ok values, middle) ∧
      Schedule.Calls reserve middle rest next := by
  cases calls with
  | cons first tail =>
    obtain ⟨values, reserved⟩ := call_events first rfl
    exact ⟨values, _, reserved, tail⟩

private theorem call_packets {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage next : R} {step : Schedule.Attempt} {length : Usize}
    (call : Schedule.Call reserve storage step next) (same : step = ⟨.packets length, true⟩) :
    ∃ values, reserve.packets storage length = ok (.Ok values, next) := by
  cases call with
  | packets reserved =>
    rename_i amount result
    cases result with
    | Err error => simp [Schedule.attempt] at same
    | Ok values =>
      simp [Schedule.attempt] at same
      subst amount
      exact ⟨values, reserved⟩
  | events reserved => simp [Schedule.attempt] at same
  | booleans reserved => simp [Schedule.attempt] at same

private theorem packets {R E : Type} {reserve : desc.prepared.Reservation R E}
    {storage next : R} {length : Usize} {rest : List Schedule.Attempt}
    (calls : Schedule.Calls reserve storage (⟨.packets length, true⟩ :: rest) next) :
    ∃ values middle, reserve.packets storage length = ok (.Ok values, middle) ∧
      Schedule.Calls reserve middle rest next := by
  cases calls with
  | cons first tail =>
    obtain ⟨values, reserved⟩ := call_packets first rfl
    exact ⟨values, _, reserved, tail⟩

private theorem fill_prefix (empty before : alloc.vec.Vec Bool) (writes bit : Bool)
    (contents : empty.val = [])
    (room : before.val.length + (if writes then 1 else 0) ≤ Usize.max) :
    ∃ after, desc.prepared.fill_prefix empty before.deref writes bit = ok after ∧
      after.val.length = before.val.length + (if writes then 1 else 0) := by
  obtain ⟨copied, copiedCall, copiedContents⟩ := append_copy_contents core.core.marker.CopyBool
    empty before.deref (by simpa [contents, deref_val] using before.property)
  have same : copied = before := Subtype.ext (by simpa [contents, deref_val] using copiedContents)
  subst copied
  cases writes with
  | false => exact ⟨before, by simp [desc.prepared.fill_prefix, copiedCall], by simp⟩
  | true =>
    obtain ⟨after, pushed, appended⟩ := vec_push before bit (by simpa using room)
    exact ⟨after, by simp [desc.prepared.fill_prefix, copiedCall, pushed], by simp [appended]⟩

private theorem fill_trace (empty : alloc.vec.Vec desc.Event) (refusal : Option desc.Event)
    (key : Usize) (kind : desc.Kind) (bit : Bool) (contents : empty.val = []) :
    ∃ tag trace, desc.prepared.fill_trace empty refusal key kind bit = ok (tag, trace) ∧
      TraceShape refusal key kind bit tag trace := by
  have total : ∃ tag trace, desc.prepared.fill_trace empty refusal key kind bit = ok (tag, trace) := by
    cases refusal with
    | some event =>
      obtain ⟨trace, pushed, _⟩ := vec_push empty event (by simp [contents]; scalar_tac)
      exact ⟨.Refusal, trace, by simp [desc.prepared.fill_trace, pushed]⟩
    | none =>
      obtain ⟨first, pushed, appended⟩ := vec_push empty (.Write key bit) (by simp [contents]; scalar_tac)
      cases kind with
      | Append => exact ⟨.Ok, first, by simp [desc.prepared.fill_trace, pushed]⟩
      | RefuseAfterAppend =>
        obtain ⟨trace, second, _⟩ := vec_push first .RefuseDomain (by simp [appended, contents]; scalar_tac)
        exact ⟨.Refusal, trace, by simp [desc.prepared.fill_trace, pushed, second]⟩
      | FaultAfterAppend =>
        obtain ⟨trace, second, _⟩ := vec_push first .Fault (by simp [appended, contents]; scalar_tac)
        exact ⟨.Fault, trace, by simp [desc.prepared.fill_trace, pushed, second]⟩
  obtain ⟨tag, trace, call⟩ := total
  exact ⟨tag, trace, call, fill_trace_success empty trace refusal key kind bit tag contents call⟩

private theorem counters (before : desc.State) (refusal : Option desc.Event)
    (checked : desc.prepared.initial_refusal before.allowance before.epoch = ok refusal) :
    ∃ epoch allowance,
      before.epoch + core.convert.num.FromU64Bool.from refusal.isNone = ok epoch ∧
      before.allowance - core.convert.num.FromU64Bool.from refusal.isNone = ok allowance := by
  cases refusal with
  | some event =>
    obtain ⟨epoch, advanced, _⟩ := spec_imp_exists
      (U64.add_spec (x := before.epoch) (y := 0#u64) (by scalar_tac))
    obtain ⟨allowance, debited, _⟩ := spec_imp_exists
      (U64.sub_spec (x := before.allowance) (y := 0#u64) (by scalar_tac))
    exact ⟨epoch, allowance, by simpa [core.convert.num.FromU64Bool.from] using advanced,
      by simpa [core.convert.num.FromU64Bool.from] using debited⟩
  | none =>
    have allowed : before.allowance ≠ 0#u64 := by
      intro same
      simp [desc.prepared.initial_refusal, same] at checked
    have epochRoom : before.epoch ≠ core.num.U64.MAX := by
      intro same
      simp [desc.prepared.initial_refusal, allowed, same] at checked
    have notMax : before.epoch.val ≠ U64.max := by
      intro same
      apply epochRoom
      exact UScalar.eq_of_val_eq (same.trans (by simp [U64.max_eq, core.num.U64.MAX, U64.rMax]))
    have room : before.epoch.val < U64.max := by
      have maximum : before.epoch.val ≤ U64.max := by scalar_tac
      omega
    obtain ⟨epoch, advanced, _⟩ := spec_imp_exists
      (U64.add_spec (x := before.epoch) (y := 1#u64) (by scalar_tac))
    obtain ⟨allowance, debited, _⟩ := spec_imp_exists
      (U64.sub_spec (x := before.allowance) (y := 1#u64) (by scalar_tac))
    exact ⟨epoch, allowance, by simpa [core.convert.num.FromU64Bool.from] using advanced,
      by simpa [core.convert.num.FromU64Bool.from] using debited⟩

private theorem copy_state {R E : Type} (reserve : desc.prepared.Reservation R E)
    (state : desc.State) (storage next : R) (values : alloc.vec.Vec Bool)
    (call : reserve.booleans storage (alloc.vec.Vec.len state.prefix) = ok (.Ok values, next))
    (contents : values.val = []) :
    desc.prepared.copy_state reserve state storage = ok (.Ok state, next) := by
  obtain ⟨copied, copiedCall, copiedContents⟩ := append_copy_contents core.core.marker.CopyBool
    values state.prefix.deref (by simpa [contents, deref_val] using state.prefix.property)
  have same : copied = state.prefix := Subtype.ext (by simpa [contents, deref_val] using copiedContents)
  subst copied
  simp [desc.prepared.copy_state, call, desc.prepared.reservation_result,
    core.result.Result.Insts.CoreOpsTry.branch, copiedCall]

private theorem cumulative (empty old extra : alloc.vec.Vec desc.Event)
    (contents : empty.val = []) (room : old.val.length + extra.val.length ≤ Usize.max) :
    ∃ first after,
      desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy empty old.deref = ok first ∧
      desc.prepared.append_copy desc.Event.Insts.CoreMarkerCopy first extra.deref = ok after := by
  obtain ⟨first, copied, firstContents⟩ := append_copy_contents desc.Event.Insts.CoreMarkerCopy
    empty old.deref (by simpa [contents, deref_val] using old.property)
  obtain ⟨after, appended, _⟩ := append_copy_contents desc.Event.Insts.CoreMarkerCopy
    first extra.deref (by simpa [firstContents, contents, deref_val] using room)
  exact ⟨first, after, copied, appended⟩

/-- Local accepting calls for the admitted plan suffice for actual generated construction. -/
theorem materialize_invariant {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (admission : desc.prepared.Admission) (storage next : R)
    (valid : Valid storage)
    (admitted : desc.prepared.admit E store program handle env limits = ok (.Ok admission))
    (calls : Schedule.Calls reserve storage (Schedule.accepted (Lengths.requests admission)) next) :
    ∃ ready, desc.prepared.materialize reserve store program handle env limits storage =
      ok (.Ok ready, next) := by
  obtain ⟨before, semantic⟩ := admit_success E store program handle env limits admission admitted
  obtain ⟨observed, view, sizes⟩ := Lengths.admit E store program handle env limits admission admitted
  have same : before = observed := by simpa [semantic.view] using view
  subst observed
  obtain ⟨current, original, _⟩ := view_ok wf semantic.view
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice desc.State)
      store.resources handle.key = ok before := by
    rw [vec_index _ _ (current.slot_lt wf), original]
    rfl
  simp only [Lengths.requests, Schedule.requests, Schedule.accepted, List.map_append,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append] at calls
  obtain ⟨emptyPrefix, storage1, prefixReserved, calls⟩ := booleans calls
  obtain ⟨prefixEmpty, valid1⟩ := law.booleans _ _ _ _ valid prefixReserved
  obtain ⟨bits, prefixCall, prefixLength⟩ := fill_prefix emptyPrefix before.prefix
    admission.refusal.isNone admission.bit prefixEmpty
    (by rw [← sizes.prefix_length]; scalar_tac)
  have prefixSize : alloc.vec.Vec.len bits = admission.prefix_length :=
    UScalar.eq_of_val_eq (prefixLength.trans sizes.prefix_length.symm)
  obtain ⟨epoch, allowance, advanced, debited⟩ := counters before admission.refusal semantic.refusal
  obtain ⟨emptyTrace, storage2, traceReserved, calls⟩ := events calls
  obtain ⟨traceEmpty, valid2⟩ := law.events _ _ _ _ valid1 traceReserved
  obtain ⟨tag, trace, traceCall, traceShape⟩ := fill_trace emptyTrace admission.refusal before.key
    admission.step.kind admission.bit traceEmpty
  have traceLength := Lengths.trace_shape _ _ _ _ _ _ _ traceShape sizes.events
  have traceRoom : store.trace.val.length + trace.val.length ≤ Usize.max := by
    rw [traceLength, ← sizes.trace]
    scalar_tac
  have flag : desc.Tag.Insts.CoreCmpPartialEqTag.eq tag .Fault = ok (Lengths.fault admission) := by
    cases refusal : admission.refusal <;> cases kind : admission.step.kind <;>
      simp [TraceShape, refusal, kind] at traceShape <;>
      simp [traceShape.1, Lengths.fault, refusal, kind,
        desc.Tag.Insts.CoreCmpPartialEqTag.eq, desc.Tag.read_discriminant]
  let state : desc.State := { before with epoch, «prefix» := bits, allowance }
  cases fault : Lengths.fault admission with
  | true =>
    simp only [fault, ↓reduceIte, List.map_nil, List.nil_append] at calls
    obtain ⟨emptyCumulative, storage3, cumulativeReserved, calls⟩ := events calls
    have last : storage3 = next := by cases calls; rfl
    subst next
    obtain ⟨first, after, firstCall, afterCall⟩ := cumulative emptyCumulative store.trace trace
      (law.events _ _ _ _ valid2 cumulativeReserved).1 traceRoom
    refine ⟨⟨admission.renewed, state, after, ⟨tag, alloc.vec.Vec.new desc.Packet, none, trace⟩⟩, ?_⟩
    simp [lift, desc.prepared.materialize, desc.prepared.fill_cumulative, admitted, index,
      prefixReserved, prefixCall, advanced, debited, traceReserved, traceCall, flag, fault,
      cumulativeReserved, firstCall, afterCall,
      desc.prepared.reservation_result, core.result.Result.Insts.CoreOpsTry.branch, state]
  | false =>
    simp only [fault, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] at calls
    obtain ⟨emptyHistory, storage3, historyReserved, calls⟩ := packets calls
    obtain ⟨emptyView, storage4, viewReserved, calls⟩ := booleans calls
    obtain ⟨historyEmpty, valid3⟩ := law.packets _ _ _ _ valid2 historyReserved
    obtain ⟨viewEmpty, valid4⟩ := law.booleans _ _ _ _ valid3 viewReserved
    have viewCall := copy_state reserve state storage3 storage4 emptyView
      (by simpa [state, prefixSize] using viewReserved) viewEmpty
    let packet : desc.Packet := ⟨admission.bit, state, ⟨before.epoch, epoch, admission.bit, admission.step.tag⟩⟩
    obtain ⟨history, historyCall, _⟩ := vec_push emptyHistory packet
      (by simp [historyEmpty]; scalar_tac)
    obtain ⟨emptyResource, storage5, resourceReserved, calls⟩ := booleans calls
    obtain ⟨resourceEmpty, valid5⟩ := law.booleans _ _ _ _ valid4 resourceReserved
    have resourceCall := copy_state reserve state storage4 storage5 emptyResource
      (by simpa [state, prefixSize] using resourceReserved) resourceEmpty
    obtain ⟨emptyCumulative, storage6, cumulativeReserved, calls⟩ := events calls
    have last : storage6 = next := by cases calls; rfl
    subst next
    obtain ⟨first, after, firstCall, afterCall⟩ := cumulative emptyCumulative store.trace trace
      (law.events _ _ _ _ valid5 cumulativeReserved).1 traceRoom
    refine ⟨⟨admission.renewed, state, after, ⟨tag, history, some state, trace⟩⟩, ?_⟩
    simp [lift, desc.prepared.materialize, desc.prepared.fill_cumulative, admitted, index,
      prefixReserved, prefixCall, advanced, debited, traceReserved, traceCall, flag, fault,
      historyReserved, viewCall, resourceCall,
      cumulativeReserved, firstCall, afterCall, desc.prepared.reservation_result,
      core.result.Result.Insts.CoreOpsTry.branch, state, packet, historyCall]

theorem factory_of_materialize {R E : Type} (reserve : desc.prepared.Reservation R E)
    (store : desc.Store) (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (storage next : R) (ready : desc.prepared.Materialized)
    (call : desc.prepared.materialize reserve store program handle env limits storage = ok (.Ok ready, next)) :
    desc.prepared.prepared_factory_extraction_root reserve store program handle env limits storage =
      ok (.Ok (attach store ready), factoryWriteback store, next) := by
  simp! only [desc.prepared.prepared_factory_extraction_root, desc.prepared.prepare, call, bind_tc_ok, attach]
  congr 3
  funext result
  cases result with
  | Ok prepared => cases prepared; rfl
  | Err error => rfl

theorem materialize {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (program : desc.Program) (handle : desc.Handle) (env : Slice Bool)
    (limits : desc.prepared.Limits) (admission : desc.prepared.Admission) (storage next : R)
    (admitted : desc.prepared.admit E store program handle env limits = ok (.Ok admission))
    (calls : Schedule.Calls reserve storage (Schedule.accepted (Lengths.requests admission)) next) :
    ∃ ready, desc.prepared.materialize reserve store program handle env limits storage =
      ok (.Ok ready, next) := by
  exact materialize_invariant reserve law.invariant store wf program handle env limits admission
    storage next trivial admitted calls

/-- Readiness is derived after constructing the actual successful factory return. -/
theorem factory_invariant {R E : Type} (reserve : desc.prepared.Reservation R E)
    {Valid : R → Prop} (law : ReservationInvariant reserve Valid) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission) (storage next : R)
    (valid : Valid storage)
    (admitted : desc.prepared.admit E store request.program handle request.env limits = ok (.Ok admission))
    (calls : Schedule.Calls reserve storage (Schedule.accepted (Lengths.requests admission)) next) :
    ∃ before prepared,
      desc.prepared.prepared_factory_extraction_root reserve store request.program handle request.env limits storage =
        ok (.Ok prepared, factoryWriteback store, next) ∧
      prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request := by
  obtain ⟨ready, built⟩ := materialize_invariant reserve law store wf request.program handle request.env limits
    admission storage next valid admitted calls
  have created := factory_of_materialize reserve store request.program handle request.env limits storage next ready built
  obtain ⟨before, same, readyProof, _⟩ := factory_ready_invariant reserve law store wf request handle limits storage next
    (attach store ready) (factoryWriteback store) valid created
  exact ⟨before, attach store ready, created, same, readyProof⟩

theorem factory {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission) (storage next : R)
    (admitted : desc.prepared.admit E store request.program handle request.env limits = ok (.Ok admission))
    (calls : Schedule.Calls reserve storage (Schedule.accepted (Lengths.requests admission)) next) :
    ∃ before prepared,
      desc.prepared.prepared_factory_extraction_root reserve store request.program handle request.env limits storage =
        ok (.Ok prepared, factoryWriteback store, next) ∧
      prepared.store = store ∧ Ready prepared ⟨handle, before⟩ request := by
  exact factory_invariant reserve law.invariant store wf request handle limits admission
    storage next trivial admitted calls

/-- The accepted plan reaches the same complete receipt, retired owners, and source result. -/
theorem handoff {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (handle : desc.Handle) (limits : desc.prepared.Limits)
    (admission : desc.prepared.Admission) (storage next : R)
    (admitted : desc.prepared.admit E store request.program handle request.env limits = ok (.Ok admission))
    (calls : Schedule.Calls reserve storage (Schedule.accepted (Lengths.requests admission)) next) :
    ∃ before prepared receipt after,
      prepared.store = store ∧ after = committed prepared ∧
      desc.prepared.prepared_factory_extraction_root reserve store request.program handle request.env limits storage =
        ok (.Ok prepared, factoryWriteback store, next) ∧
      desc.prepared.prepared_commit_extraction_root prepared = ok (receipt, { prepared with store := after }) ∧
      desc.Store.run store request.program handle request.env = ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      desc.prepared.receipt_outcome_extraction_root receipt = ok prepared.outcome ∧
      desc.prepared.receipt_owner_extraction_root receipt = ok (prepared.outcome.resource.map (fun _ => prepared.renewed)) ∧
      receipt.retired_state = before ∧ receipt.retired_trace = store.trace ∧
      desc.Store.view after handle = ok (.Err .Stale) := by
  obtain ⟨before, prepared, built, same, ready⟩ := factory reserve law store wf request handle limits
    admission storage next admitted calls
  obtain ⟨receipt, after, commit, run, outcome, owner, retiredState, retiredTrace, installed, stale⟩ := ready.handoff
  exact ⟨before, prepared, receipt, after, same, installed, built, commit, by simpa [same] using run,
    outcome, owner, retiredState, by simpa [same] using retiredTrace, stale⟩

end Desc.Prepared.Acceptance

/-- info: 'Desc.Prepared.Acceptance.materialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Acceptance.materialize

/-- info: 'Desc.Prepared.Acceptance.factory_of_materialize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Acceptance.factory_of_materialize

/-- info: 'Desc.Prepared.Acceptance.factory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Acceptance.factory

/-- info: 'Desc.Prepared.Acceptance.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Acceptance.handoff

/-- info: 'Desc.Prepared.Acceptance.materialize_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Acceptance.materialize_invariant

/-- info: 'Desc.Prepared.Acceptance.factory_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.Acceptance.factory_invariant
