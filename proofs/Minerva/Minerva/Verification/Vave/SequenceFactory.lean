import Minerva.Verification.Vave.SequenceCut
import Desc.Vave.ProtectedSchedule
import Desc.Vave.ProtectedDemand
import Desc.FrameSchedule

/-! Generated finite driver cuts and actual per-call factory observations. -/

open Aeneas Aeneas.Std Result ControlFlow WP affectio vav_core
open vave.continuation.sequence

namespace Minerva.Verification.Vave.Sequence

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

private theorem pending_cases (prepared : Prepared) (index : Usize) (selected : Bool)
    (owner : desc.Handle) (journal : Journal) (program : desc.Program)
    (picked : Residual.pending ⟨prepared, index, selected, owner, journal⟩ = ok program) :
    (index = 0#usize ∧ program = prepared.first) ∨
    ∃ prior value, index ≠ 0#usize ∧ index - 1#usize = ok prior ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Alternatives)
        prepared.tails prior = ok value ∧
      program = if selected then value.when_true else value.when_false := by
  by_cases first : index = 0#usize
  · exact .inl ⟨first, by simpa [Residual.pending, first] using picked.symm⟩
  · apply Or.inr
    cases selected with
    | false =>
      simp only [Residual.pending, first, if_false, Bool.false_eq_true] at picked
      obtain ⟨prior, subtracted, picked⟩ := (bind_ok _ _ _).mp picked
      obtain ⟨value, fetched, picked⟩ := (bind_ok _ _ _).mp picked
      exact ⟨prior, value, first, subtracted, fetched, by simpa using picked.symm⟩
    | true =>
      simp only [Residual.pending, first, if_false, if_true] at picked
      obtain ⟨prior, subtracted, picked⟩ := (bind_ok _ _ _).mp picked
      obtain ⟨value, fetched, picked⟩ := (bind_ok _ _ _).mp picked
      exact ⟨prior, value, first, subtracted, fetched, by simpa using picked.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- A denied invocation preserves the exact current cut and actual provider writeback. -/
theorem body_denied {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (prepared : Prepared) (index : Usize) (selected : Bool) (owner : desc.Handle)
    (journal : Journal) (store after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : I) (error : desc.prepared.PrepareError E) (count : Usize)
    (program : desc.Program) (size : Prepared.invocations prepared = ok count)
    (within : index < count)
    (picked : Residual.pending ⟨prepared, index, selected, owner, journal⟩ = ok program)
    (call : invoker.invoke provider store program owner limits = ok (.Err error, next, after)) :
    Residual.resume_with_loop.body invoker limits prepared index selected owner journal store provider =
      ok (.done (.Paused error ⟨prepared, index, selected, owner, journal⟩, after, next)) := by
  have withinNat : index.val < count.val := within
  rcases pending_cases prepared index selected owner journal program picked with
    ⟨rfl, rfl⟩ | ⟨prior, value, nonzero, subtracted, fetched, rfl⟩
  · have positive : count.val ≠ 0 := by scalar_tac
    simp [Residual.resume_with_loop.body, size, positive, call]
  · rw [alloc.vec.Vec.index_slice_index] at fetched
    cases selected with
    | false =>
      change invoker.invoke provider store value.when_false owner limits = ok (.Err error, next, after) at call
      simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched, call]
    | true =>
      change invoker.invoke provider store value.when_true owner limits = ok (.Err error, next, after) at call
      simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched, call]

set_option backward.isDefEq.respectTransparency false in
/-- Refusal at the first attempted cut does not rewind or manufacture an entry owner. -/
theorem resume_denied {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (residual : Residual) (store after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : I) (error : desc.prepared.PrepareError E) (count : Usize)
    (program : desc.Program) (size : Prepared.invocations residual.prepared = ok count)
    (within : residual.next < count) (picked : Residual.pending residual = ok program)
    (call : invoker.invoke provider store program residual.attempted limits = ok (.Err error, next, after)) :
    Residual.resume_with invoker residual store limits provider =
      ok (.Paused error residual, after, next) := by
  cases residual with
  | mk prepared index selected owner journal =>
    unfold Residual.resume_with Residual.resume_with_loop
    rw [loop.eq_1]
    dsimp only
    rw [body_denied invoker prepared index selected owner journal store after limits provider next
      error count program size within picked call]


theorem resume_factory_denied {R E : Type} (reserve : desc.prepared.Reservation R E)
    (residual : Residual) (store after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : R) (error : desc.prepared.PrepareError E) (count : Usize)
    (program : desc.Program) (size : Prepared.invocations residual.prepared = ok count)
    (within : residual.next < count) (picked : Residual.pending residual = ok program)
    (call : (Desc.Vave.Protected.factory reserve).invoke provider store program residual.attempted limits =
      ok (.Err error, next, after)) :
    Residual.resume_with (Desc.Vave.Protected.factory reserve) residual store limits provider =
      ok (.Paused error residual, store, next) := by
  have unchanged := Desc.Vave.Protected.factory_denial reserve store program residual.attempted limits
    provider next error after call
  subst after
  exact resume_denied _ residual store store limits provider next error count program size within picked call

theorem caller_admission_denied {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (source : owned.sequence.Source)
    (limit : Usize) (captures : alloc.vec.Vec Bool) (slot : Option Prepared)
    (store : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial : S) (provider : I) (error : owned.sequence.AdmissionFailure)
    (denied : owned.sequence.Program.admit source limit = ok (.Err error)) :
    sequence_caller_with storage invoker source limit captures slot store owner limits initial provider =
      ok (.Err (.Admission error captures), slot, store, initial, provider) := by
  simp [sequence_caller_with, vav.owned.sequence.Program.admit, denied]

theorem caller_capture_denied {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (source : owned.sequence.Source)
    (limit : Usize) (program : owned.sequence.Program) (captures : alloc.vec.Vec Bool)
    (slot : Option Prepared) (store : desc.Store) (owner : desc.Handle)
    (limits : desc.prepared.Limits) (initial : S) (provider : I)
    (error : owned.sequence.CaptureFailure)
    (admitted : owned.sequence.Program.admit source limit = ok (.Ok program))
    (denied : owned.sequence.Program.capture program captures = ok (.Err error)) :
    sequence_caller_with storage invoker source limit captures slot store owner limits initial provider =
      ok (.Err (.Capture error), slot, store, initial, provider) := by
  simp [sequence_caller_with, vav.owned.sequence.Program.admit, admitted,
    vav.owned.sequence.Program.capture, denied]

theorem caller_preparation_denied {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (raw : owned.sequence.Source)
    (limit : Usize) (program : owned.sequence.Program) (captures : alloc.vec.Vec Bool)
    (source : owned.sequence.Captured) (slot : Option Prepared) (store : desc.Store)
    (owner : desc.Handle) (limits : desc.prepared.Limits) (initial next : S) (provider : I)
    (error : alloc.collections.TryReserveError)
    (admitted : owned.sequence.Program.admit raw limit = ok (.Ok program))
    (captured : owned.sequence.Program.capture program captures = ok (.Ok source))
    (denied : storage.alternatives initial (alloc.vec.Vec.len source.program.source.tails) =
      ok (.Err error, next)) :
    sequence_caller_with storage invoker raw limit captures slot store owner limits initial provider =
      ok (.Err (.Preparation ⟨error, source⟩), slot, store, next, provider) := by
  simp [sequence_caller_with, vav.owned.sequence.Program.admit, admitted,
    vav.owned.sequence.Program.capture, captured, prepared_denial storage source initial next error denied]

theorem caller_start_denied {S I E : Type} (storage : Storage S)
    (invoker : vave.continuation.protected.Invoker I E) (raw : owned.sequence.Source)
    (limit : Usize) (program : owned.sequence.Program) (captures : alloc.vec.Vec Bool)
    (source : owned.sequence.Captured) (prepared : Prepared) (slot : Option Prepared)
    (store : desc.Store) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (initial middle next : S) (provider : I) (error : alloc.collections.TryReserveError) (count : Usize)
    (admitted : owned.sequence.Program.admit raw limit = ok (.Ok program))
    (captured : owned.sequence.Program.capture program captures = ok (.Ok source))
    (constructed : Prepared.new_with storage source initial = ok (.Ok prepared, middle))
    (size : Prepared.invocations prepared = ok count)
    (denied : storage.receipts middle count = ok (.Err error, next)) :
    sequence_caller_with storage invoker raw limit captures slot store owner limits initial provider =
      ok (.Err (.Start ⟨error, prepared, owner⟩), some prepared, store, next, provider) := by
  simp [sequence_caller_with, vav.owned.sequence.Program.admit, admitted,
    vav.owned.sequence.Program.capture, captured, constructed,
    start_denial storage invoker prepared store owner limits count middle next provider error size denied]


set_option backward.isDefEq.respectTransparency false in
/-- The complete entered receipt is installed before an entered stop is returned. -/
theorem body_stopped {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (prepared : Prepared) (index : Usize) (selected : Bool) (owner : desc.Handle)
    (journal : Journal) (store after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : I) (count advanced : Usize) (program : desc.Program)
    (receipt : desc.prepared.Receipt) (stop : Stop)
    (size : Prepared.invocations prepared = ok count) (within : index < count)
    (length : journal.slots.val.length = count.val) (filled : journal.filled = index)
    (advance : index + 1#usize = ok advanced) (distance : advanced.val = index.val + 1)
    (picked : Residual.pending ⟨prepared, index, selected, owner, journal⟩ = ok program)
    (call : invoker.invoke provider store program owner limits = ok (.Ok receipt, next, after))
    (tagged : (stop = .Refused ∧ receipt.outcome.tag = .Refusal) ∨
      (stop = .Faulted ∧ receipt.outcome.tag = .Fault)) :
    Residual.resume_with_loop.body invoker limits prepared index selected owner journal store provider =
      ok (.done (.Stopped ⟨prepared, ⟨journal.slots.set index (some receipt), advanced⟩, stop⟩,
        after, next)) := by
  have withinNat : index.val < count.val := within
  have bound : index.val < journal.slots.val.length := by omega
  have indexed := Desc.vec_index_mut journal.slots index bound
  rw [alloc.vec.Vec.index_mut_slice_index] at indexed
  have installed := installed_lookup journal index receipt bound
  rw [alloc.vec.Vec.index_slice_index] at installed
  have predecessor := successor_predecessor index advanced distance
  rcases tagged with ⟨rfl, tagged⟩ | ⟨rfl, tagged⟩
  all_goals
    rcases pending_cases prepared index selected owner journal program picked with
      ⟨rfl, rfl⟩ | ⟨prior, value, nonzero, subtracted, fetched, rfl⟩
    · have positive : count.val ≠ 0 := by scalar_tac
      simp [Residual.resume_with_loop.body, size, positive, call, indexed, filled, advance,
        predecessor, installed, desc.prepared.Receipt.impl.outcome, tagged, Residual.finish]
    · rw [alloc.vec.Vec.index_slice_index] at fetched
      cases selected with
      | false =>
        change invoker.invoke provider store value.when_false owner limits = ok (.Ok receipt, next, after) at call
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched,
          call, indexed, filled, advance, predecessor, installed,
          desc.prepared.Receipt.impl.outcome, tagged, Residual.finish]
      | true =>
        change invoker.invoke provider store value.when_true owner limits = ok (.Ok receipt, next, after) at call
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched,
          call, indexed, filled, advance, predecessor, installed,
          desc.prepared.Receipt.impl.outcome, tagged, Residual.finish]

set_option backward.isDefEq.respectTransparency false in
theorem body_completed {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (residual : Residual) (store : desc.Store) (limits : desc.prepared.Limits)
    (provider : I) (count : Usize) (size : Prepared.invocations residual.prepared = ok count)
    (finished : ¬ residual.next < count) :
    Residual.resume_with_loop.body invoker limits residual.prepared residual.next residual.selected
      residual.attempted residual.journal store provider =
      ok (.done (.Stopped ⟨residual.prepared, residual.journal, .Completed⟩, store, provider)) := by
  have finishedNat : ¬ residual.next.val < count.val := finished
  simp [Residual.resume_with_loop.body, size, finishedNat, Residual.finish]


/-- Local returning-call facts; neither provider normalization nor return existence. -/
structure InvocationLaw {I E : Type} (invoker : vave.continuation.protected.Invoker I E) : Prop where
  denied : ∀ provider before program owner limits error next after,
    invoker.invoke provider before program owner limits = ok (.Err error, next, after) →
    after = before
  returned : ∀ provider before (request : Desc.Request) owner limits receipt next after,
    request.env = Slice.new Bool →
    Desc.Wf before →
    invoker.invoke provider before request.program owner limits = ok (.Ok receipt, next, after) →
    Desc.Vave.Protected.Demand.CommitPost ⟨request.program, owner, limits⟩ before after receipt ∧
      after.trace.val = before.trace.val ++ receipt.outcome.trace.val ∧
      ∃ invocation, Desc.Vave.Protected.Represents receipt invocation

theorem factory_retired_state {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (before : desc.Store) (wf : Desc.Wf before)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (owner : desc.Handle) (limits : desc.prepared.Limits)
    (provider next : R) (receipt : desc.prepared.Receipt) (after : desc.Store)
    (call : (Desc.Vave.Protected.factory reserve).invoke provider before request.program owner limits =
      ok (.Ok receipt, next, after)) :
    desc.Store.view before owner = ok (.Ok receipt.retired_state) := by
  unfold Desc.Vave.Protected.factory at call
  obtain ⟨⟨result, back, returned⟩, construction, call⟩ := (bind_ok _ _ _).mp call
  simp only [uncurry] at call
  cases result with
  | Err reason => simp at call
  | Ok prepared =>
    rw [← empty] at construction
    obtain ⟨prior, same, ready, _⟩ := Desc.Prepared.factory_ready reserve law before wf
      request owner limits provider returned prepared back construction
    simp only [Desc.Prepared.commit_eq prepared ready.bounds, bind_tc_ok] at call
    cases call
    simpa only [same, ready.retired_state] using ready.view

theorem factory_trace {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (before : desc.Store) (wf : Desc.Wf before)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (owner : desc.Handle) (limits : desc.prepared.Limits)
    (provider next : R) (receipt : desc.prepared.Receipt) (after : desc.Store)
    (call : (Desc.Vave.Protected.factory reserve).invoke provider before request.program owner limits =
      ok (.Ok receipt, next, after)) :
    after.trace.val = before.trace.val ++ receipt.outcome.trace.val := by
  unfold Desc.Vave.Protected.factory at call
  obtain ⟨⟨result, back, returned⟩, construction, call⟩ := (bind_ok _ _ _).mp call
  simp only [uncurry] at call
  cases result with
  | Err reason => simp at call
  | Ok prepared =>
    rw [← empty] at construction
    obtain ⟨prior, same, ready, writeback⟩ := Desc.Prepared.factory_ready reserve law before wf
      request owner limits provider returned prepared back construction
    simp only [Desc.Prepared.commit_eq prepared ready.bounds, bind_tc_ok] at call
    cases call
    simpa only [writeback, Desc.Prepared.factoryWriteback, Desc.Prepared.committed,
      Desc.Prepared.retained, same] using ready.trace

theorem factory_law {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) :
    InvocationLaw (Desc.Vave.Protected.factory reserve) := by
  constructor
  · intro provider before program owner limits error next after call
    exact Desc.Vave.Protected.factory_denial reserve before program owner limits provider next error after call
  · intro provider before request owner limits receipt next after empty wf call
    obtain ⟨invocation, represents, _, raw, wellformed, trace, stale⟩ :=
      Desc.Vave.Protected.factory_invocation reserve law before wf request owner empty
        limits provider next receipt after call
    exact ⟨⟨by simpa only [empty] using raw,
      factory_retired_state reserve law before wf request empty owner limits provider next receipt after call,
      trace, wellformed, stale⟩,
      factory_trace reserve law before wf request empty owner limits provider next receipt after call,
      invocation, represents⟩

theorem InvocationLaw.refusal_owner {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (provider : I) (before : desc.Store) (wf : Desc.Wf before)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (owner : desc.Handle) (limits : desc.prepared.Limits)
    (receipt : desc.prepared.Receipt) (next : I) (after : desc.Store)
    (call : invoker.invoke provider before request.program owner limits = ok (.Ok receipt, next, after))
    (tagged : receipt.outcome.tag = .Refusal) :
    ∃ endpoint : vave.Endpoint, receipt.owner = some endpoint.owner ∧
      receipt.outcome.resource = some endpoint.state := by
  obtain ⟨_, _, invocation, represents⟩ := law.returned provider before request owner limits receipt next after empty wf call
  cases invocation with
  | Returned endpoint =>
    have tag := congrArg desc.Outcome.tag represents.1
    simp [Desc.Vave.invocationRaw, Desc.Vave.endpointOutcome, tagged] at tag
  | Refused endpoint =>
    refine ⟨endpoint, ?_, ?_⟩
    · simpa [Desc.Vave.invocationRaw] using represents.2
    · simpa [Desc.Vave.invocationRaw, Desc.Vave.endpointOutcome] using congrArg desc.Outcome.resource represents.1
  | Faulted observation =>
    have tag := congrArg desc.Outcome.tag represents.1
    simp [Desc.Vave.invocationRaw, Desc.Vave.faultOutcome, tagged] at tag

theorem InvocationLaw.fault_owner {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (provider : I) (before : desc.Store) (wf : Desc.Wf before)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (owner : desc.Handle) (limits : desc.prepared.Limits)
    (receipt : desc.prepared.Receipt) (next : I) (after : desc.Store)
    (call : invoker.invoke provider before request.program owner limits = ok (.Ok receipt, next, after))
    (tagged : receipt.outcome.tag = .Fault) : receipt.owner = none ∧ receipt.outcome.resource = none := by
  obtain ⟨_, _, invocation, represents⟩ := law.returned provider before request owner limits receipt next after empty wf call
  cases invocation with
  | Returned endpoint =>
    have tag := congrArg desc.Outcome.tag represents.1
    simp [Desc.Vave.invocationRaw, Desc.Vave.endpointOutcome, tagged] at tag
  | Refused endpoint =>
    have tag := congrArg desc.Outcome.tag represents.1
    simp [Desc.Vave.invocationRaw, Desc.Vave.endpointOutcome, tagged] at tag
  | Faulted observation =>
    exact ⟨by simpa [Desc.Vave.invocationRaw] using represents.2,
      by simpa [Desc.Vave.invocationRaw, Desc.Vave.faultOutcome] using congrArg desc.Outcome.resource represents.1⟩


set_option backward.isDefEq.respectTransparency false in
/-- Only an actual successful receipt advances, after its journal installation. -/
theorem body_continued {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (prepared : Prepared) (index : Usize) (selected : Bool) (owner : desc.Handle)
    (journal : Journal) (store after : desc.Store) (limits : desc.prepared.Limits)
    (provider next : I) (count advanced : Usize) (program : desc.Program)
    (receipt : desc.prepared.Receipt) (returned : desc.Handle) (nextBit : Bool)
    (size : Prepared.invocations prepared = ok count) (within : index < count)
    (length : journal.slots.val.length = count.val) (filled : journal.filled = index)
    (advance : index + 1#usize = ok advanced) (distance : advanced.val = index.val + 1)
    (picked : Residual.pending ⟨prepared, index, selected, owner, journal⟩ = ok program)
    (call : invoker.invoke provider store program owner limits = ok (.Ok receipt, next, after))
    (tagged : receipt.outcome.tag = .Ok) (returnedOwner : receipt.owner = some returned)
    (selection : advanced.val < count.val → Prepared.selected prepared index receipt = ok nextBit)
    (finished : count.val ≤ advanced.val → nextBit = selected) :
    Residual.resume_with_loop.body invoker limits prepared index selected owner journal store provider =
      ok (.cont (prepared, advanced, nextBit, returned,
        ⟨journal.slots.set index (some receipt), advanced⟩, after, next)) := by
  have withinNat : index.val < count.val := within
  have bound : index.val < journal.slots.val.length := by omega
  have indexed := Desc.vec_index_mut journal.slots index bound
  rw [alloc.vec.Vec.index_mut_slice_index] at indexed
  have installed := installed_lookup journal index receipt bound
  rw [alloc.vec.Vec.index_slice_index] at installed
  have predecessor := successor_predecessor index advanced distance
  rcases pending_cases prepared index selected owner journal program picked with
    ⟨rfl, rfl⟩ | ⟨prior, value, nonzero, subtracted, fetched, rfl⟩
  ·
    by_cases more : advanced.val < count.val
    · have selectedNext := selection more
      simp [Residual.resume_with_loop.body, size, call, indexed, filled, advance,
        predecessor, installed, desc.prepared.Receipt.impl.outcome, tagged,
        desc.prepared.Receipt.impl.owner, returnedOwner, more, selectedNext]
      intro zero
      have positive : 0 < count.val := by scalar_tac
      omega
    · have same := finished (by omega)
      subst nextBit
      simp [Residual.resume_with_loop.body, size, call, indexed, filled, advance,
        predecessor, installed, desc.prepared.Receipt.impl.outcome, tagged,
        desc.prepared.Receipt.impl.owner, returnedOwner, more]
      intro zero
      have positive : 0 < count.val := by scalar_tac
      omega
  · rw [alloc.vec.Vec.index_slice_index] at fetched
    cases selected with
    | false =>
      change invoker.invoke provider store value.when_false owner limits = ok (.Ok receipt, next, after) at call
      by_cases more : advanced.val < count.val
      · have selectedNext := selection more
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched,
          call, indexed, filled, advance, predecessor, installed,
          desc.prepared.Receipt.impl.outcome, tagged, desc.prepared.Receipt.impl.owner,
          returnedOwner, more, selectedNext]
      · have same := finished (by omega)
        subst nextBit
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched,
          call, indexed, filled, advance, predecessor, installed,
          desc.prepared.Receipt.impl.outcome, tagged, desc.prepared.Receipt.impl.owner,
          returnedOwner, more]
    | true =>
      change invoker.invoke provider store value.when_true owner limits = ok (.Ok receipt, next, after) at call
      by_cases more : advanced.val < count.val
      · have selectedNext := selection more
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched,
          call, indexed, filled, advance, predecessor, installed,
          desc.prepared.Receipt.impl.outcome, tagged, desc.prepared.Receipt.impl.owner,
          returnedOwner, more, selectedNext]
      · have same := finished (by omega)
        subst nextBit
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched,
          call, indexed, filled, advance, predecessor, installed,
          desc.prepared.Receipt.impl.outcome, tagged, desc.prepared.Receipt.impl.owner,
          returnedOwner, more]


theorem InvocationLaw.ok_owner {I E : Type} {invoker : vave.continuation.protected.Invoker I E}
    (law : InvocationLaw invoker) (provider : I) (before : desc.Store) (wf : Desc.Wf before)
    (request : Desc.Request) (empty : request.env = Slice.new Bool)
    (owner : desc.Handle) (limits : desc.prepared.Limits)
    (receipt : desc.prepared.Receipt) (next : I) (after : desc.Store)
    (call : invoker.invoke provider before request.program owner limits = ok (.Ok receipt, next, after))
    (tagged : receipt.outcome.tag = .Ok) :
    ∃ endpoint : vave.Endpoint, receipt.owner = some endpoint.owner ∧
      receipt.outcome.resource = some endpoint.state := by
  obtain ⟨_, _, invocation, represents⟩ := law.returned provider before request owner limits receipt next after empty wf call
  cases invocation with
  | Returned endpoint =>
    refine ⟨endpoint, ?_, ?_⟩
    · simpa [Desc.Vave.invocationRaw] using represents.2
    · simpa [Desc.Vave.invocationRaw, Desc.Vave.endpointOutcome] using congrArg desc.Outcome.resource represents.1
  | Refused endpoint =>
    have tag := congrArg desc.Outcome.tag represents.1
    simp [Desc.Vave.invocationRaw, Desc.Vave.endpointOutcome, tagged] at tag
  | Faulted observation =>
    have tag := congrArg desc.Outcome.tag represents.1
    simp [Desc.Vave.invocationRaw, Desc.Vave.faultOutcome, tagged] at tag

set_option backward.isDefEq.respectTransparency false in
theorem body_failed {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (residual : Residual) (store : desc.Store) (limits : desc.prepared.Limits)
    (provider : I) (count : Usize) (program : desc.Program) (error : Error)
    (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
    (picked : Residual.pending residual = ok program)
    (call : invoker.invoke provider store program residual.attempted limits = fail error) :
    Residual.resume_with_loop.body invoker limits residual.prepared residual.next residual.selected
      residual.attempted residual.journal store provider = fail error := by
  cases residual with
  | mk prepared index selected owner journal =>
    dsimp only at size within picked call ⊢
    have withinNat : index.val < count.val := within
    rcases pending_cases prepared index selected owner journal program picked with
      ⟨rfl, rfl⟩ | ⟨prior, value, nonzero, subtracted, fetched, rfl⟩
    · have positive : count.val ≠ 0 := by scalar_tac
      simp [Residual.resume_with_loop.body, size, positive, call]
    · rw [alloc.vec.Vec.index_slice_index] at fetched
      cases selected with
      | false =>
        change invoker.invoke provider store value.when_false owner limits = fail error at call
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched, call]
      | true =>
        change invoker.invoke provider store value.when_true owner limits = fail error at call
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched, call]

set_option backward.isDefEq.respectTransparency false in
theorem body_diverged {I E : Type} (invoker : vave.continuation.protected.Invoker I E)
    (residual : Residual) (store : desc.Store) (limits : desc.prepared.Limits)
    (provider : I) (count : Usize) (program : desc.Program)
    (size : Prepared.invocations residual.prepared = ok count) (within : residual.next < count)
    (picked : Residual.pending residual = ok program)
    (call : invoker.invoke provider store program residual.attempted limits = div) :
    Residual.resume_with_loop.body invoker limits residual.prepared residual.next residual.selected
      residual.attempted residual.journal store provider = div := by
  cases residual with
  | mk prepared index selected owner journal =>
    dsimp only at size within picked call ⊢
    have withinNat : index.val < count.val := within
    rcases pending_cases prepared index selected owner journal program picked with
      ⟨rfl, rfl⟩ | ⟨prior, value, nonzero, subtracted, fetched, rfl⟩
    · have positive : count.val ≠ 0 := by scalar_tac
      simp [Residual.resume_with_loop.body, size, positive, call]
    · rw [alloc.vec.Vec.index_slice_index] at fetched
      cases selected with
      | false =>
        change invoker.invoke provider store value.when_false owner limits = div at call
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched, call]
      | true =>
        change invoker.invoke provider store value.when_true owner limits = div at call
        simp [Residual.resume_with_loop.body, size, withinNat, nonzero, subtracted, fetched, call]

end Minerva.Verification.Vave.Sequence

/-- info: 'Minerva.Verification.Vave.Sequence.body_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.body_denied

/-- info: 'Minerva.Verification.Vave.Sequence.resume_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.resume_denied

/-- info: 'Minerva.Verification.Vave.Sequence.resume_factory_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.resume_factory_denied

/-- info: 'Minerva.Verification.Vave.Sequence.caller_admission_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.caller_admission_denied

/-- info: 'Minerva.Verification.Vave.Sequence.caller_capture_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.caller_capture_denied

/-- info: 'Minerva.Verification.Vave.Sequence.caller_preparation_denied' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.caller_preparation_denied

/-- info: 'Minerva.Verification.Vave.Sequence.caller_start_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.caller_start_denied

/-- info: 'Minerva.Verification.Vave.Sequence.body_stopped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.body_stopped

/-- info: 'Minerva.Verification.Vave.Sequence.body_completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.body_completed

/-- info: 'Minerva.Verification.Vave.Sequence.InvocationLaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.InvocationLaw

/-- info: 'Minerva.Verification.Vave.Sequence.factory_retired_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.factory_retired_state

/-- info: 'Minerva.Verification.Vave.Sequence.factory_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.factory_trace

/-- info: 'Minerva.Verification.Vave.Sequence.factory_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.factory_law

/-- info: 'Minerva.Verification.Vave.Sequence.InvocationLaw.refusal_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.InvocationLaw.refusal_owner

/-- info: 'Minerva.Verification.Vave.Sequence.InvocationLaw.fault_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.InvocationLaw.fault_owner

/-- info: 'Minerva.Verification.Vave.Sequence.body_continued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.body_continued

/-- info: 'Minerva.Verification.Vave.Sequence.InvocationLaw.ok_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.InvocationLaw.ok_owner

/-- info: 'Minerva.Verification.Vave.Sequence.body_failed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.body_failed

/-- info: 'Minerva.Verification.Vave.Sequence.body_diverged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Vave.Sequence.body_diverged
