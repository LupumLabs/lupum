import Desc.Vave.Protected

open Aeneas Aeneas.Std Result WP affectio vav_core

namespace Desc.Vave.Protected

open vave.continuation.protected

private theorem bind_ok {A B : Type} (x : Result A) (f : A → Result B) (b : B) :
    (x >>= f) = ok b ↔ ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp

/-- Successful materialization excludes the malformed receipt branches. -/
theorem factory_represents {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (owner : desc.Handle) (limits : desc.prepared.Limits)
    (storage next : R) (prepared : desc.prepared.Prepared)
    (back : core.result.Result desc.prepared.Prepared (desc.prepared.PrepareError E) → desc.Store)
    (call : desc.prepared.prepared_factory_extraction_root reserve store request.program owner
      request.env limits storage = ok (.Ok prepared, back, next))
    (bounds : Desc.Prepared.Bounds prepared) :
    ∃ invocation, Represents (Desc.Prepared.retained prepared bounds) invocation := by
  obtain ⟨materialized, construction, same, _⟩ :=
    Desc.Prepared.factory_success reserve store request.program owner request.env limits storage next
      prepared back call
  obtain ⟨before, admission, _, _, _, image, _⟩ :=
    Desc.Prepared.materialize_success reserve law store wf request.program owner request.env limits
      storage next materialized construction
  have shape : prepared.outcome.resource = match prepared.outcome.tag with
      | .Fault => none | .Ok | .Refusal => some prepared.state := by
    rw [same]
    cases tag : materialized.outcome.tag <;>
      simpa only [Desc.Prepared.attach, tag] using image.resource
  let endpoint : vave.Endpoint := ⟨prepared.renewed, prepared.state,
    ⟨prepared.outcome.history, prepared.outcome.trace⟩⟩
  cases tag : prepared.outcome.tag with
  | Ok =>
    refine ⟨.Returned endpoint, ?_, ?_⟩
    · cases outcome : prepared.outcome
      simp_all [Desc.Prepared.retained, invocationRaw, endpointOutcome, endpoint]
    · simp [Desc.Prepared.retained, shape, tag, invocationRaw, endpoint]
  | Refusal =>
    refine ⟨.Refused endpoint, ?_, ?_⟩
    · cases outcome : prepared.outcome
      simp_all [Desc.Prepared.retained, invocationRaw, endpointOutcome, endpoint]
    · simp [Desc.Prepared.retained, shape, tag, invocationRaw, endpoint]
  | Fault =>
    refine ⟨.Faulted ⟨prepared.outcome.history, prepared.outcome.trace⟩, ?_, ?_⟩
    · cases outcome : prepared.outcome
      simp_all [Desc.Prepared.retained, invocationRaw, faultOutcome]
    · simp [Desc.Prepared.retained, shape, tag, invocationRaw]

theorem represents_invoke {before after : desc.Store} {program : desc.Program} {owner : desc.Handle}
    (receipt : desc.prepared.Receipt) (invocation : vave.Invocation) (rep : Represents receipt invocation)
    (call : desc.Store.run before program owner (Slice.new Bool) =
      ok (.Ok (receipt.outcome, receipt.owner), after)) :
    vave.invoke before program owner = ok (.Ok invocation, after) := by
  rw [rep.1, rep.2] at call
  cases invocation with
  | Returned endpoint => exact invoke_returned endpoint call
  | Refused endpoint => exact invoke_refused endpoint call
  | Faulted observation => exact invoke_faulted observation call

/-- The provider state and displaced buffers belong to the actual returning invocation. -/
theorem factory_invocation {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (store : desc.Store) (wf : Wf store)
    (request : Request) (owner : desc.Handle) (empty : request.env = Slice.new Bool)
    (limits : desc.prepared.Limits) (storage next : R)
    (receipt : desc.prepared.Receipt) (after : desc.Store)
    (call : (factory reserve).invoke storage store request.program owner limits =
      ok (.Ok receipt, next, after)) :
    ∃ invocation,
      Represents receipt invocation ∧
      vave.invoke store request.program owner = ok (.Ok invocation, after) ∧
      desc.Store.run store request.program owner request.env =
        ok (.Ok (receipt.outcome, receipt.owner), after) ∧
      Wf after ∧ receipt.retired_trace = store.trace ∧
      desc.Store.view after owner = ok (.Err .Stale) := by
  unfold factory at call
  obtain ⟨⟨result, back, returned⟩, constructed, call⟩ := (bind_ok _ _ _).mp call
  simp only [uncurry] at call
  cases result with
  | Err error => simp at call
  | Ok prepared =>
    rw [← empty] at constructed
    obtain ⟨before, same, ready, writeback⟩ :=
      Desc.Prepared.factory_ready reserve law store wf request owner limits storage returned prepared back constructed
    simp only [Desc.Prepared.commit_eq prepared ready.bounds, bind_tc_ok] at call
    cases call
    obtain ⟨invocation, rep⟩ := factory_represents reserve law store wf request owner limits storage
      next prepared back constructed ready.bounds
    have raw : desc.Store.run store request.program owner request.env =
        ok (.Ok ((Desc.Prepared.retained prepared ready.bounds).outcome,
          (Desc.Prepared.retained prepared ready.bounds).owner), Desc.Prepared.committed prepared) := by
      rw [← same, ← ready.correspondence, Desc.Prepared.commit_eq prepared ready.bounds]
      rfl
    simp only [writeback, Desc.Prepared.factoryWriteback]
    refine ⟨invocation, rep, represents_invoke _ _ rep (by simpa [empty] using raw), raw, ?_, ?_, ready.stale⟩
    · simpa [Wf, Desc.Prepared.committed, vec_set_val, List.length_set] using ready.wf
    · simpa [Desc.Prepared.retained] using congrArg desc.Store.trace same

theorem factory_denial {R E : Type} (reserve : desc.prepared.Reservation R E)
    (store : desc.Store) (program : desc.Program) (owner : desc.Handle)
    (limits : desc.prepared.Limits) (storage next : R) (error : desc.prepared.PrepareError E)
    (after : desc.Store)
    (call : (factory reserve).invoke storage store program owner limits = ok (.Err error, next, after)) :
    after = store := by
  unfold factory at call
  obtain ⟨⟨result, back, returned⟩, constructed, call⟩ := (bind_ok _ _ _).mp call
  simp only [uncurry] at call
  cases result with
  | Err reason =>
    have unchanged := (Desc.Prepared.factory_error reserve store program owner (Slice.new Bool)
      limits storage returned reason back constructed).2
    simp only [unchanged] at call
    cases call
    rfl
  | Ok prepared =>
    obtain ⟨⟨receipt, written⟩, _, call⟩ := (bind_ok _ _ _).mp call
    simp at call

/-- Administrative denial stays at its actual source cut; it is not a protocol refusal. -/
inductive AtCut {E : Type} {source : owned.continuation.Captured} (owner : desc.Handle) :
    Execution E → ContinuationCuts.Cut source → Prop
  | denied (error : desc.prepared.PrepareError E) :
      AtCut owner ⟨source, .NotStarted error owner⟩ .entry
  | refused (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
      (rep : Represents receipt (.Refused endpoint)) :
      AtCut owner ⟨source, .Refused ⟨receipt⟩⟩ (.firstReturned (.refused endpoint))
  | faulted (receipt : desc.prepared.Receipt) (observation : vave.Observation)
      (rep : Represents receipt (.Faulted observation)) :
      AtCut owner ⟨source, .Faulted receipt⟩ (.firstReturned (.faulted observation))
  | pending (receipt : desc.prepared.Receipt) (endpoint : vave.Endpoint)
      (rep : Represents receipt (.Returned endpoint))
      (binding : Record.Binding source.program.template source.program.consumer endpoint
        (alloc.vec.Vec.deref source.captures)) (error : desc.prepared.PrepareError E) :
      AtCut owner ⟨source, .Continued ⟨receipt⟩ (.Err error)⟩ (.ready endpoint binding)
  | tail (first last : desc.prepared.Receipt) (endpoint : vave.Endpoint)
      (rep : Represents first (.Returned endpoint))
      (binding : Record.Binding source.program.template source.program.consumer endpoint
        (alloc.vec.Vec.deref source.captures)) (invocation : vave.Invocation)
      (lastRep : Represents last invocation) :
      AtCut owner ⟨source, finish first (.Ok last)⟩ (.tailReturned endpoint binding (.Ok invocation))

/-- Every actual returning dispatch has source provenance, including preparation denials. -/
theorem run_refines {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (source : owned.continuation.Captured)
    (checked : Continuation.Checked source) (bit : Bool)
    (before after : desc.Store) (origin : Claim) (frame : List Claim)
    (ready : Continuation.Ready checked bit before origin frame)
    (limits : desc.prepared.Limits) (initial final : R) (execution : Execution E)
    (executed : run (factory reserve) (Continuation.prepare source bit) before origin.handle limits initial =
      ok (execution, after, final)) :
    ∃ cut, AtCut origin.handle execution cut ∧
      ContinuationCuts.Reached checked bit before origin frame cut after := by
  have outer := executed
  unfold run at outer
  obtain ⟨⟨state, lastStore, lastProvider⟩, dispatch, outer⟩ := (bind_ok _ _ _).mp outer
  simp only [uncurry] at outer
  cases outer
  unfold run_state at dispatch
  obtain ⟨⟨first, second, middle⟩, firstCall, dispatch⟩ := (bind_ok _ _ _).mp dispatch
  simp only [uncurry] at dispatch
  change (factory reserve).invoke initial before (Source.request source.program.first bit).program
    origin.handle limits = ok (first, second, middle) at firstCall
  cases first with
  | Err error =>
    have same := factory_denial reserve before _ origin.handle limits initial second error middle firstCall
    subst middle
    cases dispatch
    exact ⟨.entry, .denied error, .entry⟩
  | Ok receipt =>
    obtain ⟨invocation, rep, _, raw, wf, _, _⟩ := factory_invocation reserve law before
      ready.owns.invariant.shape (Source.request source.program.first bit) origin.handle rfl
      limits initial second receipt middle firstCall
    change desc.Store.run before (Source.request source.program.first bit).program origin.handle
      (Slice.new Bool) = ok (.Ok (receipt.outcome, receipt.owner), middle) at raw
    have post := ready.owns.run_judgment _ (Slice.new Bool)
      (admitted_scoped (Source.request source.program.first bit).admitted) ready.firstRoom
    rw [raw, rep.1, rep.2] at post
    rw [rep.1, rep.2] at raw
    simp only [classify_eq receipt invocation rep, bind_tc_ok] at dispatch
    cases invocation with
    | Refused endpoint =>
      cases dispatch
      exact ⟨.firstReturned (.refused endpoint), .refused receipt endpoint rep,
        .firstReturned _ after (.refused endpoint after raw post)⟩
    | Faulted observation =>
      cases dispatch
      exact ⟨.firstReturned (.faulted observation), .faulted receipt observation rep,
        .firstReturned _ after (.faulted observation after raw post)⟩
    | Returned endpoint =>
      let binding := checked.binding endpoint
      have selected : ContinuationCuts.Reached checked bit before origin frame
          (.ready endpoint binding) middle :=
        .ready endpoint binding middle (.rawReturned endpoint middle raw post)
      have choose : (if binding.bit then ok (Source.primitive source.program.«then» true)
          else ok (Source.primitive source.program.«then» false)) =
          ok (Source.primitive source.program.«then» binding.bit) := by cases binding.bit <;> rfl
      simp only [retainedInvocation, Continuation.prepare,
        endpoint_readout receipt endpoint (congrArg desc.Outcome.resource rep.1),
        selection source receipt endpoint checked.count binding, bind_tc_ok, choose,
        endpoint_owner receipt endpoint rep.2] at dispatch
      obtain ⟨⟨tail, lastProvider, lastStore⟩, tailCall, dispatch⟩ := (bind_ok _ _ _).mp dispatch
      simp only [uncurry] at dispatch
      cases tail with
      | Err error =>
        have same := factory_denial reserve middle _ endpoint.owner limits second lastProvider error
          lastStore tailCall
        subst lastStore
        cases dispatch
        exact ⟨.ready endpoint binding, .pending receipt endpoint rep binding error, selected⟩
      | Ok last =>
        obtain ⟨lastInvocation, lastRep, _, tailRaw, _, _, _⟩ := factory_invocation reserve law middle wf
          (Source.request source.program.«then» binding.bit) endpoint.owner rfl limits second lastProvider
          last lastStore tailCall
        change desc.Store.run middle (Source.request source.program.«then» binding.bit).program endpoint.owner
          (Slice.new Bool) = ok (.Ok (last.outcome, last.owner), lastStore) at tailRaw
        have tailOwns := (post.returned_owns (returned endpoint .Ok)).1
        have tailPost := tailOwns.run_judgment _ (Slice.new Bool)
          (admitted_scoped (Source.request source.program.«then» binding.bit).admitted)
          (ready.nextRoom endpoint middle raw post)
        change RunJudgment (Source.request source.program.«then» binding.bit).program (Slice.new Bool)
          (claim endpoint) frame middle (desc.Store.run middle
            (Source.request source.program.«then» binding.bit).program endpoint.owner (Slice.new Bool)) at tailPost
        rw [tailRaw, lastRep.1, lastRep.2] at tailPost
        rw [lastRep.1, lastRep.2] at tailRaw
        have reached : ContinuationCuts.Reached checked bit before origin frame
            (.tailReturned endpoint binding (.Ok lastInvocation)) lastStore :=
          .tailReturned endpoint binding middle (.Ok lastInvocation) lastStore selected tailRaw tailPost
        have actual := run_continued (factory reserve) source bit checked.count receipt endpoint rep binding
          before middle lastStore origin.handle limits initial second lastProvider (.Ok last) firstCall tailCall
        rw [executed] at actual
        cases actual
        exact ⟨.tailReturned endpoint binding (.Ok lastInvocation),
          .tail receipt last endpoint rep binding lastInvocation lastRep, reached⟩

/-- The actual prepared source, dispatcher, store, frame, and trace share one reached cut. -/
theorem prepared_run_contract {R E : Type} (reserve : desc.prepared.Reservation R E)
    (law : Desc.Prepared.ReservationContents reserve) (source : owned.continuation.Captured)
    (checked : Continuation.Checked source) (bit : Bool)
    (before after : desc.Store) (origin : Claim) (frame : List Claim)
    (ready : Continuation.Ready checked bit before origin frame)
    (prepared : vave.continuation.Prepared) (limits : desc.prepared.Limits)
    (initial final : R) (execution : Execution E)
    (constructed : vave.continuation.Prepared.new source = ok prepared)
    (executed : run (factory reserve) prepared before origin.handle limits initial =
      ok (execution, after, final)) :
    ∃ cut, AtCut origin.handle execution cut ∧
      ContinuationCuts.Reached checked bit before origin frame cut after ∧
      ContinuationCuts.Exports after origin frame (cut.current origin) ∧
      after.trace.val = before.trace.val ++ cut.events := by
  rw [Continuation.prepare_eq source bit ready.first] at constructed
  cases constructed
  obtain ⟨cut, aligned, reached⟩ := run_refines reserve law source checked bit before after origin frame ready
    limits initial final execution executed
  exact ⟨cut, aligned, reached, reached.exports ready.owns, reached.trace⟩

end Desc.Vave.Protected

/-- info: 'Desc.Vave.Protected.factory_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.factory_represents

/-- info: 'Desc.Vave.Protected.represents_invoke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.represents_invoke

/-- info: 'Desc.Vave.Protected.factory_invocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.factory_invocation

/-- info: 'Desc.Vave.Protected.factory_denial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.factory_denial

/-- info: 'Desc.Vave.Protected.AtCut' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.AtCut

/-- info: 'Desc.Vave.Protected.run_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.run_refines

/-- info: 'Desc.Vave.Protected.prepared_run_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Vave.Protected.prepared_run_contract
