import Desc.Allocation
import Desc.Evaluation

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

/-- Input bounds cover evaluation, trace aggregation, and private fault replay. -/
structure StoreRunRoom (store : desc.Store) (program : desc.Program) (state : desc.State) : Prop where
  prefix_room : state.prefix.val.length + program.steps.val.length ≤ Usize.max
  trace_room : store.trace.val.length + 2 * program.steps.val.length ≤ Usize.max

theorem StoreRunRoom.evaluation {store : desc.Store} {program : desc.Program} {state : desc.State}
    (h : StoreRunRoom store program state) : EvaluationRoom program state :=
  ⟨h.prefix_room, by have := h.trace_room; omega⟩

def StoredOutcome (before : desc.State) (outcome : desc.Outcome) (stored : desc.State) : Prop :=
  match outcome.resource with
  | some state => stored = state
  | none => FaultReplay before stored outcome.trace.val

/-- The accepted caller commits the actual outcome, including every write before a fault. -/
theorem run_live_spec {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : Slice Bool} (hwf : Wf store) (hc : Current store handle)
    (hlive : (slot store handle hwf hc).live = true)
    (hlen : env.val.length = program.arity.val) (hlt : handle.lease.val < U64.max)
    (hs : Scoped program) (hroom : StoreRunRoom store program (slot store handle hwf hc)) :
    ∃ outcome stored next trace,
      desc.run_admitted program env (slot store handle hwf hc) = ok outcome ∧
      OutcomeShape outcome ∧ StoredOutcome (slot store handle hwf hc) outcome stored ∧
      StateFrame (slot store handle hwf hc) stored ∧
      next.val = handle.lease.val + 1 ∧ trace.val = store.trace.val ++ outcome.trace.val ∧
      desc.Store.run store program handle env =
        ok (.Ok (outcome, outcome.resource.map
            (fun _ => { store := store.identity, key := handle.key, lease := next })),
          { store with
            resources := store.resources.set handle.key stored,
            leases := store.leases.set handle.key next, trace := trace }) ∧
      RunProvenance program env (slot store handle hwf hc) outcome ∧
      RunState program env (slot store handle hwf hc) outcome stored := by
  obtain ⟨outcome, ho, hshape, htrace, hwrites, hframe, hprovenance⟩ := run_admitted_bounded program env
    (slot store handle hwf hc) (by simpa [Scoped, hlen] using hs) hroom.evaluation
  obtain ⟨next, hnext, trace, htr, hsome, hnone⟩ := run_ok hwf hc hlive hlen hlt ho
    (by have := hroom.trace_room; omega)
  obtain ⟨realized, hstate, hreplay⟩ := hprovenance.realized_state
  cases hr : outcome.resource with
  | some state =>
    have heq := hstate.returned hr
    subst realized
    exact ⟨outcome, state, next, trace, ho, hshape, by simp [StoredOutcome, hr], hframe state hr, hnext, htr,
      by simpa only [hr, Option.map_some] using hsome state hr, hprovenance, hstate⟩
  | none =>
    obtain ⟨stored, hf, hstored⟩ := private_fault_total outcome (slot store handle hwf hc)
      (by have := hroom.prefix_room; omega)
    have heq := hreplay.unique hstored
    subst realized
    exact ⟨outcome, stored, next, trace, ho, hshape, by simpa [StoredOutcome, hr] using hstored,
      ⟨hstored.key, hstored.live⟩, hnext, htr, by simpa only [hr, Option.map_none] using hnone hr stored hf, hprovenance, hstate⟩

theorem wf_run_commit {store : desc.Store} (hwf : Wf store) (key : Std.Usize)
    (state : desc.State) (next : Std.U64) (trace : alloc.vec.Vec desc.Event) :
    Wf { store with
      resources := store.resources.set key state,
      leases := store.leases.set key next, trace := trace } := by
  simpa [Wf] using hwf

/-- The renewed handle views the committed resource at its actual slot. -/
theorem view_run_commit {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) (state : desc.State) (next : Std.U64)
    (trace : alloc.vec.Vec desc.Event) (hlive : state.live = true) :
    desc.Store.view
      { store with
        resources := store.resources.set handle.key state,
        leases := store.leases.set handle.key next, trace }
      { store := store.identity, key := handle.key, lease := next } = ok (.Ok state) := by
  have hwf' := wf_run_commit hwf handle.key state next trace
  have hc' : Current
      { store with
        resources := store.resources.set handle.key state,
        leases := store.leases.set handle.key next, trace }
      { store := store.identity, key := handle.key, lease := next } :=
    ⟨rfl, by simp [List.getElem?_set_self hc.key]⟩
  rw [view_current hwf' hc']
  simp [slot, hlive]

/-- A returned handle observes exactly the state paired with it, including domain refusal. -/
theorem run_live_returns {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : Slice Bool} (hwf : Wf store) (hc : Current store handle)
    (hlive : (slot store handle hwf hc).live = true)
    (hlen : env.val.length = program.arity.val) (hlt : handle.lease.val < U64.max)
    (hs : Scoped program) (hroom : StoreRunRoom store program (slot store handle hwf hc)) :
    ∃ outcome renewed store',
      desc.Store.run store program handle env = ok (.Ok (outcome, renewed), store') ∧
      (outcome.resource = none → renewed = none) ∧
      ∀ state, outcome.resource = some state →
        ∃ handle', renewed = some handle' ∧ desc.Store.view store' handle' = ok (.Ok state) := by
  obtain ⟨outcome, stored, next, trace, _, _, hout, hframe, _, _, hr, _, _⟩ :=
    run_live_spec hwf hc hlive hlen hlt hs hroom
  refine ⟨_, _, _, hr, ?_, ?_⟩
  · intro hn
    simp [hn]
  · intro state hs'
    have heq : stored = state := by simpa [StoredOutcome, hs'] using hout
    subst stored
    refine ⟨{ store := store.identity, key := handle.key, lease := next }, by simp [hs'], ?_⟩
    exact view_run_commit hwf hc state next trace (hframe.2.trans hlive)

/-- Startup refusal preserves the store; accepted execution returns an outcome and preserves shape. -/
theorem store_run_total (store : desc.Store) (handle : desc.Handle) (program : desc.Program)
    (env : Slice Bool) (hwf : Wf store) (hs : Scoped program)
    (hroom : ∀ state, desc.Store.view store handle = ok (.Ok state) →
      StoreRunRoom store program state) :
    ∃ result store', desc.Store.run store program handle env = ok (result, store') ∧ Wf store' ∧
      match result with
      | .Err _ => store' = store
      | .Ok (outcome, renewed) => OutcomeShape outcome ∧
          renewed.isSome = outcome.resource.isSome ∧
          store'.trace.val = store.trace.val ++ outcome.trace.val ∧
          desc.Store.view store' handle = ok (.Err .Stale) := by
  obtain ⟨view, hv⟩ := view_total handle hwf
  cases view with
  | Err refusal => exact ⟨_, store, run_refused program env hv, hwf, rfl⟩
  | Ok state =>
    by_cases hlen : env.val.length = program.arity.val
    · by_cases hlt : handle.lease.val < U64.max
      · obtain ⟨hc, hstate, hlive⟩ := view_ok hwf hv
        have hroom' := hroom state hv
        rw [hstate] at hlive hroom'
        obtain ⟨outcome, stored, next, trace, _, hshape, _, _, hnext, htrace, hr, _, _⟩ :=
          run_live_spec hwf hc hlive hlen hlt hs hroom'
        exact ⟨_, _, hr, wf_run_commit hwf handle.key stored next trace, hshape,
          by cases outcome.resource <;> rfl, htrace,
          stale_of_set hc.identity rfl hc.key hnext⟩
      · have hmax : handle.lease.val = U64.max := by
          have hbound : handle.lease.val ≤ U64.max := by scalar_tac
          omega
        exact ⟨_, store, run_exhausted hv hlen hmax, hwf, rfl⟩
    · exact ⟨_, store, run_env hv hlen, hwf, rfl⟩

theorem admitted_store_run_total {arity : Std.Usize} {steps : alloc.vec.Vec desc.Step}
    {program : desc.Program} (ha : desc.Program.new arity steps = ok (.Ok program))
    (store : desc.Store) (handle : desc.Handle) (env : Slice Bool) (hwf : Wf store)
    (hroom : ∀ state, desc.Store.view store handle = ok (.Ok state) →
      StoreRunRoom store program state) :
    ∃ result store', desc.Store.run store program handle env = ok (result, store') ∧ Wf store' := by
  obtain ⟨result, store', hr, hwf', _⟩ := store_run_total store handle program env hwf
    (admitted_scoped ha) hroom
  exact ⟨result, store', hr, hwf'⟩

theorem force_total (store : desc.Store) (once : desc.Once) (hwf : Wf store)
    (hs : Scoped once.program)
    (hroom : ∀ state, desc.Store.view store once.handle = ok (.Ok state) →
      StoreRunRoom store once.program state) :
    ∃ result store', desc.Once.force once store = ok (result, store') ∧ Wf store' ∧
      match result with
      | .Err (_, saved) => saved = once ∧ store' = store
      | .Ok (outcome, renewed) => OutcomeShape outcome ∧
          renewed.isSome = outcome.resource.isSome ∧
          desc.Once.force once store' = ok (.Err (.Stale, once), store') ∧
          desc.Once.discard once store' = ok (.Err (.Stale, once), store') := by
  obtain ⟨result, store', hr, hwf', hp⟩ :=
    store_run_total store once.handle once.program (alloc.vec.Vec.deref once.env) hwf hs hroom
  cases result with
  | Err refusal =>
    exact ⟨.Err (refusal, once), store', by simp [desc.Once.force, hr], hwf', rfl, hp⟩
  | Ok pair =>
    rcases pair with ⟨outcome, renewed⟩
    exact ⟨.Ok (outcome, renewed), store', by simp [desc.Once.force, hr], hwf', hp.1, hp.2.1,
      force_refused hp.2.2.2, discard_refused hp.2.2.2⟩

end Desc

/-- info: 'Desc.StoreRunRoom' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StoreRunRoom

/-- info: 'Desc.StoreRunRoom.evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreRunRoom.evaluation

/-- info: 'Desc.StoredOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoredOutcome

/-- info: 'Desc.run_live_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_live_spec

/-- info: 'Desc.wf_run_commit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.wf_run_commit

/-- info: 'Desc.view_run_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_run_commit

/-- info: 'Desc.run_live_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_live_returns

/-- info: 'Desc.store_run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.store_run_total

/-- info: 'Desc.admitted_store_run_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.admitted_store_run_total

/-- info: 'Desc.force_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.force_total
