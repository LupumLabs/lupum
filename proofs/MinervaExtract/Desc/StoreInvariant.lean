import Desc.StoreEvaluation

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

/-- Slot identity is independent of whether its resource is live or closed. -/
structure StoreInvariant (store : desc.Store) : Prop where
  shape : Wf store
  keys : ∀ i (hi : i < store.resources.val.length), store.resources.val[i].key.val = i

/-- The process-wide identity mint is outside extraction. -/
theorem StoreInvariant.empty (identity : Std.U32) :
    StoreInvariant {
      identity, resources := alloc.vec.Vec.new desc.State,
      leases := alloc.vec.Vec.new Std.U64, trace := alloc.vec.Vec.new desc.Event } :=
  ⟨rfl, by simp⟩

theorem StoreInvariant.slot_key {store : desc.Store} (h : StoreInvariant store)
    {handle : desc.Handle} (hc : Current store handle) :
    (slot store handle h.shape hc).key = handle.key :=
  UScalar.eq_of_val_eq (h.keys _ (hc.slot_lt h.shape))

theorem StoreInvariant.view_ok {store : desc.Store} (h : StoreInvariant store)
    {handle : desc.Handle} {state : desc.State}
    (hv : desc.Store.view store handle = ok (.Ok state)) :
    state.key = handle.key ∧ state.live = true := by
  obtain ⟨hc, hs, hl⟩ := Desc.view_ok h.shape hv
  exact ⟨by rw [hs]; exact h.slot_key hc, hl⟩

theorem StoreInvariant.set_lease {store : desc.Store} (h : StoreInvariant store)
    (key : Std.Usize) (next : Std.U64) :
    StoreInvariant { store with leases := store.leases.set key next } :=
  ⟨wf_set_lease key next h.shape, h.keys⟩

theorem StoreInvariant.commit {store : desc.Store} (h : StoreInvariant store)
    (key : Std.Usize) (state : desc.State) (next : Std.U64) (trace : alloc.vec.Vec desc.Event)
    (hk : state.key = key) :
    StoreInvariant { store with
      resources := store.resources.set key state,
      leases := store.leases.set key next, trace } := by
  refine ⟨wf_run_commit h.shape key state next trace, ?_⟩
  intro i hi
  simp only [vec_set_val, List.length_set] at hi ⊢
  rw [List.getElem_set]
  split
  · rename_i heq
    simp only [hk]
    omega
  · exact h.keys i hi

theorem StoreInvariant.allocate {store : desc.Store} (h : StoreInvariant store)
    (allowance : Std.U64) (hroom : store.resources.val.length < Usize.max) :
    ∃ handle store', desc.Store.allocate store allowance = ok (handle, store') ∧
      Allocation store store' allowance handle ∧ StoreInvariant store' := by
  obtain ⟨handle, store', ha, hs⟩ := allocate_spec store allowance h.shape hroom
  refine ⟨handle, store', ha, hs, hs.wf h.shape, ?_⟩
  intro i hi
  simp only [hs.resources, List.length_append, List.length_singleton] at hi ⊢
  by_cases hlt : i < store.resources.val.length
  · rw [List.getElem_append_left hlt]
    exact h.keys i hlt
  · have heq : i = store.resources.val.length := by omega
    subst i
    simp [freshState]

theorem StoreInvariant.advance {store : desc.Store} (h : StoreInvariant store)
    (handle : desc.Handle) :
    ∃ result store', desc.Store.advance store handle = ok (result, store') ∧
      StoreInvariant store' := by
  obtain ⟨view, hv⟩ := view_total handle h.shape
  cases view with
  | Err refusal => exact ⟨_, store, advance_refused hv, h⟩
  | Ok state =>
    by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨hc, _, _⟩ := Desc.view_ok h.shape hv
      obtain ⟨next, _, ha⟩ := advance_ok hv hc.key hlt
      exact ⟨_, _, ha, h.set_lease handle.key next⟩
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      exact ⟨_, store, advance_exhausted hv hmax, h⟩

theorem StoreInvariant.close {store : desc.Store} (h : StoreInvariant store)
    (handle : desc.Handle) (hroom : store.trace.val.length < Usize.max) :
    ∃ result store', desc.Store.close store handle = ok (result, store') ∧
      StoreInvariant store' := by
  obtain ⟨view, hv⟩ := view_total handle h.shape
  cases view with
  | Err refusal => exact ⟨_, store, close_refused hv, h⟩
  | Ok state =>
    by_cases hlt : handle.lease.val < U64.max
    · obtain ⟨hc, hstate, hlive⟩ := Desc.view_ok h.shape hv
      rw [hstate] at hlive
      obtain ⟨next, _, trace, _, hc'⟩ := close_ok h.shape hc hlive hlt hroom
      exact ⟨_, _, hc', h.commit handle.key _ next trace (h.slot_key hc)⟩
    · have hmax : handle.lease.val = U64.max := by
        have : handle.lease.val ≤ U64.max := by scalar_tac
        omega
      refine ⟨.Err .Exhausted, store, ?_, h⟩
      simp [desc.Store.close, advance_exhausted hv hmax,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        core.convert.FromSame.from]

theorem StoreInvariant.suspend {store : desc.Store} (h : StoreInvariant store)
    (handle : desc.Handle) (program : desc.Program) (env : alloc.vec.Vec Bool) :
    ∃ result store', desc.Once.suspend store program handle env = ok (result, store') ∧
      StoreInvariant store' := by
  by_cases hlen : env.val.length = program.arity.val
  · have heq : alloc.vec.Vec.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
    obtain ⟨result, store', ha, h'⟩ := h.advance handle
    cases result with
    | Ok renewed =>
      exact ⟨.Ok { program, handle := renewed, env }, store', by
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch], h'⟩
    | Err refusal =>
      exact ⟨.Err refusal, store', by
        simp [desc.Once.suspend, heq, ha, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          core.convert.FromSame.from], h'⟩
  · exact ⟨_, store, suspend_env hlen, h⟩

theorem StoreInvariant.run {store : desc.Store} (h : StoreInvariant store)
    (handle : desc.Handle) (program : desc.Program) (env : Slice Bool) (hs : Scoped program)
    (hroom : ∀ state, desc.Store.view store handle = ok (.Ok state) →
      StoreRunRoom store program state) :
    ∃ result store', desc.Store.run store program handle env = ok (result, store') ∧
      StoreInvariant store' := by
  obtain ⟨view, hv⟩ := view_total handle h.shape
  cases view with
  | Err refusal => exact ⟨_, store, run_refused program env hv, h⟩
  | Ok state =>
    by_cases hlen : env.val.length = program.arity.val
    · by_cases hlt : handle.lease.val < U64.max
      · obtain ⟨hc, hstate, hlive⟩ := Desc.view_ok h.shape hv
        have hroom' := hroom state hv
        rw [hstate] at hlive hroom'
        obtain ⟨outcome, stored, next, trace, _, _, _, hframe, _, _, hr, _, _⟩ :=
          run_live_spec h.shape hc hlive hlen hlt hs hroom'
        exact ⟨_, _, hr, h.commit handle.key stored next trace (hframe.1.trans (h.slot_key hc))⟩
      · have hmax : handle.lease.val = U64.max := by
          have : handle.lease.val ≤ U64.max := by scalar_tac
          omega
        exact ⟨_, store, run_exhausted hv hlen hmax, h⟩
    · exact ⟨_, store, run_env hv hlen, h⟩

theorem StoreInvariant.force {store : desc.Store} (h : StoreInvariant store)
    (once : desc.Once) (hs : Scoped once.program)
    (hroom : ∀ state, desc.Store.view store once.handle = ok (.Ok state) →
      StoreRunRoom store once.program state) :
    ∃ result store', desc.Once.force once store = ok (result, store') ∧ StoreInvariant store' := by
  obtain ⟨result, store', hr, h'⟩ := h.run once.handle once.program
    (alloc.vec.Vec.deref once.env) hs hroom
  cases result with
  | Ok entered => exact ⟨.Ok entered, store', by simp [desc.Once.force, hr], h'⟩
  | Err refusal => exact ⟨.Err (refusal, once), store', by simp [desc.Once.force, hr], h'⟩

theorem StoreInvariant.discard {store : desc.Store} (h : StoreInvariant store)
    (once : desc.Once) (hroom : store.trace.val.length < Usize.max) :
    ∃ result store', desc.Once.discard once store = ok (result, store') ∧ StoreInvariant store' := by
  obtain ⟨result, store', hc, h'⟩ := h.close once.handle hroom
  cases result with
  | Ok _ => exact ⟨.Ok (), store', by simp [desc.Once.discard, hc], h'⟩
  | Err refusal => exact ⟨.Err (refusal, once), store', by simp [desc.Once.discard, hc], h'⟩

end Desc

/-- info: 'Desc.StoreInvariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StoreInvariant

/-- info: 'Desc.StoreInvariant.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.empty

/-- info: 'Desc.StoreInvariant.slot_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.slot_key

/-- info: 'Desc.StoreInvariant.view_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.view_ok

/-- info: 'Desc.StoreInvariant.set_lease' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.set_lease

/-- info: 'Desc.StoreInvariant.commit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.commit

/-- info: 'Desc.StoreInvariant.allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.allocate

/-- info: 'Desc.StoreInvariant.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.advance

/-- info: 'Desc.StoreInvariant.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.close

/-- info: 'Desc.StoreInvariant.suspend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.suspend

/-- info: 'Desc.StoreInvariant.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.run

/-- info: 'Desc.StoreInvariant.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.force

/-- info: 'Desc.StoreInvariant.discard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreInvariant.discard
