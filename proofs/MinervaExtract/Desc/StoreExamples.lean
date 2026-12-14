import Desc.StoreInvariant

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.StoreExamples

theorem two_allocations (store : desc.Store) (first second : Std.U64) (hwf : Wf store)
    (hroom : store.resources.val.length + 2 ≤ Usize.max) :
    ∃ h₁ s₁ h₂ s₂,
      desc.Store.allocate store first = ok (h₁, s₁) ∧
      desc.Store.allocate s₁ second = ok (h₂, s₂) ∧ h₂.key ≠ h₁.key ∧ Wf s₂ ∧ Current s₂ h₁ ∧
      desc.Store.view s₂ h₁ = ok (.Ok (freshState (alloc.vec.Vec.len store.resources) first)) := by
  obtain ⟨h₁, s₁, hr₁, ha₁⟩ := allocate_spec store first hwf (by omega)
  have hroom' : s₁.resources.val.length < Usize.max := by
    simp only [ha₁.resources, List.length_append, List.length_singleton]
    omega
  obtain ⟨h₂, s₂, hr₂, ha₂⟩ := allocate_spec s₁ second (ha₁.wf hwf) hroom'
  exact ⟨h₁, s₁, h₂, s₂, hr₁, hr₂, ha₂.fresh (ha₁.wf hwf) (ha₁.current hwf),
    ha₂.wf (ha₁.wf hwf), ha₂.current_existing (ha₁.current hwf),
    (ha₂.view_existing (ha₁.wf hwf) h₁ ((ha₁.current hwf).slot_lt (ha₁.wf hwf))).trans
      (ha₁.view hwf)⟩

/-- Equal column lengths do not rule out a state stored under the wrong key. -/
theorem shape_does_not_imply_slot_identity :
    ∃ store : desc.Store, Wf store ∧ ¬ StoreInvariant store := by
  let store : desc.Store := {
    identity := 0#u32, resources := ⟨[freshState 1#usize 0#u64], by scalar_tac⟩,
    leases := ⟨[0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event }
  refine ⟨store, rfl, ?_⟩
  intro h
  have hk := h.keys 0 (by simp [store])
  change (1 : Nat) = 0 at hk
  omega

theorem allocate_close_allocate (identity : Std.U32) :
    ∃ h₁ s₁ s₂ h₂ s₃,
      desc.Store.allocate
        {
          identity, resources := alloc.vec.Vec.new desc.State,
          leases := alloc.vec.Vec.new Std.U64, trace := alloc.vec.Vec.new desc.Event }
        1#u64 = ok (h₁, s₁) ∧
      desc.Store.close s₁ h₁ = ok (.Ok (), s₂) ∧
      desc.Store.allocate s₂ 1#u64 = ok (h₂, s₃) ∧
      h₁.key = 0#usize ∧ h₂.key = 1#usize ∧ StoreInvariant s₃ ∧
      desc.Store.view s₃ h₁ = ok (.Err .Stale) := by
  obtain ⟨h₁, s₁, ha₁, hs₁, hi₁⟩ := (StoreInvariant.empty identity).allocate 1#u64 (by scalar_tac)
  have hc := hs₁.current (StoreInvariant.empty identity).shape
  have hkey : h₁.key = 0#usize := by rw [hs₁.handle_eq]; rfl
  have hlive : (slot s₁ h₁ hi₁.shape hc).live = true := by
    rw [hs₁.slot (StoreInvariant.empty identity).shape]
    rfl
  obtain ⟨next, hn, trace, ht, hclose⟩ := close_ok hi₁.shape hc hlive
    (by rw [hs₁.handle_eq]; scalar_tac) (by rw [hs₁.trace]; scalar_tac)
  have hi₂ := hi₁.commit h₁.key { slot s₁ h₁ hi₁.shape hc with live := false }
    next trace (hi₁.slot_key hc)
  have hsize : s₁.resources.val.length = 1 := by simp [hs₁.resources]
  obtain ⟨h₂, s₃, ha₂, hs₂, hi₃⟩ := hi₂.allocate 1#u64 (by simp [hsize]; scalar_tac)
  refine ⟨h₁, s₁, _, h₂, s₃, ha₁, hclose, ha₂, hkey, ?_, hi₃, ?_⟩
  · rw [hs₂.handle_eq]
    apply UScalar.eq_of_val_eq
    simpa using hsize
  · rw [hs₂.view_existing hi₂.shape h₁ (by simp [hkey, hsize])]
    exact stale_of_set hc.identity rfl hc.key hn

def replayEvents : alloc.vec.Vec desc.Event :=
  ⟨[.Write 0#usize true, .RefuseDomain, .Write 0#usize false, .Close 0#usize 2#usize, .Fault],
    by scalar_tac⟩

theorem replay_retains_only_ordered_writes :
    ∃ stored,
      desc.private_after_fault
        { tag := .Fault, history := alloc.vec.Vec.new desc.Packet, resource := none, trace := replayEvents }
        { (freshState 0#usize 0#u64) with epoch := core.num.U64.MAX } = ok stored ∧
      stored.key = 0#usize ∧ stored.live = true ∧ stored.prefix.val = [true, false] ∧
      stored.epoch = core.num.U64.MAX ∧ stored.allowance = 0#u64 := by
  obtain ⟨stored, hr, hp⟩ := private_fault_total
    { tag := .Fault, history := alloc.vec.Vec.new desc.Packet, resource := none, trace := replayEvents }
    { (freshState 0#usize 0#u64) with epoch := core.num.U64.MAX }
    (by simp [freshState, replayEvents, writeBits]; scalar_tac)
  refine ⟨stored, hr, hp.key, hp.live, ?_, ?_, ?_⟩
  · simpa [freshState, replayEvents, writeBits] using hp.prefix_eq
  · rw [hp.epoch]
    change core.num.U64.saturating_add
      (core.num.U64.saturating_add core.num.U64.MAX 1#u64) 1#u64 = core.num.U64.MAX
    simp only [core.num.U64.saturating_add, UScalar.saturating_add, UScalar.max]
    rfl
  · rw [hp.allowance]
    decide

def emptyProgram : desc.Program := { arity := 0#usize, steps := alloc.vec.Vec.new desc.Step }

theorem empty_evaluator (env : Slice Bool) (state : desc.State) :
    desc.run_admitted emptyProgram env state =
      ok {
        tag := .Ok, history := alloc.vec.Vec.new desc.Packet,
        resource := some state, trace := alloc.vec.Vec.new desc.Event } := by
  unfold desc.run_admitted desc.run_admitted_loop
  rw [state_clone, bind_tc_ok, loop.eq_1]
  simp [desc.run_admitted_loop.body, emptyProgram]

/-- A full aggregate trace still admits a program that emits no event. -/
theorem empty_run_full_trace (store : desc.Store) (handle : desc.Handle) (hwf : Wf store)
    (hc : Current store handle) (hlive : (slot store handle hwf hc).live = true)
    (hlt : handle.lease.val < U64.max) (hfull : store.trace.val.length = Usize.max) :
    ∃ outcome renewed store',
      desc.Store.run store emptyProgram handle (Slice.new Bool) = ok (.Ok (outcome, renewed), store') ∧
      store'.trace.val = store.trace.val := by
  have hs : Scoped emptyProgram := by simp [Scoped, emptyProgram]
  have hroom : StoreRunRoom store emptyProgram (slot store handle hwf hc) := by
    constructor
    · simpa [emptyProgram] using (slot store handle hwf hc).prefix.property
    · simp [emptyProgram, hfull]
  obtain ⟨outcome, stored, next, trace, ho, _, _, _, _, ht, hr, _, _⟩ :=
    run_live_spec (env := Slice.new Bool) hwf hc hlive rfl hlt hs hroom
  rw [empty_evaluator] at ho
  cases ho
  exact ⟨_, _, _, hr, by simpa using ht⟩

theorem closed_precedes_environment {store : desc.Store} {handle : desc.Handle}
    (hwf : Wf store) (hc : Current store handle) (hl : (slot store handle hwf hc).live = false) :
    desc.Store.run store emptyProgram handle ⟨[true], by scalar_tac⟩ = ok (.Err .Closed, store) :=
  run_refused _ _ (view_closed hwf hc hl)

theorem foreign_precedes_environment {store : desc.Store} {handle : desc.Handle}
    (hf : handle.store ≠ store.identity) :
    desc.Store.run store emptyProgram handle ⟨[true], by scalar_tac⟩ = ok (.Err .Foreign, store) :=
  run_refused _ _ (view_foreign hf)

theorem exhausted_force_returns_suspension {store : desc.Store} {once : desc.Once}
    {state : desc.State} (hv : desc.Store.view store once.handle = ok (.Ok state))
    (hlen : once.env.val.length = once.program.arity.val) (hmax : once.handle.lease.val = U64.max) :
    desc.Once.force once store = ok (.Err (.Exhausted, once), store) := by
  have hr := run_exhausted (program := once.program) (env := alloc.vec.Vec.deref once.env)
    hv (by simpa only [deref_val] using hlen) hmax
  simp [desc.Once.force, hr]

/-! ## Construction separators (F3a of O42)

`Handle` is `Copy`, so a client can keep a copy of the handle that a suspension consumes.
`suspend` advances the lease. A pre-construction copy is then stale; without the construction
it is current. The lease is `u64` and `checked_add` refuses `Exhausted`, so a suspension built at
lease `U64.max - 1` cannot enter while the direct run at the same point enters. -/

/-- A pre-construction copy through `view`: `Stale` after `suspend` (from `suspend_moves`),
`Ok` without it. -/
theorem copy_stale_separates {store : desc.Store} {handle : desc.Handle}
    {program : desc.Program} {env : alloc.vec.Vec Bool} (hwf : Wf store)
    (hc : Current store handle) (hlive : (slot store handle hwf hc).live = true)
    (hlt : handle.lease.val < U64.max) (hlen : env.val.length = program.arity.val) :
    (∃ once store', desc.Once.suspend store program handle env = ok (.Ok once, store') ∧
      desc.Store.view store' handle = ok (.Err .Stale)) ∧
    desc.Store.view store handle = ok (.Ok (slot store handle hwf hc)) := by
  obtain ⟨once, store', hs, -, -, -, -, hv⟩ := suspend_moves hwf hc hlive hlt hlen
  exact ⟨⟨once, store', hs, hv⟩, view_live hwf hc hlive⟩

/-- The same copy through `close`: after `suspend` it is refused `Stale` and the trace does not
change; without the construction it closes and appends one `Close` event. -/
theorem copy_close_event_separates {store : desc.Store} {handle : desc.Handle}
    {program : desc.Program} {env : alloc.vec.Vec Bool} (hwf : Wf store)
    (hc : Current store handle) (hlive : (slot store handle hwf hc).live = true)
    (hlt : handle.lease.val < U64.max) (hlen : env.val.length = program.arity.val)
    (htr : store.trace.val.length < Usize.max) :
    (∃ once store', desc.Once.suspend store program handle env = ok (.Ok once, store') ∧
      desc.Store.close store' handle = ok (.Err .Stale, store') ∧
      store'.trace.val = store.trace.val) ∧
    ∃ store'', desc.Store.close store handle = ok (.Ok (), store'') ∧
      store''.trace.val = store.trace.val ++
        [desc.Event.Close (slot store handle hwf hc).key
          (alloc.vec.Vec.len (slot store handle hwf hc).prefix)] := by
  obtain ⟨next, hval, hs⟩ := suspend_ok (env := env) (program := program) hwf hc hlive hlt hlen
  obtain ⟨_, _, trace', htrv, hclose⟩ := close_ok hwf hc hlive hlt htr
  have hv := stale_of_set (store' := { store with leases := store.leases.set handle.key next })
    hc.identity rfl hc.key hval
  exact ⟨⟨_, _, hs, close_refused hv, rfl⟩, _, hclose, htrv⟩

/-- The bound. At lease `U64.max - 1`, `suspend` succeeds and the suspension's lease is
`U64.max`, so `force` returns `Exhausted` with the suspension (from
`exhausted_force_returns_suspension`); the direct run at the same point enters. -/
theorem bound_entry_separates {store : desc.Store} {handle : desc.Handle}
    {program : desc.Program} {env : alloc.vec.Vec Bool} (hwf : Wf store)
    (hc : Current store handle) (hlive : (slot store handle hwf hc).live = true)
    (hbound : handle.lease.val = U64.max - 1) (hlen : env.val.length = program.arity.val)
    (hs : Scoped program) (hroom : StoreRunRoom store program (slot store handle hwf hc)) :
    (∃ once store', desc.Once.suspend store program handle env = ok (.Ok once, store') ∧
      desc.Once.force once store' = ok (.Err (.Exhausted, once), store')) ∧
    ∃ r store'', desc.Store.run store program handle (alloc.vec.Vec.deref env) =
      ok (.Ok r, store'') := by
  have hlt : handle.lease.val < U64.max := by
    have : 0 < U64.max := by simp [U64.max, U64.numBits]
    omega
  obtain ⟨next, hval, hsus⟩ :=
    suspend_ok (env := env) (program := program) hwf hc hlive hlt hlen
  have hc' := advance_current (store := store) hc.key next
  have hwf' := wf_set_lease handle.key next hwf
  have hv := view_live hwf' hc' hlive
  refine ⟨⟨_, _, hsus, exhausted_force_returns_suspension hv hlen (by simp; omega)⟩, ?_⟩
  obtain ⟨_, _, _, _, -, -, -, -, -, -, hr, -, -⟩ :=
    run_live_spec (env := alloc.vec.Vec.deref env) hwf hc hlive
      (by simpa only [deref_val] using hlen) hlt hs hroom
  exact ⟨_, _, hr⟩

end Desc.StoreExamples

/-- info: 'Desc.StoreExamples.two_allocations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.two_allocations

/-- info: 'Desc.StoreExamples.shape_does_not_imply_slot_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.shape_does_not_imply_slot_identity

/-- info: 'Desc.StoreExamples.allocate_close_allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.allocate_close_allocate

/-- info: 'Desc.StoreExamples.replayEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.replayEvents

/-- info: 'Desc.StoreExamples.replay_retains_only_ordered_writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.replay_retains_only_ordered_writes

/-- info: 'Desc.StoreExamples.emptyProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.emptyProgram

/-- info: 'Desc.StoreExamples.empty_evaluator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.empty_evaluator

/-- info: 'Desc.StoreExamples.empty_run_full_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.empty_run_full_trace

/-- info: 'Desc.StoreExamples.closed_precedes_environment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.closed_precedes_environment

/-- info: 'Desc.StoreExamples.foreign_precedes_environment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.foreign_precedes_environment

/-- info: 'Desc.StoreExamples.exhausted_force_returns_suspension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.exhausted_force_returns_suspension

/-- info: 'Desc.StoreExamples.copy_stale_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.copy_stale_separates

/-- info: 'Desc.StoreExamples.copy_close_event_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.copy_close_event_separates

/-- info: 'Desc.StoreExamples.bound_entry_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.StoreExamples.bound_entry_separates
