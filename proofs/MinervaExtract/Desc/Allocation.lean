import Desc.Store

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

def freshState (key : Std.Usize) (allowance : Std.U64) : desc.State :=
  { key, epoch := 0#u64, «prefix» := alloc.vec.Vec.new Bool, allowance, live := true }

/-- Allocation appends one slot without changing existing slots or the trace. -/
structure Allocation (before after : desc.Store) (allowance : Std.U64)
    (handle : desc.Handle) : Prop where
  identity : after.identity = before.identity
  resources : after.resources.val = before.resources.val ++
    [freshState (alloc.vec.Vec.len before.resources) allowance]
  leases : after.leases.val = before.leases.val ++ [0#u64]
  trace : after.trace = before.trace
  handle_eq : handle =
    { store := before.identity, key := alloc.vec.Vec.len before.resources, lease := 0#u64 }

theorem allocate_spec (store : desc.Store) (allowance : Std.U64) (hwf : Wf store)
    (hroom : store.resources.val.length < Usize.max) :
    ∃ handle store', desc.Store.allocate store allowance = ok (handle, store') ∧
      Allocation store store' allowance handle := by
  obtain ⟨resources, hr, hrv⟩ := vec_push store.resources
    (freshState (alloc.vec.Vec.len store.resources) allowance) hroom
  obtain ⟨leases, hl, hlv⟩ := vec_push store.leases 0#u64 (by rw [hwf]; exact hroom)
  refine ⟨_, { store with resources, leases }, ?_, rfl, hrv, hlv, rfl, rfl⟩
  change (do let resources ← store.resources.push (freshState _ allowance)
             let leases ← store.leases.push 0#u64
             ok (_, { store with resources, leases })) = _
  rw [hr, bind_tc_ok, hl, bind_tc_ok]

theorem Allocation.wf {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (ha : Allocation before after allowance handle) (hwf : Wf before) : Wf after := by
  simp only [Wf, ha.resources, ha.leases, List.length_append, List.length_singleton]
  exact congrArg (· + 1) hwf

theorem Allocation.current {before after : desc.Store} {allowance : Std.U64}
    {handle : desc.Handle} (ha : Allocation before after allowance handle) (hwf : Wf before) :
    Current after handle := by
  rw [ha.handle_eq]
  refine ⟨ha.identity.symm, ?_⟩
  simp only [ha.leases, alloc.vec.Vec.len_val]
  change (before.leases.val ++ [0#u64])[before.resources.val.length]? = some 0#u64
  rw [← hwf]
  simp

theorem Allocation.current_existing {before after : desc.Store} {allowance : Std.U64}
    {handle prior : desc.Handle} (ha : Allocation before after allowance handle)
    (hc : Current before prior) : Current after prior := by
  refine ⟨hc.identity.trans ha.identity.symm, ?_⟩
  rw [ha.leases, List.getElem?_append_left hc.key]
  exact hc.lease

theorem Allocation.slot {before after : desc.Store} {allowance : Std.U64}
    {handle : desc.Handle} (ha : Allocation before after allowance handle) (hwf : Wf before) :
    slot after handle (ha.wf hwf) (ha.current hwf) =
      freshState (alloc.vec.Vec.len before.resources) allowance := by
  simp [Desc.slot, ha.resources, ha.handle_eq]

theorem Allocation.view {before after : desc.Store} {allowance : Std.U64}
    {handle : desc.Handle} (ha : Allocation before after allowance handle) (hwf : Wf before) :
    desc.Store.view after handle =
      ok (.Ok (freshState (alloc.vec.Vec.len before.resources) allowance)) := by
  rw [view_current (ha.wf hwf) (ha.current hwf), ha.slot hwf]
  rfl

/-- Only previously allocated keys are framed; raw future-key handles are not authority. -/
theorem Allocation.view_existing {before after : desc.Store} {allowance : Std.U64}
    {handle : desc.Handle} (ha : Allocation before after allowance handle) (hwf : Wf before)
    (prior : desc.Handle) (hk : prior.key.val < before.resources.val.length) :
    desc.Store.view after prior = desc.Store.view before prior := by
  have hl : prior.key.val < before.leases.val.length := by rw [hwf]; exact hk
  have hr : prior.key.val < after.resources.val.length := by simp [ha.resources]; omega
  simp only [desc.Store.view, ha.identity, slice_get, bind_tc_ok, deref_val,
    ha.leases, List.getElem?_append_left hl]
  split
  · rfl
  · split
    · rfl
    · split
      · simp only [vec_index _ _ hr, vec_index _ _ hk, bind_tc_ok,
          ha.resources, List.getElem_append_left hk]
      · rfl

theorem Allocation.fresh {before after : desc.Store} {allowance : Std.U64}
    {handle : desc.Handle} (ha : Allocation before after allowance handle) (hwf : Wf before)
    {prior : desc.Handle} (hc : Current before prior) : handle.key ≠ prior.key := by
  have hk := hc.slot_lt hwf
  intro heq
  have hv := congrArg UScalar.val heq
  rw [ha.handle_eq] at hv
  change before.resources.val.length = prior.key.val at hv
  omega

end Desc

/-- info: 'Desc.freshState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.freshState

/-- info: 'Desc.Allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation

/-- info: 'Desc.allocate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.allocate_spec

/-- info: 'Desc.Allocation.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.wf

/-- info: 'Desc.Allocation.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.current

/-- info: 'Desc.Allocation.current_existing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.current_existing

/-- info: 'Desc.Allocation.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.slot

/-- info: 'Desc.Allocation.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.view

/-- info: 'Desc.Allocation.view_existing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.view_existing

/-- info: 'Desc.Allocation.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Allocation.fresh
