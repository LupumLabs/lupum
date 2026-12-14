import Desc.StoreInvariant
import Mathlib.Data.Finset.Card

open Aeneas Aeneas.Std Result
open affectio

namespace Desc

/-- A lease changes authority generation, not resource identity. -/
def resourceId (handle : desc.Handle) : Std.U32 × Std.Usize := (handle.store, handle.key)

/-- Immutable metadata for an ownership-context entry; copying it grants no authority. -/
structure Claim where
  handle : desc.Handle
  state : desc.State

def footprint (claims : List Claim) : Finset (Std.U32 × Std.Usize) :=
  (claims.map (fun claim => resourceId claim.handle)).toFinset

/-- Claims are interpreted against one store and cannot contract resource identities. -/
structure Owns (store : desc.Store) (claims : List Claim) : Prop where
  invariant : StoreInvariant store
  distinct : (claims.map (fun claim => resourceId claim.handle)).Nodup
  views : ∀ claim ∈ claims, desc.Store.view store claim.handle = ok (.Ok claim.state)

theorem owns_iff {store : desc.Store} {claims : List Claim} :
    Owns store claims ↔ StoreInvariant store ∧
      (claims.map (fun claim => resourceId claim.handle)).Nodup ∧
      ∀ claim ∈ claims, desc.Store.view store claim.handle = ok (.Ok claim.state) :=
  ⟨fun h => ⟨h.invariant, h.distinct, h.views⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem Owns.nil {store : desc.Store} (h : StoreInvariant store) : Owns store [] :=
  ⟨h, by simp, by simp⟩

theorem Owns.cons_iff {store : desc.Store} {claim : Claim} {frame : List Claim} :
    Owns store (claim :: frame) ↔
      Owns store frame ∧ desc.Store.view store claim.handle = ok (.Ok claim.state) ∧
        resourceId claim.handle ∉ footprint frame := by
  simp only [owns_iff, List.map_cons, List.nodup_cons, footprint, List.mem_toFinset,
    List.forall_mem_cons]
  aesop

theorem Owns.append_iff {store : desc.Store} {left right : List Claim} :
    Owns store (left ++ right) ↔
      Owns store left ∧ Owns store right ∧ Disjoint (footprint left) (footprint right) := by
  simp only [owns_iff, List.map_append, List.nodup_append, List.forall_mem_append,
    footprint, Finset.disjoint_left, List.mem_toFinset]
  aesop

theorem Owns.card {store : desc.Store} {claims : List Claim} (h : Owns store claims) :
    (footprint claims).card = claims.length := by
  rw [footprint, List.toFinset_card_of_nodup h.distinct, List.length_map]

theorem Owns.no_duplicate {store : desc.Store} {claim : Claim} {claims : List Claim} :
    ¬ Owns store (claim :: claim :: claims) := by
  intro h
  have hd := h.distinct
  simp at hd

theorem Owns.head {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) :
    desc.Store.view store claim.handle = ok (.Ok claim.state) :=
  h.views _ (by simp)

theorem Owns.tail {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) : Owns store frame := (Owns.cons_iff.mp h).1

theorem Owns.perm {store : desc.Store} {claims reordered : List Claim}
    (h : Owns store claims) (hp : claims.Perm reordered) : Owns store reordered :=
  ⟨h.invariant, (hp.map _).nodup_iff.mp h.distinct,
    fun claim hc => h.views claim (hp.mem_iff.mpr hc)⟩

theorem Owns.other_key {store : desc.Store} {claim other : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (ho : other ∈ frame) : other.handle.key ≠ claim.handle.key := by
  obtain ⟨hc, _, _⟩ := view_ok h.invariant.shape h.head
  obtain ⟨hc', _, _⟩ := view_ok h.invariant.shape (h.tail.views other ho)
  intro hk
  have hid : resourceId other.handle = resourceId claim.handle := by
    simp [resourceId, hc.identity, hc'.identity, hk]
  apply (Owns.cons_iff.mp h).2.2
  simp only [footprint, List.mem_toFinset, List.mem_map]
  exact ⟨other, ho, hid⟩

/-- Framed claims retain their exact handle and immutable state. -/
theorem Owns.transport {before after : desc.Store} {claims : List Claim}
    (h : Owns before claims) (hi : StoreInvariant after)
    (hv : ∀ claim ∈ claims, desc.Store.view after claim.handle = desc.Store.view before claim.handle) :
    Owns after claims :=
  ⟨hi, h.distinct, fun claim hc => (hv claim hc).trans (h.views claim hc)⟩

theorem view_set_lease_other (store : desc.Store) (handle : desc.Handle) (key : Std.Usize)
    (next : Std.U64) (hne : handle.key ≠ key) :
    desc.Store.view { store with leases := store.leases.set key next } handle =
      desc.Store.view store handle := by
  have hval : handle.key.val ≠ key.val := fun heq => hne (UScalar.eq_of_val_eq heq)
  simp [desc.Store.view, slice_get, deref_val, hval]

theorem view_commit_other {store : desc.Store} (hwf : Wf store) (handle : desc.Handle)
    (key : Std.Usize) (state : desc.State) (next : Std.U64) (trace : alloc.vec.Vec desc.Event)
    (hne : handle.key ≠ key) :
    desc.Store.view
      { store with
        resources := store.resources.set key state, leases := store.leases.set key next, trace }
      handle = desc.Store.view store handle := by
  have hval : handle.key.val ≠ key.val := fun heq => hne (UScalar.eq_of_val_eq heq)
  by_cases hs : handle.store = store.identity
  · by_cases hl : store.leases.val[handle.key.val]? = some handle.lease
    · have hc : Current store handle := ⟨hs, hl⟩
      have hwf' := wf_run_commit hwf key state next trace
      have hc' : Current
          { store with
            resources := store.resources.set key state, leases := store.leases.set key next, trace }
          handle := ⟨hs, by simpa [vec_set_val, List.getElem?_set, hval] using hl⟩
      rw [view_current hwf' hc', view_current hwf hc]
      simp [slot, Ne.symm hval]
    · rw [view_stale hs hl]
      apply view_stale (store := { store with
        resources := store.resources.set key state, leases := store.leases.set key next, trace }) hs
      simpa [vec_set_val, List.getElem?_set, hval] using hl
  · rw [view_foreign hs]
    exact view_foreign hs

theorem Owns.replace {before after : desc.Store} {claim renewed : Claim} {frame : List Claim}
    (h : Owns before (claim :: frame)) (hf : Owns after frame)
    (hid : resourceId renewed.handle = resourceId claim.handle)
    (hv : desc.Store.view after renewed.handle = ok (.Ok renewed.state)) :
    Owns after (renewed :: frame) := by
  apply Owns.cons_iff.mpr
  exact ⟨hf, hv, by rw [hid]; exact (Owns.cons_iff.mp h).2.2⟩

theorem Owns.frame_commit {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (state : desc.State) (next : Std.U64)
    (trace : alloc.vec.Vec desc.Event) (hk : state.key = claim.handle.key) :
    Owns { store with
      resources := store.resources.set claim.handle.key state,
      leases := store.leases.set claim.handle.key next, trace } frame :=
  h.tail.transport (h.invariant.commit claim.handle.key state next trace hk)
    (fun other ho => view_commit_other h.invariant.shape other.handle claim.handle.key
      state next trace (h.other_key ho))

theorem Owns.replace_commit {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (state : desc.State) (next : Std.U64)
    (trace : alloc.vec.Vec desc.Event) (hk : state.key = claim.handle.key)
    (hlive : state.live = true) :
    Owns { store with
      resources := store.resources.set claim.handle.key state,
      leases := store.leases.set claim.handle.key next, trace }
      ({ handle := { store := store.identity, key := claim.handle.key, lease := next }, state } :: frame) := by
  obtain ⟨hc, _, _⟩ := view_ok h.invariant.shape h.head
  exact h.replace (h.frame_commit state next trace hk)
    (by simp [resourceId, hc.identity])
    (view_run_commit h.invariant.shape hc state next trace hlive)

theorem Owns.replace_lease {store : desc.Store} {claim : Claim} {frame : List Claim}
    (h : Owns store (claim :: frame)) (next : Std.U64) :
    Owns { store with leases := store.leases.set claim.handle.key next }
      ({ handle := { store := store.identity, key := claim.handle.key, lease := next },
         state := claim.state } :: frame) := by
  obtain ⟨hc, hs, hl⟩ := view_ok h.invariant.shape h.head
  have hf := h.tail.transport (h.invariant.set_lease claim.handle.key next)
    (fun other ho => view_set_lease_other store other.handle claim.handle.key next (h.other_key ho))
  apply h.replace hf (by simp [resourceId, hc.identity])
  rw [view_current (wf_set_lease claim.handle.key next h.invariant.shape) (advance_current hc.key next)]
  change ok (if (slot store claim.handle h.invariant.shape hc).live then
    core.result.Result.Ok (slot store claim.handle h.invariant.shape hc)
    else core.result.Result.Err desc.Refusal.Closed) = _
  rw [← hs, if_pos hl]

end Desc

/-- info: 'Desc.resourceId' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.resourceId

/-- info: 'Desc.Claim' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Claim

/-- info: 'Desc.footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.footprint

/-- info: 'Desc.Owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns

/-- info: 'Desc.owns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.owns_iff

/-- info: 'Desc.Owns.nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.nil

/-- info: 'Desc.Owns.cons_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.cons_iff

/-- info: 'Desc.Owns.append_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.append_iff

/-- info: 'Desc.Owns.card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.card

/-- info: 'Desc.Owns.no_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.no_duplicate

/-- info: 'Desc.Owns.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.head

/-- info: 'Desc.Owns.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.tail

/-- info: 'Desc.Owns.perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.perm

/-- info: 'Desc.Owns.other_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.other_key

/-- info: 'Desc.Owns.transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.transport

/-- info: 'Desc.view_set_lease_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_set_lease_other

/-- info: 'Desc.view_commit_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_commit_other

/-- info: 'Desc.Owns.replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.replace

/-- info: 'Desc.Owns.frame_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.frame_commit

/-- info: 'Desc.Owns.replace_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.replace_commit

/-- info: 'Desc.Owns.replace_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Owns.replace_lease
