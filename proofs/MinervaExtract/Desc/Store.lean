/- Store contracts retain the evaluator result as a premise.
   Desc.Evaluation supplies it for scoped inputs with sufficient vector room. -/
import Desc.Funs

open Aeneas Aeneas.Std Result ControlFlow Error WP
open affectio

namespace Desc

/-! ## Vector and slice facts -/

theorem vec_index {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨_, hr, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec v i h)
  exact hr

theorem vec_index_mut {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i =
      ok (v.val[i.val], v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, y⟩, hr, hp⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  obtain ⟨hx, hy⟩ := hp
  subst hx hy
  exact hr

theorem vec_push {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] :=
  spec_imp_exists (alloc.vec.Vec.push_spec v x h)

theorem slice_get {α : Type} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := rfl

theorem vec_set_val {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (x : α) :
    (v.set i x).val = v.val.set i.val x := rfl

/-- The derived clone of a state is the identity. -/
theorem state_clone (s : desc.State) : desc.State.Insts.CoreCloneClone.clone s = ok s := by
  obtain ⟨p, hp, hpv⟩ := spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneBool.clone) (s := s.prefix) (fun _ _ => rfl))
  simp only [desc.State.Insts.CoreCloneClone.clone, alloc.vec.CloneVec.clone, hp, ← hpv, lift,
    bind_tc_ok, core.clone.impls.CloneBool.clone, core.clone.impls.CloneU64.clone,
    core.clone.impls.CloneUsize.clone]
  rfl

/-- The derived clone of a packet is the identity. -/
theorem packet_clone (p : desc.Packet) : desc.Packet.Insts.CoreCloneClone.clone p = ok p := by
  simp [desc.Packet.Insts.CoreCloneClone.clone, desc.Witness.Insts.CoreCloneClone.clone,
    state_clone, lift, core.clone.impls.CloneBool.clone]

/-! ## Store shape -/

/-- One lease per resource. -/
def Wf (store : desc.Store) : Prop := store.leases.val.length = store.resources.val.length

/-- The handle names the store, an allocated key, and the current generation. -/
structure Current (store : desc.Store) (handle : desc.Handle) : Prop where
  identity : handle.store = store.identity
  lease : store.leases.val[handle.key.val]? = some handle.lease

theorem Current.key {store : desc.Store} {handle : desc.Handle} (hc : Current store handle) :
    handle.key.val < store.leases.val.length := by
  have h := hc.lease
  rw [List.getElem?_eq_some_iff] at h
  exact h.1

theorem Current.slot_lt {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) : handle.key.val < store.resources.val.length := by
  unfold Wf at hwf
  have := hc.key
  omega

/-- The resource the handle names. -/
def slot (store : desc.Store) (handle : desc.Handle) (hwf : Wf store) (hc : Current store handle) :
    desc.State :=
  store.resources.val[handle.key.val]'(hc.slot_lt hwf)

/-! ## View -/

theorem view_foreign {store : desc.Store} {handle : desc.Handle}
    (h : handle.store ≠ store.identity) :
    desc.Store.view store handle = ok (.Err .Foreign) := by
  simp [desc.Store.view, h]

theorem view_stale {store : desc.Store} {handle : desc.Handle} (hs : handle.store = store.identity)
    (h : store.leases.val[handle.key.val]? ≠ some handle.lease) :
    desc.Store.view store handle = ok (.Err .Stale) := by
  simp only [desc.Store.view, hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, slice_get,
    bind_tc_ok, deref_val]
  rcases hv : store.leases.val[handle.key.val]? with _ | lease
  · rfl
  · have hne : lease ≠ handle.lease := fun heq => h (hv.trans (congrArg some heq))
    simp [hne]

theorem view_current {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) :
    desc.Store.view store handle =
      ok (if (slot store handle hwf hc).live then .Ok (slot store handle hwf hc)
        else .Err .Closed) := by
  simp only [desc.Store.view, hc.identity, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    slice_get, bind_tc_ok, deref_val, hc.lease]
  rw [vec_index _ _ (hc.slot_lt hwf)]
  simp only [bind_tc_ok, slot]
  split <;> simp_all

theorem view_live {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) (hl : (slot store handle hwf hc).live = true) :
    desc.Store.view store handle = ok (.Ok (slot store handle hwf hc)) := by
  rw [view_current hwf hc, if_pos hl]

theorem view_closed {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) (hl : (slot store handle hwf hc).live = false) :
    desc.Store.view store handle = ok (.Err .Closed) := by
  rw [view_current hwf hc, if_neg (by simp [hl])]

/-- Every view answers. -/
theorem view_total {store : desc.Store} (handle : desc.Handle) (hwf : Wf store) :
    ∃ r, desc.Store.view store handle = ok r := by
  by_cases hs : handle.store = store.identity
  · by_cases hl : store.leases.val[handle.key.val]? = some handle.lease
    · exact ⟨_, view_current hwf ⟨hs, hl⟩⟩
    · exact ⟨_, view_stale hs hl⟩
  · exact ⟨_, view_foreign hs⟩

/-- An accepted view is the live resource of a current handle. -/
theorem view_ok {store : desc.Store} {handle : desc.Handle} {state : desc.State} (hwf : Wf store)
    (hv : desc.Store.view store handle = ok (.Ok state)) :
    ∃ hc : Current store handle, state = slot store handle hwf hc ∧ state.live = true := by
  by_cases hs : handle.store = store.identity
  · by_cases hl : store.leases.val[handle.key.val]? = some handle.lease
    · have hc : Current store handle := ⟨hs, hl⟩
      refine ⟨hc, ?_⟩
      rw [view_current hwf hc] at hv
      by_cases hlive : (slot store handle hwf hc).live = true
      · rw [if_pos hlive] at hv
        cases hv
        exact ⟨rfl, hlive⟩
      · rw [if_neg hlive] at hv
        cases hv
    · rw [view_stale hs hl] at hv
      cases hv
  · rw [view_foreign hs] at hv
    cases hv

/-! ## Advance -/

theorem advance_refused {store : desc.Store} {handle : desc.Handle} {r : desc.Refusal}
    (hv : desc.Store.view store handle = ok (.Err r)) :
    desc.Store.advance store handle = ok (.Err r, store) := by
  simp [desc.Store.advance, hv, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem checked_add_one (lease : Std.U64) (h : lease.val < U64.max) :
    ∃ next : Std.U64, U64.checked_add lease 1#u64 = some next ∧ next.val = lease.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_imp_exists (U64.add_spec (x := lease) (y := 1#u64) (by scalar_tac))
  exact ⟨z, by simp [U64.checked_add, core.num.checked_add_UScalar, Option.ofResult, hz],
    by simpa using hzv⟩

theorem checked_add_one_none (lease : Std.U64) (h : lease.val = U64.max) :
    U64.checked_add lease 1#u64 = none := by
  have hequiv := UScalar.add_equiv lease 1#u64
  simp only [U64.checked_add, core.num.checked_add_UScalar, Option.ofResult]
  split
  · rename_i z hz
    rw [hz] at hequiv
    exfalso
    have := hequiv.1
    simp at this
    scalar_tac
  · rfl

theorem advance_ok {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (hv : desc.Store.view store handle = ok (.Ok state))
    (hk : handle.key.val < store.leases.val.length) (hlt : handle.lease.val < U64.max) :
    ∃ next : Std.U64, next.val = handle.lease.val + 1 ∧
      desc.Store.advance store handle =
        ok (.Ok { store := store.identity, key := handle.key, lease := next },
          { store with leases := store.leases.set handle.key next }) := by
  obtain ⟨next, hnext, hval⟩ := checked_add_one handle.lease hlt
  refine ⟨next, hval, ?_⟩
  simp [desc.Store.advance, hv, core.result.Result.Insts.CoreOpsTry.branch, lift, hnext,
    vec_index_mut _ _ hk]

theorem advance_exhausted {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    (hv : desc.Store.view store handle = ok (.Ok state)) (hmax : handle.lease.val = U64.max) :
    desc.Store.advance store handle = ok (.Err .Exhausted, store) := by
  simp [desc.Store.advance, hv, core.result.Result.Insts.CoreOpsTry.branch, lift,
    checked_add_one_none handle.lease hmax]

/-- After an advance the consumed handle is stale. -/
theorem advance_stale {store : desc.Store} {handle : desc.Handle} (hs : handle.store = store.identity)
    (hk : handle.key.val < store.leases.val.length) {next : Std.U64}
    (hval : next.val = handle.lease.val + 1) :
    desc.Store.view { store with leases := store.leases.set handle.key next } handle =
      ok (.Err .Stale) := by
  refine view_stale (store := { store with leases := store.leases.set handle.key next }) hs ?_
  simp only [vec_set_val, List.getElem?_set_self hk, ne_eq, Option.some.injEq]
  intro heq
  have := UScalar.val_eq_of_eq heq
  omega

/-- The renewed handle is current. -/
theorem advance_current {store : desc.Store} {handle : desc.Handle}
    (hk : handle.key.val < store.leases.val.length) (next : Std.U64) :
    Current { store with leases := store.leases.set handle.key next }
      { store := store.identity, key := handle.key, lease := next } :=
  ⟨rfl, by simp [List.getElem?_set_self hk]⟩

theorem wf_set_lease {store : desc.Store} (key : Std.Usize) (next : Std.U64) (hwf : Wf store) :
    Wf { store with leases := store.leases.set key next } := by
  unfold Wf at hwf ⊢
  simp [hwf]

/-- A stale view for any store whose lease column was set at the handle's key. -/
theorem stale_of_set {store store' : desc.Store} {handle : desc.Handle} {next : Std.U64}
    (hs : handle.store = store'.identity)
    (hleases : store'.leases = store.leases.set handle.key next)
    (hk : handle.key.val < store.leases.val.length) (hval : next.val = handle.lease.val + 1) :
    desc.Store.view store' handle = ok (.Err .Stale) := by
  refine view_stale hs ?_
  rw [hleases]
  simp only [vec_set_val, List.getElem?_set_self hk, ne_eq, Option.some.injEq]
  intro heq
  have := UScalar.val_eq_of_eq heq
  omega

/-! ## Appending traces and histories -/

theorem append_all_loop_spec (events : Slice desc.Event) (trace : alloc.vec.Vec desc.Event)
    (index : Std.Usize) (hi : index.val ≤ events.val.length)
    (hroom : trace.val.length + (events.val.length - index.val) ≤ Usize.max) :
    ∃ v, desc.append_all_loop trace events index = ok v ∧
      v.val = trace.val ++ events.val.drop index.val := by
  unfold desc.append_all_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.val ≤ events.val.length ∧
      q.1.val.length + (events.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ events.val.drop q.2.val = trace.val ++ events.val.drop index.val)
    (measure := fun q => events.val.length - q.2.val)
  · rintro ⟨trace1, index1⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    rw [desc.append_all_loop.body]
    by_cases hlt : index1.val < events.val.length
    · have hn : index1 < Slice.len events := by simpa using hlt
      simp only [hn, if_pos]
      obtain ⟨e, he, hev⟩ := spec_imp_exists (Slice.index_usize_spec events index1 hlt)
      rw [he]
      obtain ⟨trace2, htr, htrv⟩ := vec_push trace1 e (by omega)
      rw [bind_tc_ok, htr]
      obtain ⟨next, hnext, hnv⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index1) (y := 1#usize) (by have := events.property; scalar_tac))
      rw [bind_tc_ok, hnext]
      simp only [bind_tc_ok, spec_ok]
      have hnv' : next.val = index1.val + 1 := by simpa using hnv
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [htrv]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [htrv, hnv', ← h3, List.drop_eq_getElem_cons hlt, hev, List.append_assoc,
          List.singleton_append]
    · have hn : ¬ index1 < Slice.len events := by simpa using hlt
      simp only [hn, if_false, spec_ok]
      rw [← h3, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨hi, hroom, rfl⟩

theorem append_all_spec (trace : alloc.vec.Vec desc.Event) (events : Slice desc.Event)
    (hroom : trace.val.length + events.val.length ≤ Usize.max) :
    ∃ v, desc.append_all trace events = ok v ∧ v.val = trace.val ++ events.val := by
  have := append_all_loop_spec events trace 0#usize (by simp) (by simpa using hroom)
  simpa [desc.append_all] using this

theorem append_packets_loop_spec (packets : Slice desc.Packet)
    (history : alloc.vec.Vec desc.Packet) (index : Std.Usize)
    (hi : index.val ≤ packets.val.length)
    (hroom : history.val.length + (packets.val.length - index.val) ≤ Usize.max) :
    ∃ v, desc.append_packets_loop history packets index = ok v ∧
      v.val = history.val ++ packets.val.drop index.val := by
  unfold desc.append_packets_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.val ≤ packets.val.length ∧
      q.1.val.length + (packets.val.length - q.2.val) ≤ Usize.max ∧
      q.1.val ++ packets.val.drop q.2.val = history.val ++ packets.val.drop index.val)
    (measure := fun q => packets.val.length - q.2.val)
  · rintro ⟨history1, index1⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    rw [desc.append_packets_loop.body]
    by_cases hlt : index1.val < packets.val.length
    · have hn : index1 < Slice.len packets := by simpa using hlt
      simp only [hn, if_pos]
      obtain ⟨e, he, hev⟩ := spec_imp_exists (Slice.index_usize_spec packets index1 hlt)
      rw [he, bind_tc_ok, packet_clone, bind_tc_ok]
      obtain ⟨history2, htr, htrv⟩ := vec_push history1 e (by omega)
      rw [htr]
      obtain ⟨next, hnext, hnv⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := index1) (y := 1#usize) (by have := packets.property; scalar_tac))
      rw [bind_tc_ok, hnext]
      simp only [bind_tc_ok, spec_ok]
      have hnv' : next.val = index1.val + 1 := by simpa using hnv
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [htrv]
        simp only [List.length_append, List.length_singleton]
        omega
      · rw [htrv, hnv', ← h3, List.drop_eq_getElem_cons hlt, hev, List.append_assoc,
          List.singleton_append]
    · have hn : ¬ index1 < Slice.len packets := by simpa using hlt
      simp only [hn, if_false, spec_ok]
      rw [← h3, List.drop_of_length_le (by omega), List.append_nil]
  · exact ⟨hi, hroom, rfl⟩

theorem append_packets_spec (history : alloc.vec.Vec desc.Packet) (packets : Slice desc.Packet)
    (hroom : history.val.length + packets.val.length ≤ Usize.max) :
    ∃ v, desc.append_packets history packets = ok v ∧ v.val = history.val ++ packets.val := by
  have := append_packets_loop_spec packets history 0#usize (by simp) (by simpa using hroom)
  simpa [desc.append_packets] using this

/-! ## Close -/

theorem close_ok {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) (hlive : (slot store handle hwf hc).live = true)
    (hlt : handle.lease.val < U64.max) (htr : store.trace.val.length < Usize.max) :
    ∃ next : Std.U64, next.val = handle.lease.val + 1 ∧
      ∃ trace' : alloc.vec.Vec desc.Event,
        trace'.val = store.trace.val ++
          [desc.Event.Close (slot store handle hwf hc).key
            (alloc.vec.Vec.len (slot store handle hwf hc).prefix)] ∧
        desc.Store.close store handle =
          ok (.Ok (), { store with
            resources := store.resources.set handle.key { slot store handle hwf hc with live := false },
            leases := store.leases.set handle.key next,
            trace := trace' }) := by
  obtain ⟨next, hval, hadv⟩ := advance_ok (view_live hwf hc hlive) hc.key hlt
  obtain ⟨trace', htr', htrv⟩ := vec_push store.trace
    (desc.Event.Close (slot store handle hwf hc).key
      (alloc.vec.Vec.len (slot store handle hwf hc).prefix)) htr
  refine ⟨next, hval, trace', htrv, ?_⟩
  simp only [desc.Store.close, hadv, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    uncurry_apply_pair, vec_index_mut store.resources handle.key (hc.slot_lt hwf)]
  simp only [slot] at htr' ⊢
  simp only [htr', bind_tc_ok]

/-- After a close the consumed handle is stale. -/
theorem close_stale {store : desc.Store} {handle : desc.Handle} (hwf : Wf store)
    (hc : Current store handle) (hlive : (slot store handle hwf hc).live = true)
    (hlt : handle.lease.val < U64.max) (htr : store.trace.val.length < Usize.max) :
    ∃ store', desc.Store.close store handle = ok (.Ok (), store') ∧
      desc.Store.view store' handle = ok (.Err .Stale) ∧
      ∀ handle', handle'.key = handle.key → Current store' handle' →
        desc.Store.view store' handle' = ok (.Err .Closed) := by
  obtain ⟨next, hval, trace', -, hclose⟩ := close_ok hwf hc hlive hlt htr
  refine ⟨_, hclose, stale_of_set hc.identity rfl hc.key hval, ?_⟩
  intro handle' hkey hc'
  have hwf' : Wf { store with
                   resources := store.resources.set handle.key
                     { slot store handle hwf hc with live := false },
                   leases := store.leases.set handle.key next,
                   trace := trace' } := by
    unfold Wf at hwf ⊢
    simp [hwf]
  refine view_closed hwf' hc' ?_
  simp only [slot, vec_set_val]
  rw [List.getElem_set, if_pos (by rw [hkey])]

/-! ## Run -/

theorem run_refused {store : desc.Store} {handle : desc.Handle} {r : desc.Refusal}
    (program : desc.Program) (env : Slice Bool)
    (hv : desc.Store.view store handle = ok (.Err r)) :
    desc.Store.run store program handle env = ok (.Err r, store) := by
  simp [desc.Store.run, hv, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem run_env {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    {program : desc.Program} {env : Slice Bool}
    (hv : desc.Store.view store handle = ok (.Ok state))
    (hlen : env.val.length ≠ program.arity.val) :
    desc.Store.run store program handle env =
      ok (.Err (.Run (.Scope .Environment)), store) := by
  have hne : Slice.len env ≠ program.arity := by
    intro h
    apply hlen
    have := UScalar.val_eq_of_eq h
    simpa [Slice.len_val] using this
  simp [desc.Store.run, hv, core.result.Result.Insts.CoreOpsTry.branch, state_clone, hne]

theorem run_exhausted {store : desc.Store} {handle : desc.Handle} {state : desc.State}
    {program : desc.Program} {env : Slice Bool}
    (hv : desc.Store.view store handle = ok (.Ok state))
    (hlen : env.val.length = program.arity.val) (hmax : handle.lease.val = U64.max) :
    desc.Store.run store program handle env = ok (.Err .Exhausted, store) := by
  have heq : Slice.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
  simp [desc.Store.run, hv, core.result.Result.Insts.CoreOpsTry.branch, state_clone, heq,
    advance_exhausted hv hmax,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- An accepted run consumes the handle, appends the outcome trace, and stores
the returned resource, or the replayed private state after a fault. -/
theorem run_ok {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : Slice Bool} (hwf : Wf store) (hc : Current store handle)
    (hlive : (slot store handle hwf hc).live = true)
    (hlen : env.val.length = program.arity.val) (hlt : handle.lease.val < U64.max)
    {o : desc.Outcome} (ho : desc.run_admitted program env (slot store handle hwf hc) = ok o)
    (htr : store.trace.val.length + o.trace.val.length ≤ Usize.max) :
    ∃ next : Std.U64, next.val = handle.lease.val + 1 ∧
      ∃ trace' : alloc.vec.Vec desc.Event, trace'.val = store.trace.val ++ o.trace.val ∧
      (∀ s, o.resource = some s →
        desc.Store.run store program handle env =
          ok (.Ok (o, some { store := store.identity, key := handle.key, lease := next }),
            { store with
              resources := store.resources.set handle.key s,
              leases := store.leases.set handle.key next,
              trace := trace' })) ∧
      (o.resource = none → ∀ s',
        desc.private_after_fault o (slot store handle hwf hc) = ok s' →
        desc.Store.run store program handle env =
          ok (.Ok (o, none),
            { store with
              resources := store.resources.set handle.key s',
              leases := store.leases.set handle.key next,
              trace := trace' })) := by
  obtain ⟨next, hval, hadv⟩ := advance_ok (view_live hwf hc hlive) hc.key hlt
  obtain ⟨trace', htr', htrv⟩ := append_all_spec store.trace (alloc.vec.Vec.deref o.trace)
    (by simpa [deref_val] using htr)
  have heq : Slice.len env = program.arity := UScalar.eq_of_val_eq (by simp [hlen])
  refine ⟨next, hval, trace', htrv, ?_, ?_⟩
  · intro s hs
    simp only [desc.Store.run, view_live hwf hc hlive, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch, state_clone, heq, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hadv, uncurry_apply_pair, ho, htr', hs,
      vec_index_mut store.resources handle.key (hc.slot_lt hwf)]
  · intro hs s' hs'
    simp only [desc.Store.run, view_live hwf hc hlive, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch, state_clone, heq, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hadv, uncurry_apply_pair, ho, htr', hs,
      vec_index store.resources handle.key (hc.slot_lt hwf),
      vec_index_mut store.resources handle.key (hc.slot_lt hwf)]
    simp only [slot] at hs'
    simp only [hs', bind_tc_ok]

/-! ## Suspensions -/

theorem suspend_env {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : alloc.vec.Vec Bool} (hlen : env.val.length ≠ program.arity.val) :
    desc.Once.suspend store program handle env =
      ok (.Err (.Run (.Scope .Environment)), store) := by
  have hne : alloc.vec.Vec.len env ≠ program.arity := by
    intro h
    apply hlen
    have := UScalar.val_eq_of_eq h
    simpa [alloc.vec.Vec.len_val] using this
  simp [desc.Once.suspend, hne]

theorem suspend_refused {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : alloc.vec.Vec Bool} {r : desc.Refusal} (hlen : env.val.length = program.arity.val)
    (hv : desc.Store.view store handle = ok (.Err r)) :
    desc.Once.suspend store program handle env = ok (.Err r, store) := by
  have heq : alloc.vec.Vec.len env = program.arity :=
    UScalar.eq_of_val_eq (by simp [hlen])
  simp [desc.Once.suspend, heq, advance_refused hv, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem suspend_ok {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : alloc.vec.Vec Bool} (hwf : Wf store) (hc : Current store handle)
    (hlive : (slot store handle hwf hc).live = true) (hlt : handle.lease.val < U64.max)
    (hlen : env.val.length = program.arity.val) :
    ∃ next : Std.U64, next.val = handle.lease.val + 1 ∧
      desc.Once.suspend store program handle env =
        ok (.Ok { program := program,
                  handle := { store := store.identity, key := handle.key, lease := next },
                  env := env },
          { store with leases := store.leases.set handle.key next }) := by
  obtain ⟨next, hval, hadv⟩ := advance_ok (view_live hwf hc hlive) hc.key hlt
  have heq : alloc.vec.Vec.len env = program.arity :=
    UScalar.eq_of_val_eq (by simp [hlen])
  exact ⟨next, hval, by simp [desc.Once.suspend, heq, hadv,
    core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]⟩

/-- E2 at the generated code: a suspension takes the only current generation of
its resource, and the handle it was built from is stale. -/
theorem suspend_moves {store : desc.Store} {handle : desc.Handle} {program : desc.Program}
    {env : alloc.vec.Vec Bool} (hwf : Wf store) (hc : Current store handle)
    (hlive : (slot store handle hwf hc).live = true) (hlt : handle.lease.val < U64.max)
    (hlen : env.val.length = program.arity.val) :
    ∃ once store', desc.Once.suspend store program handle env = ok (.Ok once, store') ∧
      once.program = program ∧ once.env = env ∧ Wf store' ∧ Current store' once.handle ∧
      desc.Store.view store' handle = ok (.Err .Stale) := by
  obtain ⟨next, hval, hsus⟩ := suspend_ok hwf hc hlive hlt hlen
  exact ⟨{ program := program,
           handle := { store := store.identity, key := handle.key, lease := next },
           env := env }, _, hsus, rfl, rfl, wf_set_lease handle.key next hwf,
    advance_current hc.key next, stale_of_set hc.identity rfl hc.key hval⟩

theorem force_refused {store : desc.Store} {once : desc.Once} {r : desc.Refusal}
    (hv : desc.Store.view store once.handle = ok (.Err r)) :
    desc.Once.force once store = ok (.Err (r, once), store) := by
  simp [desc.Once.force, run_refused once.program (alloc.vec.Vec.deref once.env) hv,
    uncurry_apply_pair]

theorem close_refused {store : desc.Store} {handle : desc.Handle} {r : desc.Refusal}
    (hv : desc.Store.view store handle = ok (.Err r)) :
    desc.Store.close store handle = ok (.Err r, store) := by
  simp [desc.Store.close, advance_refused hv, core.result.Result.Insts.CoreOpsTry.branch,
    uncurry_apply_pair,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

theorem discard_refused {store : desc.Store} {once : desc.Once} {r : desc.Refusal}
    (hv : desc.Store.view store once.handle = ok (.Err r)) :
    desc.Once.discard once store = ok (.Err (r, once), store) := by
  simp [desc.Once.discard, close_refused hv, uncurry_apply_pair]

/-- A discard closes the resource: the suspension's handle is stale, and every
later current handle of the resource sees it closed. -/
theorem discard_ok {store : desc.Store} {once : desc.Once} (hwf : Wf store)
    (hc : Current store once.handle) (hlive : (slot store once.handle hwf hc).live = true)
    (hlt : once.handle.lease.val < U64.max) (htr : store.trace.val.length < Usize.max) :
    ∃ store', desc.Once.discard once store = ok (.Ok (), store') ∧
      desc.Store.view store' once.handle = ok (.Err .Stale) ∧
      ∀ handle', handle'.key = once.handle.key → Current store' handle' →
        desc.Store.view store' handle' = ok (.Err .Closed) := by
  obtain ⟨store', hclose, hstale, hclosed⟩ := close_stale hwf hc hlive hlt htr
  exact ⟨store', by simp [desc.Once.discard, hclose, uncurry_apply_pair], hstale, hclosed⟩

/-- One entry at the generated code: after an accepted force the suspension's
handle is stale, so forcing or discarding the same suspension again is refused. -/
theorem force_once {store : desc.Store} {once : desc.Once} (hwf : Wf store)
    (hc : Current store once.handle) (hlive : (slot store once.handle hwf hc).live = true)
    (hlen : once.env.val.length = once.program.arity.val) (hlt : once.handle.lease.val < U64.max)
    {o : desc.Outcome}
    (ho : desc.run_admitted once.program (alloc.vec.Vec.deref once.env)
      (slot store once.handle hwf hc) = ok o)
    (htr : store.trace.val.length + o.trace.val.length ≤ Usize.max)
    (hfault : o.resource = none →
      ∃ s', desc.private_after_fault o (slot store once.handle hwf hc) = ok s') :
    ∃ entered store', desc.Once.force once store = ok (.Ok entered, store') ∧ entered.1 = o ∧
      desc.Once.force once store' = ok (.Err (.Stale, once), store') ∧
      desc.Once.discard once store' = ok (.Err (.Stale, once), store') := by
  obtain ⟨next, hval, trace', htrv, hsome, hnone⟩ := run_ok hwf hc hlive hlen hlt ho htr
  rcases hres : o.resource with _ | s
  · obtain ⟨s', hs'⟩ := hfault hres
    have hrun : desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) = _ :=
      hnone hres s' hs'
    have hforce : desc.Once.force once store =
        ok (.Ok (o, none), { store with
                             resources := store.resources.set once.handle.key s',
                             leases := store.leases.set once.handle.key next,
                             trace := trace' }) := by
      simp only [desc.Once.force, hrun, bind_tc_ok, uncurry_apply_pair]
    refine ⟨_, _, hforce, rfl, ?_, ?_⟩
    · exact force_refused (stale_of_set hc.identity rfl hc.key hval)
    · exact discard_refused (stale_of_set hc.identity rfl hc.key hval)
  · have hrun : desc.Store.run store once.program once.handle (alloc.vec.Vec.deref once.env) = _ :=
      hsome s hres
    have hforce : desc.Once.force once store =
        ok (.Ok (o, some { store := store.identity, key := once.handle.key, lease := next }),
          { store with
            resources := store.resources.set once.handle.key s,
            leases := store.leases.set once.handle.key next,
            trace := trace' }) := by
      simp only [desc.Once.force, hrun, bind_tc_ok, uncurry_apply_pair]
    refine ⟨_, _, hforce, rfl, ?_, ?_⟩
    · exact force_refused (stale_of_set hc.identity rfl hc.key hval)
    · exact discard_refused (stale_of_set hc.identity rfl hc.key hval)

/-- E6 at the generated code: a discard closes the resource without entering
the body, and the suspension cannot be forced afterwards. -/
theorem discard_excludes_force {store : desc.Store} {once : desc.Once} (hwf : Wf store)
    (hc : Current store once.handle) (hlive : (slot store once.handle hwf hc).live = true)
    (hlt : once.handle.lease.val < U64.max) (htr : store.trace.val.length < Usize.max) :
    ∃ store', desc.Once.discard once store = ok (.Ok (), store') ∧
      desc.Once.force once store' = ok (.Err (.Stale, once), store') ∧
      ∀ handle', handle'.key = once.handle.key → Current store' handle' →
        desc.Store.view store' handle' = ok (.Err .Closed) := by
  obtain ⟨store', hdis, hstale, hclosed⟩ := discard_ok hwf hc hlive hlt htr
  exact ⟨store', hdis, force_refused hstale, hclosed⟩

end Desc

/-- info: 'Desc.vec_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.vec_index

/-- info: 'Desc.vec_index_mut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.vec_index_mut

/-- info: 'Desc.vec_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.vec_push

/-- info: 'Desc.slice_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.slice_get

/-- info: 'Desc.deref_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.deref_val

/-- info: 'Desc.vec_set_val' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.vec_set_val

/-- info: 'Desc.state_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.state_clone

/-- info: 'Desc.packet_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.packet_clone

/-- info: 'Desc.Current.key' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Current.key

/-- info: 'Desc.Current.slot_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Current.slot_lt

/-- info: 'Desc.view_foreign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_foreign

/-- info: 'Desc.view_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_stale

/-- info: 'Desc.view_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_current

/-- info: 'Desc.view_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_live

/-- info: 'Desc.view_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_closed

/-- info: 'Desc.view_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_total

/-- info: 'Desc.view_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.view_ok

/-- info: 'Desc.advance_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.advance_refused

/-- info: 'Desc.checked_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.checked_add_one

/-- info: 'Desc.checked_add_one_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.checked_add_one_none

/-- info: 'Desc.advance_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.advance_ok

/-- info: 'Desc.advance_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.advance_exhausted

/-- info: 'Desc.advance_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.advance_stale

/-- info: 'Desc.advance_current' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.advance_current

/-- info: 'Desc.wf_set_lease' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.wf_set_lease

/-- info: 'Desc.stale_of_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.stale_of_set

/-- info: 'Desc.append_all_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.append_all_loop_spec

/-- info: 'Desc.append_all_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.append_all_spec

/-- info: 'Desc.append_packets_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.append_packets_loop_spec

/-- info: 'Desc.append_packets_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.append_packets_spec

/-- info: 'Desc.close_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.close_ok

/-- info: 'Desc.close_stale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.close_stale

/-- info: 'Desc.run_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_refused

/-- info: 'Desc.run_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_env

/-- info: 'Desc.run_exhausted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_exhausted

/-- info: 'Desc.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.run_ok

/-- info: 'Desc.suspend_env' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.suspend_env

/-- info: 'Desc.suspend_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.suspend_refused

/-- info: 'Desc.suspend_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.suspend_ok

/-- info: 'Desc.suspend_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.suspend_moves

/-- info: 'Desc.force_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.force_refused

/-- info: 'Desc.close_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.close_refused

/-- info: 'Desc.discard_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.discard_refused

/-- info: 'Desc.discard_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.discard_ok

/-- info: 'Desc.force_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.force_once

/-- info: 'Desc.discard_excludes_force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.discard_excludes_force
