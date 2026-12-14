/- Frame commutation at the generated store.
   Two accepted commands on distinct owned resources commute: both orders return the same
   results, renewed handles included, and agree on identity, resources and leases. The two
   appended trace blocks keep their order of execution, so the flat traces differ by a block
   exchange. On one resource the order is observable; `shared_order_differs` is the control. -/
import Desc.OwnershipEvaluation
import Desc.SingleStep

open Aeneas Aeneas.Std Result
open affectio

namespace Desc.Frame

/-- Writes at distinct slots commute. -/
theorem set_set_comm {α : Type} (v : alloc.vec.Vec α) (i j : Std.Usize) (x y : α)
    (hne : i.val ≠ j.val) : (v.set i x).set j y = (v.set j y).set i x := by
  apply Subtype.ext
  exact List.set_comm x y hne

/-- The stored state of an accepted run is a function of the slot and the outcome. -/
theorem stored_unique {before : desc.State} {o : desc.Outcome} {s t : desc.State}
    (hs : StoredOutcome before o s) (ht : StoredOutcome before o t) : s = t := by
  unfold StoredOutcome at hs ht
  cases hr : o.resource with
  | some x => rw [hr] at hs ht; exact hs.trans ht.symm
  | none => rw [hr] at hs ht; exact hs.unique ht

/-- One accepted run, with its post-store named. -/
theorem accepted {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (p : desc.Program) (e : Slice Bool) (hs : Scoped p)
    (hlen : e.val.length = p.arity.val) (hlt : c.handle.lease.val < U64.max)
    (hroom : StoreRunRoom store p c.state) :
    ∃ outcome stored next trace,
      desc.run_admitted p e c.state = ok outcome ∧
      StoredOutcome c.state outcome stored ∧ stored.key = c.handle.key ∧
      next.val = c.handle.lease.val + 1 ∧ trace.val = store.trace.val ++ outcome.trace.val ∧
      outcome.trace.val.length ≤ 2 * p.steps.val.length ∧
      RunState p e c.state outcome stored ∧
      desc.Store.run store p c.handle e =
        ok (.Ok (outcome, outcome.resource.map
            (fun _ => { store := store.identity, key := c.handle.key, lease := next })),
          { store with
            resources := store.resources.set c.handle.key stored,
            leases := store.leases.set c.handle.key next, trace := trace }) := by
  obtain ⟨hc, hstate, hlive⟩ := view_ok h.invariant.shape h.head
  rw [hstate] at hlive hroom
  obtain ⟨outcome, stored, next, trace, ho, _, hout, hframe, hn, ht, hr, _, hrs⟩ :=
    run_live_spec h.invariant.shape hc hlive hlen hlt hs hroom
  obtain ⟨o', ho', _, hbound, _⟩ := run_admitted_bounded p e
    (slot store c.handle h.invariant.shape hc) (by simpa [Scoped, hlen] using hs) hroom.evaluation
  rw [ho] at ho'
  cases ho'
  exact ⟨outcome, stored, next, trace, hstate ▸ ho, hstate ▸ hout,
    hframe.1.trans (h.invariant.slot_key hc), hn, ht, hbound, hstate ▸ hrs, hr⟩

/-- One accepted close, with its post-store named. -/
theorem closed {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (hlt : c.handle.lease.val < U64.max)
    (hroom : store.trace.val.length < Usize.max) :
    ∃ next trace, next.val = c.handle.lease.val + 1 ∧
      trace.val = store.trace.val ++ [.Close c.handle.key (alloc.vec.Vec.len c.state.prefix)] ∧
      { c.state with live := false }.key = c.handle.key ∧
      desc.Store.close store c.handle =
        ok (.Ok (), { store with
          resources := store.resources.set c.handle.key { c.state with live := false },
          leases := store.leases.set c.handle.key next, trace := trace }) := by
  obtain ⟨hc, hstate, hlive⟩ := view_ok h.invariant.shape h.head
  rw [hstate] at hlive
  obtain ⟨next, hn, trace, ht, hclose⟩ := close_ok h.invariant.shape hc hlive hlt hroom
  have hkey := h.invariant.slot_key hc
  rw [← hstate] at hclose ht hkey
  exact ⟨next, trace, hn, by simpa [hkey] using ht, hkey, hclose⟩

/-- One accepted advance; the post-store is stated in commit form, slot unchanged. -/
theorem advanced {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (hlt : c.handle.lease.val < U64.max) :
    ∃ next, next.val = c.handle.lease.val + 1 ∧ c.state.key = c.handle.key ∧
      desc.Store.advance store c.handle =
        ok (.Ok { store := store.identity, key := c.handle.key, lease := next },
          { store with
            resources := store.resources.set c.handle.key c.state,
            leases := store.leases.set c.handle.key next, trace := store.trace }) := by
  obtain ⟨hc, hstate, hlive⟩ := view_ok h.invariant.shape h.head
  obtain ⟨next, hn, hadv⟩ := advance_ok h.head hc.key hlt
  have hkey := h.invariant.slot_key hc
  rw [← hstate] at hkey
  have hset : store.resources.set c.handle.key c.state = store.resources := by
    apply Subtype.ext
    rw [vec_set_val, hstate]
    exact List.set_getElem_self _
  refine ⟨next, hn, hkey, ?_⟩
  rw [hadv, hset]

/-- Distinct claims in one context name distinct slots. -/
theorem key_ne {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame)) : a.handle.key.val ≠ b.handle.key.val := by
  intro same
  exact h.other_key (List.mem_cons_self ..) (UScalar.eq_of_val_eq same.symm)

/-- Frame commutation at generated code: two accepted runs on distinct owned resources
give the same results in either order; the final stores agree except for the order of the
two appended trace blocks. -/
theorem run_run_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (pa pb : desc.Program) (ea eb : Slice Bool) (sa : Scoped pa) (sb : Scoped pb)
    (la : ea.val.length = pa.arity.val) (lb : eb.val.length = pb.arity.val)
    (ma : a.handle.lease.val < U64.max) (mb : b.handle.lease.val < U64.max)
    (pra : a.state.prefix.val.length + pa.steps.val.length ≤ Usize.max)
    (prb : b.state.prefix.val.length + pb.steps.val.length ≤ Usize.max)
    (joint : store.trace.val.length + 2 * pa.steps.val.length + 2 * pb.steps.val.length ≤
      Usize.max) :
    ∃ ra rb s1 ab s1' ba,
      desc.Store.run store pa a.handle ea = ok (.Ok ra, s1) ∧
      desc.Store.run s1 pb b.handle eb = ok (.Ok rb, ab) ∧
      desc.Store.run store pb b.handle eb = ok (.Ok rb, s1') ∧
      desc.Store.run s1' pa a.handle ea = ok (.Ok ra, ba) ∧
      ab.identity = ba.identity ∧ ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = store.trace.val ++ ra.1.trace.val ++ rb.1.trace.val ∧
      ba.trace.val = store.trace.val ++ rb.1.trace.val ++ ra.1.trace.val := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  have hne := key_ne h
  obtain ⟨oa, sta, na, ta, hoa, hsta, hka, hna, hta, hba, -, hra⟩ :=
    accepted h pa ea sa la ma ⟨pra, by omega⟩
  obtain ⟨ob1, stb1, nb1, tb1, hob1, hstb1, -, hnb1, htb1, -, -, hrb1⟩ :=
    accepted (h.frame_commit sta na ta hka) pb eb sb lb mb ⟨prb, by simp [hta]; omega⟩
  obtain ⟨ob, stb, nb, tb, hob, hstb, hkb, hnb, htb, hbb, -, hrb⟩ :=
    accepted hb pb eb sb lb mb ⟨prb, by omega⟩
  obtain ⟨oa1, sta1, na1, ta1, hoa1, hsta1, -, hna1, hta1, -, -, hra1⟩ :=
    accepted (hb.frame_commit stb nb tb hkb) pa ea sa la ma ⟨pra, by simp [htb]; omega⟩
  rw [hob] at hob1; cases hob1
  rw [hoa] at hoa1; cases hoa1
  obtain rfl := stored_unique hstb1 hstb
  obtain rfl := stored_unique hsta1 hsta
  obtain rfl : nb1 = nb := UScalar.eq_of_val_eq (hnb1.trans hnb.symm)
  obtain rfl : na1 = na := UScalar.eq_of_val_eq (hna1.trans hna.symm)
  refine ⟨_, _, _, _, _, _, hra, hrb1, hrb, hra1, rfl, set_set_comm _ _ _ _ _ hne,
    set_set_comm _ _ _ _ _ hne, ?_, ?_⟩
  · simp [htb1, hta, List.append_assoc]
  · simp [hta1, htb, List.append_assoc]

/-- An accepted run and an accepted close on distinct owned resources commute. -/
theorem run_close_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (pa : desc.Program) (ea : Slice Bool) (sa : Scoped pa) (la : ea.val.length = pa.arity.val)
    (ma : a.handle.lease.val < U64.max) (mb : b.handle.lease.val < U64.max)
    (pra : a.state.prefix.val.length + pa.steps.val.length ≤ Usize.max)
    (joint : store.trace.val.length + 2 * pa.steps.val.length + 1 ≤ Usize.max) :
    ∃ ra s1 ab s1' ba,
      desc.Store.run store pa a.handle ea = ok (.Ok ra, s1) ∧
      desc.Store.close s1 b.handle = ok (.Ok (), ab) ∧
      desc.Store.close store b.handle = ok (.Ok (), s1') ∧
      desc.Store.run s1' pa a.handle ea = ok (.Ok ra, ba) ∧
      ab.identity = ba.identity ∧ ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = store.trace.val ++ ra.1.trace.val ++
        [.Close b.handle.key (alloc.vec.Vec.len b.state.prefix)] ∧
      ba.trace.val = store.trace.val ++
        [.Close b.handle.key (alloc.vec.Vec.len b.state.prefix)] ++ ra.1.trace.val := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  have hne := key_ne h
  obtain ⟨oa, sta, na, ta, hoa, hsta, hka, hna, hta, hba, -, hra⟩ :=
    accepted h pa ea sa la ma ⟨pra, by omega⟩
  obtain ⟨nb1, tb1, hnb1, htb1, -, hcb1⟩ :=
    closed (h.frame_commit sta na ta hka) mb (by simp [hta]; omega)
  obtain ⟨nb, tb, hnb, htb, hkb, hcb⟩ := closed hb mb (by omega)
  obtain ⟨oa1, sta1, na1, ta1, hoa1, hsta1, -, hna1, hta1, -, -, hra1⟩ :=
    accepted (hb.frame_commit _ nb tb hkb) pa ea sa la ma ⟨pra, by simp [htb]; omega⟩
  rw [hoa] at hoa1; cases hoa1
  obtain rfl := stored_unique hsta1 hsta
  obtain rfl : nb1 = nb := UScalar.eq_of_val_eq (hnb1.trans hnb.symm)
  obtain rfl : na1 = na := UScalar.eq_of_val_eq (hna1.trans hna.symm)
  refine ⟨_, _, _, _, _, hra, hcb1, hcb, hra1, rfl, set_set_comm _ _ _ _ _ hne,
    set_set_comm _ _ _ _ _ hne, ?_, ?_⟩
  · simp [htb1, hta, List.append_assoc]
  · simp [hta1, htb, List.append_assoc]

/-- Two accepted closes on distinct owned resources commute. -/
theorem close_close_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (ma : a.handle.lease.val < U64.max) (mb : b.handle.lease.val < U64.max)
    (joint : store.trace.val.length + 2 ≤ Usize.max) :
    ∃ s1 ab s1' ba,
      desc.Store.close store a.handle = ok (.Ok (), s1) ∧
      desc.Store.close s1 b.handle = ok (.Ok (), ab) ∧
      desc.Store.close store b.handle = ok (.Ok (), s1') ∧
      desc.Store.close s1' a.handle = ok (.Ok (), ba) ∧
      ab.identity = ba.identity ∧ ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = store.trace.val ++
        [.Close a.handle.key (alloc.vec.Vec.len a.state.prefix),
         .Close b.handle.key (alloc.vec.Vec.len b.state.prefix)] ∧
      ba.trace.val = store.trace.val ++
        [.Close b.handle.key (alloc.vec.Vec.len b.state.prefix),
         .Close a.handle.key (alloc.vec.Vec.len a.state.prefix)] := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  have hne := key_ne h
  obtain ⟨na, ta, hna, hta, hka, hca⟩ := closed h ma (by omega)
  obtain ⟨nb1, tb1, hnb1, htb1, -, hcb1⟩ :=
    closed (h.frame_commit _ na ta hka) mb (by simp [hta]; omega)
  obtain ⟨nb, tb, hnb, htb, hkb, hcb⟩ := closed hb mb (by omega)
  obtain ⟨na1, ta1, hna1, hta1, -, hca1⟩ :=
    closed (hb.frame_commit _ nb tb hkb) ma (by simp [htb]; omega)
  obtain rfl : nb1 = nb := UScalar.eq_of_val_eq (hnb1.trans hnb.symm)
  obtain rfl : na1 = na := UScalar.eq_of_val_eq (hna1.trans hna.symm)
  refine ⟨_, _, _, _, hca, hcb1, hcb, hca1, rfl, set_set_comm _ _ _ _ _ hne,
    set_set_comm _ _ _ _ _ hne, ?_, ?_⟩
  · simp [htb1, hta]
  · simp [hta1, htb]

/-- An accepted advance and an accepted run on distinct owned resources commute. -/
theorem advance_run_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (pb : desc.Program) (eb : Slice Bool) (sb : Scoped pb) (lb : eb.val.length = pb.arity.val)
    (ma : a.handle.lease.val < U64.max) (mb : b.handle.lease.val < U64.max)
    (prb : b.state.prefix.val.length + pb.steps.val.length ≤ Usize.max)
    (room : store.trace.val.length + 2 * pb.steps.val.length ≤ Usize.max) :
    ∃ ra rb s1 ab s1' ba,
      desc.Store.advance store a.handle = ok (.Ok ra, s1) ∧
      desc.Store.run s1 pb b.handle eb = ok (.Ok rb, ab) ∧
      desc.Store.run store pb b.handle eb = ok (.Ok rb, s1') ∧
      desc.Store.advance s1' a.handle = ok (.Ok ra, ba) ∧
      ab.identity = ba.identity ∧ ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = store.trace.val ++ rb.1.trace.val ∧
      ba.trace.val = store.trace.val ++ rb.1.trace.val := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  have hne := key_ne h
  obtain ⟨na, hna, hka, hra⟩ := advanced h ma
  obtain ⟨ob1, stb1, nb1, tb1, hob1, hstb1, -, hnb1, htb1, -, -, hrb1⟩ :=
    accepted (h.frame_commit _ na store.trace hka) pb eb sb lb mb ⟨prb, by omega⟩
  obtain ⟨ob, stb, nb, tb, hob, hstb, hkb, hnb, htb, hbb, -, hrb⟩ :=
    accepted hb pb eb sb lb mb ⟨prb, by omega⟩
  obtain ⟨na1, hna1, -, hra1⟩ := advanced (hb.frame_commit stb nb tb hkb) ma
  rw [hob] at hob1; cases hob1
  obtain rfl := stored_unique hstb1 hstb
  obtain rfl : nb1 = nb := UScalar.eq_of_val_eq (hnb1.trans hnb.symm)
  obtain rfl : na1 = na := UScalar.eq_of_val_eq (hna1.trans hna.symm)
  refine ⟨_, _, _, _, _, _, hra, hrb1, hrb, hra1, rfl, set_set_comm _ _ _ _ _ hne,
    set_set_comm _ _ _ _ _ hne, ?_, ?_⟩
  · simp [htb1]
  · simp [htb]

/-- An accepted advance and an accepted close on distinct owned resources commute. -/
theorem advance_close_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (ma : a.handle.lease.val < U64.max) (mb : b.handle.lease.val < U64.max)
    (room : store.trace.val.length < Usize.max) :
    ∃ ra s1 ab s1' ba,
      desc.Store.advance store a.handle = ok (.Ok ra, s1) ∧
      desc.Store.close s1 b.handle = ok (.Ok (), ab) ∧
      desc.Store.close store b.handle = ok (.Ok (), s1') ∧
      desc.Store.advance s1' a.handle = ok (.Ok ra, ba) ∧
      ab.identity = ba.identity ∧ ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = store.trace.val ++ [.Close b.handle.key (alloc.vec.Vec.len b.state.prefix)] ∧
      ba.trace.val = store.trace.val ++ [.Close b.handle.key (alloc.vec.Vec.len b.state.prefix)] := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  have hne := key_ne h
  obtain ⟨na, hna, hka, hra⟩ := advanced h ma
  obtain ⟨nb1, tb1, hnb1, htb1, -, hcb1⟩ := closed (h.frame_commit _ na store.trace hka) mb room
  obtain ⟨nb, tb, hnb, htb, hkb, hcb⟩ := closed hb mb room
  obtain ⟨na1, hna1, -, hra1⟩ := advanced (hb.frame_commit _ nb tb hkb) ma
  obtain rfl : nb1 = nb := UScalar.eq_of_val_eq (hnb1.trans hnb.symm)
  obtain rfl : na1 = na := UScalar.eq_of_val_eq (hna1.trans hna.symm)
  refine ⟨_, _, _, _, _, hra, hcb1, hcb, hra1, rfl, set_set_comm _ _ _ _ _ hne,
    set_set_comm _ _ _ _ _ hne, htb1, htb⟩

/-- Two accepted advances on distinct owned resources commute; neither appends an event. -/
theorem advance_advance_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (ma : a.handle.lease.val < U64.max) (mb : b.handle.lease.val < U64.max) :
    ∃ ra rb s1 ab s1' ba,
      desc.Store.advance store a.handle = ok (.Ok ra, s1) ∧
      desc.Store.advance s1 b.handle = ok (.Ok rb, ab) ∧
      desc.Store.advance store b.handle = ok (.Ok rb, s1') ∧
      desc.Store.advance s1' a.handle = ok (.Ok ra, ba) ∧
      ab.identity = ba.identity ∧ ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace = store.trace ∧ ba.trace = store.trace := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  have hne := key_ne h
  obtain ⟨na, hna, hka, hra⟩ := advanced h ma
  obtain ⟨nb1, hnb1, -, hrb1⟩ := advanced (h.frame_commit _ na store.trace hka) mb
  obtain ⟨nb, hnb, hkb, hrb⟩ := advanced hb mb
  obtain ⟨na1, hna1, -, hra1⟩ := advanced (hb.frame_commit _ nb store.trace hkb) ma
  obtain rfl : nb1 = nb := UScalar.eq_of_val_eq (hnb1.trans hnb.symm)
  obtain rfl : na1 = na := UScalar.eq_of_val_eq (hna1.trans hna.symm)
  exact ⟨_, _, _, _, _, _, hra, hrb1, hrb, hra1, rfl, set_set_comm _ _ _ _ _ hne,
    set_set_comm _ _ _ _ _ hne, rfl, rfl⟩

/-- A run refused for its environment changes nothing, so it agrees with an accepted run
on another owned resource in either order. -/
theorem run_env_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (pa pb : desc.Program) (ea eb : Slice Bool) (la : ea.val.length ≠ pa.arity.val)
    (sb : Scoped pb) (lb : eb.val.length = pb.arity.val) (mb : b.handle.lease.val < U64.max)
    (prb : b.state.prefix.val.length + pb.steps.val.length ≤ Usize.max)
    (room : store.trace.val.length + 2 * pb.steps.val.length ≤ Usize.max) :
    ∃ rb s1,
      desc.Store.run store pa a.handle ea = ok (.Err (.Run (.Scope .Environment)), store) ∧
      desc.Store.run store pb b.handle eb = ok (.Ok rb, s1) ∧
      desc.Store.run s1 pa a.handle ea = ok (.Err (.Run (.Scope .Environment)), s1) := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  obtain ⟨ob, stb, nb, tb, -, -, hkb, -, -, -, -, hrb⟩ := accepted hb pb eb sb lb mb ⟨prb, room⟩
  exact ⟨_, _, run_env h.head la, hrb, run_env ((hb.frame_commit stb nb tb hkb).head) la⟩

/-- A run refused for an exhausted generation changes nothing, so it agrees with an accepted
run on another owned resource in either order. -/
theorem run_exhausted_comm {store : desc.Store} {a b : Claim} {frame : List Claim}
    (h : Owns store (a :: b :: frame))
    (pa pb : desc.Program) (ea eb : Slice Bool) (la : ea.val.length = pa.arity.val)
    (ma : a.handle.lease.val = U64.max)
    (sb : Scoped pb) (lb : eb.val.length = pb.arity.val) (mb : b.handle.lease.val < U64.max)
    (prb : b.state.prefix.val.length + pb.steps.val.length ≤ Usize.max)
    (room : store.trace.val.length + 2 * pb.steps.val.length ≤ Usize.max) :
    ∃ rb s1,
      desc.Store.run store pa a.handle ea = ok (.Err .Exhausted, store) ∧
      desc.Store.run store pb b.handle eb = ok (.Ok rb, s1) ∧
      desc.Store.run s1 pa a.handle ea = ok (.Err .Exhausted, s1) := by
  have hb : Owns store (b :: a :: frame) := h.perm (List.Perm.swap b a frame)
  obtain ⟨ob, stb, nb, tb, -, -, hkb, -, -, -, -, hrb⟩ := accepted hb pb eb sb lb mb ⟨prb, room⟩
  exact ⟨_, _, run_exhausted h.head la ma, hrb,
    run_exhausted ((hb.frame_commit stb nb tb hkb).head) la ma⟩

/-! ## A constant write -/

/-- A one-step program that appends a constant bit. -/
def write (bit : Bool) : desc.Program :=
  { arity := 0#usize,
    steps := ⟨[{ kind := .Append, term := .Constant bit, tag := false }], by scalar_tac⟩ }

theorem write_scoped (bit : Bool) : Scoped (write bit) := by
  simp [Scoped, write, ScopedTerm]

/-- With allowance and epoch room, the constant write returns the appended state. -/
theorem write_returns (bit : Bool) (env : Slice Bool) (state : desc.State)
    (ha : state.allowance ≠ 0#u64) (he : state.epoch ≠ core.num.U64.MAX)
    (hroom : state.prefix.val.length < Usize.max) :
    ∃ outcome after, desc.run_admitted (write bit) env state = ok outcome ∧
      outcome.resource = some after ∧ outcome.trace.val = [.Write state.key bit] ∧
      AppendTransition state bit after := by
  obtain ⟨result, hp, -, htrace⟩ := primitive_total
    { kind := .Append, term := .Constant bit, tag := false } env (initialPacket state) state
    (by simp [ScopedTerm]) hroom
  obtain ⟨read, hread, h⟩ := htrace
  obtain rfl : read = bit := by simpa [desc.read] using hread.symm
  simp only [ha, he, ↓reduceIte] at h
  obtain ⟨after, ht, rfl⟩ := h
  obtain ⟨outcome, ho, -, -, hres, htr⟩ := run_single_returned (write read) env state _ _ after
    rfl hp
  exact ⟨outcome, after, ho, hres, by simpa [receipt, ht.1] using htr, ht⟩

/-- An accepted constant write on an owned claim, with the renewed claim owned again. -/
theorem write_accepted {store : desc.Store} {c : Claim} {frame : List Claim}
    (h : Owns store (c :: frame)) (bit : Bool) (env : Slice Bool) (hlen : env.val.length = 0)
    (ha : c.state.allowance ≠ 0#u64) (he : c.state.epoch ≠ core.num.U64.MAX)
    (hprefix : c.state.prefix.val.length + 1 ≤ Usize.max)
    (hlt : c.handle.lease.val < U64.max) (hroom : store.trace.val.length + 2 ≤ Usize.max) :
    ∃ outcome after next trace,
      outcome.trace.val = [.Write c.handle.key bit] ∧ AppendTransition c.state bit after ∧
      next.val = c.handle.lease.val + 1 ∧ trace.val = store.trace.val ++ [.Write c.handle.key bit] ∧
      desc.Store.run store (write bit) c.handle env =
        ok (.Ok (outcome, some { store := store.identity, key := c.handle.key, lease := next }),
          { store with
            resources := store.resources.set c.handle.key after,
            leases := store.leases.set c.handle.key next, trace := trace }) ∧
      Owns { store with
          resources := store.resources.set c.handle.key after,
          leases := store.leases.set c.handle.key next, trace := trace }
        ({ handle := { store := store.identity, key := c.handle.key, lease := next },
           state := after } :: frame) := by
  obtain ⟨outcome, stored, next, trace, ho, hs, hk, hn, ht, -, -, hr⟩ :=
    accepted h (write bit) env (write_scoped bit) hlen hlt
      ⟨by simpa [write] using hprefix, by simpa [write] using hroom⟩
  obtain ⟨o, after, ho', hres, htr, hta⟩ := write_returns bit env c.state ha he (by omega)
  rw [ho] at ho'
  cases ho'
  have hstored : stored = after := by simpa [StoredOutcome, hres] using hs
  subst hstored
  have hkey : c.state.key = c.handle.key := (h.invariant.view_ok h.head).1
  rw [hkey] at htr
  refine ⟨outcome, stored, next, trace, htr, hta, hn, by rw [ht, htr], by simpa [hres] using hr,
    h.replace_commit stored next trace hk ?_⟩
  rw [hta.2.1]
  exact (h.invariant.view_ok h.head).2

/-! ## Control and pins -/

/-- A live cell with allowance two. -/
def cell (key : Std.Usize) : desc.State :=
  { key, epoch := 0#u64, «prefix» := alloc.vec.Vec.new Bool, allowance := 2#u64, live := true }

/-- Two live cells; the first lease is a parameter so the exhausted case shares the fixture. -/
def pairStore (lease : Std.U64) : desc.Store :=
  { identity := 7#u32, resources := ⟨[cell 0#usize, cell 1#usize], by scalar_tac⟩,
    leases := ⟨[lease, 0#u64], by scalar_tac⟩, trace := alloc.vec.Vec.new desc.Event }

def first (lease : Std.U64) : Claim := ⟨⟨7#u32, 0#usize, lease⟩, cell 0#usize⟩

def second : Claim := ⟨⟨7#u32, 1#usize, 0#u64⟩, cell 1#usize⟩

def noArgs : Slice Bool := ⟨[], by scalar_tac⟩

def oneArg : Slice Bool := ⟨[true], by scalar_tac⟩

theorem pair_owns (lease : Std.U64) : Owns (pairStore lease) [first lease, second] := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · intro i hi
    simp only [pairStore, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · simp [resourceId, first, second]
  · intro claim hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact view_live (store := pairStore lease) rfl ⟨rfl, rfl⟩ rfl
    · exact view_live (store := pairStore lease) rfl ⟨rfl, rfl⟩ rfl

/-- Control: on one resource the order of two runs is observable. Writing `true` then
`false` through the renewed handle leaves a different slot than the reverse order. -/
theorem shared_order_differs :
    ∃ r1 h1 s1 r2 s2 r1' h1' s1' r2' s2',
      desc.Store.run (pairStore 0#u64) (write true) (first 0#u64).handle noArgs =
        ok (.Ok (r1, some h1), s1) ∧
      desc.Store.run s1 (write false) h1 noArgs = ok (.Ok r2, s2) ∧
      desc.Store.run (pairStore 0#u64) (write false) (first 0#u64).handle noArgs =
        ok (.Ok (r1', some h1'), s1') ∧
      desc.Store.run s1' (write true) h1' noArgs = ok (.Ok r2', s2') ∧
      s2.resources.val[0]?.map (fun state => state.prefix.val) = some [true, false] ∧
      s2'.resources.val[0]?.map (fun state => state.prefix.val) = some [false, true] ∧
      s2.resources ≠ s2'.resources := by
  have h := pair_owns 0#u64
  have second_write : ∀ (bit : Bool) {c : Claim} {store : desc.Store},
      Owns store [c, second] → c.state.allowance.val = 1 → c.state.epoch.val = 1 →
      c.state.prefix.val.length = 1 → c.handle.lease.val = 1 → store.trace.val.length = 1 →
      ∃ outcome after next trace,
        outcome.trace.val = [.Write c.handle.key bit] ∧ AppendTransition c.state bit after ∧
        next.val = c.handle.lease.val + 1 ∧
        trace.val = store.trace.val ++ [.Write c.handle.key bit] ∧
        desc.Store.run store (write bit) c.handle noArgs =
          ok (.Ok (outcome, some { store := store.identity, key := c.handle.key, lease := next }),
            { store with
              resources := store.resources.set c.handle.key after,
              leases := store.leases.set c.handle.key next, trace := trace }) ∧
        Owns { store with
            resources := store.resources.set c.handle.key after,
            leases := store.leases.set c.handle.key next, trace := trace }
          ({ handle := { store := store.identity, key := c.handle.key, lease := next },
             state := after } :: [second]) := by
    intro bit c store hc ha he hp hl ht
    refine write_accepted hc bit noArgs rfl ?_ ?_ (by rw [hp]; scalar_tac) (by rw [hl]; scalar_tac)
      (by rw [ht]; scalar_tac)
    · intro heq; rw [heq] at ha; simp at ha
    · intro heq; rw [heq] at he; simp [core.num.U64.MAX, U64.rMax] at he
  obtain ⟨o1, a1, n1, t1, -, ht1, hn1, htr1, hr1, ho1⟩ := write_accepted h true noArgs rfl
    (by decide) (by decide) (by simp [first, cell]; scalar_tac) (by simp [first]; scalar_tac)
    (by simp [pairStore]; scalar_tac)
  obtain ⟨o2, a2, n2, t2, -, ht2, -, -, hr2, -⟩ := second_write false ho1
    (by have := ht1.2.2.2.2; simp [first, cell] at this ⊢; omega)
    (by have := ht1.2.2.2.1; simp [first, cell] at this ⊢; omega)
    (by have := ht1.2.2.1; simp [first, cell] at this ⊢; simp [this])
    (by simp [hn1, first]) (by simp [htr1, pairStore])
  obtain ⟨o1', a1', n1', t1', -, ht1', hn1', htr1', hr1', ho1'⟩ := write_accepted h false noArgs rfl
    (by decide) (by decide) (by simp [first, cell]; scalar_tac) (by simp [first]; scalar_tac)
    (by simp [pairStore]; scalar_tac)
  obtain ⟨o2', a2', n2', t2', -, ht2', -, -, hr2', -⟩ := second_write true ho1'
    (by have := ht1'.2.2.2.2; simp [first, cell] at this ⊢; omega)
    (by have := ht1'.2.2.2.1; simp [first, cell] at this ⊢; omega)
    (by have := ht1'.2.2.1; simp [first, cell] at this ⊢; simp [this])
    (by simp [hn1', first]) (by simp [htr1', pairStore])
  have p1 := ht1.2.2.1
  have p2 := ht2.2.2.1
  have p1' := ht1'.2.2.1
  have p2' := ht2'.2.2.1
  simp only [first, cell] at p1 p2 p1' p2'
  have left : ((((pairStore 0#u64).resources.set (first 0#u64).handle.key a1).set
      (first 0#u64).handle.key a2).val[0]?).map (fun state => state.prefix.val) =
      some [true, false] := by
    simp [first, pairStore, p2, p1]
  have right : ((((pairStore 0#u64).resources.set (first 0#u64).handle.key a1').set
      (first 0#u64).handle.key a2').val[0]?).map (fun state => state.prefix.val) =
      some [false, true] := by
    simp [first, pairStore, p2', p1']
  refine ⟨_, _, _, _, _, _, _, _, _, _, hr1, hr2, hr1', hr2', left, right, ?_⟩
  intro same
  have := left.symm.trans ((congrArg (fun v : alloc.vec.Vec desc.State =>
    v.val[0]?.map (fun state => state.prefix.val)) same).trans right)
  simp at this

/-- Pin: `run_run_comm` on two concrete cells exchanges two nonempty blocks. -/
theorem run_run_pin :
    ∃ ra rb s1 ab s1' ba,
      desc.Store.run (pairStore 0#u64) (write true) (first 0#u64).handle noArgs = ok (.Ok ra, s1) ∧
      desc.Store.run s1 (write false) second.handle noArgs = ok (.Ok rb, ab) ∧
      desc.Store.run (pairStore 0#u64) (write false) second.handle noArgs = ok (.Ok rb, s1') ∧
      desc.Store.run s1' (write true) (first 0#u64).handle noArgs = ok (.Ok ra, ba) ∧
      ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = [.Write 0#usize true, .Write 1#usize false] ∧
      ba.trace.val = [.Write 1#usize false, .Write 0#usize true] := by
  have h := pair_owns 0#u64
  obtain ⟨ra, rb, s1, ab, s1', ba, c1, c2, c3, c4, -, hr, hl, ht, ht'⟩ :=
    run_run_comm h (write true) (write false) noArgs noArgs (write_scoped _) (write_scoped _)
      rfl rfl (by simp [first]; scalar_tac) (by simp [second]; scalar_tac)
      (by simp [first, cell, write]; scalar_tac) (by simp [second, cell, write]; scalar_tac)
      (by simp [pairStore, write]; scalar_tac)
  obtain ⟨oa, _, _, _, hoa, -, -, -, hra, -⟩ := write_accepted h true noArgs rfl
    (by decide) (by decide) (by simp [first, cell]; scalar_tac) (by simp [first]; scalar_tac)
    (by simp [pairStore]; scalar_tac)
  obtain ⟨ob, _, _, _, hob, -, -, -, hrb, -⟩ := write_accepted
    (h.perm (List.Perm.swap second (first 0#u64) [])) false noArgs rfl
    (by decide) (by decide) (by simp [second, cell]; scalar_tac) (by simp [second]; scalar_tac)
    (by simp [pairStore]; scalar_tac)
  rw [hra] at c1
  rw [hrb] at c3
  cases c1
  cases c3
  refine ⟨_, _, _, _, _, _, hra, c2, hrb, c4, hr, hl, ?_, ?_⟩
  · simpa [pairStore, hoa, hob, first, second] using ht
  · simpa [pairStore, hoa, hob, first, second] using ht'

/-- Pin: `run_close_comm` on two concrete cells. -/
theorem run_close_pin :
    ∃ ra s1 ab s1' ba,
      desc.Store.run (pairStore 0#u64) (write true) (first 0#u64).handle noArgs = ok (.Ok ra, s1) ∧
      desc.Store.close s1 second.handle = ok (.Ok (), ab) ∧
      desc.Store.close (pairStore 0#u64) second.handle = ok (.Ok (), s1') ∧
      desc.Store.run s1' (write true) (first 0#u64).handle noArgs = ok (.Ok ra, ba) ∧
      ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = [.Write 0#usize true, .Close 1#usize 0#usize] ∧
      ba.trace.val = [.Close 1#usize 0#usize, .Write 0#usize true] := by
  have h := pair_owns 0#u64
  obtain ⟨ra, s1, ab, s1', ba, c1, c2, c3, c4, -, hr, hl, ht, ht'⟩ :=
    run_close_comm h (write true) noArgs (write_scoped _) rfl (by simp [first]; scalar_tac)
      (by simp [second]; scalar_tac) (by simp [first, cell, write]; scalar_tac) (by simp [pairStore, write]; scalar_tac)
  obtain ⟨oa, _, _, _, hoa, -, -, -, hra, -⟩ := write_accepted h true noArgs rfl
    (by decide) (by decide) (by simp [first, cell]; scalar_tac) (by simp [first]; scalar_tac)
    (by simp [pairStore]; scalar_tac)
  rw [hra] at c1
  cases c1
  refine ⟨_, _, _, _, _, hra, c2, c3, c4, hr, hl, ?_, ?_⟩
  · have e := ht
    simp only [pairStore, hoa, first, second, cell] at e
    simp at e
    exact e
  · have e := ht'
    simp only [pairStore, hoa, first, second, cell] at e
    simp at e
    exact e

/-- Pin: `close_close_comm` on two concrete cells. -/
theorem close_close_pin :
    ∃ s1 ab s1' ba,
      desc.Store.close (pairStore 0#u64) (first 0#u64).handle = ok (.Ok (), s1) ∧
      desc.Store.close s1 second.handle = ok (.Ok (), ab) ∧
      desc.Store.close (pairStore 0#u64) second.handle = ok (.Ok (), s1') ∧
      desc.Store.close s1' (first 0#u64).handle = ok (.Ok (), ba) ∧
      ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = [.Close 0#usize 0#usize, .Close 1#usize 0#usize] ∧
      ba.trace.val = [.Close 1#usize 0#usize, .Close 0#usize 0#usize] := by
  obtain ⟨s1, ab, s1', ba, c1, c2, c3, c4, -, hr, hl, ht, ht'⟩ :=
    close_close_comm (pair_owns 0#u64) (by simp [first]; scalar_tac)
      (by simp [second]; scalar_tac) (by simp [pairStore]; scalar_tac)
  refine ⟨_, _, _, _, c1, c2, c3, c4, hr, hl, ?_, ?_⟩
  · have e := ht
    simp only [pairStore, first, second, cell] at e
    simp at e
    exact e
  · have e := ht'
    simp only [pairStore, first, second, cell] at e
    simp at e
    exact e

/-- Pin: `advance_run_comm` on two concrete cells. -/
theorem advance_run_pin :
    ∃ ra rb s1 ab s1' ba,
      desc.Store.advance (pairStore 0#u64) (first 0#u64).handle = ok (.Ok ra, s1) ∧
      desc.Store.run s1 (write false) second.handle noArgs = ok (.Ok rb, ab) ∧
      desc.Store.run (pairStore 0#u64) (write false) second.handle noArgs = ok (.Ok rb, s1') ∧
      desc.Store.advance s1' (first 0#u64).handle = ok (.Ok ra, ba) ∧
      ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = [.Write 1#usize false] ∧ ba.trace.val = [.Write 1#usize false] := by
  have h := pair_owns 0#u64
  obtain ⟨ra, rb, s1, ab, s1', ba, c1, c2, c3, c4, -, hr, hl, ht, ht'⟩ :=
    advance_run_comm h (write false) noArgs (write_scoped _) rfl (by simp [first]; scalar_tac)
      (by simp [second]; scalar_tac) (by simp [second, cell, write]; scalar_tac) (by simp [pairStore, write]; scalar_tac)
  obtain ⟨ob, _, _, _, hob, -, -, -, hrb, -⟩ := write_accepted
    (h.perm (List.Perm.swap second (first 0#u64) [])) false noArgs rfl
    (by decide) (by decide) (by simp [second, cell]; scalar_tac) (by simp [second]; scalar_tac)
    (by simp [pairStore]; scalar_tac)
  rw [hrb] at c3
  cases c3
  refine ⟨_, _, _, _, _, _, c1, c2, hrb, c4, hr, hl, ?_, ?_⟩
  · simpa [pairStore, hob, second] using ht
  · simpa [pairStore, hob, second] using ht'

/-- Pin: `advance_close_comm` on two concrete cells. -/
theorem advance_close_pin :
    ∃ ra s1 ab s1' ba,
      desc.Store.advance (pairStore 0#u64) (first 0#u64).handle = ok (.Ok ra, s1) ∧
      desc.Store.close s1 second.handle = ok (.Ok (), ab) ∧
      desc.Store.close (pairStore 0#u64) second.handle = ok (.Ok (), s1') ∧
      desc.Store.advance s1' (first 0#u64).handle = ok (.Ok ra, ba) ∧
      ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace.val = [.Close 1#usize 0#usize] ∧ ba.trace.val = [.Close 1#usize 0#usize] := by
  obtain ⟨ra, s1, ab, s1', ba, c1, c2, c3, c4, -, hr, hl, ht, ht'⟩ :=
    advance_close_comm (pair_owns 0#u64) (by simp [first]; scalar_tac)
      (by simp [second]; scalar_tac) (by simp [pairStore]; scalar_tac)
  refine ⟨_, _, _, _, _, c1, c2, c3, c4, hr, hl, ?_, ?_⟩
  · have e := ht
    simp only [pairStore, second, cell] at e
    simp at e
    exact e
  · have e := ht'
    simp only [pairStore, second, cell] at e
    simp at e
    exact e

/-- Pin: `advance_advance_comm` on two concrete cells. -/
theorem advance_advance_pin :
    ∃ ra rb s1 ab s1' ba,
      desc.Store.advance (pairStore 0#u64) (first 0#u64).handle = ok (.Ok ra, s1) ∧
      desc.Store.advance s1 second.handle = ok (.Ok rb, ab) ∧
      desc.Store.advance (pairStore 0#u64) second.handle = ok (.Ok rb, s1') ∧
      desc.Store.advance s1' (first 0#u64).handle = ok (.Ok ra, ba) ∧
      ab.resources = ba.resources ∧ ab.leases = ba.leases ∧
      ab.trace = (pairStore 0#u64).trace ∧ ba.trace = (pairStore 0#u64).trace := by
  obtain ⟨ra, rb, s1, ab, s1', ba, c1, c2, c3, c4, -, hr, hl, ht, ht'⟩ :=
    advance_advance_comm (pair_owns 0#u64) (by simp [first]; scalar_tac)
      (by simp [second]; scalar_tac)
  exact ⟨_, _, _, _, _, _, c1, c2, c3, c4, hr, hl, ht, ht'⟩

/-- Pin: `run_env_comm` with one argument supplied to a nullary write. -/
theorem run_env_pin :
    ∃ rb s1,
      desc.Store.run (pairStore 0#u64) (write true) (first 0#u64).handle oneArg =
        ok (.Err (.Run (.Scope .Environment)), pairStore 0#u64) ∧
      desc.Store.run (pairStore 0#u64) (write false) second.handle noArgs = ok (.Ok rb, s1) ∧
      desc.Store.run s1 (write true) (first 0#u64).handle oneArg =
        ok (.Err (.Run (.Scope .Environment)), s1) :=
  run_env_comm (pair_owns 0#u64) (write true) (write false) oneArg noArgs
    (by simp [oneArg, write]) (write_scoped _) rfl (by simp [second]; scalar_tac)
    (by simp [second, cell, write]; scalar_tac) (by simp [pairStore, write]; scalar_tac)

/-- Pin: `run_exhausted_comm` with the first lease at its maximum. -/
theorem run_exhausted_pin :
    ∃ rb s1,
      desc.Store.run (pairStore 18446744073709551615#u64) (write true)
        (first 18446744073709551615#u64).handle noArgs =
        ok (.Err .Exhausted, pairStore 18446744073709551615#u64) ∧
      desc.Store.run (pairStore 18446744073709551615#u64) (write false) second.handle noArgs =
        ok (.Ok rb, s1) ∧
      desc.Store.run s1 (write true) (first 18446744073709551615#u64).handle noArgs =
        ok (.Err .Exhausted, s1) :=
  run_exhausted_comm (pair_owns _) (write true) (write false) noArgs noArgs rfl
    (by simp [first]; scalar_tac) (write_scoped _) rfl (by simp [second]; scalar_tac)
    (by simp [second, cell, write]; scalar_tac) (by simp [pairStore, write]; scalar_tac)

end Desc.Frame

/-- info: 'Desc.Frame.set_set_comm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Desc.Frame.set_set_comm

/-- info: 'Desc.Frame.stored_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.stored_unique

/-- info: 'Desc.Frame.accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.accepted

/-- info: 'Desc.Frame.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.closed

/-- info: 'Desc.Frame.advanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advanced

/-- info: 'Desc.Frame.key_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.key_ne

/-- info: 'Desc.Frame.run_run_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_run_comm

/-- info: 'Desc.Frame.run_close_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_close_comm

/-- info: 'Desc.Frame.close_close_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.close_close_comm

/-- info: 'Desc.Frame.advance_run_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advance_run_comm

/-- info: 'Desc.Frame.advance_close_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advance_close_comm

/-- info: 'Desc.Frame.advance_advance_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advance_advance_comm

/-- info: 'Desc.Frame.run_env_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_env_comm

/-- info: 'Desc.Frame.run_exhausted_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_exhausted_comm

/-- info: 'Desc.Frame.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.write

/-- info: 'Desc.Frame.write_scoped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.write_scoped

/-- info: 'Desc.Frame.write_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.write_returns

/-- info: 'Desc.Frame.write_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.write_accepted

/-- info: 'Desc.Frame.cell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.cell

/-- info: 'Desc.Frame.pairStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.pairStore

/-- info: 'Desc.Frame.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.first

/-- info: 'Desc.Frame.second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.second

/-- info: 'Desc.Frame.noArgs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.noArgs

/-- info: 'Desc.Frame.oneArg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.oneArg

/-- info: 'Desc.Frame.pair_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.pair_owns

/-- info: 'Desc.Frame.shared_order_differs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.shared_order_differs

/-- info: 'Desc.Frame.run_run_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_run_pin

/-- info: 'Desc.Frame.run_close_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_close_pin

/-- info: 'Desc.Frame.close_close_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.close_close_pin

/-- info: 'Desc.Frame.advance_run_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advance_run_pin

/-- info: 'Desc.Frame.advance_close_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advance_close_pin

/-- info: 'Desc.Frame.advance_advance_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.advance_advance_pin

/-- info: 'Desc.Frame.run_env_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_env_pin

/-- info: 'Desc.Frame.run_exhausted_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Frame.run_exhausted_pin
