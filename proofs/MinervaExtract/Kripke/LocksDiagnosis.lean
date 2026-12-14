import Kripke.Locks

/-! The diagnosis of a stuck state at the generated code. `diagnose` answers on every
    state. A returned cycle is a closed chain of wait edges, and a returned leak names
    a waiter at an acquire of a lock whose recorded holder is finished. When some
    thread is unfinished, no thread can move, and every unfinished thread waits for a
    thread of the program set, `diagnose` returns a diagnosis. -/

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Kripke.LocksDiagnosis

open Kripke.Locks

/-! ## Primitive readings -/

private theorem slice_get {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

private theorem list_set_opt_some {α : Type} :
    ∀ (l : List α) (i : ℕ) (x : α), List.set_opt l i (some x) = l.set i x
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | y :: ys, i + 1, x => by
    simp only [List.set_opt, Nat.add_one_ne_zero, if_false, List.set_cons_succ,
      Nat.add_sub_cancel]
    rw [list_set_opt_some ys i x]

private theorem list_set_opt_none {α : Type} :
    ∀ (l : List α) (i : ℕ), List.set_opt l i none = l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | y :: ys, i + 1 => by
    simp only [List.set_opt, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rw [list_set_opt_none ys i]

private theorem from_elem_eq {T : Type} (inst : core.clone.Clone T) (x : T) (n : Std.Usize)
    (h : inst.clone x = ok x) :
    ∃ v : alloc.vec.Vec T, alloc.vec.from_elem inst x n = ok v ∧
      v.val = List.replicate n.val x := by
  obtain ⟨v, hv, hval, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec inst x n h)
  exact ⟨v, hv, hval⟩

private theorem thread_index_eq (t : deadlock.ThreadId) :
    deadlock.ThreadId.index t = ok (core.convert.num.FromUsizeU8.from t) := rfl

@[simp] private theorem from_u8_val (t : Std.U8) :
    (core.convert.num.FromUsizeU8.from t).val = t.val :=
  core.convert.num.FromUsizeU8.from_val_eq t

/-- The lock that thread `t` waits for and its recorded holder: `t` is at an acquire of
a lock whose holder entry names a thread. -/
def waitsRef (threads : List (alloc.vec.Vec deadlock.Op)) (s : deadlock.LockState) (t : ℕ) :
    Option (deadlock.LockId × deadlock.ThreadId) :=
  match threads[t]?, s.next.val[t]? with
  | some ops, some q =>
    match ops.val[q.val]? with
    | some (.Acquire l) =>
      match s.holder.val[l.val]? with
      | some (.Held o) => some (l, o)
      | _ => none
    | _ => none
  | _, _ => none

theorem waitsRef_lt {threads : List (alloc.vec.Vec deadlock.Op)} {s : deadlock.LockState}
    {t : ℕ} {r : deadlock.LockId × deadlock.ThreadId} (h : waitsRef threads s t = some r) :
    t < threads.length := by
  unfold waitsRef at h
  cases ht : threads[t]? with
  | none => rw [ht] at h; cases h
  | some ops => exact (List.getElem?_eq_some_iff.mp ht).1

theorem waits_for_eq (threads : Slice (alloc.vec.Vec deadlock.Op)) (s : deadlock.LockState)
    (t : deadlock.ThreadId) :
    deadlock.waits_for threads s t = ok (waitsRef threads.val s t.val) := by
  unfold deadlock.waits_for deadlock.next_op waitsRef
  simp only [thread_index_eq, bind_tc_ok, slice_get, from_u8_val, alloc.vec.Vec.deref]
  cases threads.val[t.val]? with
  | none => rfl
  | some ops =>
    simp only [position_at_eq, bind_tc_ok, from_u8_val]
    cases s.next.val[t.val]? with
    | none => rfl
    | some q =>
      simp only [lift, bind_tc_ok, op_at_eq, from_u16_val]
      cases ops.val[q.val]? with
      | none => rfl
      | some op =>
        cases op with
        | Release l => rfl
        | Acquire l =>
          simp only [lock_index_eq, bind_tc_ok, holder_at_eq, from_u16_val]
          cases s.holder.val[l.val]? with
          | none => rfl
          | some h => cases h <;> rfl

/-! ## Enabled threads -/

/-- Thread `i` has an enabled next operation. -/
def Enabled (threads : List (alloc.vec.Vec deadlock.Op)) (s : deadlock.LockState)
    (i : Std.Usize) : Prop :=
  ∃ ops mv, threads[i.val]? = some ops ∧ fireRef s i ⟨ops.val, ops.property⟩ = .Ok (some mv)

theorem enabled_at_spec (threads : Slice (alloc.vec.Vec deadlock.Op)) (s : deadlock.LockState)
    (i : Std.Usize) :
    ∃ b, deadlock.enabled_at threads s i = ok b ∧ (b = true ↔ Enabled threads.val s i) := by
  unfold deadlock.enabled_at Enabled
  simp only [slice_get, bind_tc_ok, alloc.vec.Vec.deref]
  cases hops : threads.val[i.val]? with
  | none => exact ⟨false, rfl, by simp⟩
  | some ops =>
    simp only [fire_eq, bind_tc_ok]
    have refuse : ∀ {r}, fireRef s i ⟨ops.val, ops.property⟩ = r → (∀ mv, r ≠ .Ok (some mv)) →
        ¬∃ ops' mv, some ops = some ops' ∧
          fireRef s i ⟨ops'.val, ops'.property⟩ = .Ok (some mv) := by
      rintro r hf hr ⟨ops', mv, h1, h2⟩
      cases Option.some.inj h1
      exact hr mv (hf.symm.trans h2)
    cases hf : fireRef s i ⟨ops.val, ops.property⟩ with
    | Err e =>
      exact ⟨false, rfl, ⟨(fun h => by cases h), fun h => absurd h (refuse hf (by simp))⟩⟩
    | Ok o =>
      cases o with
      | none =>
        exact ⟨false, rfl, ⟨(fun h => by cases h), fun h => absurd h (refuse hf (by simp))⟩⟩
      | some mv => exact ⟨true, rfl, ⟨fun _ => ⟨ops, mv, rfl, hf⟩, fun _ => rfl⟩⟩

theorem any_enabled_spec (threads : Slice (alloc.vec.Vec deadlock.Op)) (s : deadlock.LockState) :
    ∃ b, deadlock.any_enabled threads s = ok b ∧
      (b = false ↔ ∀ i : Std.Usize, i.val < threads.val.length → ¬Enabled threads.val s i) := by
  unfold deadlock.any_enabled deadlock.any_enabled_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ threads.val.length ∧
      (q.2 = false → ∀ j : Std.Usize, j.val < q.1.val → ¬Enabled threads.val s j) ∧
      (q.2 = true → ∃ j : Std.Usize, j.val < threads.val.length ∧ Enabled threads.val s j))
    (measure := fun q => threads.val.length + 1 - q.1.val - (if q.2 then 1 else 0))
  · rintro ⟨index, found⟩ ⟨hle, hfalse, htrue⟩
    dsimp only at hle hfalse htrue ⊢
    rw [deadlock.any_enabled_loop.body]
    cases found with
    | true =>
      simp only [if_true, spec_ok]
      obtain ⟨j, hj, hen⟩ := htrue rfl
      exact ⟨(fun h => by cases h), fun h => absurd hen (h j hj)⟩
    | false =>
      simp only [Bool.false_eq_true, if_false]
      by_cases hlt : index.val < threads.val.length
      · have hn : index < Slice.len threads := by simpa [Slice.len] using hlt
        obtain ⟨b, hb, hiff⟩ := enabled_at_spec threads s index
        obtain ⟨i1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hv' : i1.val = index.val + 1 := by simpa using hv
        simp only [hn, if_true, hb, bind_tc_ok, hi1, spec_ok]
        refine ⟨⟨by show i1.val ≤ threads.val.length; omega, fun hb0 j hj => ?_,
          fun hb1 => ⟨index, hlt, hiff.mp hb1⟩⟩, ?_⟩
        · have hj' : j.val < index.val + 1 := hv' ▸ hj
          rcases Nat.lt_or_ge j.val index.val with h | h
          · exact hfalse rfl j h
          · have : j = index := UScalar.eq_of_val_eq (by omega)
            subst this
            intro hen
            have := hiff.mpr hen
            rw [hb0] at this
            cases this
        · cases b <;> simp <;> omega
      · have hn : ¬index < Slice.len threads := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        constructor
        · intro _ j hj
          exact hfalse rfl j (by omega)
        · intro _
          first | rfl | trivial
  · exact ⟨by simp, fun _ j hj => by simp at hj, fun h => by cases h⟩

/-! ## Marks and the cycle suffix -/

theorem set_mark_eq (seen : Slice Std.U8) (i : Std.Usize) (v : Std.U8) :
    ∃ s', deadlock.set_mark seen i v = ok s' ∧ s'.val = seen.val.set i.val v := by
  unfold deadlock.set_mark
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_tc_ok,
    Slice.getElem?_Usize_eq]
  by_cases hi : i.val < seen.val.length
  · rw [List.getElem?_eq_getElem hi]
    exact ⟨_, rfl, by simp [Slice.set_opt, list_set_opt_some]⟩
  · rw [List.getElem?_eq_none (not_lt.mp hi)]
    refine ⟨_, rfl, ?_⟩
    simp [Slice.set_opt, list_set_opt_none, List.set_eq_of_length_le (not_lt.mp hi)]

theorem mark_at_eq (seen : Slice Std.U8) (i : Std.Usize) :
    deadlock.mark_at seen i = ok (seen.val[i.val]?.getD 0#u8) := by
  unfold deadlock.mark_at
  simp only [slice_get, bind_tc_ok]
  cases seen.val[i.val]? <;> rfl

/-- `cycle_from` returns the edges of the path from `start` on. -/
theorem cycle_from_spec (path : Slice deadlock.WaitEdge) (start : Std.Usize) :
    ∃ wc, deadlock.cycle_from path start = ok wc ∧ wc.edges.val = path.val.drop start.val := by
  unfold deadlock.cycle_from
  have hloop : ∃ edges, deadlock.cycle_from_loop path (alloc.vec.Vec.new deadlock.WaitEdge)
      start = ok edges ∧ edges.val = path.val.drop start.val := by
    unfold deadlock.cycle_from_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => start.val ≤ q.2.val ∧ (q.2.val ≤ path.val.length ∨ q.2 = start) ∧
        q.1.val = (path.val.take q.2.val).drop start.val)
      (measure := fun q => path.val.length + 1 - q.2.val)
    · rintro ⟨edges, index⟩ ⟨hstart, hbound, hedges⟩
      dsimp only at hstart hbound hedges ⊢
      rw [deadlock.cycle_from_loop.body]
      by_cases hlt : index.val < path.val.length
      · have hn : index < Slice.len path := by simpa [Slice.len] using hlt
        have hidx : Slice.index_usize path index = ok path.val[index.val] := by
          obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec path index hlt)
          exact hr
        have hlen : edges.val.length < Usize.max := by
          have : edges.val.length ≤ index.val := by
            rw [hedges]; simp only [List.length_drop, List.length_take]; omega
          have := path.property
          omega
        obtain ⟨e1, he1, hv1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec edges
          path.val[index.val] hlen)
        obtain ⟨i1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hv' : i1.val = index.val + 1 := by simpa using hv
        simp only [hn, if_true, hidx, bind_tc_ok, he1, hi1, spec_ok]
        refine ⟨⟨by show start.val ≤ i1.val; omega, Or.inl (by show i1.val ≤ _; omega), ?_⟩, ?_⟩
        · show e1.val = (path.val.take i1.val).drop start.val
          rw [hv1, hedges, hv', List.take_add_one, List.getElem?_eq_getElem hlt]
          simp only [Option.toList_some]
          rw [List.drop_append_of_le_length (by simp; omega)]
          rfl
        · show path.val.length + 1 - i1.val < path.val.length + 1 - index.val
          omega
      · have hn : ¬index < Slice.len path := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        rw [hedges, List.take_of_length_le (by omega)]
    · refine ⟨le_refl _, Or.inr rfl, ?_⟩
      simp
  obtain ⟨edges, hq, hval⟩ := hloop
  simp only [hq, bind_tc_ok]
  exact ⟨_, rfl, hval⟩

/-! ## The walk -/

section Walk

variable (threads : List (alloc.vec.Vec deadlock.Op)) (s : deadlock.LockState)

/-- The waiter after edge `k` of a path that continues to `current`. -/
def nextWaiter (path : List deadlock.WaitEdge) (current : deadlock.ThreadId) (k : ℕ) :
    deadlock.ThreadId :=
  ((path[k + 1]?).map (·.waiter)).getD current

/-- Each edge's waiter waits at an acquire of the edge's lock, held by the next waiter. -/
def Chain (path : List deadlock.WaitEdge) (current : deadlock.ThreadId) : Prop :=
  ∀ k (hk : k < path.length),
    waitsRef threads s path[k].waiter.val = some (path[k].lock, nextWaiter path current k)

/-- A closed chain of wait edges: each edge's lock is held by the next edge's waiter, and
the last edge's lock by the first waiter. -/
def Closed (edges : List deadlock.WaitEdge) : Prop :=
  ∃ h : 0 < edges.length,
    (∀ k (hk : k + 1 < edges.length),
      waitsRef threads s edges[k].waiter.val = some (edges[k].lock, edges[k + 1].waiter)) ∧
    waitsRef threads s (edges[edges.length - 1]'(by omega)).waiter.val =
      some ((edges[edges.length - 1]'(by omega)).lock, edges[0].waiter)

/-- Every unfinished thread waits for a thread of the program set. -/
def AllWait : Prop :=
  ∀ t < threads.length, ¬Finished threads s.next.val t →
    ∃ l o, waitsRef threads s t = some (l, o) ∧ o.val < threads.length

/-- Some thread is unfinished and no thread has an enabled next operation. -/
def Stalled : Prop :=
  (∃ t < threads.length, ¬Finished threads s.next.val t) ∧
    ∀ i : Std.Usize, i.val < threads.length → ¬Enabled threads s i

/-- What a returned diagnosis states about the generated state. -/
def Explains : Option deadlock.Diagnosis → Prop
  | none => True
  | some (.Cycle wc) => Closed threads s wc.edges.val
  | some (.Leak w l o) =>
    waitsRef threads s w.val = some (l, o) ∧ Finished threads s.next.val o.val

/-- Each waiter's mark is one plus its position in the path, and every other mark is 0. -/
def Marked (seen : List Std.U8) (path : List deadlock.WaitEdge) : Prop :=
  seen.length = threads.length ∧ ∀ t < threads.length,
    (seen[t]? = some 0#u8 ∧ ∀ k (hk : k < path.length), path[k].waiter.val ≠ t) ∨
    (∃ k, ∃ hk : k < path.length, path[k].waiter.val = t ∧
      ∃ m : Std.U8, seen[t]? = some m ∧ m.val = k + 1)

end Walk

theorem chain_push {threads : List (alloc.vec.Vec deadlock.Op)} {s : deadlock.LockState}
    {path : List deadlock.WaitEdge} {current holder : deadlock.ThreadId} {lock : deadlock.LockId}
    (hc : Chain threads s path current)
    (hw : waitsRef threads s current.val = some (lock, holder)) :
    Chain threads s (path ++ [⟨current, lock⟩]) holder := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k path.length with h | h
  · rw [List.getElem_append_left h]
    rw [hc k h]
    congr 2
    unfold nextWaiter
    rcases Nat.lt_or_ge (k + 1) path.length with h' | h'
    · rw [List.getElem?_append_left h', List.getElem?_eq_getElem h']
      simp
    · have : k + 1 = path.length := by omega
      rw [this]
      simp
  · have : k = path.length := by omega
    subst this
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    rw [hw]
    unfold nextWaiter
    simp

theorem closed_drop {threads : List (alloc.vec.Vec deadlock.Op)} {s : deadlock.LockState}
    {path : List deadlock.WaitEdge} {holder : deadlock.ThreadId} (hc : Chain threads s path holder)
    {j : ℕ} (hj : j < path.length) (hh : path[j].waiter = holder) :
    Closed threads s (path.drop j) := by
  have hlen : (path.drop j).length = path.length - j := List.length_drop ..
  refine ⟨by omega, fun k hk => ?_, ?_⟩
  · have hjk : j + k + 1 < path.length := by omega
    simp only [List.getElem_drop]
    rw [hc (j + k) (by omega)]
    unfold nextWaiter
    rw [List.getElem?_eq_getElem hjk]
    rfl
  · have hlast : j + ((path.drop j).length - 1) = path.length - 1 := by omega
    simp only [List.getElem_drop]
    have e1 : path[j + ((path.drop j).length - 1)]'(by omega) = path[path.length - 1]'(by omega) :=
      by simp only [hlast]
    rw [e1, hc (path.length - 1) (by omega)]
    unfold nextWaiter
    rw [List.getElem?_eq_none (by omega)]
    simp only [Option.map_none, Option.getD_none, Nat.add_zero]
    rw [hh]

/-- n distinct naturals below n cover every natural below n. -/
private theorem covers {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (hlen : n ≤ l.length)
    {t : ℕ} (ht : t < n) : t ∈ l := by
  have hsub : l.toFinset ⊆ Finset.range n := fun x hx => by
    simpa using hlt x (List.mem_toFinset.mp hx)
  have hcard : (Finset.range n).card ≤ l.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, Finset.card_range]
    exact hlen
  have := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← List.mem_toFinset, this]
  simpa using ht

private theorem nodup_push {path : List deadlock.WaitEdge} {e : deadlock.WaitEdge}
    (hnd : (path.map (·.waiter.val)).Nodup)
    (hfresh : ∀ k (hk : k < path.length), path[k].waiter.val ≠ e.waiter.val) :
    ((path ++ [e]).map (·.waiter.val)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  simp only [List.getElem_map]
  exact hfresh k (by simpa using hk)

private theorem marked_push {threads : List (alloc.vec.Vec deadlock.Op)} {seen : List Std.U8}
    {path : List deadlock.WaitEdge} {e : deadlock.WaitEdge} {m : Std.U8}
    (hm : Marked threads seen path) (hlt : e.waiter.val < threads.length)
    (hmv : m.val = path.length + 1) :
    Marked threads (seen.set e.waiter.val m) (path ++ [e]) := by
  obtain ⟨hsl, hsm⟩ := hm
  refine ⟨by simp [hsl], fun t ht => ?_⟩
  by_cases htc : t = e.waiter.val
  · subst htc
    refine Or.inr ⟨path.length, by simp, by simp, m, ?_, hmv⟩
    rw [List.getElem?_set_self (by omega)]
  · rw [List.getElem?_set_ne (Ne.symm htc)]
    rcases hsm t ht with ⟨h0, hne⟩ | ⟨k, hk, hkw, m', hm', hmv'⟩
    · refine Or.inl ⟨h0, fun k hk => ?_⟩
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_ge k path.length with h | h
      · rw [List.getElem_append_left h]; exact hne k h
      · have : k = path.length := by omega
        subst this
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact fun h => htc h.symm
    · refine Or.inr ⟨k, by simp; omega, ?_, m', hm', hmv'⟩
      rw [List.getElem_append_left hk]
      exact hkw

private theorem chain_lt {threads : List (alloc.vec.Vec deadlock.Op)} {s : deadlock.LockState}
    {path : List deadlock.WaitEdge} {current : deadlock.ThreadId}
    (hc : Chain threads s path current) (k : ℕ) (hk : k < path.length) :
    path[k].waiter.val < threads.length :=
  waitsRef_lt (hc k hk)

/-- The walk from `start`: a returned diagnosis explains the state, and when every
unfinished thread waits for a thread of the program set, a walk from an unfinished
thread returns a diagnosis. -/
theorem walk_spec (p : deadlock.Programs) (s : deadlock.LockState)
    (hn : p.threads.val.length ≤ 64) (start : deadlock.ThreadId)
    (hstart : AllWait p.threads.val s →
      start.val < p.threads.val.length ∧ ¬Finished p.threads.val s.next.val start.val) :
    ∃ r, deadlock.walk p s start = ok r ∧ Explains p.threads.val s r ∧
      (AllWait p.threads.val s → r ≠ none) := by
  unfold deadlock.walk
  obtain ⟨seen₀, hseen₀, hval₀⟩ := from_elem_eq core.clone.CloneU8 0#u8
    (alloc.vec.Vec.len p.threads) rfl
  simp only [hseen₀, bind_tc_ok]
  unfold deadlock.walk_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val.length ≤ p.threads.val.length ∧
      (q.1.val.map (·.waiter.val)).Nodup ∧ Marked p.threads.val q.2.1.val q.1.val ∧
      (q.2.2.2.2 = false → q.2.2.2.1 = none ∧ Chain p.threads.val s q.1.val q.2.2.1 ∧
        (∀ k (hk : k < q.1.val.length), q.1.val[k].waiter.val ≠ q.2.2.1.val) ∧
        (AllWait p.threads.val s →
          q.2.2.1.val < p.threads.val.length ∧ ¬Finished p.threads.val s.next.val q.2.2.1.val)) ∧
      (q.2.2.2.2 = true → Explains p.threads.val s q.2.2.2.1 ∧
        (AllWait p.threads.val s → q.2.2.2.1 ≠ none)))
    (measure := fun q => 2 * (p.threads.val.length + 1 - q.1.val.length) +
      (if q.2.2.2.2 then 0 else 1))
  · rintro ⟨path, seen, current, result, stop⟩ ⟨hlen, hnodup, hmarked, hgo, hstopped⟩
    dsimp only at hlen hnodup hmarked hgo hstopped ⊢
    rw [deadlock.walk_loop.body]
    cases stop with
    | true =>
      simp only [if_true, spec_ok]
      exact hstopped rfl
    | false =>
      obtain ⟨rfl, hchain, hfresh, hall⟩ := hgo rfl
      simp only [Bool.false_eq_true, if_false]
      by_cases hlt : path.val.length < p.threads.val.length
      · have hc : alloc.vec.Vec.len path < alloc.vec.Vec.len p.threads := by
          simpa [alloc.vec.Vec.len] using hlt
        simp only [hc, if_true, alloc.vec.Vec.deref, waits_for_eq, bind_tc_ok]
        cases hw : waitsRef p.threads.val s current.val with
        | none =>
          simp only [spec_ok]
          refine ⟨⟨hlen, hnodup, hmarked, (fun h => by cases h), fun _ => ⟨trivial, fun hA => ?_⟩⟩,
            by simp⟩
          obtain ⟨hcn, hcf⟩ := hall hA
          obtain ⟨l, o, hw', -⟩ := hA _ hcn hcf
          rw [hw] at hw'
          cases hw'
        | some lo =>
          obtain ⟨lock, holder⟩ := lo
          have hcur : current.val < p.threads.val.length := waitsRef_lt hw
          have hplen : path.val.length < Usize.max := by
            have := p.threads.property; omega
          obtain ⟨path1, hp1, hpv⟩ := spec_imp_exists
            (alloc.vec.Vec.push_spec path ({ waiter := current, lock } : deadlock.WaitEdge) hplen)
          have hlen1 : path1.val.length = path.val.length + 1 := by rw [hpv]; simp
          have hcast : (UScalar.cast .U8 (alloc.vec.Vec.len path1)).val = path.val.length + 1 := by
            simp only [UScalar.cast_val_eq, alloc.vec.Vec.len_val]
            show path1.val.length % _ = _
            rw [hlen1]
            apply Nat.mod_eq_of_lt
            simp; omega
          obtain ⟨s2, hs2, hs2v⟩ := set_mark_eq ⟨seen.val, seen.property⟩
            (core.convert.num.FromUsizeU8.from current) (UScalar.cast .U8 (alloc.vec.Vec.len path1))
          simp only [hp1, bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair,
            thread_index_eq]
          simp only [hs2, bind_tc_ok, mark_at_eq, from_u8_val]
          have hchain1 : Chain p.threads.val s path1.val holder := by
            rw [hpv]; exact chain_push hchain hw
          have hnodup1 : (path1.val.map (·.waiter.val)).Nodup := by
            rw [hpv]; exact nodup_push hnodup hfresh
          have hmarked1 : Marked p.threads.val s2.val path1.val := by
            rw [hs2v, hpv]
            simpa using marked_push (e := ({ waiter := current, lock } : deadlock.WaitEdge))
              hmarked hcur hcast
          have hlen1' : path1.val.length ≤ p.threads.val.length := by omega
          have hmeas : ∀ c : ℕ, c ≤ 1 → 2 * (p.threads.val.length + 1 - path1.val.length) + c <
              2 * (p.threads.val.length + 1 - path.val.length) + 1 := by intro c hc; omega
          obtain ⟨hsl, hsm⟩ := hmarked1
          by_cases h0 : (s2.val[holder.val]?).getD 0#u8 > 0#u8
          · simp only [h0, if_true]
            have hpos : 0 < ((s2.val[holder.val]?).getD 0#u8).val := h0
            have hhn : holder.val < p.threads.val.length := by
              by_contra hge
              rw [List.getElem?_eq_none (by omega)] at hpos
              simp at hpos
            rcases hsm holder.val hhn with ⟨h0', -⟩ | ⟨k, hk, hkw, m, hm, hmv⟩
            · rw [h0'] at hpos
              simp at hpos
            · rw [hm] at hpos ⊢
              simp only [Option.getD_some] at hpos ⊢
              obtain ⟨i7, hi7, hv7⟩ := spec_imp_exists (Std.Usize.sub_spec
                (x := core.convert.num.FromUsizeU8.from m) (y := 1#usize) (by simp; omega))
              have hv7' : i7.val = k := by simp at hv7; omega
              obtain ⟨wc, hwc, hwcv⟩ := cycle_from_spec ⟨path1.val, path1.property⟩ i7
              simp only [hi7, bind_tc_ok, hwc, spec_ok]
              refine ⟨⟨hlen1', hnodup1, ⟨hsl, hsm⟩, (fun h => by cases h),
                fun _ => ⟨?_, fun _ => by simp⟩⟩, by simpa using hmeas 0 (by omega)⟩
              show Closed _ s wc.edges.val
              rw [hwcv, hv7']
              exact closed_drop hchain1 hk (UScalar.eq_of_val_eq hkw)
          · simp only [h0, if_false]
            have hzero : ((s2.val[holder.val]?).getD 0#u8).val = 0 := by
              have : ¬0 < ((s2.val[holder.val]?).getD 0#u8).val := h0
              omega
            obtain ⟨b, hb, hbiff⟩ := finished_at_spec ⟨p.threads.val, p.threads.property⟩
              ⟨s.next.val, s.next.property⟩ (core.convert.num.FromUsizeU8.from holder)
            simp only [from_u8_val] at hbiff
            simp only [hb, bind_tc_ok]
            cases b with
            | true =>
              simp only [if_true, spec_ok]
              refine ⟨⟨hlen1', hnodup1, ⟨hsl, hsm⟩, (fun h => by cases h),
                fun _ => ⟨⟨hw, hbiff.mp rfl⟩, fun _ => by simp⟩⟩, by simpa using hmeas 0 (by omega)⟩
            | false =>
              simp only [Bool.false_eq_true, if_false, spec_ok]
              have hfresh1 : ∀ k (hk : k < path1.val.length),
                  path1.val[k].waiter.val ≠ holder.val := by
                intro k hk hkh
                by_cases hhn : holder.val < p.threads.val.length
                · rcases hsm holder.val hhn with ⟨-, hne⟩ | ⟨k', hk', -, m, hm, hmv⟩
                  · exact hne k hk hkh
                  · rw [hm] at hzero
                    simp at hzero
                    omega
                · have := chain_lt hchain1 k hk
                  omega
              refine ⟨⟨hlen1', hnodup1, ⟨hsl, hsm⟩,
                fun _ => ⟨trivial, hchain1, hfresh1, fun hA => ?_⟩, (fun h => by cases h)⟩,
                by simpa using hmeas 1 (le_refl _)⟩
              obtain ⟨hcn, hcf⟩ := hall hA
              obtain ⟨l, o, hw', ho⟩ := hA _ hcn hcf
              rw [hw] at hw'
              cases hw'
              exact ⟨ho, fun hf => by simpa using hbiff.mpr hf⟩
      · have hn' : ¬alloc.vec.Vec.len path < alloc.vec.Vec.len p.threads := by
          simpa [alloc.vec.Vec.len] using hlt
        simp only [hn', if_false, spec_ok]
        refine ⟨trivial, fun hA => ?_⟩
        exfalso
        obtain ⟨hcn, -⟩ := hall hA
        have hwl : ∀ x ∈ path.val.map (·.waiter.val), x < p.threads.val.length := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
          simp only [List.getElem_map]
          exact waitsRef_lt (hchain k (by simpa using hk))
        have hmem := covers hnodup hwl (by simp; omega) hcn
        obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hmem
        simp only [List.getElem_map, List.length_map] at hkv hk
        exact hfresh k hk hkv
  · refine ⟨by simp, by simp, ⟨by simp [hval₀], fun t ht => Or.inl ⟨?_, fun k hk => by simp at hk⟩⟩,
      fun _ => ⟨rfl, fun k hk => by simp at hk, fun k hk => by simp at hk, hstart⟩,
      fun h => by cases h⟩
    rw [hval₀, List.getElem?_replicate]
    simp only [alloc.vec.Vec.len_val] at ht ⊢
    simp [ht]

/-- `diagnose` answers on every state of a program set with at most 64 threads. A
returned diagnosis explains the state. On a stalled state where every unfinished thread
waits for a thread of the program set, `diagnose` returns a diagnosis. -/
theorem diagnose_spec (p : deadlock.Programs) (s : deadlock.LockState)
    (hn : p.threads.val.length ≤ 64) :
    ∃ r, deadlock.diagnose p s = ok r ∧ Explains p.threads.val s r ∧
      (Stalled p.threads.val s → AllWait p.threads.val s → r ≠ none) := by
  unfold deadlock.diagnose
  simp only [alloc.vec.Vec.deref]
  obtain ⟨o, ho, hopost⟩ := first_unfinished_spec ⟨p.threads.val, p.threads.property⟩
    ⟨s.next.val, s.next.property⟩
  simp only [ho, bind_tc_ok]
  cases o with
  | none =>
    exact ⟨none, rfl, trivial, fun ⟨⟨t, ht, hnf⟩, _⟩ _ => absurd (hopost t ht) hnf⟩
  | some start =>
    obtain ⟨k, hk, rfl, hnf, -⟩ := hopost
    obtain ⟨b, hb, hbiff⟩ := any_enabled_spec ⟨p.threads.val, p.threads.property⟩ s
    simp only [hb, bind_tc_ok]
    cases b with
    | true =>
      simp only [if_true]
      refine ⟨none, rfl, trivial, fun ⟨_, hne⟩ _ => ?_⟩
      have := hbiff.mpr hne
      cases this
    | false =>
      simp only [Bool.false_eq_true, if_false]
      have hkv : (UScalar.cast .U8 k : deadlock.ThreadId).val = k.val := by
        simp only [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        have : k.val < p.threads.val.length := hk
        simp; omega
      obtain ⟨r, hr, hexp, hall⟩ := walk_spec p s hn (UScalar.cast .U8 k)
        (fun _ => ⟨by rw [hkv]; exact hk, by rw [hkv]; exact hnf⟩)
      exact ⟨r, hr, hexp, fun _ hA => hall hA⟩

end Kripke.LocksDiagnosis

/-- info: 'Kripke.LocksDiagnosis.waitsRef_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.waitsRef_lt

/-- info: 'Kripke.LocksDiagnosis.waits_for_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.waits_for_eq

/-- info: 'Kripke.LocksDiagnosis.enabled_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.enabled_at_spec

/-- info: 'Kripke.LocksDiagnosis.any_enabled_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.any_enabled_spec

/-- info: 'Kripke.LocksDiagnosis.set_mark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.set_mark_eq

/-- info: 'Kripke.LocksDiagnosis.mark_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.mark_at_eq

/-- info: 'Kripke.LocksDiagnosis.cycle_from_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.cycle_from_spec

/-- info: 'Kripke.LocksDiagnosis.chain_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.chain_push

/-- info: 'Kripke.LocksDiagnosis.closed_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.closed_drop

/-- info: 'Kripke.LocksDiagnosis.walk_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.walk_spec

/-- info: 'Kripke.LocksDiagnosis.diagnose_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.LocksDiagnosis.diagnose_spec
