import Kripke.Locks
import Minerva.Verification.KripkeDeadlock
import Minerva.Process.Deadlock.Locks
import MinervaOrder.SpineRelabel

/-!
# Lock verdicts as lock-system theorems

Reads the verdicts of the generated lock-program model (`minerva/src/deadlock.rs`) as
theorems about `Minerva.Process.Deadlock.Locks.system`. Threads are `Fin n`, locks
are `u16` indices.

* `decode` reads a model state as a lock-system state. `Encodes` adds the shape
  (one position per thread, one holder per lock, every holder a thread).
* `bisimulation`: over encoded states, one model step is one lock-system step of the
  same thread (`step_iff`). The lock system is relabelled by the thread index.
* `complete_deadlockFree`: a `Complete` run gives `DeadlockFree` at the root.
* `stuck_reachable`: a `Stuck` run gives a reachable stuck state of the lock system,
  encoded by the last trace state; under `Balanced` it carries a wait-for cycle.
* `validate_wf` and `balanced_iff`: `Programs::new` accepts only `WF` programs, and
  its balance record is exactly `Balanced`.
* `ordered_deadlockFree`: a passing `check_order` gives `DeadlockFree` with no
  exploration. `order_refusal_sound`: each refusal names a true reason.

Not claimed:
* These theorems are about a model of lock programs, not about Rust source. The
  model has no `try_lock`, poisoning, `RwLock`, `Condvar`, or channel receive.
* A partial deadlock is a permanent wait at a state that still has a step: a
  wait-for cycle, or a waiter on a lock that a finished thread still holds. It is
  reported only as the stuck state that the lock system eventually reaches
  (`Locks.WaitCycle.closure_stuck`; the leak case is `Locks.LeakWait.closure_stuck`
  in `Deadlock.Obstruction`).
* The explored state space grows with the product of the program lengths. An
  `Incomplete` run says nothing.
* `diagnose` has no theorem here. `Minerva.Verification.KripkeLocksDiagnosis`
  reads it.
-/

namespace Minerva.Verification.KripkeLocks

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Process.Deadlock
open Kripke.Locks (Moves Shaped Valid Built positions heldAfter recordRef lockOf WellFormedAt
  ThreadsWF Released OrderedAt OutOfOrderAt Below)

/-! ## Programs and states -/

/-- The lock-system operation of a model operation. -/
def opOf : deadlock.Op → Locks.Op Std.U16
  | .Acquire l => .acquire l
  | .Release l => .release l

section Decode

variable (p : deadlock.Programs)

/-- The threads of a program set. -/
abbrev Thread := Fin p.threads.val.length

/-- The program of each thread, as lock-system operations. -/
def program (i : Thread p) : List (Locks.Op Std.U16) :=
  p.threads.val[i.val].val.map opOf

/-- The model index of a thread. -/
def index (i : Thread p) : Std.Usize :=
  UScalar.ofNatCore i.val (by have := p.threads.property; have := i.isLt; scalar_tac)

/-- The model step label of a thread. -/
def enc (i : Thread p) : deadlock.ThreadId :=
  UScalar.cast .U8 (index p i)

/-- The thread that a holder names, when it names one. -/
def holderOf : deadlock.Holder → Option (Thread p)
  | .Free => none
  | .Held t => if h : t.val < p.threads.val.length then some ⟨t.val, h⟩ else none

/-- The lock-system state of a model state: the program suffix after each position,
and the holder of each lock. -/
def decode (s : deadlock.LockState) : Locks.State Std.U16 (Thread p) where
  program i := (program p i).drop (((positions s)[i.val]?).getD 0)
  holder l := (s.holder.val[l.val]?).bind (holderOf p)

/-- A well-shaped state whose holders are threads of the program set. -/
structure WellShaped (s : deadlock.LockState) : Prop where
  shaped : Shaped p s
  owned : ∀ (k : ℕ) (t : deadlock.ThreadId), s.holder.val[k]? = some (.Held t) →
    t.val < p.threads.val.length

/-- The model state `s` encodes the lock-system state `σ`. -/
def Encodes (s : deadlock.LockState) (σ : Locks.State Std.U16 (Thread p)) : Prop :=
  WellShaped p s ∧ decode p s = σ

end Decode

/-! ## Held sets -/

/-- `opOf` keeps the operation kind. -/
theorem opOf_lock {op : deadlock.Op} {l : Std.U16} :
    (opOf op = .acquire l → op = .Acquire l) ∧ (opOf op = .release l → op = .Release l) := by
  cases op <;> simp [opOf]

/-- The held bitmap after a prefix is the held set of the prefix, lock by lock, when
every operation of the prefix names a lock in range. -/
theorem heldAfter_iff (locks : ℕ) (u : List deadlock.Op)
    (hu : ∀ op ∈ u, (lockOf op).val < locks) (l : Std.U16) :
    (heldAfter locks u)[l.val]? = some true ↔ l ∈ Locks.held (u.map opOf) := by
  suffices key : ∀ (h : List Bool) (H : Finset Std.U16), h.length = locks →
      (∀ m : Std.U16, h[m.val]? = some true ↔ m ∈ H) →
      ∀ m : Std.U16, (u.foldl recordRef h)[m.val]? = some true ↔
        m ∈ (u.map opOf).foldl Locks.record H by
    simpa only [heldAfter, Locks.held] using
      key (List.replicate locks false) ∅ (by simp)
        (fun m => by rw [List.getElem?_replicate]; split <;> simp) l
  induction u with
  | nil => intro h H _ hH m; exact hH m
  | cons op rest ih =>
    intro h H hlen hH
    simp only [List.foldl_cons, List.map_cons]
    have hop := hu op List.mem_cons_self
    have hrest : ∀ op' ∈ rest, (lockOf op').val < locks :=
      fun op' hop' => hu op' (List.mem_cons_of_mem _ hop')
    refine ih hrest (recordRef h op) (Locks.record H (opOf op)) ?_ ?_
    · cases op <;> simp [recordRef, hlen]
    · intro m
      have hne : ∀ l : Std.U16, m ≠ l → l.val ≠ m.val :=
        fun l hm h => hm (UScalar.eq_of_val_eq h.symm)
      cases op with
      | Acquire l =>
        simp only [recordRef, opOf, Locks.record, Finset.mem_insert]
        by_cases hm : m = l
        · subst hm
          simp only [lockOf] at hop
          rw [List.getElem?_set_self (by omega)]
          simp
        · rw [List.getElem?_set_ne (hne l hm), hH m]
          simp [hm]
      | Release l =>
        simp only [recordRef, opOf, Locks.record, Finset.mem_erase]
        by_cases hm : m = l
        · subst hm
          simp only [lockOf] at hop
          rw [List.getElem?_set_self (by omega)]
          simp
        · rw [List.getElem?_set_ne (hne l hm), hH m]
          simp [hm]

/-- An operation found at position `u.length` of a mapped program splits it. -/
private theorem split_program {ops : List deadlock.Op} {u v : List (Locks.Op Std.U16)}
    {x : Locks.Op Std.U16} (h : ops.map opOf = u ++ x :: v) :
    ∃ op, ops[u.length]? = some op ∧ opOf op = x ∧ u = (ops.take u.length).map opOf := by
  have h1 : (ops.map opOf)[u.length]? = some x := by rw [h]; simp
  rw [List.getElem?_map] at h1
  cases hop : ops[u.length]? with
  | none => rw [hop] at h1; cases h1
  | some op =>
    rw [hop] at h1
    refine ⟨op, rfl, Option.some.inj h1, ?_⟩
    rw [List.map_take, h]
    simp

/-- A mapped program suffix that starts with `x` starts with the image of the operation
at that position. -/
theorem drop_map_cons {ops : List deadlock.Op} {q : ℕ} {x : Locks.Op Std.U16}
    {rest : List (Locks.Op Std.U16)} (h : (ops.map opOf).drop q = x :: rest) :
    ∃ op, ops[q]? = some op ∧ opOf op = x := by
  have h1 := congrArg (·[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_map, List.getElem?_cons_zero] at h1
  cases hop : ops[q]? with
  | none => rw [hop] at h1; cases h1
  | some op => rw [hop] at h1; exact ⟨op, rfl, Option.some.inj h1⟩

/-! ## Threads and holders -/

section Threads

variable {p : deadlock.Programs}

private theorem index_val (i : Thread p) : (index p i).val = i.val :=
  UScalar.ofNatCore_val_eq _

private theorem index_of {j : Std.Usize} (hj : j.val < p.threads.val.length) :
    index p ⟨j.val, hj⟩ = j :=
  UScalar.eq_of_val_eq (index_val _)

private theorem cast_val (hv : Valid p) {j : Std.Usize} (hj : j.val < p.threads.val.length) :
    (UScalar.cast .U8 j : deadlock.ThreadId).val = j.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := hv.threads
  simp
  omega

/-- The step label of a thread is its index. -/
theorem enc_val (hv : Valid p) (i : Thread p) : (enc p i).val = i.val := by
  have hi : (index p i).val < p.threads.val.length := by rw [index_val]; exact i.isLt
  unfold enc
  rw [cast_val hv hi, index_val]

private theorem holderOf_cast (hv : Valid p) {j : Std.Usize} (hj : j.val < p.threads.val.length) :
    holderOf p (.Held (UScalar.cast .U8 j)) = some ⟨j.val, hj⟩ := by
  simp only [holderOf]
  split
  · simp only [Option.some.injEq, Fin.mk.injEq]
    exact cast_val hv hj
  · rename_i h
    exact absurd (by rw [cast_val hv hj]; exact hj) h

private theorem holderOf_eq_none {h : deadlock.Holder}
    (howned : ∀ t, h = .Held t → t.val < p.threads.val.length) :
    holderOf p h = none → h = .Free := by
  cases h with
  | Free => intro; rfl
  | Held t =>
    simp only [holderOf]
    split
    · intro h; cases h
    · rename_i h
      exact absurd (howned t rfl) h

/-- A holder that names a thread is that thread's `Held` entry. -/
theorem holderOf_eq_some {h : deadlock.Holder} {i : Thread p} :
    holderOf p h = some i → ∃ t, h = .Held t ∧ t.val = i.val := by
  cases h with
  | Free => intro h; cases h
  | Held t =>
    simp only [holderOf]
    split
    · intro h
      exact ⟨t, rfl, by rw [← Option.some.inj h]⟩
    · intro h; cases h

/-- The program of a thread is its stored operations, mapped. -/
theorem program_eq {i : Thread p} {ops : alloc.vec.Vec deadlock.Op}
    (hops : p.threads.val[i.val]? = some ops) : program p i = ops.val.map opOf := by
  unfold program
  rw [List.getElem?_eq_getElem i.isLt] at hops
  cases Option.some.inj hops
  rfl

/-- The decoded program of a thread is its program after its position. -/
theorem decode_program {s : deadlock.LockState} (i : Thread p) {q : Std.U16}
    (hq : s.next.val[i.val]? = some q) :
    (decode p s).program i = (program p i).drop q.val := by
  simp [decode, positions, List.getElem?_map, hq]

/-- A state reached by a move, read through `decode`: the moving thread's program
loses its first operation, and only the moved lock changes holder. -/
private theorem decode_moves {s t : deadlock.LockState} {j : Std.Usize}
    (hj : j.val < p.threads.val.length) (hjn : j.val < s.next.val.length) {q : Std.U16}
    (hpos : positions t = (positions s).set j.val (q.val + 1)) {l : Std.U16}
    {h : deadlock.Holder} (hl : l.val < s.holder.val.length)
    (hhold : t.holder.val = s.holder.val.set l.val h) :
    decode p t = ⟨Function.update (decode p s).program ⟨j.val, hj⟩
        ((program p ⟨j.val, hj⟩).drop (q.val + 1)),
      Function.update (decode p s).holder l (holderOf p h)⟩ := by
  unfold decode
  congr 1
  · funext x
    by_cases hx : x = ⟨j.val, hj⟩
    · subst hx
      rw [Function.update_self, hpos, List.getElem?_set_self (by simpa [positions] using hjn)]
      rfl
    · rw [Function.update_of_ne hx, hpos, List.getElem?_set_ne (fun h => hx (Fin.ext h.symm))]
  · funext l'
    by_cases hl' : l' = l
    · subst hl'
      rw [Function.update_self, hhold, List.getElem?_set_self hl]
      rfl
    · rw [Function.update_of_ne hl', hhold,
        List.getElem?_set_ne (fun e => hl' (UScalar.eq_of_val_eq e.symm))]

end Threads

/-! ## One step -/

section Step

variable {p : deadlock.Programs}

/-- A model move is the lock-system step of the same thread. -/
theorem moves_fire (hv : Valid p) {s t : deadlock.LockState} {j : Std.Usize}
    (hj : j.val < p.threads.val.length) (hm : Moves p s j t) :
    Locks.fire (decode p s) ⟨j.val, hj⟩ = some (decode p t) := by
  obtain ⟨ops, q, op, hops, hq, hop, -, hpos, hrest⟩ := hm
  have hjn : j.val < s.next.val.length := (List.getElem?_eq_some_iff.mp hq).1
  have hlt : q.val < ops.val.length := (List.getElem?_eq_some_iff.mp hop).1
  have hget : ops.val[q.val] = op := (List.getElem?_eq_some_iff.mp hop).2
  have hprog : (decode p s).program ⟨j.val, hj⟩ =
      opOf op :: (program p ⟨j.val, hj⟩).drop (q.val + 1) := by
    rw [decode_program ⟨j.val, hj⟩ hq, program_eq hops,
      List.drop_eq_getElem_cons (by simpa using hlt)]
    simp [hget]
  cases op with
  | Acquire l =>
    obtain ⟨hfree, hhold⟩ := hrest
    have hl : l.val < s.holder.val.length := (List.getElem?_eq_some_iff.mp hfree).1
    have hnone : (decode p s).holder l = none := by simp [decode, hfree, holderOf]
    rw [decode_moves hj hjn hpos hl hhold, holderOf_cast hv hj]
    exact Locks.fire_eq_some_iff.mpr (Or.inl ⟨l, _, hprog, hnone, rfl⟩)
  | Release l =>
    obtain ⟨hheld, hhold⟩ := hrest
    have hl : l.val < s.holder.val.length := (List.getElem?_eq_some_iff.mp hheld).1
    have hsome : (decode p s).holder l = some ⟨j.val, hj⟩ := by
      simp only [decode, hheld, Option.bind_some]
      exact holderOf_cast hv hj
    rw [decode_moves hj hjn hpos hl hhold]
    exact Locks.fire_eq_some_iff.mpr (Or.inr ⟨l, _, hprog, hsome, rfl⟩)

/-- An enabled lock-system step of an encoded state is a model move of the same
thread. -/
theorem fire_moves (hv : Valid p) {s : deadlock.LockState} (hs : WellShaped p s)
    {i : Thread p} {σ' : Locks.State Std.U16 (Thread p)}
    (h : Locks.fire (decode p s) i = some σ') : ∃ t, Moves p s (index p i) t := by
  have hn : i.val < s.next.val.length := by rw [hs.shaped.next]; exact i.isLt
  have hq : s.next.val[i.val]? = some s.next.val[i.val] := List.getElem?_eq_getElem hn
  have hops : p.threads.val[i.val]? = some p.threads.val[i.val] :=
    List.getElem?_eq_getElem i.isLt
  have hmem : p.threads.val[i.val] ∈ p.threads.val := List.getElem_mem i.isLt
  have hlen := hv.length _ hmem
  have hprog := decode_program (p := p) (s := s) i hq
  rw [program_eq hops] at hprog
  have hidx : (index p i).val = i.val := index_val i
  have hlock : ∀ {op l}, p.threads.val[i.val].val[s.next.val[i.val].val]? = some op →
      lockOf op = l → ∃ hh, s.holder.val[l.val]? = some hh := by
    intro op l hop hl
    have hr := hv.ranged _ hmem op (List.mem_of_getElem? hop)
    rw [hl, ← hs.shaped.holder] at hr
    exact ⟨_, List.getElem?_eq_getElem hr⟩
  rcases Locks.fire_eq_some_iff.mp h with ⟨l, rest, hpr, hnone, -⟩ | ⟨l, rest, hpr, hsome, -⟩
  · rw [hprog] at hpr
    obtain ⟨op, hop, hopl⟩ := drop_map_cons hpr
    cases opOf_lock.1 hopl
    obtain ⟨hh, hhh⟩ := hlock (l := l) hop rfl
    have hfree : hh = .Free := by
      apply holderOf_eq_none (p := p) (fun t ht => hs.owned l.val t (ht ▸ hhh))
      calc holderOf p hh = (s.holder.val[l.val]?).bind (holderOf p) := by rw [hhh]; rfl
        _ = none := hnone
    subst hfree
    have hfit : s.next.val[i.val].val + 1 ≤ U16.max := by
      have := (List.getElem?_eq_some_iff.mp hop).1
      scalar_tac
    exact Kripke.Locks.moves_exists p s (index p i) (by rw [hidx]; exact hops)
      (by rw [hidx]; exact hq) hop hfit hhh
  · rw [hprog] at hpr
    obtain ⟨op, hop, hopl⟩ := drop_map_cons hpr
    cases opOf_lock.2 hopl
    obtain ⟨hh, hhh⟩ := hlock (l := l) hop rfl
    have hsome' : holderOf p hh = some i :=
      calc holderOf p hh = (s.holder.val[l.val]?).bind (holderOf p) := by rw [hhh]; rfl
        _ = some i := hsome
    obtain ⟨t, rfl, htv⟩ := holderOf_eq_some hsome'
    have ht : t = UScalar.cast .U8 (index p i) := by
      apply UScalar.eq_of_val_eq
      rw [cast_val hv (by rw [hidx]; exact i.isLt), hidx, htv]
    subst ht
    have hfit : s.next.val[i.val].val + 1 ≤ U16.max := by
      have := (List.getElem?_eq_some_iff.mp hop).1
      scalar_tac
    exact Kripke.Locks.moves_exists p s (index p i) (by rw [hidx]; exact hops)
      (by rw [hidx]; exact hq) hop hfit hhh

/-- A move keeps the encoding shape. -/
theorem Moves.wellShaped (hv : Valid p) {s t : deadlock.LockState} {j : Std.Usize}
    (hs : WellShaped p s) (hj : j.val < p.threads.val.length) (hm : Moves p s j t) :
    WellShaped p t := by
  refine ⟨hm.shaped hs.shaped, fun k u hk => ?_⟩
  obtain ⟨ops, q, op, -, -, -, -, -, hrest⟩ := hm
  have key : ∀ {l : Std.U16} {h : deadlock.Holder}, t.holder.val = s.holder.val.set l.val h →
      (∀ u, h = .Held u → u.val < p.threads.val.length) →
      t.holder.val[k]? = some (.Held u) → u.val < p.threads.val.length := by
    intro l h hhold hh hk
    rw [hhold, List.getElem?_set] at hk
    split_ifs at hk with h1 h2
    · exact hh u (Option.some.inj hk)
    · exact hs.owned k u hk
  cases op with
  | Acquire l =>
    refine key hrest.2 (fun u hu => ?_) hk
    cases hu
    rw [cast_val hv hj]; exact hj
  | Release l => exact key hrest.2 (fun u hu => by cases hu) hk

/-- A `Held` entry of a thread of the program set names that thread. -/
theorem holderOf_held {t : deadlock.ThreadId} (ht : t.val < p.threads.val.length) :
    holderOf p (.Held t) = some ⟨t.val, ht⟩ := by
  simp only [holderOf]
  split
  · rfl
  · rename_i h; exact absurd ht h

private theorem holderOf_inj {a b : deadlock.Holder}
    (ha : ∀ t, a = .Held t → t.val < p.threads.val.length)
    (hb : ∀ t, b = .Held t → t.val < p.threads.val.length)
    (h : holderOf p a = holderOf p b) : a = b := by
  cases a with
  | Free =>
    cases b with
    | Free => rfl
    | Held u => rw [holderOf_held (hb u rfl)] at h; cases h
  | Held t =>
    rw [holderOf_held (ha t rfl)] at h
    cases b with
    | Free => cases h
    | Held u =>
      rw [holderOf_held (hb u rfl)] at h
      simp only [Option.some.injEq, Fin.mk.injEq] at h
      rw [UScalar.eq_of_val_eq h]

/-- `decode` is injective on encoded states. -/
theorem decode_injective {s t : deadlock.LockState} (hs : WellShaped p s)
    (ht : WellShaped p t) (h : decode p s = decode p t) : s = t := by
  apply Kripke.Locks.state_ext
  · apply List.ext_getElem?
    intro k
    have hls : (positions s).length = p.threads.val.length := by
      simp [positions, hs.shaped.next]
    have hlt : (positions t).length = p.threads.val.length := by
      simp [positions, ht.shaped.next]
    by_cases hk : k < p.threads.val.length
    · have hsk : k < s.next.val.length := by rw [hs.shaped.next]; exact hk
      have htk : k < t.next.val.length := by rw [ht.shaped.next]; exact hk
      have hp : (decode p s).program ⟨k, hk⟩ = (decode p t).program ⟨k, hk⟩ := by rw [h]
      rw [decode_program ⟨k, hk⟩ (List.getElem?_eq_getElem hsk),
        decode_program ⟨k, hk⟩ (List.getElem?_eq_getElem htk)] at hp
      have hl := congrArg List.length hp
      have ws := hs.shaped.within k hsk hk
      have wt := ht.shaped.within k htk hk
      simp only [List.length_drop, program, List.length_map] at hl
      simp only [positions, List.getElem?_map, List.getElem?_eq_getElem hsk,
        List.getElem?_eq_getElem htk, Option.map_some, Option.some.injEq]
      omega
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < p.locks.val
    · have hsk : k < s.holder.val.length := by rw [hs.shaped.holder]; exact hk
      have htk : k < t.holder.val.length := by rw [ht.shaped.holder]; exact hk
      have hb : k < 2 ^ UScalarTy.U16.numBits := lt_trans hk p.locks.hmax
      let l : Std.U16 := UScalar.ofNatCore k hb
      have hlk : l.val = k := UScalar.ofNatCore_val_eq hb
      have hh : (decode p s).holder l = (decode p t).holder l := by rw [h]
      simp only [decode, hlk, List.getElem?_eq_getElem hsk, List.getElem?_eq_getElem htk,
        Option.bind_some] at hh
      rw [List.getElem?_eq_getElem hsk, List.getElem?_eq_getElem htk,
        holderOf_inj (fun u hu => hs.owned k u (by rw [List.getElem?_eq_getElem hsk, hu]))
          (fun u hu => ht.owned k u (by rw [List.getElem?_eq_getElem htk, hu])) hh]
    · rw [List.getElem?_eq_none (by rw [hs.shaped.holder]; omega),
        List.getElem?_eq_none (by rw [ht.shaped.holder]; omega)]

/-- Over encoded states, one model step is one lock-system step of the same thread. -/
theorem step_iff (hv : Valid p) {s : deadlock.LockState} (hs : WellShaped p s)
    (a : deadlock.ThreadId) (t : deadlock.LockState) :
    (Kripke.enumerated Kripke.Locks.model p).step s a t ↔
      ∃ i : Thread p, a = enc p i ∧ WellShaped p t ∧
        Locks.fire (decode p s) i = some (decode p t) := by
  constructor
  · intro hstep
    obtain ⟨j, hj, rfl, hm⟩ := (Kripke.Locks.step_iff p s hv hs.shaped a t).mp hstep
    refine ⟨⟨j.val, hj⟩, ?_, Moves.wellShaped hv hs hj hm, moves_fire hv hj hm⟩
    unfold enc
    rw [index_of]
  · rintro ⟨i, rfl, ht, hfire⟩
    obtain ⟨t', hm⟩ := fire_moves hv hs hfire
    have hi : (index p i).val < p.threads.val.length := by rw [index_val]; exact i.isLt
    have hf' := moves_fire hv hi hm
    have hfin : (⟨(index p i).val, hi⟩ : Thread p) = i := Fin.ext (index_val i)
    rw [hfin, hfire] at hf'
    have heq : t' = t :=
      decode_injective (Moves.wellShaped hv hs hi hm) ht (Option.some.inj hf').symm
    subst heq
    exact (Kripke.Locks.step_iff p s hv hs.shaped _ _).mpr ⟨index p i, hi, rfl, hm⟩

/-- Encoded states relate the relabelled lock system and the enumerated model by a
bisimulation. -/
theorem bisimulation (hv : Valid p) :
    Bisimulation ((Locks.system (L := Std.U16) (Θ := Thread p)).relabel (enc p))
      (Kripke.enumerated Kripke.Locks.model p) (fun σ s => Encodes p s σ) := by
  constructor
  · rintro σ s ⟨hs, rfl⟩ a σ' ⟨i, hstep, rfl⟩
    obtain ⟨t, hm⟩ := fire_moves hv hs hstep
    have hi : (index p i).val < p.threads.val.length := by rw [index_val]; exact i.isLt
    have ht := Moves.wellShaped hv hs hi hm
    have hf' := moves_fire hv hi hm
    have hfin : (⟨(index p i).val, hi⟩ : Thread p) = i := Fin.ext (index_val i)
    rw [hfin] at hf'
    refine ⟨t, (step_iff hv hs _ t).mpr ⟨i, rfl, ht, hf'⟩, ht, ?_⟩
    exact Option.some.inj (hf'.symm.trans hstep)
  · rintro s σ ⟨hs, rfl⟩ a t hstep
    obtain ⟨i, rfl, ht, hfire⟩ := (step_iff hv hs a t).mp hstep
    exact ⟨decode p t, ⟨i, hfire, rfl⟩, ht, rfl⟩

/-- On encoded states, the lock system's `Final` is the model's designation. -/
theorem final_iff {s : deadlock.LockState} {σ : Locks.State Std.U16 (Thread p)}
    (h : Encodes p s σ) : Locks.Final σ ↔ Kripke.Accepts Kripke.Locks.final p s := by
  obtain ⟨hs, rfl⟩ := h
  rw [Kripke.Locks.accepts_iff]
  constructor
  · intro hf k hk
    have hsk : k < s.next.val.length := by rw [hs.shaped.next]; exact hk
    have hops := List.getElem?_eq_getElem hk
    have hq := List.getElem?_eq_getElem hsk
    have hnil := hf ⟨k, hk⟩
    rw [decode_program ⟨k, hk⟩ hq, program_eq hops, List.drop_eq_nil_iff,
      List.length_map] at hnil
    exact ⟨_, _, hops, hq, le_antisymm (hs.shaped.within k hsk hk) hnil⟩
  · intro hacc i
    obtain ⟨ops, q, hops, hq, heq⟩ := hacc i.val i.isLt
    show (decode p s).program i = []
    rw [decode_program i hq, program_eq hops, List.drop_eq_nil_iff, List.length_map]
    omega

end Step

/-! ## Roots and the designation -/

section Root

variable (p : deadlock.Programs)

/-- The model root encodes the lock-system root of the programs. -/
theorem root_encodes {s : deadlock.LockState} (hr : Kripke.Root Kripke.Locks.model p s) :
    Encodes p s (Locks.root (program p)) := by
  obtain ⟨hn, hh⟩ := (Kripke.Locks.root_iff p s).mp hr
  refine ⟨⟨Kripke.Locks.root_shaped p s hr, fun k t hk => ?_⟩, ?_⟩
  · rw [hh, List.getElem?_replicate] at hk
    split at hk <;> cases hk
  · unfold decode Locks.root
    congr 1
    · funext i
      simp [positions, hn]
    · funext l
      rw [hh, List.getElem?_replicate]
      split <;> rfl

private theorem root_exists : ∃ s, Kripke.Root Kripke.Locks.model p s := by
  obtain ⟨r, hr, hp⟩ := Kripke.Locks.initial_spec p 0#usize
  cases r with
  | none => exact absurd rfl hp
  | some s =>
    obtain ⟨-, hn, hh⟩ := hp
    exact ⟨s, (Kripke.Locks.root_iff p s).mpr ⟨hn, hh⟩⟩

/-- The enumerated model with its own designation, as a designated exact system. -/
theorem designated :
    Kripke.Designated Kripke.Locks.model Kripke.Locks.final p p
      (Kripke.enumerated Kripke.Locks.model p) (Kripke.Root Kripke.Locks.model p)
      (Kripke.Accepts Kripke.Locks.final p) :=
  { toExact := Kripke.Exact.enumeration _ _, designates := fun _ => Iff.rfl }

/-- An accepted program set is `Built`. -/
theorem built_of_new {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) : Built p := by
  obtain ⟨r, hr, hpost⟩ := Kripke.Locks.new_spec locks threads
  rw [built] at hr
  cases ok.inj hr
  exact hpost.2.2

end Root

private theorem deadlockFree_relabel {S A B : Type*} (T : LTS S A) (f : A → B) (final : S → Prop)
    (s : S) : DeadlockFree (T.relabel f) final s ↔ DeadlockFree T final s := by
  simp only [DeadlockFree, LTS.relabel_reach_iff, LTS.relabel_terminal_iff]

private theorem stuck_relabel {S A B : Type*} (T : LTS S A) (f : A → B) (final : S → Prop) (s : S) :
    Stuck (T.relabel f) final s ↔ Stuck T final s := by
  simp only [Stuck, LTS.relabel_terminal_iff]

/-! ## Verdicts -/

section Verdicts

variable {p : deadlock.Programs} {locks : Std.Usize}
  {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}

/-- A complete run: the lock system of the programs is deadlock free at its root. -/
theorem complete_deadlockFree (built : deadlock.Programs.new locks threads = ok (.Ok p))
    {limits : kripke.Limits} {stats : kripke.Statistics}
    (run : deadlock.check_locks p limits = ok (.Complete stats)) :
    DeadlockFree Locks.system Locks.Final (Locks.root (program p)) := by
  have hb := built_of_new p built
  obtain ⟨s₀, hs₀⟩ := root_exists p
  have free := KripkeDeadlock.complete_deadlockFree (designated p) Kripke.Locks.invariant ()
    (Kripke.Locks.callbacks_total p) Kripke.Locks.eq_sound (Kripke.Locks.final_answers p)
    limits stats run s₀ hs₀
  rw [← deadlockFree_relabel _ (enc p)]
  exact (bisimulation_deadlockFree_iff (bisimulation hb.valid)
    (fun _ _ h _ => final_iff h) (root_encodes p hs₀)).mpr free

/-- `Programs::new` accepts only `WF` programs. -/
theorem validate_wf (built : deadlock.Programs.new locks threads = ok (.Ok p)) :
    Locks.WF (program p) := by
  have hb := built_of_new p built
  rw [Locks.wf_iff]
  intro i
  rw [Locks.along_iff]
  intro u op v hP
  have hops := List.getElem?_eq_getElem i.isLt
  have hmem : p.threads.val[i.val] ∈ p.threads.val := List.getElem_mem i.isLt
  rw [program_eq hops] at hP
  obtain ⟨op', hop', rfl, hu⟩ := split_program hP
  cases op' with
  | Acquire l => trivial
  | Release l =>
    have hk : u.length < p.threads.val[i.val].val.length :=
      (List.getElem?_eq_some_iff.mp hop').1
    obtain ⟨-, hwf⟩ := hb.wellFormed i.val i.isLt _ hops
    have hheld := (hwf u.length hk _ hop').2 l rfl
    rw [heldAfter_iff _ _ (fun op hop => hb.valid.ranged _ hmem op
      (List.mem_of_mem_take hop)) l] at hheld
    show l ∈ u.foldl Locks.record ∅
    rw [hu]
    exact hheld

/-- The balance record of `Programs::new` is exactly `Balanced`. -/
theorem balanced_iff (built : deadlock.Programs.new locks threads = ok (.Ok p)) :
    p.balance = .Balanced ↔ Locks.Balanced (program p) := by
  have hb := built_of_new p built
  rw [hb.balanced]
  constructor
  · intro h i
    have hops := List.getElem?_eq_getElem i.isLt
    have hmem : p.threads.val[i.val] ∈ p.threads.val := List.getElem_mem i.isLt
    have hall := h i.val i.isLt _ hops
    rw [Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rw [program_eq hops, ← heldAfter_iff _ _ (fun op hop => hb.valid.ranged _ hmem op hop)] at hl
    exact absurd (hall _ (List.mem_of_getElem? hl)) (by simp)
  · intro h j hj ops hops b hmemb
    have hmem : ops ∈ p.threads.val := List.mem_of_getElem? hops
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmemb
    rw [Kripke.Locks.heldAfter_length] at hm
    have hb16 : m < 2 ^ UScalarTy.U16.numBits := lt_trans hm p.locks.hmax
    let l : Std.U16 := UScalar.ofNatCore m hb16
    have hlm : l.val = m := UScalar.ofNatCore_val_eq hb16
    cases hx : (heldAfter p.locks.val ops.val)[m] with
    | false => rfl
    | true =>
      exfalso
      have hin : (heldAfter p.locks.val ops.val)[l.val]? = some true := by
        rw [List.getElem?_eq_some_iff]
        exact ⟨by rw [hlm, Kripke.Locks.heldAfter_length]; exact hm, by simp only [hlm]; exact hx⟩
      rw [heldAfter_iff _ _ (fun op hop => hb.valid.ranged _ hmem op hop)] at hin
      have hi := h ⟨j, hj⟩
      rw [program_eq hops] at hi
      rw [hi] at hin
      simp at hin

/-- A stuck run: the lock system reaches a stuck state from its root, encoded by the
last state of the trace. Under `Balanced` the stuck state carries a wait-for cycle. -/
theorem stuck_reachable (built : deadlock.Programs.new locks threads = ok (.Ok p))
    {limits : kripke.Limits} {refusal : deadlock.Unfinished}
    {trace : kripke.Trace deadlock.LockState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.check_locks p limits = ok (.Stuck refusal trace stats)) :
    ∃ σ, Locks.system.Reach (Locks.root (program p)) σ ∧ Stuck Locks.system Locks.Final σ ∧
      Encodes p (Kripke.lastState trace.initial trace.steps.val) σ ∧
      (Locks.Balanced (program p) → Locks.WaitCycle σ) := by
  have hb := built_of_new p built
  obtain ⟨hroot, hpath, hterm, hnot⟩ := (designated p).stuck Kripke.Locks.invariant ()
    (Kripke.Locks.callbacks_total p) Kripke.Locks.eq_sound (Kripke.Locks.final_answers p)
    limits refusal trace stats run
  have hbis := bisimulation hb.valid
  obtain ⟨σ, hreach, hσ⟩ := hbis.2.reach (root_encodes p hroot) hpath.reach
  have hstuck := (bisimulation_stuck_iff hbis (fun _ _ h _ => final_iff h) hσ).mpr
    ⟨hterm, hnot⟩
  rw [stuck_relabel] at hstuck
  rw [LTS.relabel_reach_iff] at hreach
  exact ⟨σ, hreach, hstuck, hσ, fun bal => Locks.stuck_waitCycle (validate_wf built) bal
    hreach hstuck⟩

/-! ## The lock order certificate -/

/-- The rank of a lock in a rank table. A lock with no entry has rank zero. -/
def rankOf (ranks : Slice Std.U32) (l : Std.U16) : ℕ :=
  ((ranks.val[l.val]?).map (·.val)).getD 0

/-- The strict lock order of a rank table. -/
def RankLt (ranks : Slice Std.U32) (a b : Std.U16) : Prop :=
  rankOf ranks a < rankOf ranks b

instance (ranks : Slice Std.U32) : IsStrictOrder Std.U16 (RankLt ranks) where
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

/-- A passing order check makes the programs `Ordered` by the rank table. -/
theorem ordered_of_check (built : deadlock.Programs.new locks threads = ok (.Ok p))
    {ranks : Slice Std.U32}
    (hord : ∀ ops ∈ p.threads.val, ∀ k < ops.val.length,
      OrderedAt ranks.val p.locks.val ops.val k) :
    Locks.Ordered (RankLt ranks) (program p) := by
  have hb := built_of_new p built
  rw [Locks.ordered_iff]
  intro i
  rw [Locks.along_iff]
  intro u op v hP
  have hops := List.getElem?_eq_getElem i.isLt
  have hmem : p.threads.val[i.val] ∈ p.threads.val := List.getElem_mem i.isLt
  rw [program_eq hops] at hP
  obtain ⟨op', hop', rfl, hu⟩ := split_program hP
  cases op' with
  | Release l => trivial
  | Acquire l =>
    have hk : u.length < p.threads.val[i.val].val.length :=
      (List.getElem?_eq_some_iff.mp hop').1
    obtain ⟨rk, hrk, hall⟩ := hord _ hmem u.length hk l hop'
    intro m hm
    change m ∈ u.foldl Locks.record ∅ at hm
    rw [hu] at hm
    replace hm := (heldAfter_iff _ _ (fun op hop => hb.valid.ranged _ hmem op
      (List.mem_of_mem_take hop)) m).mpr hm
    have hmlt : m.val < p.locks.val := by
      have := (List.getElem?_eq_some_iff.mp hm).1
      rwa [Kripke.Locks.heldAfter_length] at this
    obtain ⟨r, hr, hlt⟩ := hall m.val hmlt hm
    unfold RankLt rankOf
    rw [hr, hrk]
    exact hlt

/-- A passing order check: the lock system of the programs is deadlock free, with no
exploration. -/
theorem ordered_deadlockFree (built : deadlock.Programs.new locks threads = ok (.Ok p))
    {ranks : Slice Std.U32} (checked : deadlock.check_order p ranks = ok (.Ok ())) :
    DeadlockFree Locks.system Locks.Final (Locks.root (program p)) := by
  obtain ⟨r, hr, hpost⟩ := Kripke.Locks.check_order_spec p ranks
  rw [checked] at hr
  cases ok.inj hr
  obtain ⟨-, hbal, hord⟩ := hpost
  exact Locks.deadlockFree_of_ordered (RankLt ranks) (validate_wf built)
    ((balanced_iff built).mp hbal) (ordered_of_check built hord)

/-- Each order refusal names a reason that holds: a rank table of the wrong size, an
unbalanced program set, or an acquire at a named site of a lock not ranked above a
lock held there. -/
theorem order_refusal_sound (built : deadlock.Programs.new locks threads = ok (.Ok p))
    {ranks : Slice Std.U32} {e : deadlock.OrderRefusal}
    (refused : deadlock.check_order p ranks = ok (.Err e)) :
    match e with
    | .RankCount _ _ => ranks.val.length ≠ p.locks.val
    | .Unbalanced _ _ => ¬Locks.Balanced (program p)
    | .OutOfOrder site held requested => ∃ i : Thread p, site.thread = enc p i ∧
        ∃ u v, program p i = u ++ .acquire requested :: v ∧ u.length = site.position.val ∧
          held ∈ Locks.held u ∧ ¬RankLt ranks held requested ∧
          ¬Locks.Ordered (RankLt ranks) (program p) := by
  have hb := built_of_new p built
  obtain ⟨r, hr, hpost⟩ := Kripke.Locks.check_order_spec p ranks
  rw [refused] at hr
  cases ok.inj hr
  cases e with
  | RankCount a b =>
    rcases hpost with hne | ⟨ops, hmem, k, l, hop, hnone⟩
    · exact hne
    · intro hc
      have hl := hb.valid.ranged _ hmem _ (List.mem_of_getElem? hop)
      simp only [lockOf] at hl
      rw [List.getElem?_eq_none_iff] at hnone
      omega
  | Unbalanced t l =>
    intro hbal
    have := (balanced_iff built).mpr hbal
    rw [hpost] at this
    cases this
  | OutOfOrder site held requested =>
    obtain ⟨hc, j, hj, hthread, ops, hops, k, hk, hpos, hop, rk, hrk, hheldlt, hnot⟩ := hpost
    have hmem : ops ∈ p.threads.val := List.mem_of_getElem? hops
    have hlen := hb.valid.length _ hmem
    let i : Thread p := ⟨j.val, hj⟩
    have hopsi : p.threads.val[i.val]? = some ops := hops
    have hkv : site.position.val = k.val := by
      rw [hpos, UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      simp
      omega
    have hsplit : program p i = (ops.val.take k.val).map opOf ++
        .acquire requested :: (ops.val.drop (k.val + 1)).map opOf := by
      rw [program_eq hopsi]
      conv_lhs => rw [← List.take_append_drop k.val ops.val,
        List.drop_eq_getElem_cons (by simpa using hk)]
      rw [(List.getElem?_eq_some_iff.mp hop).2]
      simp [opOf]
    have hheld : (heldAfter p.locks.val (ops.val.take k.val))[held.val]? = some true := by
      by_contra hne
      exact hnot fun h => absurd h hne
    have hranks : ¬∃ r, ranks.val[held.val]? = some r ∧ r.val < rk.val := fun hex =>
      hnot fun _ => hex
    rw [heldAfter_iff _ _ (fun op hop => hb.valid.ranged _ hmem op
      (List.mem_of_mem_take hop))] at hheld
    have hnotlt : ¬RankLt ranks held requested := by
      unfold RankLt rankOf
      rw [hrk, List.getElem?_eq_getElem (by rw [hc]; exact hheldlt)]
      intro hlt
      exact hranks ⟨_, List.getElem?_eq_getElem (by rw [hc]; exact hheldlt), by simpa using hlt⟩
    refine ⟨i, ?_, _, _, hsplit, by simp [hkv]; omega, hheld, hnotlt, fun hord => ?_⟩
    · rw [hthread]
      unfold enc
      rw [index_of]
    · exact hnotlt (hord i _ requested _ hsplit held hheld)

end Verdicts

end Minerva.Verification.KripkeLocks

/-- info: 'Minerva.Verification.KripkeLocks.opOf_lock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.opOf_lock

/-- info: 'Minerva.Verification.KripkeLocks.heldAfter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.heldAfter_iff

/-- info: 'Minerva.Verification.KripkeLocks.drop_map_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.drop_map_cons

/-- info: 'Minerva.Verification.KripkeLocks.enc_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.enc_val

/-- info: 'Minerva.Verification.KripkeLocks.holderOf_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.holderOf_eq_some

/-- info: 'Minerva.Verification.KripkeLocks.program_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.program_eq

/-- info: 'Minerva.Verification.KripkeLocks.decode_program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.decode_program

/-- info: 'Minerva.Verification.KripkeLocks.moves_fire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.moves_fire

/-- info: 'Minerva.Verification.KripkeLocks.fire_moves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.fire_moves

/-- info: 'Minerva.Verification.KripkeLocks.Moves.wellShaped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.Moves.wellShaped

/-- info: 'Minerva.Verification.KripkeLocks.holderOf_held' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.holderOf_held

/-- info: 'Minerva.Verification.KripkeLocks.decode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.decode_injective

/-- info: 'Minerva.Verification.KripkeLocks.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.step_iff

/-- info: 'Minerva.Verification.KripkeLocks.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.bisimulation

/-- info: 'Minerva.Verification.KripkeLocks.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.final_iff

/-- info: 'Minerva.Verification.KripkeLocks.root_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.root_encodes

/-- info: 'Minerva.Verification.KripkeLocks.designated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.designated

/-- info: 'Minerva.Verification.KripkeLocks.built_of_new' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.built_of_new

/-- info: 'Minerva.Verification.KripkeLocks.complete_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.complete_deadlockFree

/-- info: 'Minerva.Verification.KripkeLocks.validate_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.validate_wf

/-- info: 'Minerva.Verification.KripkeLocks.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.balanced_iff

/-- info: 'Minerva.Verification.KripkeLocks.stuck_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.stuck_reachable

/-- info: 'Minerva.Verification.KripkeLocks.ordered_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.ordered_of_check

/-- info: 'Minerva.Verification.KripkeLocks.ordered_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.ordered_deadlockFree

/-- info: 'Minerva.Verification.KripkeLocks.order_refusal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocks.order_refusal_sound
