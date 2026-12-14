/- Allocation as a schedule command at generated code.
   `FrameSchedule.exec` threads a fixed set of claims that hold a handle from entry, and
   `Accounting.exec_slots` shows that it allocates nothing. This module adds allocation as a
   command. A claim holds `none` before its allocation. The command `allocate` on an empty
   claim calls the generated `Store.allocate`, gives the claim the new handle, and appends one
   ghost keyed block at the new key. The block has no events, because allocation appends
   nothing to the trace (`allocate_ok`). Every other command runs the `FrameSchedule.step` of
   the claim; a command that the claim cannot take changes nothing.
   Lifting. A schedule without allocation runs as before, with the same replies, log and
   store (`aexec_lift`).
   Accounting. From a live entry, every accepted schedule puts each key that is live at entry,
   and each key that the schedule allocated, in the class `classOf` of its log projection and
   the returned keys (`aexec_accounting`). The allocated keys are exactly the new slots, and
   each belongs to the claim that allocated it (`aexec_minted`). No allocated key is abandoned
   (`aexec_minted_not_abandoned`), and no claimed key is abandoned (`aexec_no_abandon`).
   Exchange. An allocation and a command on another claim at an old slot commute exactly: the
   exchanged order is accepted with the same replies, holdings and final store. The
   proof uses the agreement of an allocation with every old slot (`allocation_agree`, the fact
   behind `Allocation.view_existing`) and the locality of the command (`alloc_cmd_comm`,
   `cmd_alloc_comm`, `aexec_swap_alloc`). Two allocations commute only up to a permutation of
   the two new slots: the claims exchange their keys, the stores agree after the exchange of
   the two slots, and the final holdings always differ (`allocate_pair`,
   `allocate_pair_perm`, `allocate_pair_not_exchange`, `allocate_pair_pin`). -/
import Minerva.Verification.Desc.Accounting

open Aeneas Aeneas.Std Result ControlFlow WP
open affectio
open Desc

namespace Minerva.Verification.Desc.AllocationSchedule

open Desc.FrameSchedule Desc.Accounting

/-! ## The generated allocation -/

/-- Inversion of an accepted generated allocation: it is an `Allocation`. -/
theorem allocate_ok {store after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (h : desc.Store.allocate store allowance = ok (handle, after)) :
    Allocation store after allowance handle := by
  simp only [desc.Store.allocate, desc.State.fresh, bind_tc_ok] at h
  cases hr : alloc.vec.Vec.push store.resources
      (freshState (alloc.vec.Vec.len store.resources) allowance) with
  | ok v =>
    cases hl : alloc.vec.Vec.push store.leases 0#u64 with
    | ok w =>
      have hr' := push_ok hr
      have hl' := push_ok hl
      simp only [freshState] at hr hr'
      rw [hr, bind_tc_ok, hl, bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simpa [freshState] using hr', hl', rfl, rfl⟩
    | fail _ =>
      simp only [freshState] at hr
      rw [hr, bind_tc_ok, hl] at h; cases h
    | div =>
      simp only [freshState] at hr
      rw [hr, bind_tc_ok, hl] at h; cases h
  | fail _ =>
    simp only [freshState] at hr
    rw [hr] at h; cases h
  | div =>
    simp only [freshState] at hr
    rw [hr] at h; cases h

/-- An accepted allocation had room for one more slot. -/
theorem allocation_room {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (ha : Allocation before after allowance handle) :
    before.resources.val.length < Usize.max := by
  have := after.resources.property
  rw [ha.resources] at this
  simp only [List.length_append, List.length_singleton] at this
  omega

/-- The allocated key is the old slot count. -/
theorem allocation_key_val {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (ha : Allocation before after allowance handle) :
    handle.key.val = before.resources.val.length := by
  rw [ha.handle_eq]
  rfl

/-- Allocation agrees with the old store at every old slot. -/
theorem allocation_agree {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (ha : Allocation before after allowance handle) (hwf : Wf before) {key : Std.Usize}
    (hk : key.val < before.resources.val.length) : Agree before after key := by
  have hl : key.val < before.leases.val.length := by rw [hwf]; exact hk
  exact ⟨ha.identity, by rw [ha.resources, List.getElem?_append_left hk],
    by rw [ha.leases, List.getElem?_append_left hl]⟩

/-- The slot count after an allocation. -/
theorem allocation_length {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (ha : Allocation before after allowance handle) :
    after.resources.val.length = before.resources.val.length + 1 := by
  simp [ha.resources]

/-- The new slot is live. -/
theorem allocation_live {before after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (ha : Allocation before after allowance handle) : liveAt after handle.key = true := by
  simp [liveAt, ha.resources, allocation_key_val ha, freshState]

/-! ## Allocating schedules -/

/-- A command of an allocating schedule. -/
inductive ACommand where
  | cmd (command : Command)
  | allocate (allowance : Std.U64)

/-- The reply of one command; `mismatch` marks a command the claim cannot take. -/
inductive AReply where
  | cmd (reply : Reply)
  | allocate (handle : desc.Handle)
  | mismatch

/-- One command on one claim. An empty claim takes `allocate` only; a holding claim takes
every `FrameSchedule` command and refuses a second allocation. -/
def astep : ACommand → Option Holding → desc.Store →
    Result ((AReply × Option Holding) × desc.Store)
  | .cmd command, some holding, store => do
    let ((r, holding'), after) ← step command holding store
    ok ((.cmd r, some holding'), after)
  | .allocate allowance, none, store => do
    let (handle, after) ← desc.Store.allocate store allowance
    ok ((.allocate handle, some (.handle handle)), after)
  | _, claim, store => ok ((.mismatch, claim), store)

theorem astep_cmd {command : Command} {x x' : Holding} {reply : Reply} {store after : desc.Store}
    (h : step command x store = ok ((reply, x'), after)) :
    astep (.cmd command) (some x) store = ok ((.cmd reply, some x'), after) := by
  simp only [astep, h, bind_tc_ok]; rfl

theorem astep_alloc {allowance : Std.U64} {handle : desc.Handle} {store after : desc.Store}
    (h : desc.Store.allocate store allowance = ok (handle, after)) :
    astep (.allocate allowance) none store =
      ok ((.allocate handle, some (.handle handle)), after) := by
  simp only [astep, h, bind_tc_ok]; rfl

/-- The ghost keyed block of one command: the slot of the claim before the command, or the
allocated slot, with the appended events. A command on an empty claim that is not an
allocation names no slot and appends no block. -/
def blockOf : Option Holding → Option Holding → List desc.Event → List Block
  | some holding, _, events => [(holding.key, events)]
  | none, some holding, events => [(holding.key, events)]
  | none, none, _ => []

/-- An allocating schedule. -/
abbrev ASchedule (n : ℕ) := List (Fin n × ACommand)

/-- Execute an allocating schedule, threading each claim. -/
def aexec {n : ℕ} : ASchedule n → (Fin n → Option Holding) → desc.Store →
    Result ((List (Fin n × AReply) × List Block × (Fin n → Option Holding)) × desc.Store)
  | [], claims, store => ok (([], [], claims), store)
  | (i, command) :: rest, claims, store =>
    astep command (claims i) store >>= fun first =>
    aexec rest (Function.update claims i first.1.2) first.2 >>= fun later =>
    ok (((i, first.1.1) :: later.1.1,
      blockOf (claims i) first.1.2 (appended store first.2) ++ later.1.2.1, later.1.2.2), later.2)

theorem aexec_cons_ok {n : ℕ} {i : Fin n} {command : ACommand} {rest : ASchedule n}
    {claims final : Fin n → Option Holding} {store after : desc.Store}
    {replies : List (Fin n × AReply)} {log : List Block}
    (h : aexec ((i, command) :: rest) claims store = ok ((replies, log, final), after)) :
    ∃ reply claim middle replies' log',
      astep command (claims i) store = ok ((reply, claim), middle) ∧
      aexec rest (Function.update claims i claim) middle = ok ((replies', log', final), after) ∧
      replies = (i, reply) :: replies' ∧
      log = blockOf (claims i) claim (appended store middle) ++ log' := by
  simp only [aexec] at h
  cases hs : astep command (claims i) store with
  | ok p =>
    obtain ⟨⟨reply, claim⟩, middle⟩ := p
    rw [hs] at h
    simp only [bind_tc_ok] at h
    cases he : aexec rest (Function.update claims i claim) middle with
    | ok q =>
      obtain ⟨⟨replies', log', final'⟩, after'⟩ := q
      rw [he] at h
      simp only [bind_tc_ok, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
      exact ⟨reply, claim, middle, replies', log', rfl, he, rfl, rfl⟩
    | fail _ => rw [he] at h; cases h
    | div => rw [he] at h; cases h
  | fail _ => rw [hs] at h; cases h
  | div => rw [hs] at h; cases h

theorem aexec_cons_of {n : ℕ} {i : Fin n} {command : ACommand} {rest : ASchedule n}
    {claims final : Fin n → Option Holding} {store middle after : desc.Store} {reply : AReply}
    {claim : Option Holding} {replies : List (Fin n × AReply)} {log : List Block}
    (h1 : astep command (claims i) store = ok ((reply, claim), middle))
    (h2 : aexec rest (Function.update claims i claim) middle = ok ((replies, log, final), after)) :
    aexec ((i, command) :: rest) claims store =
      ok (((i, reply) :: replies,
        blockOf (claims i) claim (appended store middle) ++ log, final), after) := by
  simp only [aexec, h1, h2, bind_tc_ok]

/-! ## Lifting schedules without allocation -/

/-- A `FrameSchedule` schedule as an allocating schedule. -/
def lift {n : ℕ} (s : Schedule n) : ASchedule n := s.map fun x => (x.1, .cmd x.2)

theorem update_some {n : ℕ} (holdings : Fin n → Holding) (i : Fin n) (holding : Holding) :
    Function.update (fun j => some (holdings j)) i (some holding) =
      fun j => some (Function.update holdings i holding j) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- A schedule without allocation runs unchanged: the same replies, keyed log, holdings and
store. -/
theorem aexec_lift {n : ℕ} :
    ∀ (s : Schedule n) (holdings final : Fin n → Holding) (store after : desc.Store)
      (replies : List (Fin n × Reply)) (log : List Block),
      exec s holdings store = ok ((replies, log, final), after) →
      aexec (lift s) (fun i => some (holdings i)) store =
        ok ((replies.map (fun x => (x.1, AReply.cmd x.2)), log, fun i => some (final i)), after)
  | [], _, _, _, _, _, _, h => by
    simp only [exec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    rfl
  | (i, command) :: rest, holdings, final, store, after, replies, log, h => by
    obtain ⟨reply, holding, middle, replies', log', h1, h2, rfl, rfl⟩ := exec_cons_ok h
    have ih := aexec_lift rest _ final middle after replies' log' h2
    rw [← update_some] at ih
    have h1' : astep (.cmd command) ((fun j => some (holdings j)) i) store =
        ok ((.cmd reply, some holding), middle) := astep_cmd h1
    rw [lift, List.map_cons, ← lift, aexec_cons_of h1' ih]
    rfl

/-! ## Keyed log arithmetic -/

/-- A block without events changes no key's events. -/
theorem keyEvents_empty (log : List Block) (k key : Std.Usize) :
    keyEvents (log ++ [(k, [])]) key = keyEvents log key := by
  by_cases h : k = key
  · subst h; rw [keyEvents_self, List.append_nil]
  · exact keyEvents_ne log [] h

/-- The returned holdings of a final claim map. -/
def returned {n : ℕ} (claims : Fin n → Option Holding) : List Holding :=
  (List.ofFn claims).filterMap id

theorem mem_returned {n : ℕ} {claims : Fin n → Option Holding} {x : Holding} :
    x ∈ returned claims ↔ ∃ i, claims i = some x := by
  simp [returned, List.mem_filterMap, List.mem_ofFn]

theorem mem_returned_keys {n : ℕ} {claims : Fin n → Option Holding} {key : Std.Usize} :
    key ∈ (returned claims).map Holding.key ↔ ∃ i x, claims i = some x ∧ x.key = key := by
  simp only [List.mem_map, mem_returned]
  constructor
  · rintro ⟨x, ⟨i, hi⟩, hk⟩; exact ⟨i, x, hi, hk⟩
  · rintro ⟨i, x, hi, hk⟩; exact ⟨x, ⟨i, hi⟩, hk⟩

/-! ## Entry and invariant -/

/-- Schedule entry: claimed slots are distinct, and each holding views a live current lease.
Empty claims wait for an allocation. -/
structure AStart {n : ℕ} (store : desc.Store) (claims : Fin n → Option Holding) : Prop where
  wf : Wf store
  injective : ∀ i j x y, claims i = some x → claims j = some y → x.key = y.key → i = j
  live : ∀ i x, claims i = some x → ∃ state, desc.Store.view store (token x) = ok (.Ok state)

/-- A `FrameSchedule` entry, followed by `m` empty claims, is an allocating entry. -/
theorem AStart.of_start {n m : ℕ} {store : desc.Store} {holdings : Fin n → Holding}
    (hs : Start store holdings) :
    AStart store fun i : Fin (n + m) =>
      if h : i.val < n then some (holdings ⟨i.val, h⟩) else none := by
  refine ⟨hs.wf, fun i j x y hi hj hk => ?_, fun i x hi => ?_⟩
  · by_cases hi' : i.val < n
    · by_cases hj' : j.val < n
      · rw [dif_pos hi', Option.some.injEq] at hi
        rw [dif_pos hj', Option.some.injEq] at hj
        subst hi hj
        exact Fin.ext (by simpa using congrArg Fin.val (hs.injective hk))
      · simp [hj'] at hj
    · simp [hi'] at hi
  · by_cases hi' : i.val < n
    · rw [dif_pos hi', Option.some.injEq] at hi
      subst hi
      exact hs.live _
    · simp [hi'] at hi

/-- The invariant of an allocating schedule prefix. Claims never empty again, keep their
slots, and stay distinct; each holding claim is tracked at its slot; an unclaimed old slot is
unchanged and has no events; every new slot is claimed; no event names a slot past the end. -/
structure AInv {n : ℕ} (start : desc.Store) (initial : Fin n → Option Holding)
    (store : desc.Store) (log : List Block) (claims : Fin n → Option Holding) : Prop where
  wf : Wf store
  grow : start.resources.val.length ≤ store.resources.val.length
  entry : ∀ i x, initial i = some x → ∃ y, claims i = some y ∧ y.key = x.key
  minted_key : ∀ i x, initial i = none → claims i = some x →
    start.resources.val.length ≤ x.key.val
  bound : ∀ i x, claims i = some x → x.key.val < store.resources.val.length
  injective : ∀ i j x y, claims i = some x → claims j = some y → x.key = y.key → i = j
  tracked : ∀ i x, claims i = some x → Tracked store log x x.key
  frame : ∀ key, (∀ i x, claims i = some x → x.key ≠ key) →
    key.val < start.resources.val.length →
    store.resources.val[key.val]? = start.resources.val[key.val]? ∧ keyEvents log key = []
  minted : ∀ key, start.resources.val.length ≤ key.val →
    key.val < store.resources.val.length → ∃ i x, claims i = some x ∧ x.key = key
  fresh : ∀ key, store.resources.val.length ≤ key.val → keyEvents log key = []

theorem slot_bound {store : desc.Store} {x : Holding} {state : desc.State} (hwf : Wf store)
    (hv : desc.Store.view store (token x) = ok (.Ok state)) :
    x.key.val < store.resources.val.length := by
  rw [← token_key]
  exact (view_ok hwf hv).1.slot_lt hwf

theorem AInv.start {n : ℕ} {store : desc.Store} {claims : Fin n → Option Holding}
    (h : AStart store claims) : AInv store claims store [] claims := by
  refine ⟨h.wf, le_rfl, fun i x hi => ⟨x, hi, rfl⟩, fun i x hi hx => by simp [hi] at hx,
    fun i x hi => ?_, h.injective, fun i x hi => ?_, fun _ _ _ => ⟨rfl, rfl⟩,
    fun key h1 h2 => absurd h2 (by omega), fun _ _ => rfl⟩
  · obtain ⟨_, hv⟩ := h.live i x hi
    exact slot_bound h.wf hv
  · exact .inl ⟨h.live i x hi, by simp [keyEvents, project], by simp [keyEvents, project]⟩

/-- A block without events at a store that did not change keeps the invariant. -/
theorem AInv.empty {n : ℕ} {start store : desc.Store} {initial claims : Fin n → Option Holding}
    {log : List Block} (k : Std.Usize) (h : AInv start initial store log claims) :
    AInv start initial store (log ++ [(k, [])]) claims := by
  have he : keyEvents (log ++ [(k, [])]) = keyEvents log := funext (keyEvents_empty log k)
  refine ⟨h.wf, h.grow, h.entry, h.minted_key, h.bound, h.injective, fun i x hi => ?_,
    fun key h1 h2 => ?_, h.minted, fun key hk => ?_⟩
  · have := h.tracked i x hi
    simp only [Tracked, Closes, Faults, he] at this ⊢
    exact this
  · rw [he]; exact h.frame key h1 h2
  · rw [he]; exact h.fresh key hk

/-- A command on a holding claim keeps the invariant. -/
theorem cmd_inv {n : ℕ} {start store after : desc.Store}
    {initial claims : Fin n → Option Holding}
    {log : List Block} {i : Fin n} {command : Command} {x x' : Holding} {reply : Reply}
    (hinv : AInv start initial store log claims) (hi : claims i = some x)
    (h : step command x store = ok ((reply, x'), after)) :
    AInv start initial after (log ++ [(x.key, appended store after)])
      (Function.update claims i (some x')) := by
  obtain ⟨δ, hδk, hδ, -⟩ := step_local command x store _ _ hinv.wf h
  have hwf' := hδ.wf hinv.wf
  have hk' : x'.key = x.key := step_key hinv.wf h
  have hlen : after.resources.val.length = store.resources.val.length := by
    rw [hδ.resources, setOpt_length]
  -- every other claim names another slot
  have hother : ∀ j y, j ≠ i → claims j = some y → y.key ≠ x.key :=
    fun j y hj hy e => hj (hinv.injective j i y x hy hi e)
  have hupd : ∀ j y, Function.update claims i (some x') j = some y →
      (j = i ∧ y = x') ∨ (j ≠ i ∧ claims j = some y) := by
    intro j y hy
    by_cases hj : j = i
    · subst hj; simp at hy; exact .inl ⟨rfl, hy.symm⟩
    · rw [Function.update_of_ne hj] at hy; exact .inr ⟨hj, hy⟩
  refine ⟨hwf', by rw [hlen]; exact hinv.grow, fun j y hy => ?_, fun j y hj hy => ?_,
    fun j y hy => ?_, fun j j' y y' hy hy' hk => ?_, fun j y hy => ?_, fun key hkey hlt => ?_,
    fun key h1 h2 => ?_, fun key hk => ?_⟩
  · obtain ⟨z, hz, hzk⟩ := hinv.entry j y hy
    by_cases hj : j = i
    · subst hj
      rw [hi] at hz; cases hz
      exact ⟨x', by simp, hk'.trans hzk⟩
    · exact ⟨z, by rw [Function.update_of_ne hj]; exact hz, hzk⟩
  · rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨-, hy'⟩
    · rw [hk']; exact hinv.minted_key j x hj hi
    · exact hinv.minted_key j y hj hy'
  · rw [hlen]
    rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨-, hy'⟩
    · rw [hk']; exact hinv.bound j x hi
    · exact hinv.bound j y hy'
  · rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨hj, hy1⟩ <;>
      rcases hupd j' y' hy' with ⟨rfl, rfl⟩ | ⟨hj', hy2⟩
    · rfl
    · exact absurd (hk.symm.trans hk') (hother j' y' hj' hy2)
    · exact absurd (hk.trans hk') (hother j y hj hy1)
    · exact hinv.injective j j' y y' hy1 hy2 hk
  · rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨hj, hy'⟩
    · rw [hk']
      exact step_tracked hinv.wf (hinv.tracked j x hi) h
    · have hne := hother j y hj hy'
      exact (hinv.tracked j y hy').transport hinv.wf hwf'
        (hδ.agree (by rw [hδk]; exact usize_val_ne (Ne.symm hne))) rfl
        (keyEvents_ne _ _ (Ne.symm hne))
  · have hne : x.key ≠ key := by
      intro e
      exact hkey i x' (by simp) (hk'.trans e)
    have hfr : ∀ j y, claims j = some y → y.key ≠ key := by
      intro j y hy
      by_cases hj : j = i
      · subst hj; rw [hi] at hy; cases hy; exact hne
      · exact hkey j y (by rw [Function.update_of_ne hj]; exact hy)
    obtain ⟨hr, he⟩ := hinv.frame key hfr hlt
    refine ⟨?_, by rw [keyEvents_ne _ _ hne, he]⟩
    rw [← hr]
    exact (hδ.agree (by rw [hδk]; exact usize_val_ne hne)).resource
  · rw [hlen] at h2
    obtain ⟨j, y, hy, hyk⟩ := hinv.minted key h1 h2
    by_cases hj : j = i
    · subst hj; rw [hi] at hy; cases hy
      exact ⟨j, x', by simp, hk'.trans hyk⟩
    · exact ⟨j, y, by rw [Function.update_of_ne hj]; exact hy, hyk⟩
  · rw [hlen] at hk
    have hne : x.key ≠ key := by
      intro e
      have := hinv.bound i x hi
      rw [e] at this
      omega
    rw [keyEvents_ne _ _ hne]
    exact hinv.fresh key hk

/-- An allocation on an empty claim keeps the invariant. -/
theorem alloc_inv {n : ℕ} {start store after : desc.Store}
    {initial claims : Fin n → Option Holding} {log : List Block} {i : Fin n}
    {allowance : Std.U64} {handle : desc.Handle}
    (hinv : AInv start initial store log claims) (hi : claims i = none)
    (ha : Allocation store after allowance handle) :
    AInv start initial after (log ++ [(handle.key, [])])
      (Function.update claims i (some (.handle handle))) := by
  have hwf' := ha.wf hinv.wf
  have hkv := allocation_key_val ha
  have hlen := allocation_length ha
  have he : keyEvents (log ++ [(handle.key, [])]) = keyEvents log :=
    funext (keyEvents_empty log handle.key)
  have hupd : ∀ j y, Function.update claims i (some (.handle handle)) j = some y →
      (j = i ∧ y = .handle handle) ∨ (j ≠ i ∧ claims j = some y) := by
    intro j y hy
    by_cases hj : j = i
    · subst hj; simp at hy; exact .inl ⟨rfl, hy.symm⟩
    · rw [Function.update_of_ne hj] at hy; exact .inr ⟨hj, hy⟩
  have hhk : (Holding.handle handle).key = handle.key := rfl
  refine ⟨hwf', by rw [hlen]; exact Nat.le_succ_of_le hinv.grow, fun j y hy => ?_,
    fun j y hj hy => ?_, fun j y hy => ?_, fun j j' y y' hy hy' hk => ?_, fun j y hy => ?_,
    fun key hkey hlt => ?_, fun key h1 h2 => ?_, fun key hk => ?_⟩
  · obtain ⟨z, hz, hzk⟩ := hinv.entry j y hy
    have hj : j ≠ i := by rintro rfl; rw [hi] at hz; cases hz
    exact ⟨z, by rw [Function.update_of_ne hj]; exact hz, hzk⟩
  · rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨-, hy'⟩
    · rw [hhk, hkv]; exact hinv.grow
    · exact hinv.minted_key j y hj hy'
  · rw [hlen]
    rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨-, hy'⟩
    · rw [hhk, hkv]; omega
    · have := hinv.bound j y hy'; omega
  · rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨hj, hy1⟩ <;>
      rcases hupd j' y' hy' with ⟨rfl, rfl⟩ | ⟨hj', hy2⟩
    · rfl
    · have := hinv.bound j' y' hy2
      rw [← hk, hhk, hkv] at this; omega
    · have := hinv.bound j y hy1
      rw [hk, hhk, hkv] at this; omega
    · exact hinv.injective j j' y y' hy1 hy2 hk
  · simp only [Tracked, Closes, Faults, he]
    rcases hupd j y hy with ⟨rfl, rfl⟩ | ⟨hj, hy'⟩
    · have hf := hinv.fresh handle.key (by rw [hkv])
      exact .inl ⟨⟨_, ha.view hinv.wf⟩, by rw [hhk, hf]; simp, by rw [hhk, hf]; simp⟩
    · have hb := hinv.bound j y hy'
      have ht := (hinv.tracked j y hy').transport hinv.wf hwf' (allocation_agree ha hinv.wf hb) rfl
        (log' := log) rfl
      simpa only [Tracked, Closes, Faults] using ht
  · have hfr : ∀ j y, claims j = some y → y.key ≠ key := by
      intro j y hy
      have hj : j ≠ i := by rintro rfl; rw [hi] at hy; cases hy
      exact hkey j y (by rw [Function.update_of_ne hj]; exact hy)
    obtain ⟨hr, hev⟩ := hinv.frame key hfr hlt
    have hk : key.val < store.resources.val.length := by have := hinv.grow; omega
    refine ⟨?_, by rw [he]; exact hev⟩
    rw [← hr]
    exact (allocation_agree ha hinv.wf hk).resource
  · rw [hlen] at h2
    by_cases hk : key.val < store.resources.val.length
    · obtain ⟨j, y, hy, hyk⟩ := hinv.minted key h1 hk
      have hj : j ≠ i := by rintro rfl; rw [hi] at hy; cases hy
      exact ⟨j, y, by rw [Function.update_of_ne hj]; exact hy, hyk⟩
    · refine ⟨i, .handle handle, by simp, ?_⟩
      apply UScalar.eq_of_val_eq
      rw [hhk, hkv]; omega
  · rw [he]
    exact hinv.fresh key (by rw [hlen] at hk; omega)

/-- One accepted command keeps the invariant. -/
theorem astep_inv {n : ℕ} {start store after : desc.Store}
    {initial claims : Fin n → Option Holding} {log : List Block} {i : Fin n}
    {command : ACommand} {reply : AReply} {claim : Option Holding}
    (hinv : AInv start initial store log claims)
    (h : astep command (claims i) store = ok ((reply, claim), after)) :
    AInv start initial after (log ++ blockOf (claims i) claim (appended store after))
      (Function.update claims i claim) := by
  cases command with
  | cmd command =>
    cases hc : claims i with
    | none =>
      rw [hc] at h
      simp only [astep, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      rw [Function.update_eq_self_iff.2 hc.symm]
      simpa [blockOf] using hinv
    | some x =>
      rw [hc] at h
      simp only [astep] at h
      obtain ⟨⟨r, x'⟩, hr, he⟩ := post_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj he
      exact cmd_inv hinv hc hr
  | allocate allowance =>
    cases hc : claims i with
    | none =>
      rw [hc] at h
      simp only [astep] at h
      obtain ⟨handle, hr, he⟩ := post_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj he
      have ha := allocate_ok hr
      have hap : appended store after = [] := appended_eq (by rw [ha.trace, List.append_nil])
      simp only [blockOf, hap]
      exact alloc_inv hinv hc ha
    | some x =>
      rw [hc] at h
      simp only [astep, Result.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      rw [← hc, Function.update_eq_self_iff.2 rfl, hc]
      simp only [blockOf, appended_self]
      exact hinv.empty x.key

/-- Every accepted allocating schedule keeps the invariant. -/
theorem aexec_inv {n : ℕ} {start : desc.Store} {initial : Fin n → Option Holding} :
    ∀ (s : ASchedule n) (claims final : Fin n → Option Holding) (store after : desc.Store)
      (log log' : List Block) (replies : List (Fin n × AReply)),
      AInv start initial store log claims →
      aexec s claims store = ok ((replies, log', final), after) →
      AInv start initial after (log ++ log') final
  | [], _, _, _, _, _, _, _, hinv, h => by
    simp only [aexec, Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨-, rfl, rfl⟩, rfl⟩ := h
    simpa using hinv
  | (i, command) :: rest, claims, final, store, after, log, log', replies, hinv, h => by
    obtain ⟨reply, claim, middle, replies', log'', h1, h2, -, rfl⟩ := aexec_cons_ok h
    have := aexec_inv rest _ final middle after _ log'' replies' (astep_inv hinv h1) h2
    simpa using this

/-! ## Accounting with allocation -/

/-- The invariant fixes the class of every key live at entry and of every new slot. -/
theorem AInv.disposed {n : ℕ} {start store : desc.Store}
    {initial claims : Fin n → Option Holding}
    {log : List Block} (hinv : AInv start initial store log claims) {key : Std.Usize}
    (hdom : liveAt start key = true ∨
      (start.resources.val.length ≤ key.val ∧ key.val < store.resources.val.length)) :
    Disposed store log (returned claims) key
      (classOf log ((returned claims).map Holding.key) key) := by
  by_cases hk : ∃ i x, claims i = some x ∧ x.key = key
  · obtain ⟨i, x, hi, rfl⟩ := hk
    have hmem : x.key ∈ (returned claims).map Holding.key :=
      mem_returned_keys.2 ⟨i, x, hi, rfl⟩
    rcases hinv.tracked i x hi with
      ⟨⟨state, hv⟩, hc, hf⟩ | ⟨hl, hc, hf⟩ | ⟨hl, hn, hf, hc⟩
    · rw [classOf_held hc hf hmem]
      have hl := liveAt_of_view hinv.wf hv
      rw [token_key] at hl
      exact ⟨hl, x, mem_returned.2 ⟨i, hi⟩, rfl, (view_ok hinv.wf hv).1⟩
    · rw [classOf_closed hc]
      exact ⟨hl, hc⟩
    · rw [classOf_stranded hc hf]
      refine ⟨hl, ?_, hf⟩
      rintro ⟨y, hy, hyk, hcur⟩
      obtain ⟨j, hj⟩ := mem_returned.1 hy
      have hji : j = i := hinv.injective j i y x hj hi hyk
      subst hji
      rw [hi] at hj; cases hj
      exact hn hcur
  · have hk' : ∀ i x, claims i = some x → x.key ≠ key := fun i x hi e => hk ⟨i, x, hi, e⟩
    have hlt : key.val < start.resources.val.length := by
      rcases hdom with hl | ⟨h1, h2⟩
      · by_contra hge
        simp only [liveAt] at hl
        rw [List.getElem?_eq_none (by omega)] at hl
        cases hl
      · exact absurd (hinv.minted key h1 h2) hk
    have hlive : liveAt start key = true := by
      rcases hdom with hl | ⟨h1, -⟩
      · exact hl
      · omega
    obtain ⟨hr, he⟩ := hinv.frame key hk' hlt
    have hmem : key ∉ (returned claims).map Holding.key := fun hm => hk (mem_returned_keys.1 hm)
    have hno : ¬ Closes log key ∧ ¬ Faults log key := by simp [Closes, Faults, he]
    rw [classOf_abandoned.2 ⟨hno.1, hno.2, hmem⟩]
    refine ⟨by simpa only [liveAt, hr] using hlive, ?_, hno.2⟩
    rintro ⟨x, hx, hxk, -⟩
    exact hmem (List.mem_map.2 ⟨x, hx, hxk⟩)

/-- Accounting with allocation: after an accepted allocating schedule from a live entry,
every key live at entry and every allocated slot is in exactly one class, the class `classOf`
reads from its log projection and the returned keys. -/
theorem aexec_accounting {n : ℕ} {s : ASchedule n} {initial final : Fin n → Option Holding}
    {start after : desc.Store} {replies : List (Fin n × AReply)} {log : List Block}
    (hs : AStart start initial) (h : aexec s initial start = ok ((replies, log, final), after))
    {key : Std.Usize}
    (hdom : liveAt start key = true ∨
      (start.resources.val.length ≤ key.val ∧ key.val < after.resources.val.length)) :
    Disposed after log (returned final) key (classOf log ((returned final).map Holding.key) key) ∧
      ∀ d, Disposed after log (returned final) key d →
        d = classOf log ((returned final).map Holding.key) key := by
  have hinv := aexec_inv s initial final start after [] log replies (AInv.start hs) h
  simp only [List.nil_append] at hinv
  have hd := hinv.disposed hdom
  exact ⟨hd, fun d hd' => disposed_unique hd' hd⟩

/-- The allocated keys are exactly the new slots, each held by the claim that was empty at
entry and allocated it. -/
theorem aexec_minted {n : ℕ} {s : ASchedule n} {initial final : Fin n → Option Holding}
    {start after : desc.Store} {replies : List (Fin n × AReply)} {log : List Block}
    (hs : AStart start initial) (h : aexec s initial start = ok ((replies, log, final), after))
    (key : Std.Usize) :
    (start.resources.val.length ≤ key.val ∧ key.val < after.resources.val.length) ↔
      ∃ i x, initial i = none ∧ final i = some x ∧ x.key = key := by
  have hinv := aexec_inv s initial final start after [] log replies (AInv.start hs) h
  simp only [List.nil_append] at hinv
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, x, hx, rfl⟩ := hinv.minted key h1 h2
    refine ⟨i, x, ?_, hx, rfl⟩
    cases hi : initial i with
    | none => rfl
    | some y =>
      obtain ⟨z, hz, hzk⟩ := hinv.entry i y hi
      rw [hx] at hz; cases hz
      obtain ⟨_, hv⟩ := hs.live i y hi
      have := slot_bound hs.wf hv
      rw [hzk] at h1
      omega
  · rintro ⟨i, x, hi, hx, rfl⟩
    exact ⟨hinv.minted_key i x hi hx, hinv.bound i x hx⟩

/-- No claimed key is abandoned: every key of a returned holding ends held, closed or
stranded. -/
theorem aexec_no_abandon {n : ℕ} {s : ASchedule n} {initial final : Fin n → Option Holding}
    {start after : desc.Store} {replies : List (Fin n × AReply)} {log : List Block}
    (hs : AStart start initial) (h : aexec s initial start = ok ((replies, log, final), after)) :
    NoAbandon after log (returned final) ((returned final).map Holding.key) := by
  have hinv := aexec_inv s initial final start after [] log replies (AInv.start hs) h
  simp only [List.nil_append] at hinv
  intro key hkey
  obtain ⟨i, x, hx, rfl⟩ := mem_returned_keys.1 hkey
  have hdom : liveAt start x.key = true ∨
      (start.resources.val.length ≤ x.key.val ∧ x.key.val < after.resources.val.length) := by
    cases hi : initial i with
    | none => exact .inr ⟨hinv.minted_key i x hi hx, hinv.bound i x hx⟩
    | some y =>
      obtain ⟨z, hz, hzk⟩ := hinv.entry i y hi
      rw [hx] at hz; cases hz
      obtain ⟨_, hv⟩ := hs.live i y hi
      have hl := liveAt_of_view hs.wf hv
      rw [token_key] at hl
      exact .inl (hzk ▸ hl)
  refine ⟨_, ?_, (aexec_accounting hs h hdom).1⟩
  exact fun e => (classOf_abandoned.1 e).2.2 hkey

/-- No allocated slot is abandoned. -/
theorem aexec_minted_not_abandoned {n : ℕ} {s : ASchedule n}
    {initial final : Fin n → Option Holding} {start after : desc.Store}
    {replies : List (Fin n × AReply)} {log : List Block}
    (hs : AStart start initial) (h : aexec s initial start = ok ((replies, log, final), after))
    {key : Std.Usize} (h1 : start.resources.val.length ≤ key.val)
    (h2 : key.val < after.resources.val.length) :
    ¬ Disposed after log (returned final) key .abandoned := by
  intro ha
  have hd := (aexec_accounting hs h (.inr ⟨h1, h2⟩)).2 _ ha
  obtain ⟨i, x, -, hx, rfl⟩ := (aexec_minted hs h key).1 ⟨h1, h2⟩
  exact (classOf_abandoned.1 hd.symm).2.2 (mem_returned_keys.2 ⟨i, x, hx, rfl⟩)

/-- The abandoned keys live at entry are exactly the unclaimed frame. -/
theorem aexec_abandoned_iff {n : ℕ} {s : ASchedule n} {initial final : Fin n → Option Holding}
    {start after : desc.Store} {replies : List (Fin n × AReply)} {log : List Block}
    (hs : AStart start initial) (h : aexec s initial start = ok ((replies, log, final), after))
    {key : Std.Usize} (hlive : liveAt start key = true) :
    Disposed after log (returned final) key .abandoned ↔
      ∀ i x, final i = some x → x.key ≠ key := by
  have hinv := aexec_inv s initial final start after [] log replies (AInv.start hs) h
  simp only [List.nil_append] at hinv
  obtain ⟨hd, hu⟩ := aexec_accounting hs h (.inl hlive)
  constructor
  · intro ha i x hx e
    exact (classOf_abandoned.1 (hu _ ha).symm).2.2 (mem_returned_keys.2 ⟨i, x, hx, e⟩)
  · intro hk
    have hlt : key.val < start.resources.val.length := by
      by_contra hge
      simp only [liveAt] at hlive
      rw [List.getElem?_eq_none (by omega)] at hlive
      cases hlive
    obtain ⟨-, he⟩ := hinv.frame key hk hlt
    have hmem : key ∉ (returned final).map Holding.key := by
      intro hm
      obtain ⟨i, x, hx, e⟩ := mem_returned_keys.1 hm
      exact hk i x hx e
    have hc : classOf log ((returned final).map Holding.key) key = .abandoned :=
      classOf_abandoned.2 ⟨by simp [Closes, he], by simp [Faults, he], hmem⟩
    exact hc ▸ hd

/-- The final slot count is the entry count plus the allocated slots, which grow only. -/
theorem aexec_grow {n : ℕ} {s : ASchedule n} {initial final : Fin n → Option Holding}
    {start after : desc.Store} {replies : List (Fin n × AReply)} {log : List Block}
    (hs : AStart start initial) (h : aexec s initial start = ok ((replies, log, final), after)) :
    start.resources.val.length ≤ after.resources.val.length :=
  (aexec_inv s initial final start after [] log replies (AInv.start hs) h).grow

/-! ## The allocate command and `Owns` -/

/-- The allocate command extends an ownership context, by `Owns.allocate`. -/
theorem allocate_owns {store : desc.Store} {frame : List Claim} (h : Owns store frame)
    (allowance : Std.U64) (hroom : store.resources.val.length < Usize.max) :
    ∃ handle store', astep (.allocate allowance) none store =
        ok ((.allocate handle, some (.handle handle)), store') ∧
      Owns store' ({ handle, state := freshState (alloc.vec.Vec.len store.resources) allowance } ::
        frame) ∧ resourceId handle ∉ footprint frame := by
  obtain ⟨handle, store', ha, ho, -, hn⟩ := h.allocate allowance hroom
  exact ⟨handle, store', astep_alloc ha, ho, hn⟩

/-! ## Exchange of an allocation with a command on another claim -/

theorem store_ext {a b : desc.Store} (hi : a.identity = b.identity)
    (hr : a.resources.val = b.resources.val) (hl : a.leases.val = b.leases.val)
    (ht : a.trace.val = b.trace.val) : a = b := by
  obtain ⟨ai, ⟨ar, _⟩, ⟨al, _⟩, ⟨at', _⟩⟩ := a
  obtain ⟨bi, ⟨br, _⟩, ⟨bl, _⟩, ⟨bt, _⟩⟩ := b
  simp only at hi hr hl ht
  subst hi hr hl ht
  rfl

/-- An optional write below the end of a vector commutes with an append. -/
theorem setOpt_append {α : Type} {v w : alloc.vec.Vec α} {key : Std.Usize}
    (x : Option α) (y : α)
    (hw : w.val = v.val ++ [y]) (hk : key.val < v.val.length) :
    (setOpt w key x).val = (setOpt v key x).val ++ [y] := by
  cases x with
  | none => exact hw
  | some z =>
    simp only [setOpt, vec_set_val, hw]
    exact List.set_append_left _ _ hk

/-- An allocation followed by an accepted command on a holding claim: the command first is
accepted with the same reply and holding, then the allocation with the same handle, and the
final stores are equal. -/
theorem alloc_cmd_comm {store s1 s2 : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    {command : Command} {x x' : Holding} {reply : Reply} (hwf : Wf store)
    (hx : x.key.val < store.resources.val.length)
    (h1 : desc.Store.allocate store allowance = ok (handle, s1))
    (h2 : step command x s1 = ok ((reply, x'), s2)) :
    ∃ s1', step command x store = ok ((reply, x'), s1') ∧
      desc.Store.allocate s1' allowance = ok (handle, s2) ∧
      appended store s1' = appended s1 s2 := by
  have ha := allocate_ok h1
  have hwf1 := ha.wf hwf
  obtain ⟨δ, hδk, hδ, ht⟩ := step_local command x s1 _ _ hwf1 h2
  have hag := allocation_agree ha hwf hx
  have hroom : store.trace.val.length + δ.events.length ≤ Usize.max := by
    have := s2.trace.property
    rw [hδ.trace, ha.trace] at this
    simpa using this
  obtain ⟨s1', h2', hδ'⟩ := ht store hwf
    ⟨hag.identity.symm, hag.resource.symm, hag.lease.symm⟩ hroom
  refine ⟨s1', h2', ?_, by rw [appended_eq hδ'.trace, appended_eq hδ.trace]⟩
  have hwf1' := hδ'.wf hwf
  have hlen : s1'.resources.val.length = store.resources.val.length := by
    rw [hδ'.resources, setOpt_length]
  obtain ⟨handle', s2', h3, ha'⟩ :=
    allocate_spec s1' allowance hwf1' (by rw [hlen]; exact allocation_room ha)
  rw [h3]
  have hkey : alloc.vec.Vec.len s1'.resources = alloc.vec.Vec.len store.resources :=
    UScalar.eq_of_val_eq (by simp only [alloc.vec.Vec.len_val]; exact hlen)
  have hh : handle' = handle := by
    rw [ha'.handle_eq, ha.handle_eq, hδ'.identity, hkey]
  have hxk : δ.key.val < store.resources.val.length := by rw [hδk]; exact hx
  have hxl : δ.key.val < store.leases.val.length := by rw [hwf]; exact hxk
  have hs : s2' = s2 := by
    refine store_ext ?_ ?_ ?_ ?_
    · rw [ha'.identity, hδ'.identity, hδ.identity, ha.identity]
    · rw [ha'.resources, hkey, hδ'.resources, hδ.resources, setOpt_append _ _ ha.resources hxk]
    · rw [ha'.leases, hδ'.leases, hδ.leases, setOpt_append _ _ ha.leases hxl]
    · rw [ha'.trace, hδ'.trace, hδ.trace, ha.trace]
  rw [hh, hs]

/-- A command on a holding claim followed by an allocation: the allocation first is accepted
with the same handle, then the command with the same reply and holding, and the final stores
are equal. -/
theorem cmd_alloc_comm {store s1 s2 : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    {command : Command} {x x' : Holding} {reply : Reply} (hwf : Wf store)
    (hx : x.key.val < store.resources.val.length)
    (h1 : step command x store = ok ((reply, x'), s1))
    (h2 : desc.Store.allocate s1 allowance = ok (handle, s2)) :
    ∃ s1', desc.Store.allocate store allowance = ok (handle, s1') ∧
      step command x s1' = ok ((reply, x'), s2) := by
  obtain ⟨δ, hδk, hδ, ht⟩ := step_local command x store _ _ hwf h1
  have hwf1 := hδ.wf hwf
  have ha := allocate_ok h2
  have hlen : s1.resources.val.length = store.resources.val.length := by
    rw [hδ.resources, setOpt_length]
  obtain ⟨handle', s1', h3, ha'⟩ :=
    allocate_spec store allowance hwf (by rw [← hlen]; exact allocation_room ha)
  have hkey : alloc.vec.Vec.len s1.resources = alloc.vec.Vec.len store.resources :=
    UScalar.eq_of_val_eq (by simp only [alloc.vec.Vec.len_val]; exact hlen)
  have hh : handle' = handle := by
    rw [ha'.handle_eq, ha.handle_eq, hδ.identity, hkey]
  subst hh
  refine ⟨s1', h3, ?_⟩
  have hag := allocation_agree ha' hwf hx
  have hroom : s1'.trace.val.length + δ.events.length ≤ Usize.max := by
    have := s2.trace.property
    rw [ha.trace, hδ.trace] at this
    rw [ha'.trace]
    simpa using this
  obtain ⟨s2', h4, hδ'⟩ := ht s1' (ha'.wf hwf) hag hroom
  rw [h4]
  have hxk : δ.key.val < store.resources.val.length := by rw [hδk]; exact hx
  have hxl : δ.key.val < store.leases.val.length := by rw [hwf]; exact hxk
  have hs : s2' = s2 := by
    refine store_ext ?_ ?_ ?_ ?_
    · rw [hδ'.identity, ha'.identity, ha.identity, hδ.identity]
    · rw [ha.resources, hkey, hδ.resources, hδ'.resources, setOpt_append _ _ ha'.resources hxk]
    · rw [ha.leases, hδ.leases, hδ'.leases, setOpt_append _ _ ha'.leases hxl]
    · rw [hδ'.trace, ha'.trace, ha.trace, hδ.trace]
  rw [hs]

/-- Schedule form of the exchange: an allocation on an empty claim followed by a command on
another holding claim at an old slot is accepted in the exchanged order, with exchanged
replies and blocks, the same final claims and the same final store. -/
theorem aexec_swap_alloc {n : ℕ} {i j : Fin n} (hij : i ≠ j) (allowance : Std.U64)
    (command : Command) (rest : ASchedule n) {claims final : Fin n → Option Holding}
    {store after : desc.Store} {replies : List (Fin n × AReply)} {log : List Block} {x : Holding}
    (hwf : Wf store) (hi : claims i = none) (hj : claims j = some x)
    (hx : x.key.val < store.resources.val.length)
    (h : aexec ((i, .allocate allowance) :: (j, .cmd command) :: rest) claims store =
      ok ((replies, log, final), after)) :
    ∃ replies' log',
      aexec ((j, .cmd command) :: (i, .allocate allowance) :: rest) claims store =
        ok ((replies', log', final), after) ∧ Swap replies replies' ∧ Swap log log' := by
  obtain ⟨ra, ca, m1, R1, L1, h1, h2, rfl, rfl⟩ := aexec_cons_ok h
  obtain ⟨rb, cb, m2, R2, L2, h3, h4, rfl, rfl⟩ := aexec_cons_ok h2
  rw [hi] at h1
  simp only [astep] at h1
  obtain ⟨handle, ha1, he1⟩ := post_ok h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he1
  rw [Function.update_of_ne (Ne.symm hij), hj] at h3
  simp only [astep] at h3
  obtain ⟨⟨r, x'⟩, hs3, he3⟩ := post_ok h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he3
  obtain ⟨m1', hs1', ha2', hev⟩ := alloc_cmd_comm hwf hx ha1 hs3
  have hA := allocate_ok ha1
  have hS := allocate_ok ha2'
  have hupd : Function.update (Function.update claims i (some (.handle handle))) j (some x') =
      Function.update (Function.update claims j (some x')) i (some (.handle handle)) :=
    Function.update_comm hij _ _ _
  rw [hupd] at h4
  have e1 : astep (.cmd command) (claims j) store = ok ((.cmd r, some x'), m1') := by
    rw [hj]; exact astep_cmd hs1'
  have e2 : astep (.allocate allowance) (Function.update claims j (some x') i) m1' =
      ok ((.allocate handle, some (.handle handle)), m2) := by
    rw [Function.update_of_ne hij, hi]; exact astep_alloc ha2'
  refine ⟨_, _, aexec_cons_of e1 (aexec_cons_of e2 h4), .swap [] R2 _ _ hij, ?_⟩
  rw [Function.update_of_ne (Ne.symm hij), hj, Function.update_of_ne hij, hi]
  have t1 : appended store m1 = [] := appended_eq (by rw [hA.trace, List.append_nil])
  have t2 : appended m1' m2 = [] := appended_eq (by rw [hS.trace, List.append_nil])
  rw [t1, t2, ← hev]
  have hne : handle.key ≠ x.key := by
    intro e
    have := allocation_key_val hA
    rw [e] at this
    omega
  exact .swap [] L2 (handle.key, []) (x.key, appended store m1') hne

/-! ## Two allocations commute only up to slot permutation -/

/-- One accepted allocation step on an empty claim, with its block. -/
theorem astep_allocate {store after : desc.Store} {allowance : Std.U64} {handle : desc.Handle}
    (h : desc.Store.allocate store allowance = ok (handle, after)) :
    astep (.allocate allowance) none store =
        ok ((.allocate handle, some (.handle handle)), after) ∧
      blockOf none (some (.handle handle)) (appended store after) = [(handle.key, [])] := by
  refine ⟨astep_alloc h, ?_⟩
  have ha := allocate_ok h
  simp only [blockOf, appended_eq (by rw [ha.trace, List.append_nil] :
    after.trace.val = store.trace.val ++ []), Holding.key]

/-- Two allocations on distinct empty claims, in both orders. Each order is accepted, and
each claim receives the slot of its position in the order. -/
theorem allocate_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : Std.U64)
    {claims : Fin n → Option Holding} {store : desc.Store} (hwf : Wf store)
    (hroom : store.resources.val.length + 1 < Usize.max) (hi : claims i = none)
    (hj : claims j = none) :
    ∃ (ha hb ha' hb' : desc.Handle) (m m' ab ba : desc.Store),
      aexec [(i, .allocate a), (j, .allocate b)] claims store =
        ok (([(i, .allocate ha), (j, .allocate hb)], [(ha.key, []), (hb.key, [])],
          Function.update (Function.update claims i (some (.handle ha))) j (some (.handle hb))),
          ab) ∧
      aexec [(j, .allocate b), (i, .allocate a)] claims store =
        ok (([(j, .allocate hb'), (i, .allocate ha')], [(hb'.key, []), (ha'.key, [])],
          Function.update (Function.update claims j (some (.handle hb'))) i (some (.handle ha'))),
          ba) ∧
      Allocation store m a ha ∧ Allocation m ab b hb ∧
      Allocation store m' b hb' ∧ Allocation m' ba a ha' := by
  obtain ⟨ha, m, e1, A1⟩ := allocate_spec store a hwf (by omega)
  obtain ⟨hb, ab, e2, A2⟩ :=
    allocate_spec m b (A1.wf hwf) (by rw [allocation_length A1]; omega)
  obtain ⟨hb', m', e3, A3⟩ := allocate_spec store b hwf (by omega)
  obtain ⟨ha', ba, e4, A4⟩ :=
    allocate_spec m' a (A3.wf hwf) (by rw [allocation_length A3]; omega)
  obtain ⟨s1, b1⟩ := astep_allocate e1
  obtain ⟨s2, b2⟩ := astep_allocate e2
  obtain ⟨s3, b3⟩ := astep_allocate e3
  obtain ⟨s4, b4⟩ := astep_allocate e4
  refine ⟨ha, hb, ha', hb', m, m', ab, ba, ?_, ?_, A1, A2, A3, A4⟩
  · rw [← hi] at s1
    rw [← hj, ← Function.update_of_ne (Ne.symm hij) (some (.handle ha)) claims] at s2
    rw [aexec_cons_of s1 (aexec_cons_of s2 rfl), hi, b1]
    rw [Function.update_of_ne (Ne.symm hij), hj, b2]
    rfl
  · rw [← hj] at s3
    rw [← hi, ← Function.update_of_ne hij (some (.handle hb')) claims] at s4
    rw [aexec_cons_of s3 (aexec_cons_of s4 rfl), hj, b3]
    rw [Function.update_of_ne hij, hi, b4]
    rfl

/-- A state without its key field: what a slot permutation preserves. -/
def erase (state : desc.State) : Std.U64 × List Bool × Std.U64 × Bool :=
  (state.epoch, state.prefix.val, state.allowance, state.live)

/-- The exchange of slots `k` and `k + 1`. -/
def swapAt (k i : ℕ) : ℕ := if i = k then k + 1 else if i = k + 1 then k else i

/-- `other` is `store` with its slots permuted by `σ`. A state records its own key, so the
permutation renames the key field and `erase` drops it. -/
structure SlotPerm (σ : ℕ → ℕ) (store other : desc.Store) : Prop where
  identity : other.identity = store.identity
  trace : other.trace = store.trace
  resources : ∀ i, (other.resources.val[i]?).map erase = (store.resources.val[σ i]?).map erase
  leases : ∀ i, other.leases.val[i]? = store.leases.val[σ i]?

theorem getElem?_pair {α : Type} (l : List α) (x y : α) (i : ℕ) :
    (l ++ [x, y])[i]? =
      if i < l.length then l[i]? else if i = l.length then some x
      else if i = l.length + 1 then some y else none := by
  rw [List.getElem?_append]
  split_ifs with h1 h2 h3
  · rfl
  · subst h2; simp
  · subst h3; simp
  · rw [List.getElem?_eq_none (by simp; omega)]

/-- Two allocations commute up to the exchange of the two new slots: each claim's key in one
order is the other new key in the other order, and the stores agree after the exchange. -/
theorem allocate_pair_perm {store m m' ab ba : desc.Store} {a b : Std.U64}
    {ha hb ha' hb' : desc.Handle} (hwf : Wf store)
    (A1 : Allocation store m a ha) (A2 : Allocation m ab b hb)
    (A3 : Allocation store m' b hb') (A4 : Allocation m' ba a ha') :
    ha.key.val = store.resources.val.length ∧ hb.key.val = store.resources.val.length + 1 ∧
      hb'.key.val = store.resources.val.length ∧ ha'.key.val = store.resources.val.length + 1 ∧
      SlotPerm (swapAt store.resources.val.length) ab ba := by
  have k1 := allocation_key_val A1
  have k2 := allocation_key_val A2
  have k3 := allocation_key_val A3
  have k4 := allocation_key_val A4
  rw [allocation_length A1] at k2
  rw [allocation_length A3] at k4
  refine ⟨k1, k2, k3, k4, ⟨?_, ?_, fun i => ?_, fun i => ?_⟩⟩
  · rw [A4.identity, A3.identity, A2.identity, A1.identity]
  · rw [A4.trace, A3.trace, A2.trace, A1.trace]
  · have r1 : ab.resources.val = store.resources.val ++
        [freshState (alloc.vec.Vec.len store.resources) a,
          freshState (alloc.vec.Vec.len m.resources) b] := by
      rw [A2.resources, A1.resources]; simp
    have r2 : ba.resources.val = store.resources.val ++
        [freshState (alloc.vec.Vec.len store.resources) b,
          freshState (alloc.vec.Vec.len m'.resources) a] := by
      rw [A4.resources, A3.resources]; simp
    rw [r1, r2, getElem?_pair, getElem?_pair]
    unfold swapAt
    split_ifs <;> first | rfl | omega
  · have l1 : ab.leases.val = store.leases.val ++ [0#u64, 0#u64] := by
      rw [A2.leases, A1.leases]; simp
    have l2 : ba.leases.val = store.leases.val ++ [0#u64, 0#u64] := by
      rw [A4.leases, A3.leases]; simp
    rw [l1, l2, getElem?_pair, getElem?_pair, hwf]
    unfold swapAt
    split_ifs <;> first | rfl | omega

/-- Two allocations never exchange exactly: the claim allocated first holds a different
handle in the two orders, and with distinct allowances the final stores differ. -/
theorem allocate_pair_not_exchange {store m m' ab ba : desc.Store} {a b : Std.U64}
    {ha hb ha' hb' : desc.Handle} (hwf : Wf store)
    (A1 : Allocation store m a ha) (A2 : Allocation m ab b hb)
    (A3 : Allocation store m' b hb') (A4 : Allocation m' ba a ha') :
    ha ≠ ha' ∧ hb ≠ hb' ∧ (a ≠ b → ab ≠ ba) := by
  obtain ⟨k1, k2, k3, k4, -⟩ := allocate_pair_perm hwf A1 A2 A3 A4
  refine ⟨fun e => by rw [e] at k1; omega, fun e => by rw [e] at k2; omega, fun hab e => hab ?_⟩
  have r1 : ab.resources.val[store.resources.val.length]? =
      some (freshState (alloc.vec.Vec.len store.resources) a) := by
    rw [A2.resources, A1.resources]; simp
  have r2 : ba.resources.val[store.resources.val.length]? =
      some (freshState (alloc.vec.Vec.len store.resources) b) := by
    rw [A4.resources, A3.resources]; simp
  rw [e, r2, Option.some.injEq] at r1
  exact (congrArg desc.State.allowance r1).symm

/-- The claims of the pin: two empty claims. -/
def emptyClaims : Fin 2 → Option Holding := fun _ => none

/-- Pin: on the two-cell store, two allocations with allowances 1 and 2 by the claims `c0` and
`c1`. In the first order `c0` receives slot 2; in the exchanged order it receives slot 3. The
final stores differ, and they agree after the exchange of slots 2 and 3. -/
theorem allocate_pair_pin :
    ∃ (ha hb ha' hb' : desc.Handle) (ab ba : desc.Store),
      aexec [(c0, .allocate 1#u64), (c1, .allocate 2#u64)] emptyClaims (Frame.pairStore 0#u64) =
        ok (([(c0, .allocate ha), (c1, .allocate hb)], [(ha.key, []), (hb.key, [])],
          Function.update (Function.update emptyClaims c0 (some (.handle ha))) c1
            (some (.handle hb))), ab) ∧
      aexec [(c1, .allocate 2#u64), (c0, .allocate 1#u64)] emptyClaims (Frame.pairStore 0#u64) =
        ok (([(c1, .allocate hb'), (c0, .allocate ha')], [(hb'.key, []), (ha'.key, [])],
          Function.update (Function.update emptyClaims c1 (some (.handle hb'))) c0
            (some (.handle ha'))), ba) ∧
      ha.key.val = 2 ∧ hb.key.val = 3 ∧ ha'.key.val = 3 ∧ hb'.key.val = 2 ∧
      ab ≠ ba ∧ SlotPerm (swapAt 2) ab ba := by
  have hwf : Wf (Frame.pairStore 0#u64) := rfl
  have hlen : (Frame.pairStore 0#u64).resources.val.length = 2 := rfl
  obtain ⟨ha, hb, ha', hb', m, m', ab, ba, e1, e2, A1, A2, A3, A4⟩ :=
    allocate_pair (claims := emptyClaims) (show c0 ≠ c1 by decide) 1#u64 2#u64 hwf
      (by rw [hlen]; scalar_tac) rfl rfl
  obtain ⟨k1, k2, k3, k4, hp⟩ := allocate_pair_perm hwf A1 A2 A3 A4
  obtain ⟨-, -, hne⟩ := allocate_pair_not_exchange hwf A1 A2 A3 A4
  rw [hlen] at k1 k2 k3 k4 hp
  exact ⟨ha, hb, ha', hb', ab, ba, e1, e2, k1, k2, k4, k3, hne (by decide), hp⟩

end Minerva.Verification.Desc.AllocationSchedule

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocate_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocate_ok

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocation_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocation_room

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocation_key_val' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocation_key_val

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocation_agree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocation_agree

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocation_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocation_length

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocation_live' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocation_live

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.ACommand' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.ACommand

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AReply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AReply

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.astep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.astep

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.astep_cmd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.astep_cmd

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.astep_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.astep_alloc

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.blockOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.blockOf

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.ASchedule' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.ASchedule

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_cons_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_cons_ok

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_cons_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_cons_of

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.lift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.lift

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.update_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.update_some

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_lift

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.keyEvents_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.keyEvents_empty

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.returned' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.returned

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.mem_returned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.mem_returned

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.mem_returned_keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.mem_returned_keys

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AStart

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AStart.of_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AStart.of_start

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AInv

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.slot_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.slot_bound

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AInv.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AInv.start

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AInv.empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AInv.empty

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.cmd_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.cmd_inv

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.alloc_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.alloc_inv

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.astep_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.astep_inv

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_inv

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.AInv.disposed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.AInv.disposed

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_accounting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_accounting

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_minted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_minted

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_no_abandon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_no_abandon

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_minted_not_abandoned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_minted_not_abandoned

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_abandoned_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_abandoned_iff

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_grow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_grow

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocate_owns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocate_owns

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.store_ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.store_ext

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.setOpt_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.setOpt_append

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.alloc_cmd_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.alloc_cmd_comm

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.cmd_alloc_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.cmd_alloc_comm

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.aexec_swap_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.aexec_swap_alloc

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.astep_allocate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.astep_allocate

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocate_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocate_pair

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.erase

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.swapAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.swapAt

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.SlotPerm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.SlotPerm

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.getElem?_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.getElem?_pair

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocate_pair_perm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocate_pair_perm

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocate_pair_not_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocate_pair_not_exchange

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.emptyClaims' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.emptyClaims

/-- info: 'Minerva.Verification.Desc.AllocationSchedule.allocate_pair_pin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.AllocationSchedule.allocate_pair_pin
