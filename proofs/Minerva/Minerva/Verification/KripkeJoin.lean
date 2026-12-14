import Kripke.Join
import Minerva.Process.Deadlock.Join
import MinervaOrder.SpineRelabel

/-!
# Generated mutex/join states as finite script states

Resource indices are projected only with validation evidence. State decoding
requires the generated runtime invariant and retains positions, mutex holders,
and spent completions. This boundary concerns the executable script model.
-/

namespace Minerva.Verification.KripkeJoin

open Aeneas Aeneas.Std Result
open minerva Minerva.Process.Deadlock
open MinervaOrder.Spine
open Kripke.Join (Valid InRange Fits Shaped positions)

section Projection

variable (p : deadlock.join.Programs)

/-- Exactly the stored mutex range. -/
abbrev Lock := Fin p.locks.val

/-- Exactly the stored thread range. -/
abbrev Thread := Fin p.threads.val.length

/-- Validation supplies each operation's finite resource. -/
def opOf (op : deadlock.join.Op) (h : InRange p op) : Join.Op (Lock p) (Thread p) :=
  match op with
  | .Acquire l => .acquire ⟨l.val, h⟩
  | .Release l => .release ⟨l.val, h⟩
  | .Join j => .join ⟨j.val, h⟩

/-- Projection preserves every stored operation in its original position. -/
def program (hv : Valid p) (i : Thread p) : List (Join.Op (Lock p) (Thread p)) :=
  p.threads.val[i.val].val.pmap (opOf p)
    (fun op hop => hv.ranged _ (List.getElem_mem i.isLt) op hop)

/-- The generated callback index of a finite thread. -/
def index (i : Thread p) : Std.Usize :=
  UScalar.ofNatCore i.val (by have := p.threads.property; have := i.isLt; scalar_tac)

/-- The explorer label of a finite thread. -/
def enc (i : Thread p) : deadlock.ThreadId := UScalar.cast .U8 (index p i)

@[simp] theorem index_val (i : Thread p) : (index p i).val = i.val :=
  UScalar.ofNatCore_val_eq _

theorem index_of {j : Std.Usize} (hj : j.val < p.threads.val.length) :
    index p ⟨j.val, hj⟩ = j :=
  UScalar.eq_of_val_eq (index_val p _)

@[simp] theorem enc_val (hv : Valid p) (i : Thread p) : (enc p i).val = i.val := by
  simp only [enc, UScalar.cast_val_eq, index_val]
  apply Nat.mod_eq_of_lt
  have := hv.threads
  have := i.isLt
  simp
  omega

theorem enc_injective (hv : Valid p) : Function.Injective (enc p) := by
  intro i j h
  apply Fin.ext
  simpa only [enc_val p hv] using congrArg UScalar.val h

theorem opOf_injective {a b : deadlock.join.Op} (ha : InRange p a) (hb : InRange p b)
    (h : opOf p a ha = opOf p b hb) : a = b := by
  cases a <;> cases b <;> simp only [opOf, Join.Op.acquire.injEq,
    Join.Op.release.injEq, Join.Op.join.injEq, Fin.mk.injEq, reduceCtorEq] at h
  all_goals rw [UScalar.eq_of_val_eq h]

@[simp] theorem program_length (hv : Valid p) (i : Thread p) :
    (program p hv i).length = p.threads.val[i.val].val.length := by
  simp [program]

theorem program_getElem (hv : Valid p) (i : Thread p) (q : ℕ)
    (hq : q < p.threads.val[i.val].val.length) :
    (program p hv i)[q]'(by simpa using hq) =
      opOf p p.threads.val[i.val].val[q]
        (hv.ranged _ (List.getElem_mem i.isLt) _ (List.getElem_mem hq)) := by
  simp [program]

end Projection

section Decode

variable (p : deadlock.join.Programs)

/-- A holder projects only with evidence that its thread is in range. -/
def holderOf (h : deadlock.Holder)
    (hr : ∀ t, h = .Held t → t.val < p.threads.val.length) : Option (Thread p) :=
  match h with
  | .Free => none
  | .Held t => some ⟨t.val, hr t rfl⟩

private theorem holderOf_free_iff (owner : deadlock.Holder)
    (hr : ∀ t, owner = .Held t → t.val < p.threads.val.length) :
    holderOf p owner hr = none ↔ owner = .Free := by
  cases owner <;> simp [holderOf]

/-- Decoding requires exactly the generated runtime state invariant. -/
def decode (hv : Valid p) (s : deadlock.join.JoinState) (hs : Fits p s) :
    Join.State (Lock p) (Thread p) where
  program i := (program p hv i).drop
    (s.next.val[i.val]'(by rw [hs.shaped.next]; exact i.isLt)).val
  holder l := holderOf p
    (s.holder.val[l.val]'(by rw [hs.shaped.holder]; exact l.isLt))
    (fun t ht => hs.owned l.val t (by
      rw [List.getElem?_eq_getElem (by rw [hs.shaped.holder]; exact l.isLt), ht]))
  joined i := s.joined.val[i.val]'(by rw [hs.shaped.joined]; exact i.isLt)

/-- An encoded state retains the evidence used to interpret every field. -/
structure Encodes (hv : Valid p) (s : deadlock.join.JoinState)
    (σ : Join.State (Lock p) (Thread p)) : Prop where
  fits : Fits p s
  state : decode p hv s fits = σ

theorem decode_program (hv : Valid p) (s : deadlock.join.JoinState) (hs : Fits p s)
    (i : Thread p) :
    (decode p hv s hs).program i = (program p hv i).drop
      (s.next.val[i.val]'(by rw [hs.shaped.next]; exact i.isLt)).val := rfl

theorem decode_joined (hv : Valid p) (s : deadlock.join.JoinState) (hs : Fits p s)
    (i : Thread p) :
    (decode p hv s hs).joined i =
      s.joined.val[i.val]'(by rw [hs.shaped.joined]; exact i.isLt) := rfl

private theorem decode_position (hv : Valid p) {s : deadlock.join.JoinState} (hs : Fits p s)
    (i : Thread p) {q : Std.U16} (hq : s.next.val[i.val]? = some q) :
    (decode p hv s hs).program i = (program p hv i).drop q.val := by
  have hn : i.val < s.next.val.length := by rw [hs.shaped.next]; exact i.isLt
  have heq : s.next.val[i.val] = q := (List.getElem?_eq_some_iff.mp hq).2
  simp only [decode_program, heq]

private theorem decode_head (hv : Valid p) {s : deadlock.join.JoinState} (hs : Fits p s)
    (i : Thread p) {q : Std.U16} {op : deadlock.join.Op}
    (hq : s.next.val[i.val]? = some q) (hop : p.threads.val[i.val].val[q.val]? = some op)
    (hr : InRange p op) :
    (decode p hv s hs).program i =
      opOf p op hr :: (program p hv i).drop (q.val + 1) := by
  have hlt := (List.getElem?_eq_some_iff.mp hop).1
  have heq : p.threads.val[i.val].val[q.val] = op :=
    (List.getElem?_eq_some_iff.mp hop).2
  rw [decode_position p hv hs i hq,
    List.drop_eq_getElem_cons (by simpa using hlt), program_getElem p hv i q.val hlt]
  simp only [heq]

private theorem holderOf_enc (hv : Valid p) (i : Thread p)
    (hr : ∀ t, deadlock.Holder.Held (enc p i) = .Held t →
      t.val < p.threads.val.length) :
    holderOf p (.Held (enc p i)) hr = some i := by
  simp only [holderOf, enc_val p hv]

private theorem decode_holder (hv : Valid p) {s : deadlock.join.JoinState} (hs : Fits p s)
    (l : Lock p) {owner : deadlock.Holder} (hh : s.holder.val[l.val]? = some owner) :
    (decode p hv s hs).holder l = holderOf p owner
      (fun t ht => hs.owned l.val t (ht ▸ hh)) := by
  have hl : l.val < s.holder.val.length := by rw [hs.shaped.holder]; exact l.isLt
  have heq : s.holder.val[l.val] = owner := (List.getElem?_eq_some_iff.mp hh).2
  simp only [decode, heq]

/-- Completion in the raw model agrees exactly with an empty decoded suffix. -/
theorem decode_finished (hv : Valid p) (s : deadlock.join.JoinState) (hs : Fits p s)
    (i : Thread p) :
    (decode p hv s hs).program i = [] ↔
      Kripke.Join.Finished p.threads.val s.next.val i.val := by
  have hn : i.val < s.next.val.length := by rw [hs.shaped.next]; exact i.isLt
  have hwithin := hs.shaped.within i.val hn i.isLt
  constructor
  · intro hf
    refine ⟨p.threads.val[i.val], s.next.val[i.val],
      List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem hn, ?_⟩
    have hge := List.drop_eq_nil_iff.mp hf
    rw [program_length] at hge
    omega
  · rintro ⟨ops, q, hops, hq, hfin⟩
    cases Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans hops)
    cases Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans hq)
    rw [decode_program, List.drop_eq_nil_iff, program_length]
    exact hfin.ge

private theorem decode_program_update (hv : Valid p) {s t : deadlock.join.JoinState}
    (hs : Fits p s) (ht : Fits p t) (i : Thread p) (q : Std.U16)
    (hpos : positions t = (positions s).set i.val (q.val + 1)) :
    (decode p hv t ht).program = Function.update (decode p hv s hs).program i
      ((program p hv i).drop (q.val + 1)) := by
  funext x
  have hst : x.val < (positions s).length := by simp [positions, hs.shaped.next]
  have hk := congrArg (·[x.val]?) hpos
  by_cases hx : x = i
  · subst x
    rw [List.getElem?_set_self hst] at hk
    simp only [positions, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [ht.shaped.next]; exact i.isLt),
      Option.map_some, Option.some.injEq] at hk
    simp only [decode_program, Function.update_self, hk]
  · have hne : x.val ≠ i.val := fun h => hx (Fin.ext h)
    rw [List.getElem?_set_ne (Ne.symm hne)] at hk
    simp only [positions, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [ht.shaped.next]; exact x.isLt),
      List.getElem?_eq_getElem (by rw [hs.shaped.next]; exact x.isLt),
      Option.map_some, Option.some.injEq] at hk
    simp only [decode_program, Function.update_of_ne hx, hk]

private theorem decode_mutex_update (hv : Valid p) {s t : deadlock.join.JoinState}
    (hs : Fits p s) (ht : Fits p t) (i : Thread p) (q : Std.U16) (l : Lock p)
    (owner : deadlock.Holder) (hr : ∀ u, owner = .Held u → u.val < p.threads.val.length)
    (hpos : positions t = (positions s).set i.val (q.val + 1))
    (hhold : t.holder.val = s.holder.val.set l.val owner)
    (hjoined : t.joined.val = s.joined.val) :
    decode p hv t ht =
      ⟨Function.update (decode p hv s hs).program i ((program p hv i).drop (q.val + 1)),
        Function.update (decode p hv s hs).holder l (holderOf p owner hr),
        (decode p hv s hs).joined⟩ := by
  change Join.State.mk _ _ _ = Join.State.mk _ _ _
  rw [Join.State.mk.injEq]
  refine ⟨decode_program_update p hv hs ht i q hpos, ?_, ?_⟩
  · change (decode p hv t ht).holder =
      Function.update (decode p hv s hs).holder l (holderOf p owner hr)
    funext m
    have hsm : m.val < s.holder.val.length := by rw [hs.shaped.holder]; exact m.isLt
    by_cases hm : m = l
    · subst m
      have hh : t.holder.val[l.val]? = some owner := by
        rw [hhold, List.getElem?_set_self hsm]
      simp only [Function.update_self]
      exact decode_holder p hv ht l hh
    · have hne : l.val ≠ m.val := fun h => hm (Fin.ext h.symm)
      have hh : t.holder.val[m.val]? = some s.holder.val[m.val] := by
        rw [hhold, List.getElem?_set_ne hne, List.getElem?_eq_getElem hsm]
      rw [Function.update_of_ne hm, decode_holder p hv ht m hh,
        decode_holder p hv hs m (List.getElem?_eq_getElem hsm)]
  · change (decode p hv t ht).joined = (decode p hv s hs).joined
    funext x
    have hsx : x.val < s.joined.val.length := by rw [hs.shaped.joined]; exact x.isLt
    have htx : x.val < t.joined.val.length := by rw [ht.shaped.joined]; exact x.isLt
    have hj := congrArg (·[x.val]?) hjoined
    simpa only [decode_joined, List.getElem?_eq_getElem hsx, List.getElem?_eq_getElem htx,
      Option.some.injEq] using hj

private theorem decode_join_update (hv : Valid p) {s t : deadlock.join.JoinState}
    (hs : Fits p s) (ht : Fits p t) (i j : Thread p) (q : Std.U16)
    (hpos : positions t = (positions s).set i.val (q.val + 1))
    (hhold : t.holder.val = s.holder.val)
    (hjoined : t.joined.val = s.joined.val.set j.val true) :
    decode p hv t ht =
      ⟨Function.update (decode p hv s hs).program i ((program p hv i).drop (q.val + 1)),
        (decode p hv s hs).holder, Function.update (decode p hv s hs).joined j true⟩ := by
  change Join.State.mk _ _ _ = Join.State.mk _ _ _
  rw [Join.State.mk.injEq]
  refine ⟨decode_program_update p hv hs ht i q hpos, ?_, ?_⟩
  · change (decode p hv t ht).holder = (decode p hv s hs).holder
    funext l
    have hsl : l.val < s.holder.val.length := by rw [hs.shaped.holder]; exact l.isLt
    have hh : t.holder.val[l.val]? = some s.holder.val[l.val] := by
      rw [hhold, List.getElem?_eq_getElem hsl]
    rw [decode_holder p hv ht l hh,
      decode_holder p hv hs l (List.getElem?_eq_getElem hsl)]
  · change (decode p hv t ht).joined = Function.update (decode p hv s hs).joined j true
    funext x
    have hsx : x.val < s.joined.val.length := by rw [hs.shaped.joined]; exact x.isLt
    have htx : x.val < t.joined.val.length := by rw [ht.shaped.joined]; exact x.isLt
    have hj := congrArg (·[x.val]?) hjoined
    by_cases hx : x = j
    · subst x
      rw [List.getElem?_set_self hsx, List.getElem?_eq_getElem htx] at hj
      simpa only [decode_joined, Function.update_self, Option.some.injEq] using hj
    · have hne : j.val ≠ x.val := fun h => hx (Fin.ext h.symm)
      rw [List.getElem?_set_ne hne, List.getElem?_eq_getElem hsx,
        List.getElem?_eq_getElem htx] at hj
      simpa only [decode_joined, Function.update_of_ne hx, Option.some.injEq] using hj

private theorem holderOf_injective {a b : deadlock.Holder}
    (ha : ∀ t, a = .Held t → t.val < p.threads.val.length)
    (hb : ∀ t, b = .Held t → t.val < p.threads.val.length)
    (h : holderOf p a ha = holderOf p b hb) : a = b := by
  cases a <;> cases b <;> simp only [holderOf, Option.some.injEq,
    Fin.mk.injEq, reduceCtorEq] at h
  all_goals first | rfl | rw [UScalar.eq_of_val_eq h]

/-- Equal interpretations have equal positions, holders, and spent completions. -/
theorem decode_injective (hv : Valid p) {s t : deadlock.join.JoinState}
    (hs : Fits p s) (ht : Fits p t) (h : decode p hv s hs = decode p hv t ht) : s = t := by
  apply Kripke.Join.state_ext
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < p.threads.val.length
    · have hsk : k < s.next.val.length := by rw [hs.shaped.next]; exact hk
      have htk : k < t.next.val.length := by rw [ht.shaped.next]; exact hk
      have hp : (decode p hv s hs).program ⟨k, hk⟩ =
          (decode p hv t ht).program ⟨k, hk⟩ := by rw [h]
      have hl := congrArg List.length hp
      have ws := hs.shaped.within k hsk hk
      have wt := ht.shaped.within k htk hk
      simp only [decode_program, List.length_drop, program_length] at hl
      simp only [positions, List.getElem?_map, List.getElem?_eq_getElem hsk,
        List.getElem?_eq_getElem htk, Option.map_some, Option.some.injEq]
      omega
    · rw [List.getElem?_eq_none (by simp [positions, hs.shaped.next]; omega),
        List.getElem?_eq_none (by simp [positions, ht.shaped.next]; omega)]
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < p.locks.val
    · have hsk : k < s.holder.val.length := by rw [hs.shaped.holder]; exact hk
      have htk : k < t.holder.val.length := by rw [ht.shaped.holder]; exact hk
      have hh : (decode p hv s hs).holder ⟨k, hk⟩ =
          (decode p hv t ht).holder ⟨k, hk⟩ := by rw [h]
      simp only [decode] at hh
      rw [List.getElem?_eq_getElem hsk, List.getElem?_eq_getElem htk,
        holderOf_injective p _ _ hh]
    · rw [List.getElem?_eq_none (by rw [hs.shaped.holder]; omega),
        List.getElem?_eq_none (by rw [ht.shaped.holder]; omega)]
  · apply List.ext_getElem?
    intro k
    by_cases hk : k < p.threads.val.length
    · have hsk : k < s.joined.val.length := by rw [hs.shaped.joined]; exact hk
      have htk : k < t.joined.val.length := by rw [ht.shaped.joined]; exact hk
      have hj : (decode p hv s hs).joined ⟨k, hk⟩ =
          (decode p hv t ht).joined ⟨k, hk⟩ := by rw [h]
      simpa only [decode_joined, List.getElem?_eq_getElem hsk,
        List.getElem?_eq_getElem htk, Option.some.injEq] using hj
    · rw [List.getElem?_eq_none (by rw [hs.shaped.joined]; omega),
        List.getElem?_eq_none (by rw [ht.shaped.joined]; omega)]

/-- The mathematical lifetime invariant follows from the generated state check. -/
theorem decode_joinedFinished (hv : Valid p) (s : deadlock.join.JoinState) (hs : Fits p s) :
    Join.JoinedFinished (decode p hv s hs) := by
  intro i hi
  have hn : i.val < s.next.val.length := by rw [hs.shaped.next]; exact i.isLt
  have hj : i.val < s.joined.val.length := by rw [hs.shaped.joined]; exact i.isLt
  obtain ⟨ops, q, hops, hq, hfin⟩ := hs.joined_finished i.val (by
    rw [List.getElem?_eq_getElem hj]; exact congrArg some hi)
  cases Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans hops)
  cases Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans hq)
  simp only [decode_program, hfin]
  exact List.drop_eq_nil_of_le (by rw [program_length])

end Decode

section Step

variable {p : deadlock.join.Programs}

private theorem decode_head_exists (hv : Valid p) {s : deadlock.join.JoinState}
    (hs : Fits p s) (i : Thread p) {x : Join.Op (Lock p) (Thread p)}
    {rest : List (Join.Op (Lock p) (Thread p))}
    (hpr : (decode p hv s hs).program i = x :: rest) :
    ∃ (q : Std.U16) (op : deadlock.join.Op) (hr : InRange p op),
      s.next.val[i.val]? = some q ∧ p.threads.val[i.val].val[q.val]? = some op ∧
        opOf p op hr = x := by
  have hn : i.val < s.next.val.length := by rw [hs.shaped.next]; exact i.isLt
  let q := s.next.val[i.val]'hn
  have hq : s.next.val[i.val]? = some q := List.getElem?_eq_getElem hn
  have hlt : q.val < p.threads.val[i.val].val.length := by
    have hl := congrArg List.length hpr
    simp only [decode_position p hv hs i hq, List.length_drop, program_length,
      List.length_cons] at hl
    omega
  let op := p.threads.val[i.val].val[q.val]'hlt
  have hop : p.threads.val[i.val].val[q.val]? = some op := List.getElem?_eq_getElem hlt
  have hr := hv.ranged _ (List.getElem_mem i.isLt) op (List.getElem_mem hlt)
  refine ⟨q, op, hr, hq, hop, ?_⟩
  exact (List.cons.inj ((decode_head p hv hs i hq hop hr).symm.trans hpr)).1

private theorem decode_holder_free (hv : Valid p) {s : deadlock.join.JoinState}
    (hs : Fits p s) (l : Lock p) :
    (decode p hv s hs).holder l = none ↔ s.holder.val[l.val]? = some .Free := by
  have hl : l.val < s.holder.val.length := by rw [hs.shaped.holder]; exact l.isLt
  have hh : s.holder.val[l.val]? = some s.holder.val[l.val] := List.getElem?_eq_getElem hl
  rw [decode_holder p hv hs l hh]
  simp only [hh, Option.some.injEq]
  exact holderOf_free_iff p _ _

private theorem decode_holder_thread (hv : Valid p) {s : deadlock.join.JoinState}
    (hs : Fits p s) (l : Lock p) (i : Thread p) :
    (decode p hv s hs).holder l = some i ↔
      s.holder.val[l.val]? = some (.Held (enc p i)) := by
  have hl : l.val < s.holder.val.length := by rw [hs.shaped.holder]; exact l.isLt
  have hh : s.holder.val[l.val]? = some s.holder.val[l.val] := List.getElem?_eq_getElem hl
  have hr : ∀ u, deadlock.Holder.Held (enc p i) = .Held u →
      u.val < p.threads.val.length := by
    intro u hu
    cases hu
    rw [enc_val p hv]
    exact i.isLt
  constructor
  · intro h
    rw [decode_holder p hv hs l hh] at h
    have heq := holderOf_injective p _ hr (h.trans (holderOf_enc p hv i hr).symm)
    rw [hh, heq]
  · intro h
    rw [decode_holder p hv hs l h]
    exact holderOf_enc p hv i _

/-- An enabled mathematical step names an enabled stored operation at the caller's position. -/
theorem fire_enabled (hv : Valid p) {s : deadlock.join.JoinState} (hs : Fits p s)
    (i : Thread p) {σ : Join.State (Lock p) (Thread p)}
    (hfire : Join.fire (decode p hv s hs) i = some σ) :
    ∃ (q : Std.U16) (op : deadlock.join.Op), s.next.val[i.val]? = some q ∧
      p.threads.val[i.val].val[q.val]? = some op ∧ Kripke.Join.Enabled p s (index p i) op := by
  rcases Join.fire_eq_some_iff.mp hfire with ⟨m, rest, hpr, hnone, -⟩ |
    ⟨m, rest, hpr, hsome, -⟩ | ⟨target, rest, hpr, hdone, hready, -⟩
  · obtain ⟨q, op, hr, hq, hop, hproj⟩ := decode_head_exists hv hs i hpr
    refine ⟨q, op, hq, hop, ?_⟩
    cases op with
    | Acquire l =>
        cases Join.Op.acquire.inj hproj
        exact (decode_holder_free hv hs ⟨l.val, hr⟩).mp hnone
    | Release _ => cases hproj
    | Join _ => cases hproj
  · obtain ⟨q, op, hr, hq, hop, hproj⟩ := decode_head_exists hv hs i hpr
    refine ⟨q, op, hq, hop, ?_⟩
    cases op with
    | Acquire _ => cases hproj
    | Release l =>
        cases Join.Op.release.inj hproj
        exact (decode_holder_thread hv hs ⟨l.val, hr⟩ i).mp hsome
    | Join _ => cases hproj
  · obtain ⟨q, op, hr, hq, hop, hproj⟩ := decode_head_exists hv hs i hpr
    refine ⟨q, op, hq, hop, ?_⟩
    cases op with
    | Acquire _ => cases hproj
    | Release _ => cases hproj
    | Join j =>
        cases Join.Op.join.inj hproj
        refine ⟨(decode_finished p hv s hs ⟨j.val, hr⟩).mp hdone, ?_⟩
        have hj : j.val < s.joined.val.length := by rw [hs.shaped.joined]; exact hr
        rw [List.getElem?_eq_getElem hj]
        exact congrArg some hready

/-- Each stored operation has exactly its decoded resource and position effect. -/
theorem moves_fire (hv : Valid p) {s t : deadlock.join.JoinState}
    (hs : Fits p s) (ht : Fits p t) (i : Thread p)
    (hm : Kripke.Join.Moves p s (index p i) t) :
    Join.fire (decode p hv s hs) i = some (decode p hv t ht) := by
  obtain ⟨ops, q, op, hops, hq, hop, -, hpos, hrest⟩ := hm
  simp only [index_val] at hops hq hpos
  cases Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans hops)
  have hr := hv.ranged _ (List.getElem_mem i.isLt) op (List.mem_of_getElem? hop)
  have hprog := decode_head p hv hs i hq hop hr
  cases op with
  | Acquire l =>
      obtain ⟨hfree, hhold, hjoined⟩ := hrest
      let m : Lock p := ⟨l.val, hr⟩
      have hnone : (decode p hv s hs).holder m = none := by
        rw [decode_holder p hv hs m hfree]
        rfl
      have howner : ∀ u, deadlock.Holder.Held (enc p i) = .Held u →
          u.val < p.threads.val.length := by
        intro u hu
        cases hu
        rw [enc_val p hv]
        exact i.isLt
      have hdec := decode_mutex_update p hv hs ht i q m (.Held (enc p i))
        howner hpos hhold hjoined
      rw [holderOf_enc p hv i] at hdec
      exact Join.fire_eq_some_iff.mpr (Or.inl ⟨m, _, hprog, hnone, hdec⟩)
  | Release l =>
      obtain ⟨hheld, hhold, hjoined⟩ := hrest
      let m : Lock p := ⟨l.val, hr⟩
      have hsome : (decode p hv s hs).holder m = some i := by
        rw [decode_holder p hv hs m hheld]
        exact holderOf_enc p hv i _
      have hdec := decode_mutex_update p hv hs ht i q m .Free
        (fun u hu => by cases hu) hpos hhold hjoined
      exact Join.fire_eq_some_iff.mpr (Or.inr (Or.inl ⟨m, _, hprog, hsome, hdec⟩))
  | Join j =>
      obtain ⟨hfinished, hfalse, hhold, hjoined⟩ := hrest
      let target : Thread p := ⟨j.val, hr⟩
      have hdone : (decode p hv s hs).program target = [] :=
        (decode_finished p hv s hs target).mpr hfinished
      have hready : (decode p hv s hs).joined target = false :=
        (List.getElem?_eq_some_iff.mp hfalse).2
      have hdec := decode_join_update p hv hs ht i target q hpos hhold hjoined
      exact Join.fire_eq_some_iff.mpr
        (Or.inr (Or.inr ⟨target, _, hprog, hdone, hready, hdec⟩))

/-- Every enabled mathematical step has a generated successor with exactly that interpretation. -/
theorem fire_moves (hv : Valid p) {s : deadlock.join.JoinState} (hs : Fits p s)
    (i : Thread p) {σ : Join.State (Lock p) (Thread p)}
    (hfire : Join.fire (decode p hv s hs) i = some σ) :
    ∃ t, ∃ ht : Fits p t, Kripke.Join.Moves p s (index p i) t ∧ decode p hv t ht = σ := by
  obtain ⟨q, op, hq, hop, hen⟩ := fire_enabled hv hs i hfire
  obtain ⟨t, hm⟩ := Kripke.Join.moves_exists p s (index p i) hv hs
    (by rw [index_val]; exact List.getElem?_eq_getElem i.isLt)
    (by simpa only [index_val] using hq) hop hen
  have ht := Kripke.Join.Moves.fits hv hm hs
  have hf := moves_fire hv hs ht i hm
  exact ⟨t, ht, hm, Option.some.inj (hf.symm.trans hfire)⟩

/-- One enumerated model step is exactly one decoded step of the same finite thread. -/
theorem step_iff (hv : Valid p) {s : deadlock.join.JoinState} (hs : Fits p s)
    (a : deadlock.ThreadId) (t : deadlock.join.JoinState) :
    (Kripke.enumerated Kripke.Join.model p).step s a t ↔
      ∃ i : Thread p, a = enc p i ∧ ∃ ht : Fits p t,
        Join.fire (decode p hv s hs) i = some (decode p hv t ht) := by
  constructor
  · intro hstep
    obtain ⟨j, hj, rfl, hm⟩ := (Kripke.Join.step_iff p s hv hs a t).mp hstep
    have ht := Kripke.Join.Moves.fits hv hm hs
    refine ⟨⟨j.val, hj⟩, ?_, ht, ?_⟩
    · rw [enc, index_of p hj]
    · exact moves_fire hv hs ht ⟨j.val, hj⟩ (by rw [index_of p hj]; exact hm)
  · rintro ⟨i, rfl, ht, hfire⟩
    obtain ⟨t', ht', hm, hdec⟩ := fire_moves hv hs i hfire
    have heq : t' = t := decode_injective p hv ht' ht hdec
    subst t'
    exact (Kripke.Join.step_iff p s hv hs _ _).mpr
      ⟨index p i, by rw [index_val]; exact i.isLt, rfl, hm⟩

/-- The exact three-field relation is a label-preserving bisimulation. -/
theorem bisimulation (hv : Valid p) :
    Bisimulation ((Join.system (L := Lock p) (Θ := Thread p)).relabel (enc p))
      (Kripke.enumerated Kripke.Join.model p) (fun σ s => Encodes p hv s σ) := by
  constructor
  · rintro σ s ⟨hs, rfl⟩ a σ' ⟨i, hstep, rfl⟩
    obtain ⟨t, ht, -, hdec⟩ := fire_moves hv hs i hstep
    refine ⟨t, (step_iff hv hs _ t).mpr ⟨i, rfl, ht, ?_⟩, ht, hdec⟩
    rw [hdec]
    exact hstep
  · rintro s σ ⟨hs, rfl⟩ a t hstep
    obtain ⟨i, rfl, ht, hfire⟩ := (step_iff hv hs a t).mp hstep
    exact ⟨decode p hv t ht, ⟨i, hfire, rfl⟩, ht, rfl⟩

/-- Script finality is exactly the generated final designation on encoded states. -/
theorem final_iff (hv : Valid p) {s : deadlock.join.JoinState}
    {σ : Join.State (Lock p) (Thread p)} (h : Encodes p hv s σ) :
    Join.Final σ ↔ Kripke.Accepts Kripke.Join.final p s := by
  obtain ⟨hs, rfl⟩ := h
  rw [Kripke.Join.accepts_iff]
  constructor
  · intro hf
    exact ⟨hs, fun k hk => (decode_finished p hv s hs ⟨k, hk⟩).mp (hf ⟨k, hk⟩)⟩
  · rintro ⟨-, hf⟩ i
    exact (decode_finished p hv s hs i).mpr (hf i.val i.isLt)

end Step

section Root

variable (p : deadlock.join.Programs)

/-- The generated root exposes the complete scripts with free mutexes and unspent completions. -/
theorem root_encodes (hv : Valid p) {s : deadlock.join.JoinState}
    (hr : Kripke.Root Kripke.Join.model p s) : Encodes p hv s (Join.root (program p hv)) := by
  obtain ⟨hn, hh, hj⟩ := (Kripke.Join.root_iff p s).mp hr
  have hs := Kripke.Join.root_fits p s hr
  refine ⟨hs, ?_⟩
  change Join.State.mk _ _ _ = Join.State.mk _ _ _
  rw [Join.State.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · change (decode p hv s hs).program = program p hv
    funext i
    have hq : s.next.val[i.val]? = some 0#u16 := by
      rw [hn, List.getElem?_replicate]
      simp [i.isLt]
    simpa using decode_position p hv hs i hq
  · change (decode p hv s hs).holder = fun _ => none
    funext l
    have hf : s.holder.val[l.val]? = some .Free := by
      rw [hh, List.getElem?_replicate]
      simp [l.isLt]
    exact decode_holder p hv hs l hf
  · change (decode p hv s hs).joined = fun _ => false
    funext i
    have hlt : i.val < s.joined.val.length := by rw [hs.shaped.joined]; exact i.isLt
    have hf : s.joined.val[i.val]? = some false := by
      rw [hj, List.getElem?_replicate]
      simp [i.isLt]
    exact (List.getElem?_eq_some_iff.mp hf).2

/-- Every program set has a declared root, including an empty thread family. -/
theorem root_exists : ∃ s, Kripke.Root Kripke.Join.model p s := by
  obtain ⟨r, hr, hp⟩ := Kripke.Join.initial_spec p 0#usize
  cases r with
  | none => exact absurd rfl hp
  | some s =>
      obtain ⟨-, hn, hh, hj⟩ := hp
      exact ⟨s, (Kripke.Join.root_iff p s).mpr ⟨hn, hh, hj⟩⟩

end Root

end Minerva.Verification.KripkeJoin

/-- info: 'Minerva.Verification.KripkeJoin.index_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.index_val

/-- info: 'Minerva.Verification.KripkeJoin.index_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.index_of

/-- info: 'Minerva.Verification.KripkeJoin.enc_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.enc_val

/-- info: 'Minerva.Verification.KripkeJoin.enc_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.enc_injective

/-- info: 'Minerva.Verification.KripkeJoin.opOf_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.opOf_injective

/-- info: 'Minerva.Verification.KripkeJoin.program_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.program_length

/-- info: 'Minerva.Verification.KripkeJoin.program_getElem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.program_getElem

/-- info: 'Minerva.Verification.KripkeJoin.decode_program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.decode_program

/-- info: 'Minerva.Verification.KripkeJoin.decode_joined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.decode_joined

/-- info: 'Minerva.Verification.KripkeJoin.decode_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.decode_injective

/-- info: 'Minerva.Verification.KripkeJoin.decode_joinedFinished' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.decode_joinedFinished

/-- info: 'Minerva.Verification.KripkeJoin.decode_finished' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.decode_finished

/-- info: 'Minerva.Verification.KripkeJoin.fire_enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.fire_enabled

/-- info: 'Minerva.Verification.KripkeJoin.moves_fire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.moves_fire

/-- info: 'Minerva.Verification.KripkeJoin.fire_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.fire_moves

/-- info: 'Minerva.Verification.KripkeJoin.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.step_iff

/-- info: 'Minerva.Verification.KripkeJoin.bisimulation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.bisimulation

/-- info: 'Minerva.Verification.KripkeJoin.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.final_iff

/-- info: 'Minerva.Verification.KripkeJoin.root_encodes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.root_encodes

/-- info: 'Minerva.Verification.KripkeJoin.root_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeJoin.root_exists
