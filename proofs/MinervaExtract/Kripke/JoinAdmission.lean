import Kripke.Join

/-!
# Admission of generated mutex and one-use completion scripts

These facts concern the actual generated constructor, its held-bitmap scan,
and its separate balance and join-linearity observations. Leaks and repeated
consumers are admitted. The interpretation as process scripts belongs in
`Minerva.Verification`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva
open Kripke.Locks

namespace Kripke.Join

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

private theorem small_usize (k : ℕ) (hk : k ≤ 65536) : ∃ u : Std.Usize, u.val = k := by
  have hb : k < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
  exact ⟨UScalar.ofNatCore k hb, UScalar.ofNatCore_val_eq hb⟩

private theorem cast_u8_val (u : Std.Usize) (hu : u.val < 256) :
    (UScalar.cast .U8 u).val = u.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  simpa using hu

private theorem cast_u16_val (u : Std.Usize) (hu : u.val < 65536) :
    (UScalar.cast .U16 u).val = u.val := by
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  simpa using hu

private theorem max_length_val : deadlock.MAX_LENGTH.val = 4096 := by
  unfold deadlock.MAX_LENGTH; rfl

private theorem max_threads_val : deadlock.MAX_THREADS.val = 64 := by
  unfold deadlock.MAX_THREADS; rfl

private theorem max_locks_val : deadlock.MAX_LOCKS.val = 4096 := by
  unfold deadlock.MAX_LOCKS; rfl

/-! ## The held bitmap and operation checks -/

/-- A join leaves the held bitmap unchanged. -/
def recordRef (held : List Bool) : deadlock.join.Op → List Bool
  | .Acquire l => held.set l.val true
  | .Release l => held.set l.val false
  | .Join _ => held

/-- The final held bitmap of a program prefix, starting with every mutex free. -/
def heldAfter (locks : ℕ) (ops : List deadlock.join.Op) : List Bool :=
  ops.foldl recordRef (List.replicate locks false)

theorem heldAfter_length (locks : ℕ) (ops : List deadlock.join.Op) :
    (heldAfter locks ops).length = locks := by
  unfold heldAfter
  suffices ∀ (held : List Bool) (ops : List deadlock.join.Op),
      (ops.foldl recordRef held).length = held.length by
    rw [this]; simp
  intro held ops
  induction ops generalizing held with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases op <;> simp [recordRef]

theorem heldAfter_take_succ (locks : ℕ) (ops : List deadlock.join.Op) (k : ℕ)
    (hk : k < ops.length) :
    heldAfter locks (ops.take (k + 1)) = recordRef (heldAfter locks (ops.take k)) ops[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  unfold heldAfter
  rw [List.foldl_append]
  rfl

private theorem set_held_eq (held : Slice Bool) (i : Std.Usize) (v : Bool) :
    ∃ h', deadlock.set_held held i v = ok h' ∧ h'.val = held.val.set i.val v := by
  unfold deadlock.set_held
  simp only [core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_tc_ok,
    Slice.getElem?_Usize_eq]
  by_cases hi : i.val < held.val.length
  · rw [List.getElem?_eq_getElem hi]
    exact ⟨_, rfl, by simp [Slice.set_opt, list_set_opt_some]⟩
  · rw [List.getElem?_eq_none (not_lt.mp hi)]
    refine ⟨_, rfl, ?_⟩
    simp [Slice.set_opt, list_set_opt_none, List.set_eq_of_length_le (not_lt.mp hi)]

theorem record_spec (held : Slice Bool) (op : deadlock.join.Op) :
    ∃ h', deadlock.join.record held op = ok h' ∧ h'.val = recordRef held.val op := by
  unfold deadlock.join.record
  cases op with
  | Acquire l =>
    simp only [lock_index_eq, bind_tc_ok]
    obtain ⟨h', hh', hv⟩ := set_held_eq held (core.convert.num.FromUsizeU16.from l) true
    exact ⟨h', hh', by simpa [recordRef] using hv⟩
  | Release l =>
    simp only [lock_index_eq, bind_tc_ok]
    obtain ⟨h', hh', hv⟩ := set_held_eq held (core.convert.num.FromUsizeU16.from l) false
    exact ⟨h', hh', by simpa [recordRef] using hv⟩
  | Join target => exact ⟨held, rfl, rfl⟩

/-- The exact operation result, including range-before-release refusal precedence. -/
def checkRef (site : deadlock.Site) (held : List Bool) (op : deadlock.join.Op)
    (locks threads : ℕ) : core.result.Result Unit deadlock.join.ProgramError :=
  match op with
  | .Acquire l =>
      if l.val < locks then .Ok () else .Err (.UnknownLock site l)
  | .Release l =>
      if locks ≤ l.val then .Err (.UnknownLock site l)
      else if (held[l.val]?).getD false then .Ok () else .Err (.UnheldRelease site l)
  | .Join target =>
      if target.val < threads then .Ok () else .Err (.UnknownTarget site target)

theorem check_op_eq (site : deadlock.Site) (held : Slice Bool) (op : deadlock.join.Op)
    (locks : Std.U16) (threads : Std.Usize) :
    deadlock.join.check_op site held op locks threads =
      ok (checkRef site held.val op locks.val threads.val) := by
  cases op with
  | Acquire l =>
    simp only [deadlock.join.check_op, lock_index_eq, lift, bind_tc_ok, checkRef]
    by_cases h : l.val < locks.val
    · have hs : core.convert.num.FromUsizeU16.from l < core.convert.num.FromUsizeU16.from locks :=
        by simpa using h
      simp only [hs, h, if_true]
    · have hs : ¬core.convert.num.FromUsizeU16.from l < core.convert.num.FromUsizeU16.from locks :=
        by simpa using h
      simp only [hs, h, if_false]
  | Release l =>
    simp only [deadlock.join.check_op, lock_index_eq, lift, bind_tc_ok, checkRef]
    by_cases h : locks.val ≤ l.val
    · have hs : core.convert.num.FromUsizeU16.from l ≥ core.convert.num.FromUsizeU16.from locks :=
        by simpa using h
      simp only [hs, h, if_true]
    · have hs : ¬core.convert.num.FromUsizeU16.from l ≥ core.convert.num.FromUsizeU16.from locks :=
        by simpa using h
      simp only [hs, h, if_false, held_at_eq, bind_tc_ok, from_u16_val]
      split <;> rfl
  | Join target =>
    simp only [deadlock.join.check_op, target_index_eq, bind_tc_ok, checkRef]
    by_cases h : target.val < threads.val
    · have hs : core.convert.num.FromUsizeU8.from target < threads := by simpa using h
      simp only [hs, h, if_true]
    · have hs : ¬core.convert.num.FromUsizeU8.from target < threads := by simpa using h
      simp only [hs, h, if_false]

/-- Both raw ranges and the release requirement at one program position. -/
def WellFormedAt (locks threads : ℕ) (ops : List deadlock.join.Op) (k : ℕ) : Prop :=
  ∀ op, ops[k]? = some op →
    checkRef ⟨0#u8, 0#u16⟩ (heldAfter locks (ops.take k)) op locks threads = .Ok ()

/-- The generated operation check accepts at the bitmap of the preceding prefix. -/
def Passes (thread : deadlock.ThreadId) (ops : List deadlock.join.Op) (locks threads : ℕ)
    (k : Std.Usize) : Prop :=
  ∀ op, ops[k.val]? = some op → ∀ held : Slice Bool,
    held.val = heldAfter locks (ops.take k.val) →
    checkRef ⟨thread, UScalar.cast .U16 k⟩ held.val op locks threads = .Ok ()

/-- An actual refused operation, retaining its exact error and preceding bitmap. -/
def Refuses (thread : deadlock.ThreadId) (ops : List deadlock.join.Op) (locks threads : ℕ)
    (k : Std.Usize) (e : deadlock.join.ProgramError) : Prop :=
  ∃ op, ops[k.val]? = some op ∧
    checkRef ⟨thread, UScalar.cast .U16 k⟩ (heldAfter locks (ops.take k.val)) op locks threads =
      .Err e

private theorem checkRef_ok_site (site site' : deadlock.Site) (held : List Bool)
    (op : deadlock.join.Op) (locks threads : ℕ) :
    checkRef site held op locks threads = .Ok () ↔
      checkRef site' held op locks threads = .Ok () := by
  cases op <;> simp only [checkRef] <;> split <;> simp_all

/-! ## Bounded validation and first refusals -/

/-- A refused thread has either its length refusal or its first refused operation. -/
def ThreadRefusal (thread : deadlock.ThreadId) (ops : Slice deadlock.join.Op)
    (locks threads : ℕ) (e : deadlock.join.ProgramError) : Prop :=
  (4096 < ops.val.length ∧ e = .TooLong thread (Slice.len ops)) ∨
    (ops.val.length ≤ 4096 ∧ ∃ k : Std.Usize, k.val < ops.val.length ∧
      (∀ j : Std.Usize, j.val < k.val → Passes thread ops.val locks threads j) ∧
      Refuses thread ops.val locks threads k e)

/-- The scan terminates with the exact final bitmap or the first operation refusal. -/
theorem validation_scan (thread : deadlock.ThreadId) (ops : Slice deadlock.join.Op)
    (locks : Std.U16) (threads : Std.Usize) (initial : alloc.vec.Vec Bool)
    (hinit : initial.val = List.replicate locks.val false) :
    ∃ q, deadlock.join.validate_thread_loop thread ops locks threads
        initial 0#usize none = ok q ∧
      match q.2 with
      | none => q.1.val = heldAfter locks.val ops.val ∧
          ∀ k : Std.Usize, k.val < ops.val.length →
            Passes thread ops.val locks.val threads.val k
      | some e => ∃ k : Std.Usize, k.val < ops.val.length ∧
          (∀ j : Std.Usize, j.val < k.val → Passes thread ops.val locks.val threads.val j) ∧
          Refuses thread ops.val locks.val threads.val k e := by
  unfold deadlock.join.validate_thread_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.1.val ≤ ops.val.length ∧
      match q.2.2 with
      | none => q.1.val = heldAfter locks.val (ops.val.take q.2.1.val) ∧
          ∀ j : Std.Usize, j.val < q.2.1.val → Passes thread ops.val locks.val threads.val j
      | some e => ∃ k : Std.Usize, k.val < ops.val.length ∧
          (∀ j : Std.Usize, j.val < k.val → Passes thread ops.val locks.val threads.val j) ∧
          Refuses thread ops.val locks.val threads.val k e)
    (measure := fun q => ops.val.length + 1 - q.2.1.val)
  · rintro ⟨held, position, failure⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    rw [deadlock.join.validate_thread_loop.body]
    cases failure with
    | some e =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
        spec_ok]
      exact hinv
    | none =>
      obtain ⟨hheld, hpass⟩ := hinv
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      by_cases hlt : position.val < ops.val.length
      · have hn : position < Slice.len ops := by simpa [Slice.len] using hlt
        have hidx : Slice.index_usize ops position = ok ops.val[position.val] := by
          obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec ops position hlt)
          exact hr
        simp only [hn, if_true, hidx, bind_tc_ok, deadlock.site_at, lift, check_op_eq]
        obtain ⟨p1, hp1, hpv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have hp1' : p1.val = position.val + 1 := by simpa using hpv
        have hderef : (alloc.vec.Vec.deref held).val =
            heldAfter locks.val (ops.val.take position.val) := hheld
        cases hr : checkRef ⟨thread, UScalar.cast .U16 position⟩
            (alloc.vec.Vec.deref held).val ops.val[position.val] locks.val threads.val with
        | Ok u =>
          obtain ⟨h', hh', hh'v⟩ := record_spec (alloc.vec.Vec.deref held) ops.val[position.val]
          simp only [bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair, hp1]
          have hrec : deadlock.join.record ⟨held.val, held.property⟩ ops.val[position.val] = ok h' :=
            hh'
          simp only [hrec, bind_tc_ok]
          refine ⟨⟨by show p1.val ≤ ops.val.length; omega, ?_, fun j hj => ?_⟩, ?_⟩
          · show h'.val = heldAfter locks.val (ops.val.take p1.val)
            rw [hp1', heldAfter_take_succ _ _ _ hlt, ← hderef]
            exact hh'v
          · rcases Nat.lt_or_ge j.val position.val with h | h
            · exact hpass j h
            · have hj₁ : j.val < p1.val := hj
              have hj' : j = position := UScalar.eq_of_val_eq (by omega)
              subst hj'
              intro op hop h hh
              rw [List.getElem?_eq_getElem hlt] at hop
              cases Option.some.inj hop
              have hunit : u = () := Subsingleton.elim _ _
              rw [hunit] at hr
              rw [hh, ← hderef]
              exact hr
          · show ops.val.length + 1 - p1.val < ops.val.length + 1 - position.val
            omega
        | Err e =>
          simp only [bind_tc_ok, hp1]
          refine ⟨⟨by show p1.val ≤ ops.val.length; omega, position, hlt, hpass,
            ops.val[position.val], List.getElem?_eq_getElem hlt, ?_⟩, ?_⟩
          · simpa only [hderef] using hr
          · show ops.val.length + 1 - p1.val < ops.val.length + 1 - position.val
            omega
      · have hn : ¬position < Slice.len ops := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        have heq : position.val = ops.val.length := by omega
        refine ⟨?_, fun k hk => hpass k (by omega)⟩
        rw [hheld, heq, List.take_length]
  · refine ⟨by simp, ?_, fun j hj => by simp at hj⟩
    change initial.val = List.replicate locks.val false
    exact hinit

/-- The lowest true entry, retaining the absence of earlier held locks. -/
def FirstHeld (held : List Bool) (o : Option deadlock.LockId) : Prop :=
  match o with
  | none => ∀ b ∈ held, b = false
  | some l => held[l.val]? = some true ∧ ∀ j < l.val, held[j]? = some false

theorem first_held_min_spec (held : Slice Bool) (hsmall : held.val.length ≤ 65536) :
    ∃ o, deadlock.first_held held = ok o ∧ FirstHeld held.val o := by
  unfold deadlock.first_held deadlock.first_held_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ held.val.length ∧
      match q.2 with
      | none => ∀ j < q.1.val, held.val[j]? = some false
      | some l => FirstHeld held.val (some l))
    (measure := fun q => held.val.length + 1 - q.1.val - (if q.2.isSome then 1 else 0))
  · rintro ⟨index, found⟩ ⟨hle, hfound⟩
    dsimp only at hle hfound ⊢
    rw [deadlock.first_held_loop.body]
    cases found with
    | some l =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
        spec_ok]
      exact hfound
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      by_cases hlt : index.val < held.val.length
      · have hn : index < Slice.len held := by simpa [Slice.len] using hlt
        have hidx : Slice.index_usize held index = ok held.val[index.val] := by
          obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec held index hlt)
          exact hr
        simp only [hn, if_true, hidx, bind_tc_ok]
        obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hv' : index1.val = index.val + 1 := by simpa using hv
        cases hb : held.val[index.val] with
        | true =>
          simp only [if_true, deadlock.lock_at, lift, bind_tc_ok, hi1, spec_ok]
          have hc : (UScalar.cast .U16 index).val = index.val := cast_u16_val index (by omega)
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, ?_⟩, ?_⟩
          · simp only [FirstHeld, hc]
            exact ⟨by rw [List.getElem?_eq_some_iff]; exact ⟨hlt, hb⟩, hfound⟩
          · simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true,
              if_false]
            omega
        | false =>
          simp only [Bool.false_eq_true, if_false, bind_tc_ok, hi1, spec_ok]
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, fun j hj => ?_⟩, ?_⟩
          · rcases Nat.lt_or_ge j index.val with h | h
            · exact hfound j h
            · have : j = index.val := by omega
              subst this
              rw [List.getElem?_eq_some_iff]
              exact ⟨hlt, hb⟩
          · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
            omega
      · have hn : ¬index < Slice.len held := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok, FirstHeld]
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have := hfound j (by omega)
        rw [List.getElem?_eq_getElem hj] at this
        exact Option.some.inj this
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem validate_thread_spec (thread : deadlock.ThreadId) (ops : Slice deadlock.join.Op)
    (locks : Std.U16) (threads : Std.Usize) :
    ∃ r, deadlock.join.validate_thread thread ops locks threads = ok r ∧
      match r with
      | .Ok o => ops.val.length ≤ 4096 ∧
          (∀ k < ops.val.length, WellFormedAt locks.val threads.val ops.val k) ∧
          FirstHeld (heldAfter locks.val ops.val) o
      | .Err e => ThreadRefusal thread ops locks.val threads.val e := by
  unfold deadlock.join.validate_thread
  by_cases hlong : Slice.len ops > deadlock.MAX_LENGTH
  · simp only [hlong, if_true]
    refine ⟨_, rfl, Or.inl ⟨?_, rfl⟩⟩
    have := max_length_val
    simp only [Slice.len, gt_iff_lt] at hlong
    scalar_tac
  · simp only [hlong, if_false]
    have hlen : ops.val.length ≤ 4096 := by
      have := max_length_val
      simp only [Slice.len, gt_iff_lt, not_lt] at hlong
      scalar_tac
    obtain ⟨v, hv, hval⟩ := from_elem_eq core.clone.CloneBool false
      (core.convert.num.FromUsizeU16.from locks) rfl
    simp only [lift, bind_tc_ok, hv]
    have hv' : v.val = List.replicate locks.val false := by
      simpa only [from_u16_val] using hval
    obtain ⟨⟨held, failure⟩, hr, hpost⟩ := validation_scan thread ops locks threads v hv'
    simp only [hr, bind_tc_ok]
    cases failure with
    | some e => exact ⟨_, rfl, Or.inr ⟨hlen, hpost⟩⟩
    | none =>
      obtain ⟨hheld, hpass⟩ := hpost
      have hsmall : (alloc.vec.Vec.deref held).val.length ≤ 65536 := by
        show held.val.length ≤ 65536
        rw [hheld, heldAfter_length]
        scalar_tac
      obtain ⟨o, ho, hopost⟩ := first_held_min_spec (alloc.vec.Vec.deref held) hsmall
      refine ⟨.Ok o, ?_, hlen, fun k hk => ?_, ?_⟩
      · change (do let o ← deadlock.first_held (alloc.vec.Vec.deref held)
                   ok (core.result.Result.Ok o)) = ok (.Ok o)
        rw [ho]
        rfl
      · obtain ⟨u, hu⟩ := small_usize k (by omega)
        have h := hpass u (by omega)
        have h' : WellFormedAt locks.val threads.val ops.val u.val := by
          intro op hop
          let heldPrefix : Slice Bool := ⟨heldAfter locks.val (ops.val.take u.val), by
            rw [heldAfter_length]; scalar_tac⟩
          exact (checkRef_ok_site _ _ _ _ _ _).mp (h op hop heldPrefix rfl)
        rwa [hu] at h'
      · show FirstHeld (heldAfter locks.val ops.val) o
        rw [← hheld]
        exact hopost

/-- Every earlier thread has bounded length, valid raw indices, and well-formed releases. -/
def ThreadsWF (locks count : ℕ) (threads : List (alloc.vec.Vec deadlock.join.Op)) (m : ℕ) :
    Prop :=
  ∀ j < m, ∀ ops, threads[j]? = some ops →
    ops.val.length ≤ 4096 ∧ ∀ k < ops.val.length, WellFormedAt locks count ops.val k

/-- Every earlier thread ends with no held mutex. -/
def Released (locks : ℕ) (threads : List (alloc.vec.Vec deadlock.join.Op)) (m : ℕ) : Prop :=
  ∀ j < m, ∀ ops, threads[j]? = some ops → ∀ b ∈ heldAfter locks ops.val, b = false

/-- Balance records the first leaking thread and its least final-held mutex. -/
def BalanceRecords (locks : ℕ) (threads : List (alloc.vec.Vec deadlock.join.Op)) (m : ℕ) :
    deadlock.Balance → Prop
  | .Balanced => Released locks threads m
  | .Leaks thread lock => thread.val < m ∧ ∃ ops, threads[thread.val]? = some ops ∧
      FirstHeld (heldAfter locks ops.val) (some lock) ∧ Released locks threads thread.val

/-- The first refused thread, after every earlier thread passed validation. -/
def ValidationRefusal (locks : ℕ) (threads : List (alloc.vec.Vec deadlock.join.Op))
    (e : deadlock.join.ProgramError) : Prop :=
  ∃ j, j < threads.length ∧ ThreadsWF locks threads.length threads j ∧
    ∃ thread ops, thread.val = j ∧ threads[j]? = some ops ∧
      ThreadRefusal thread (alloc.vec.Vec.deref ops) locks threads.length e

private theorem threadsWF_succ {locks count : ℕ}
    {threads : List (alloc.vec.Vec deadlock.join.Op)} {m : ℕ} (hm : m < threads.length) :
    ThreadsWF locks count threads (m + 1) ↔ ThreadsWF locks count threads m ∧
      threads[m].val.length ≤ 4096 ∧
        ∀ k < threads[m].val.length, WellFormedAt locks count threads[m].val k := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h m (by omega) _ (List.getElem?_eq_getElem hm)⟩
  · rintro ⟨h, hlen, hk⟩ j hj ops hops
    rcases Nat.lt_or_ge j m with hlt | hge
    · exact h j hlt ops hops
    · have : j = m := by omega
      subst this
      rw [List.getElem?_eq_getElem hm] at hops
      cases Option.some.inj hops
      exact ⟨hlen, hk⟩

private theorem released_succ {locks : ℕ}
    {threads : List (alloc.vec.Vec deadlock.join.Op)} {m : ℕ} (hm : m < threads.length) :
    Released locks threads (m + 1) ↔ Released locks threads m ∧
      ∀ b ∈ heldAfter locks threads[m].val, b = false := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega), h m (by omega) _ (List.getElem?_eq_getElem hm)⟩
  · rintro ⟨h, hlast⟩ j hj ops hops
    rcases Nat.lt_or_ge j m with hlt | hge
    · exact h j hlt ops hops
    · have : j = m := by omega
      subst this
      rw [List.getElem?_eq_getElem hm] at hops
      cases Option.some.inj hops
      exact hlast

theorem balanceRecords_balanced {locks m : ℕ}
    {threads : List (alloc.vec.Vec deadlock.join.Op)} {b : deadlock.Balance}
    (h : BalanceRecords locks threads m b) :
    b = .Balanced ↔ Released locks threads m := by
  cases b with
  | Balanced => exact ⟨fun _ => h, fun _ => rfl⟩
  | Leaks thread lock =>
    simp only [BalanceRecords, FirstHeld] at h
    obtain ⟨hlt, ops, hops, ⟨hheld, -⟩, -⟩ := h
    constructor
    · intro h; cases h
    · intro hr
      have := hr thread.val hlt ops hops true (List.mem_of_getElem? hheld)
      cases this

/-- Bounded validation answers, records exact balance, or retains the first refusal. -/
theorem validate_spec (threads : Slice (alloc.vec.Vec deadlock.join.Op)) (locks : Std.U16)
    (hthreads : threads.val.length ≤ 64) :
    ∃ r, deadlock.join.validate threads locks = ok r ∧
      match r with
      | .Ok b => ThreadsWF locks.val threads.val.length threads.val threads.val.length ∧
          BalanceRecords locks.val threads.val threads.val.length b
      | .Err e => ValidationRefusal locks.val threads.val e := by
  unfold deadlock.join.validate
  have hloop : ∃ q, deadlock.join.validate_loop threads locks .Balanced none 0#usize = ok q ∧
      match q.2 with
      | none => ThreadsWF locks.val threads.val.length threads.val threads.val.length ∧
          BalanceRecords locks.val threads.val threads.val.length q.1
      | some e => ValidationRefusal locks.val threads.val e := by
    unfold deadlock.join.validate_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.2.2.val ≤ threads.val.length ∧
        match q.2.1 with
        | none => ThreadsWF locks.val threads.val.length threads.val q.2.2.val ∧
            BalanceRecords locks.val threads.val q.2.2.val q.1
        | some e => ValidationRefusal locks.val threads.val e)
      (measure := fun q => threads.val.length + 1 - q.2.2.val)
    · rintro ⟨balance, failure, index⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      unfold deadlock.join.validate_loop.body
      cases failure with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
          spec_ok]
        exact hinv
      | none =>
        obtain ⟨hwf, hbal⟩ := hinv
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        by_cases hlt : index.val < threads.val.length
        · have hn : index < Slice.len threads := by simpa [Slice.len] using hlt
          have hidx : Slice.index_usize threads index = ok threads.val[index.val] := by
            obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec threads index hlt)
            exact hr
          obtain ⟨r, hr, hpost⟩ := validate_thread_spec (UScalar.cast .U8 index)
            (alloc.vec.Vec.deref threads.val[index.val]) locks (Slice.len threads)
          obtain ⟨i1, hi1, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have hv' : i1.val = index.val + 1 := by simpa using hv
          have ht : (UScalar.cast .U8 index).val = index.val := cast_u8_val index (by omega)
          have hdec : threads.val.length + 1 - i1.val < threads.val.length + 1 - index.val :=
            by omega
          simp only [hn, if_true, thread_at_eq, bind_tc_ok, hidx, hr]
          cases r with
          | Err e =>
            simp only [bind_tc_ok, hi1]
            exact ⟨⟨by show i1.val ≤ _; omega,
              index.val, hlt, hwf, UScalar.cast .U8 index, threads.val[index.val],
              ht, List.getElem?_eq_getElem hlt, hpost⟩, hdec⟩
          | Ok o =>
            obtain ⟨hlen, hwfk, ho⟩ := hpost
            have hwf' : ThreadsWF locks.val threads.val.length threads.val i1.val := by
              rw [hv', threadsWF_succ hlt]
              exact ⟨hwf, hlen, hwfk⟩
            cases o with
            | none =>
              simp only [bind_tc_ok, hi1]
              refine ⟨⟨by show i1.val ≤ _; omega, hwf', ?_⟩, hdec⟩
              cases balance with
              | Balanced =>
                change Released locks.val threads.val i1.val
                rw [hv', released_succ hlt]
                exact ⟨hbal, ho⟩
              | Leaks thread lock =>
                change BalanceRecords locks.val threads.val i1.val (.Leaks thread lock)
                obtain ⟨hj, ops, hops, hheld, hprev⟩ := hbal
                exact ⟨by omega, ops, hops, hheld, hprev⟩
            | some lock =>
              cases balance with
              | Balanced =>
                simp only [bind_tc_ok, if_true, hi1]
                refine ⟨⟨by show i1.val ≤ _; omega, hwf', ?_⟩, hdec⟩
                change BalanceRecords locks.val threads.val i1.val
                  (.Leaks (UScalar.cast .U8 index) lock)
                change Released locks.val threads.val index.val at hbal
                exact ⟨by rw [ht]; omega, threads.val[index.val],
                  by rw [ht]; exact List.getElem?_eq_getElem hlt, ho, by simpa [ht] using hbal⟩
              | Leaks thread lock' =>
                simp only [bind_tc_ok, Bool.false_eq_true, if_false, hi1]
                refine ⟨⟨by show i1.val ≤ _; omega, hwf', ?_⟩, hdec⟩
                change BalanceRecords locks.val threads.val i1.val (.Leaks thread lock')
                obtain ⟨hj, ops, hops, hheld, hprev⟩ := hbal
                exact ⟨by omega, ops, hops, hheld, hprev⟩
        · have hn : ¬index < Slice.len threads := by simpa [Slice.len] using hlt
          simp only [hn, if_false, spec_ok]
          have heq : index.val = threads.val.length := by omega
          simpa only [heq] using And.intro hwf hbal
    · exact ⟨by simp, fun j hj => by simp at hj, fun j hj => by simp at hj⟩
  obtain ⟨⟨balance, failure⟩, hq, hpost⟩ := hloop
  simp only [hq, bind_tc_ok]
  cases failure with
  | none => exact ⟨_, rfl, hpost⟩
  | some e => exact ⟨_, rfl, hpost⟩

private theorem checkRef_ok_range (p : deadlock.join.Programs) (site : deadlock.Site)
    (held : List Bool) (op : deadlock.join.Op)
    (h : checkRef site held op p.locks.val p.threads.val.length = .Ok ()) : InRange p op := by
  cases op with
  | Acquire l =>
    simp only [checkRef] at h
    by_cases hl : l.val < p.locks.val
    · exact hl
    · simp [hl] at h
  | Release l =>
    simp only [checkRef] at h
    by_cases hl : p.locks.val ≤ l.val
    · simp [hl] at h
    · exact Nat.lt_of_not_ge hl
  | Join target =>
    simp only [checkRef] at h
    by_cases ht : target.val < p.threads.val.length
    · exact ht
    · simp [ht] at h

theorem wellFormedAt_release {locks threads k : ℕ} {ops : List deadlock.join.Op}
    (h : WellFormedAt locks threads ops k) {l : deadlock.LockId}
    (hop : ops[k]? = some (.Release l)) :
    l.val < locks ∧ (heldAfter locks (ops.take k))[l.val]? = some true := by
  have hr := h (.Release l) hop
  simp only [checkRef] at hr
  by_cases hl : locks ≤ l.val
  · simp [hl] at hr
  · simp only [hl, if_false] at hr
    refine ⟨by omega, ?_⟩
    cases hh : (heldAfter locks (ops.take k))[l.val]? with
    | none => simp [hh] at hr
    | some b =>
      cases b with
      | false => simp [hh] at hr
      | true => rfl

private theorem valid_of_threadsWF {p : deadlock.join.Programs}
    (hthreads : p.threads.val.length ≤ 64) (hlocks : p.locks.val ≤ 4096)
    (h : ThreadsWF p.locks.val p.threads.val.length p.threads.val p.threads.val.length) :
    Valid p := by
  refine ⟨hthreads, hlocks, fun ops hops => ?_, fun ops hops op hop => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hops
    exact (h j hj _ (List.getElem?_eq_getElem hj)).1
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hops
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hop
    exact checkRef_ok_range p _ _ _ ((h j hj _ (List.getElem?_eq_getElem hj)).2 k hk _
      (List.getElem?_eq_getElem hk))

/-! ## Exact global consuming occurrences -/

/-- One actual consuming occurrence in the raw stored program family. -/
def Consumes (threads : List (alloc.vec.Vec deadlock.join.Op))
    (target : deadlock.join.JoinTarget) (thread position : ℕ) : Prop :=
  ∃ ops, threads[thread]? = some ops ∧ ops.val[position]? = some (.Join target)

/-- The constructor scans in increasing thread and then operation order. -/
def SiteBefore (thread position nextThread nextPosition : ℕ) : Prop :=
  thread < nextThread ∨ thread = nextThread ∧ position < nextPosition

def PriorConsumes (threads : List (alloc.vec.Vec deadlock.join.Op))
    (nextThread nextPosition : ℕ) (target : deadlock.join.JoinTarget)
    (thread position : ℕ) : Prop :=
  SiteBefore thread position nextThread nextPosition ∧ Consumes threads target thread position

/-- Every target has at most one consuming occurrence in the entire raw family. -/
def UniqueJoins (threads : List (alloc.vec.Vec deadlock.join.Op)) : Prop :=
  ∀ target i k j n, Consumes threads target i k → Consumes threads target j n → i = j ∧ k = n

/-- No target has repeated before the supplied scan boundary. -/
def UniqueBefore (threads : List (alloc.vec.Vec deadlock.join.Op)) (thread position : ℕ) :
    Prop :=
  ∀ target i k j n, PriorConsumes threads thread position target i k →
    PriorConsumes threads thread position target j n → i = j ∧ k = n

/-- A conflict records both actual occurrences, the unique first occurrence, and
the earliest repeated occurrence in scan order. -/
structure ConflictRecords (threads : List (alloc.vec.Vec deadlock.join.Op))
    (target : deadlock.join.JoinTarget) (first second : deadlock.Site) : Prop where
  firstOccurrence : Consumes threads target first.thread.val first.position.val
  secondOccurrence : Consumes threads target second.thread.val second.position.val
  before : SiteBefore first.thread.val first.position.val second.thread.val second.position.val
  earlier : UniqueBefore threads second.thread.val second.position.val
  firstUnique : ∀ i k, PriorConsumes threads second.thread.val second.position.val target i k →
    i = first.thread.val ∧ k = first.position.val

/-- The complete meaning of either stored linearity observation. -/
def LinearityRecords (threads : List (alloc.vec.Vec deadlock.join.Op)) :
    deadlock.join.JoinLinearity → Prop
  | .Linear => UniqueJoins threads
  | .Conflict target first second => ConflictRecords threads target first second

private theorem consumes_thread_lt {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {target : deadlock.join.JoinTarget} {i k : ℕ} (h : Consumes threads target i k) :
    i < threads.length := by
  obtain ⟨ops, hops, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hops).1

private theorem consumes_at_iff {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {ops : alloc.vec.Vec deadlock.join.Op} {m k : ℕ}
    (hops : threads[m]? = some ops) {target : deadlock.join.JoinTarget}
    (hop : ops.val[k]? = some (.Join target)) (t : deadlock.join.JoinTarget) :
    Consumes threads t m k ↔ t = target := by
  constructor
  · rintro ⟨ops', hops', hop'⟩
    have heq : ops' = ops := Option.some.inj (hops'.symm.trans hops)
    subst ops'
    exact deadlock.join.Op.Join.inj (Option.some.inj (hop'.symm.trans hop))
  · rintro rfl
    exact ⟨ops, hops, hop⟩

private theorem prior_step_iff (threads : List (alloc.vec.Vec deadlock.join.Op))
    (m n : ℕ) (target : deadlock.join.JoinTarget) (i k : ℕ) :
    PriorConsumes threads m (n + 1) target i k ↔
      PriorConsumes threads m n target i k ∨ i = m ∧ k = n ∧ Consumes threads target m n := by
  unfold PriorConsumes SiteBefore
  constructor
  · rintro ⟨hbefore, hconsumes⟩
    rcases hbefore with h | ⟨rfl, hk⟩
    · exact Or.inl ⟨Or.inl h, hconsumes⟩
    · rcases Nat.lt_or_ge k n with h | h
      · exact Or.inl ⟨Or.inr ⟨rfl, h⟩, hconsumes⟩
      · have : k = n := by omega
        subst k
        exact Or.inr ⟨rfl, rfl, hconsumes⟩
  · rintro (⟨hbefore, hconsumes⟩ | ⟨rfl, rfl, hconsumes⟩)
    · exact ⟨by rcases hbefore with h | ⟨h, hk⟩; exact Or.inl h; exact Or.inr ⟨h, by omega⟩,
        hconsumes⟩
    · exact ⟨Or.inr ⟨rfl, by omega⟩, hconsumes⟩

private theorem prior_end_iff {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {ops : alloc.vec.Vec deadlock.join.Op} {m : ℕ} (hops : threads[m]? = some ops)
    (target : deadlock.join.JoinTarget) (i k : ℕ) :
    PriorConsumes threads m ops.val.length target i k ↔
      PriorConsumes threads (m + 1) 0 target i k := by
  unfold PriorConsumes SiteBefore
  constructor
  · rintro ⟨hbefore, hconsumes⟩
    exact ⟨Or.inl (by rcases hbefore with h | ⟨h, -⟩ <;> omega), hconsumes⟩
  · rintro ⟨hbefore, hconsumes⟩
    have hi : i ≤ m := by rcases hbefore with h | ⟨-, h⟩ <;> omega
    by_cases him : i < m
    · exact ⟨Or.inl him, hconsumes⟩
    · have heq : i = m := by omega
      subst i
      obtain ⟨ops', hops', hop⟩ := hconsumes
      have heq : ops' = ops := Option.some.inj (hops'.symm.trans hops)
      subst ops'
      exact ⟨Or.inr ⟨rfl, (List.getElem?_eq_some_iff.mp hop).1⟩, ops, hops, hop⟩

private structure SeenTracks (threads : List (alloc.vec.Vec deadlock.join.Op))
    (thread position : ℕ) (seen : List deadlock.join.SeenJoin) : Prop where
  length : seen.length = threads.length
  value : ∀ target : deadlock.join.JoinTarget, target.val < threads.length →
    match seen[target.val]? with
    | none => False
    | some .Unseen => ∀ i k, ¬PriorConsumes threads thread position target i k
    | some (.Seen first) => PriorConsumes threads thread position target
        first.thread.val first.position.val ∧
        ∀ i k, PriorConsumes threads thread position target i k →
          i = first.thread.val ∧ k = first.position.val

private theorem seenTracks_boundary {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {m n m' n' : ℕ} {seen : List deadlock.join.SeenJoin} (h : SeenTracks threads m n seen)
    (heq : ∀ target i k, PriorConsumes threads m n target i k ↔
      PriorConsumes threads m' n' target i k) : SeenTracks threads m' n' seen := by
  refine ⟨h.length, fun target ht => ?_⟩
  simpa only [← heq] using h.value target ht

private theorem seenTracks_unique {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {m n : ℕ} {seen : List deadlock.join.SeenJoin} (h : SeenTracks threads m n seen)
    (ranged : ∀ target i k, Consumes threads target i k → target.val < threads.length) :
    UniqueBefore threads m n := by
  intro target i k j q hi hj
  have hv := h.value target (ranged target i k hi.2)
  cases hs : seen[target.val]? with
  | none => simp only [hs] at hv
  | some s =>
    rw [hs] at hv
    cases s with
    | Unseen => exact False.elim (hv i k hi)
    | Seen first =>
      obtain ⟨-, hfirst⟩ := hv
      obtain ⟨hi', hk'⟩ := hfirst i k hi
      obtain ⟨hj', hq'⟩ := hfirst j q hj
      exact ⟨hi'.trans hj'.symm, hk'.trans hq'.symm⟩

private theorem seenTracks_skip {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {ops : alloc.vec.Vec deadlock.join.Op} {m n : ℕ} {seen : List deadlock.join.SeenJoin}
    (h : SeenTracks threads m n seen) (hops : threads[m]? = some ops)
    (hno : ∀ target, ops.val[n]? ≠ some (.Join target)) :
    SeenTracks threads m (n + 1) seen := by
  apply seenTracks_boundary h
  intro target i k
  rw [prior_step_iff]
  constructor
  · exact Or.inl
  · rintro (h | ⟨rfl, rfl, ops', hops', hop⟩)
    · exact h
    · have heq : ops' = ops := Option.some.inj (hops'.symm.trans hops)
      subst ops'
      exact False.elim (hno target hop)

private theorem seenTracks_join {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {ops : alloc.vec.Vec deadlock.join.Op} {m n : ℕ} {seen : List deadlock.join.SeenJoin}
    (h : SeenTracks threads m n seen) (hops : threads[m]? = some ops)
    {target : deadlock.join.JoinTarget} (hop : ops.val[n]? = some (.Join target))
    (ht : target.val < threads.length) (hseen : seen[target.val]? = some .Unseen)
    (site : deadlock.Site) (hthread : site.thread.val = m) (hposition : site.position.val = n) :
    SeenTracks threads m (n + 1) (seen.set target.val (.Seen site)) := by
  have hnone := h.value target ht
  rw [hseen] at hnone
  refine ⟨by simpa using h.length, fun t ht' => ?_⟩
  by_cases heq : t = target
  · subst t
    have hlt : target.val < seen.length := by rw [h.length]; exact ht
    simp only [List.getElem?_set, hlt, if_true]
    refine ⟨?_, fun i k hi => ?_⟩
    · rw [hthread, hposition, prior_step_iff]
      exact Or.inr ⟨rfl, rfl, (consumes_at_iff hops hop target).mpr rfl⟩
    · rw [prior_step_iff] at hi
      rcases hi with hi | ⟨hi, hk, -⟩
      · exact False.elim (hnone i k hi)
      · exact ⟨hi.trans hthread.symm, hk.trans hposition.symm⟩
  · have hne : target.val ≠ t.val := by
      intro hval
      exact heq (UScalar.eq_of_val_eq hval.symm)
    simp only [List.getElem?_set, hne, if_false]
    have hsame : ∀ i k, PriorConsumes threads m n t i k ↔
        PriorConsumes threads m (n + 1) t i k := by
      intro i k
      rw [prior_step_iff]
      constructor
      · exact Or.inl
      · rintro (h | ⟨rfl, rfl, hc⟩)
        · exact h
        · exact False.elim (heq ((consumes_at_iff hops hop t).mp hc))
    simpa only [← hsame] using h.value t ht'

private theorem seenTracks_conflict {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {ops : alloc.vec.Vec deadlock.join.Op} {m n : ℕ} {seen : List deadlock.join.SeenJoin}
    (h : SeenTracks threads m n seen) (hops : threads[m]? = some ops)
    (ranged : ∀ target i k, Consumes threads target i k → target.val < threads.length)
    {target : deadlock.join.JoinTarget} (hop : ops.val[n]? = some (.Join target))
    {first : deadlock.Site} (hseen : seen[target.val]? = some (.Seen first))
    (site : deadlock.Site) (hthread : site.thread.val = m) (hposition : site.position.val = n) :
    ConflictRecords threads target first site := by
  have ht := ranged target m n ((consumes_at_iff hops hop target).mpr rfl)
  have hv := h.value target ht
  rw [hseen] at hv
  obtain ⟨hfirst, hunique⟩ := hv
  refine ⟨hfirst.2, ?_, ?_, ?_, ?_⟩
  · rw [hthread, hposition]
    exact (consumes_at_iff hops hop target).mpr rfl
  · simpa only [hthread, hposition] using hfirst.1
  · rw [hthread, hposition]
    exact seenTracks_unique h ranged
  · simpa only [hthread, hposition] using hunique

theorem linearityRecords_linear {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {linearity : deadlock.join.JoinLinearity} (h : LinearityRecords threads linearity) :
    linearity = .Linear ↔ UniqueJoins threads := by
  cases linearity with
  | Linear => exact ⟨fun _ => h, fun _ => rfl⟩
  | Conflict target first second =>
    constructor
    · intro h; cases h
    · intro hu
      obtain ⟨ht, hp⟩ := hu target _ _ _ _ h.firstOccurrence h.secondOccurrence
      have hb := h.before
      unfold SiteBefore at hb
      rcases hb with hb | ⟨-, hb⟩ <;> omega

theorem observe_join_spec (seen : Slice deadlock.join.SeenJoin)
    (target : deadlock.join.JoinTarget) (site : deadlock.Site) :
    ∃ q, deadlock.join.observe_join seen target site = ok q ∧
      match seen.val[target.val]? with
      | none => q.1 = .Linear ∧ q.2.val = seen.val
      | some .Unseen => q.1 = .Linear ∧ q.2.val = seen.val.set target.val (.Seen site)
      | some (.Seen first) => q.1 = .Conflict target first site ∧ q.2.val = seen.val := by
  unfold deadlock.join.observe_join
  simp only [target_index_eq, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut,
    bind_tc_ok, Slice.getElem?_Usize_eq, from_u8_val]
  cases hs : seen.val[target.val]? with
  | none =>
    exact ⟨_, rfl, rfl, by simp [Slice.set_opt, list_set_opt_none]⟩
  | some s =>
    cases s with
    | Unseen =>
      exact ⟨_, rfl, rfl, by simp [Slice.set_opt, list_set_opt_some]⟩
    | Seen first =>
      refine ⟨_, rfl, rfl, ?_⟩
      simp only [Slice.set_opt, list_set_opt_some, from_u8_val]
      have hlt : target.val < seen.val.length := (List.getElem?_eq_some_iff.mp hs).1
      have hget : seen.val[target.val]'hlt = .Seen first :=
        Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hs)
      rw [← hget, List.set_getElem_self]

private theorem targets_ranged_of_threadsWF {locks : ℕ}
    {threads : List (alloc.vec.Vec deadlock.join.Op)}
    (h : ThreadsWF locks threads.length threads threads.length) :
    ∀ target i k, Consumes threads target i k → target.val < threads.length := by
  intro target i k hc
  obtain ⟨ops, hops, hop⟩ := hc
  have hi := (List.getElem?_eq_some_iff.mp hops).1
  have hk := (List.getElem?_eq_some_iff.mp hop).1
  have hpass := (h i hi ops hops).2 k hk (.Join target) hop
  simp only [checkRef] at hpass
  by_cases ht : target.val < threads.length
  · exact ht
  · simp [ht] at hpass

private theorem seenTracks_initial (threads : List (alloc.vec.Vec deadlock.join.Op)) :
    SeenTracks threads 0 0 (List.replicate threads.length .Unseen) := by
  refine ⟨by simp, fun target ht => ?_⟩
  simp only [List.getElem?_replicate, ht, if_true]
  intro i k hc
  have hb := hc.1
  unfold SiteBefore at hb
  rcases hb with hb | ⟨-, hb⟩ <;> omega

private theorem seenTracks_complete {threads : List (alloc.vec.Vec deadlock.join.Op)}
    {seen : List deadlock.join.SeenJoin} (h : SeenTracks threads threads.length 0 seen)
    (ranged : ∀ target i k, Consumes threads target i k → target.val < threads.length) :
    UniqueJoins threads := by
  intro target i k j n hi hj
  exact seenTracks_unique h ranged target i k j n
    ⟨Or.inl (consumes_thread_lt hi), hi⟩ ⟨Or.inl (consumes_thread_lt hj), hj⟩

private def ThreadLinearityPost (threads : List (alloc.vec.Vec deadlock.join.Op)) (m : ℕ)
    (q : deadlock.join.JoinLinearity × Slice deadlock.join.SeenJoin) : Prop :=
  match q.1 with
  | .Linear => SeenTracks threads (m + 1) 0 q.2.val
  | .Conflict target first second => ConflictRecords threads target first second

private theorem thread_linearity_spec (threads : List (alloc.vec.Vec deadlock.join.Op))
    (m : ℕ) (thread : deadlock.ThreadId) (ops : alloc.vec.Vec deadlock.join.Op)
    (seen : Slice deadlock.join.SeenJoin)
    (hthread : thread.val = m) (hops : threads[m]? = some ops) (hlen : ops.val.length ≤ 4096)
    (ranged : ∀ target i k, Consumes threads target i k → target.val < threads.length)
    (hseen : SeenTracks threads m 0 seen.val) :
    ∃ q, deadlock.join.thread_linearity thread (alloc.vec.Vec.deref ops) seen = ok q ∧
      ThreadLinearityPost threads m q := by
  unfold deadlock.join.thread_linearity deadlock.join.thread_linearity_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.2.val ≤ ops.val.length ∧
      match q.1 with
      | .Linear => SeenTracks threads m q.2.2.val q.2.1.val
      | .Conflict target first second => ConflictRecords threads target first second)
    (measure := fun q => ops.val.length + 1 - q.2.2.val)
  · rintro ⟨linearity, seen, position⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    unfold deadlock.join.thread_linearity_loop.body
    cases linearity with
    | Conflict target first second => exact hinv
    | Linear =>
      by_cases hlt : position.val < ops.val.length
      · have hn : position < Slice.len (alloc.vec.Vec.deref ops) :=
          by simpa [Slice.len, alloc.vec.Vec.deref] using hlt
        have hidx : Slice.index_usize (alloc.vec.Vec.deref ops) position =
            ok ops.val[position.val] := by
          obtain ⟨_, hr, rfl⟩ := spec_imp_exists
            (Slice.index_usize_spec (alloc.vec.Vec.deref ops) position hlt)
          exact hr
        obtain ⟨p1, hp1, hpv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
        have hp1' : p1.val = position.val + 1 := by simpa using hpv
        have hdec : ops.val.length + 1 - p1.val < ops.val.length + 1 - position.val := by omega
        simp only [hn, if_true, hidx, bind_tc_ok]
        cases hop : ops.val[position.val] with
        | Acquire lock =>
          simp only [bind_tc_ok, hp1]
          refine ⟨⟨by show p1.val ≤ ops.val.length; omega, ?_⟩, hdec⟩
          change SeenTracks threads m p1.val seen.val
          rw [hp1']
          exact seenTracks_skip hinv hops (fun target h => by
            have hc := hop.symm.trans
              (Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h))
            cases hc)
        | Release lock =>
          simp only [bind_tc_ok, hp1]
          refine ⟨⟨by show p1.val ≤ ops.val.length; omega, ?_⟩, hdec⟩
          change SeenTracks threads m p1.val seen.val
          rw [hp1']
          exact seenTracks_skip hinv hops (fun target h => by
            have hc := hop.symm.trans
              (Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h))
            cases hc)
        | Join target =>
          simp only [deadlock.site_at, lift, bind_tc_ok]
          have hpos : (UScalar.cast .U16 position).val = position.val :=
            cast_u16_val position (by omega)
          have hop' : ops.val[position.val]? = some (.Join target) :=
            (List.getElem?_eq_getElem hlt).trans (congrArg some hop)
          have hconsumes : Consumes threads target m position.val :=
            ⟨ops, hops, hop'⟩
          have ht := ranged target m position.val hconsumes
          obtain ⟨⟨out, seen'⟩, hout, hpost⟩ :=
            observe_join_spec seen target ⟨thread, UScalar.cast .U16 position⟩
          rw [hout]
          simp only [bind_tc_ok, hp1]
          cases hs : seen.val[target.val]? with
          | none =>
            have hv := hinv.value target ht
            simp only [hs] at hv
          | some previous =>
            rw [hs] at hpost
            cases previous with
            | Unseen =>
              obtain ⟨rfl, hval⟩ := hpost
              refine ⟨⟨by show p1.val ≤ ops.val.length; omega, ?_⟩, hdec⟩
              change SeenTracks threads m p1.val seen'.val
              rw [hp1', hval]
              exact seenTracks_join hinv hops hop' ht hs
                ⟨thread, UScalar.cast .U16 position⟩ hthread hpos
            | Seen first =>
              obtain ⟨rfl, -⟩ := hpost
              refine ⟨⟨by show p1.val ≤ ops.val.length; omega, ?_⟩, hdec⟩
              exact seenTracks_conflict hinv hops ranged hop' hs
                ⟨thread, UScalar.cast .U16 position⟩ hthread hpos
      · have hn : ¬position < Slice.len (alloc.vec.Vec.deref ops) :=
          by simpa [Slice.len, alloc.vec.Vec.deref] using hlt
        simp only [hn, if_false, spec_ok]
        have heq : position.val = ops.val.length := by omega
        apply seenTracks_boundary hinv
        intro target i k
        rw [heq]
        exact prior_end_iff hops target i k
  · exact ⟨by simp, hseen⟩

/-- On bounded programs with in-range consuming targets, the metadata scan answers
and records either global uniqueness or the first concrete conflict. -/
theorem global_linearity_spec (threads : Slice (alloc.vec.Vec deadlock.join.Op))
    (hthreads : threads.val.length ≤ 64)
    (hlength : ∀ ops ∈ threads.val, ops.val.length ≤ 4096)
    (ranged : ∀ target i k, Consumes threads.val target i k → target.val < threads.val.length) :
    ∃ linearity, deadlock.join.global_linearity threads = ok linearity ∧
      LinearityRecords threads.val linearity := by
  unfold deadlock.join.global_linearity
  obtain ⟨v, hv, hval⟩ := from_elem_eq deadlock.join.SeenJoin.Insts.CoreCloneClone
    .Unseen (Slice.len threads) rfl
  simp only [hv, bind_tc_ok]
  unfold deadlock.join.global_linearity_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.2.2.val ≤ threads.val.length ∧
      match q.1 with
      | .Linear => SeenTracks threads.val q.2.2.val 0 q.2.1.val
      | .Conflict target first second => ConflictRecords threads.val target first second)
    (measure := fun q => threads.val.length + 1 - q.2.2.val)
  · rintro ⟨linearity, seen, index⟩ ⟨hle, hinv⟩
    dsimp only at hle hinv ⊢
    unfold deadlock.join.global_linearity_loop.body
    cases linearity with
    | Conflict target first second => exact hinv
    | Linear =>
      by_cases hlt : index.val < threads.val.length
      · have hn : index < Slice.len threads := by simpa [Slice.len] using hlt
        have hidx : Slice.index_usize threads index = ok threads.val[index.val] := by
          obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec threads index hlt)
          exact hr
        have ht : (UScalar.cast .U8 index).val = index.val := cast_u8_val index (by omega)
        have hops : threads.val[index.val]? = some threads.val[index.val] :=
          List.getElem?_eq_getElem hlt
        obtain ⟨⟨out, seen'⟩, hout, hpost⟩ := thread_linearity_spec threads.val index.val
          (UScalar.cast .U8 index) threads.val[index.val] (alloc.vec.Vec.deref seen)
          ht hops (hlength _ (List.getElem_mem hlt)) ranged hinv
        obtain ⟨i1, hi1, hiv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hiv' : i1.val = index.val + 1 := by simpa using hiv
        have hdec : threads.val.length + 1 - i1.val < threads.val.length + 1 - index.val := by
          omega
        simp only [hn, if_true, thread_at_eq, hidx, bind_tc_ok, alloc.vec.Vec.deref_mut,
          lift, uncurry_apply_pair]
        have hcall : deadlock.join.thread_linearity (UScalar.cast .U8 index)
            (alloc.vec.Vec.deref threads.val[index.val]) ⟨seen.val, seen.property⟩ =
            ok (out, seen') := hout
        rw [hcall]
        simp only [bind_tc_ok, hi1]
        refine ⟨⟨by show i1.val ≤ threads.val.length; omega, ?_⟩, hdec⟩
        cases out with
        | Linear =>
          change SeenTracks threads.val i1.val 0 seen'.val
          rw [hiv']
          exact hpost
        | Conflict target first second => exact hpost
      · have hn : ¬index < Slice.len threads := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        have heq : index.val = threads.val.length := by omega
        exact seenTracks_complete (seen := seen.val) (by simpa only [heq] using hinv) ranged
  · refine ⟨by simp, ?_⟩
    change SeenTracks threads.val 0 0 v.val
    rw [hval]
    exact seenTracks_initial threads.val

/-! ## The successful constructor and its exact refusal evidence -/

/-- The validated constructor's complete generated-carrier facts. -/
structure Built (p : deadlock.join.Programs) : Prop where
  valid : Valid p
  wellFormed : ThreadsWF p.locks.val p.threads.val.length p.threads.val p.threads.val.length
  balance : BalanceRecords p.locks.val p.threads.val p.threads.val.length p.balance
  linearity : LinearityRecords p.threads.val p.join_linearity

theorem Built.balanced {p : deadlock.join.Programs} (h : Built p) :
    p.balance = .Balanced ↔ Released p.locks.val p.threads.val p.threads.val.length :=
  balanceRecords_balanced h.balance

theorem Built.joinLinear {p : deadlock.join.Programs} (h : Built p) :
    p.join_linearity = .Linear ↔ UniqueJoins p.threads.val :=
  linearityRecords_linear h.linearity

/-- Constructor refusal precedence: thread limit, then lock limit, then the first
thread's length or operation refusal. -/
def NewRefusal (locks : Std.Usize) (threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op))
    (e : deadlock.join.ProgramError) : Prop :=
  (64 < threads.val.length ∧ e = .TooManyThreads (alloc.vec.Vec.len threads)) ∨
    (threads.val.length ≤ 64 ∧ 4096 < locks.val ∧ e = .TooManyLocks locks) ∨
    (threads.val.length ≤ 64 ∧ locks.val ≤ 4096 ∧ ValidationRefusal locks.val threads.val e)

/-- The generated constructor answers on every input. Acceptance preserves its
inputs, establishes validity and release-WF, and records both metadata exactly. -/
theorem new_spec (locks : Std.Usize) (threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)) :
    ∃ r, deadlock.join.Programs.new locks threads = ok r ∧
      match r with
      | .Ok p => p.threads = threads ∧ p.locks.val = locks.val ∧ Built p
      | .Err e => NewRefusal locks threads e := by
  unfold deadlock.join.Programs.new
  by_cases hthreads : alloc.vec.Vec.len threads > deadlock.MAX_THREADS
  · simp only [hthreads, if_true]
    refine ⟨_, rfl, Or.inl ⟨?_, rfl⟩⟩
    have := max_threads_val
    simp only [alloc.vec.Vec.len, gt_iff_lt] at hthreads
    scalar_tac
  · simp only [hthreads, if_false]
    have hn : threads.val.length ≤ 64 := by
      have := max_threads_val
      simp only [alloc.vec.Vec.len, gt_iff_lt, not_lt] at hthreads
      scalar_tac
    by_cases hlocks : locks > deadlock.MAX_LOCKS
    · simp only [hlocks, if_true]
      refine ⟨_, rfl, Or.inr (Or.inl ⟨hn, ?_, rfl⟩)⟩
      have := max_locks_val
      simp only [gt_iff_lt] at hlocks
      scalar_tac
    · simp only [hlocks, if_false, deadlock.lock_count, bind_tc_ok]
      have hl : locks.val ≤ 4096 := by
        have := max_locks_val
        simp only [gt_iff_lt, not_lt] at hlocks
        scalar_tac
      have hcount : (UScalar.cast .U16 locks).val = locks.val :=
        cast_u16_val locks (by omega)
      obtain ⟨r, hr, hpost⟩ := validate_spec (alloc.vec.Vec.deref threads)
        (UScalar.cast .U16 locks) hn
      simp only [hr, bind_tc_ok]
      cases r with
      | Err e =>
        refine ⟨_, rfl, Or.inr (Or.inr ⟨hn, hl, ?_⟩)⟩
        change ValidationRefusal (UScalar.cast .U16 locks).val threads.val e at hpost
        rw [hcount] at hpost
        exact hpost
      | Ok balance =>
        obtain ⟨hwf, hbal⟩ := hpost
        have hlen : ∀ ops ∈ threads.val, ops.val.length ≤ 4096 := by
          intro ops hops
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hops
          exact (hwf j hj _ (List.getElem?_eq_getElem hj)).1
        obtain ⟨linearity, hlin, hlinpost⟩ := global_linearity_spec (alloc.vec.Vec.deref threads)
          hn hlen (targets_ranged_of_threadsWF hwf)
        simp only [hlin, bind_tc_ok]
        refine ⟨_, rfl, rfl, hcount, ?_⟩
        exact ⟨valid_of_threadsWF hn (by rw [hcount]; exact hl) hwf, hwf, hbal, hlinpost⟩

theorem new_accepted {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)} {p : deadlock.join.Programs}
    (h : deadlock.join.Programs.new locks threads = ok (.Ok p)) :
    p.threads = threads ∧ p.locks.val = locks.val ∧ Built p := by
  obtain ⟨r, hr, hpost⟩ := new_spec locks threads
  have heq : r = .Ok p := ok.inj (hr.symm.trans h)
  subst r
  exact hpost

theorem extraction_root_spec (locks : Std.Usize)
    (threads : alloc.vec.Vec (alloc.vec.Vec deadlock.join.Op)) :
    ∃ r, deadlock.join.join_programs_extraction_root locks threads = ok r ∧
      match r with
      | .Ok p => p.threads = threads ∧ p.locks.val = locks.val ∧ Built p
      | .Err e => NewRefusal locks threads e := by
  simpa only [deadlock.join.join_programs_extraction_root] using new_spec locks threads

end Kripke.Join

/-- info: 'Kripke.Join.heldAfter_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Join.heldAfter_length

/-- info: 'Kripke.Join.heldAfter_take_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.heldAfter_take_succ

/-- info: 'Kripke.Join.record_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.record_spec

/-- info: 'Kripke.Join.check_op_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.check_op_eq

/-- info: 'Kripke.Join.validation_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.validation_scan

/-- info: 'Kripke.Join.first_held_min_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.first_held_min_spec

/-- info: 'Kripke.Join.validate_thread_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.validate_thread_spec

/-- info: 'Kripke.Join.balanceRecords_balanced' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Join.balanceRecords_balanced

/-- info: 'Kripke.Join.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.validate_spec

/-- info: 'Kripke.Join.wellFormedAt_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.wellFormedAt_release

/-- info: 'Kripke.Join.linearityRecords_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.linearityRecords_linear

/-- info: 'Kripke.Join.observe_join_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.observe_join_spec

/-- info: 'Kripke.Join.global_linearity_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.global_linearity_spec

/-- info: 'Kripke.Join.Built.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Built.balanced

/-- info: 'Kripke.Join.Built.joinLinear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Built.joinLinear

/-- info: 'Kripke.Join.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.new_spec

/-- info: 'Kripke.Join.new_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.new_accepted

/-- info: 'Kripke.Join.extraction_root_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.extraction_root_spec
