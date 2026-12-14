import Kripke.Proofs

/-! Facts about the generated lock-program model, over generated code only: exact state
    equality, callback totality, the root, one step per thread slot, finality, the
    held-set scan, validation, and the order check. `diagnose` has no theorem here. -/

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Kripke.Locks

abbrev model := deadlock.Programs.Insts.MinervaKripkeModelLockStateThreadIdMalformed
abbrev invariant := deadlock.Unconstrained.Insts.MinervaKripkeInvariantLockStateInfallible
abbrev final := deadlock.Programs.Insts.MinervaKripkeFinalLockStateUnfinished

/-! ## Primitive readings -/

private theorem slice_get {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

/-- An equality call that answers, and answers `true` exactly on equal values. -/
def Decides {α : Type} (f : α → α → Result Bool) : Prop :=
  ∀ x y, ∃ r, f x y = ok r ∧ (r = true ↔ x = y)

theorem u16_eq : Decides core.cmp.PartialEqU16.eq := by
  intro a b
  refine ⟨_, by simp [liftFun2, core.cmp.impls.PartialEqU16.eq]; rfl, ?_⟩
  simp

private theorem holder_disc_free : deadlock.Holder.Free.read_discriminant = 0#isize := rfl

private theorem holder_disc_held (t : deadlock.ThreadId) :
    (deadlock.Holder.Held t).read_discriminant = 1#isize := rfl

theorem holder_eq : Decides deadlock.Holder.Insts.CoreCmpPartialEqHolder.eq := by
  intro a b
  cases a <;> cases b <;>
    simp [deadlock.Holder.Insts.CoreCmpPartialEqHolder.eq, holder_disc_free, holder_disc_held,
      deadlock.ThreadId.Insts.CoreCmpPartialEqThreadId.eq]

/-- Element-wise equality through `List.allM` over a zip. -/
private theorem allM_zip {α : Type} (f : α → α → Result Bool) (hf : Decides f) :
    ∀ l₀ l₁ : List α, l₀.length = l₁.length →
      ∃ r, List.allM (fun (p : α × α) => f p.1 p.2) (List.zip l₀ l₁) = ok r ∧
        (r = true ↔ l₀ = l₁)
  | [], [], _ => ⟨true, rfl, by simp⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    obtain ⟨r, hr, hiff⟩ := hf x y
    simp only [List.zip_cons_cons, List.allM, hr, bind_tc_ok]
    cases r with
    | true =>
      obtain ⟨r', hr', hiff'⟩ := allM_zip f hf xs ys (by simpa using h)
      refine ⟨r', hr', ?_⟩
      rw [hiff', List.cons.injEq]
      exact ⟨fun h => ⟨hiff.mp rfl, h⟩, fun h => h.2⟩
    | false =>
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, List.cons.injEq, not_and]
      intro hxy
      exact absurd (hiff.mpr hxy) (by simp)

theorem vec_eq {α : Type} (inst : core.cmp.PartialEq α α) (hf : Decides inst.eq) :
    Decides (alloc.vec.partial_eq.PartialEqVec.eq inst) := by
  intro v₀ v₁
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  by_cases hl : v₀.length = v₁.length
  · rw [if_pos hl]
    obtain ⟨r, hr, hiff⟩ := allM_zip inst.eq hf v₀.val v₁.val hl
    exact ⟨r, hr, hiff.trans Subtype.ext_iff.symm⟩
  · rw [if_neg hl]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => hl (h ▸ rfl)

/-- Derived equality on lock states is exact. -/
theorem state_eq : Decides model.corecmpEqInst.partialEqInst.eq := by
  intro a b
  simp only [deadlock.LockState.Insts.CoreCmpPartialEqLockState.eq]
  obtain ⟨r, hr, hiff⟩ := vec_eq core.cmp.PartialEqU16 u16_eq a.next b.next
  rw [hr]
  simp only [bind_tc_ok]
  cases r with
  | true =>
    obtain ⟨r', hr', hiff'⟩ :=
      vec_eq deadlock.Holder.Insts.CoreCmpPartialEqHolder holder_eq a.holder b.holder
    refine ⟨r', by simpa using hr', ?_⟩
    rw [hiff']
    rcases a with ⟨an, ah⟩
    rcases b with ⟨bn, bh⟩
    have hn : an = bn := hiff.mp rfl
    subst hn
    simp
  | false =>
    refine ⟨false, by simp, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro h
    exact absurd (hiff.mpr (h ▸ rfl)) (by simp)

theorem eq_sound : Kripke.EqSound model := by
  intro a b h
  obtain ⟨r, hr, hiff⟩ := state_eq a b
  rw [hr] at h
  exact hiff.mp (ok.inj h)

/-! ## Helper equations -/

theorem position_at_eq (next : Slice Std.U16) (i : Std.Usize) :
    deadlock.position_at next i = ok next.val[i.val]? := by
  unfold deadlock.position_at
  simp only [slice_get, bind_tc_ok]
  cases next.val[i.val]? <;> rfl

theorem holder_at_eq (holder : Slice deadlock.Holder) (i : Std.Usize) :
    deadlock.holder_at holder i = ok holder.val[i.val]? := by
  unfold deadlock.holder_at
  simp only [slice_get, bind_tc_ok]
  cases holder.val[i.val]? <;> rfl

theorem op_at_eq (ops : Slice deadlock.Op) (i : Std.Usize) :
    deadlock.op_at ops i = ok ops.val[i.val]? := by
  unfold deadlock.op_at
  simp only [slice_get, bind_tc_ok]
  cases ops.val[i.val]? <;> rfl

theorem length_at_eq (threads : Slice (alloc.vec.Vec deadlock.Op)) (i : Std.Usize) :
    deadlock.length_at threads i = ok (threads.val[i.val]?.map alloc.vec.Vec.len) := by
  unfold deadlock.length_at
  simp only [slice_get, bind_tc_ok]
  cases threads.val[i.val]? <;> rfl

theorem held_at_eq (held : Slice Bool) (i : Std.Usize) :
    deadlock.held_at held i = ok (held.val[i.val]?.getD false) := by
  unfold deadlock.held_at
  simp only [slice_get, bind_tc_ok]
  cases held.val[i.val]? <;> rfl

theorem thread_at_eq (i : Std.Usize) : deadlock.thread_at i = ok (UScalar.cast .U8 i) := rfl

theorem lock_index_eq (l : deadlock.LockId) :
    deadlock.LockId.index l = ok (core.convert.num.FromUsizeU16.from l) := rfl

@[simp] theorem from_u16_val (l : Std.U16) : (core.convert.num.FromUsizeU16.from l).val = l.val :=
  core.convert.num.FromUsizeU16.from_val_eq l

/-- The step data of `fire`, as a reference function. -/
def fireRef (s : deadlock.LockState) (i : Std.Usize) (ops : Slice deadlock.Op) :
    core.result.Result (Option deadlock.Move) deadlock.Malformed :=
  match s.next.val[i.val]? with
  | none => .Err ()
  | some q =>
    if q.val = ops.length then .Ok none
    else
      match ops.val[q.val]? with
      | none => .Err ()
      | some (.Acquire l) =>
        match s.holder.val[l.val]? with
        | none => .Err ()
        | some .Free => .Ok (some ⟨q, l, .Held (UScalar.cast .U8 i)⟩)
        | some (.Held _) => .Ok none
      | some (.Release l) =>
        match s.holder.val[l.val]? with
        | none => .Err ()
        | some .Free => .Ok none
        | some (.Held t) => if t = UScalar.cast .U8 i then .Ok (some ⟨q, l, .Free⟩) else .Ok none

theorem fire_eq (s : deadlock.LockState) (i : Std.Usize) (ops : Slice deadlock.Op) :
    deadlock.fire s i ops = ok (fireRef s i ops) := by
  unfold deadlock.fire fireRef
  simp only [alloc.vec.Vec.deref, position_at_eq, bind_tc_ok]
  cases hq : s.next.val[i.val]? with
  | none => rfl
  | some q =>
    simp only [lift, bind_tc_ok, Slice.len]
    by_cases hlen : q.val = ops.length
    · have : core.convert.num.FromUsizeU16.from q = Slice.len ops := by
        apply UScalar.eq_of_val_eq; simp [hlen]
      simp [this, hlen]
    · have : core.convert.num.FromUsizeU16.from q ≠ Slice.len ops := by
        intro h; apply hlen; have := congrArg UScalar.val h; simpa using this
      simp only [this, hlen, if_false, op_at_eq, bind_tc_ok, from_u16_val, thread_at_eq]
      cases hop : ops.val[q.val]? with
      | none => rfl
      | some op =>
        cases op with
        | Acquire l =>
          simp only [holder_at_eq, lock_index_eq, from_u16_val, bind_tc_ok]
          cases hh : s.holder.val[l.val]? with
          | none => rfl
          | some h => cases h <;> rfl
        | Release l =>
          simp only [holder_at_eq, lock_index_eq, from_u16_val, bind_tc_ok]
          cases hh : s.holder.val[l.val]? with
          | none => rfl
          | some h =>
            simp only
            obtain ⟨r, hr, hiff⟩ := holder_eq h (.Held (UScalar.cast .U8 i))
            rw [hr]
            simp only [bind_tc_ok]
            cases h with
            | Free =>
              have : r = false := by
                cases r
                · rfl
                · exact absurd (hiff.mp rfl) (by simp)
              subst this; rfl
            | Held t =>
              by_cases ht : t = UScalar.cast .U8 i
              · have : r = true := hiff.mpr (by rw [ht])
                subst this; simp [ht]
              · have : r = false := by
                  cases r
                  · rfl
                  · exact absurd (by simpa using hiff.mp rfl) ht
                subst this; simp [ht]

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

private theorem clone_u16 (v : alloc.vec.Vec Std.U16) :
    alloc.vec.CloneVec.clone core.clone.CloneU16 v = ok v := by
  obtain ⟨w, hw, heq⟩ := spec_imp_exists (Slice.clone_spec (s := v)
    (clone := core.clone.CloneU16.clone) (by intro x _; rfl))
  simp only [alloc.vec.CloneVec.clone]
  rw [hw]
  exact congrArg ok heq.symm

private theorem clone_holder (v : alloc.vec.Vec deadlock.Holder) :
    alloc.vec.CloneVec.clone deadlock.Holder.Insts.CoreCloneClone v = ok v := by
  obtain ⟨w, hw, heq⟩ := spec_imp_exists (Slice.clone_spec (s := v)
    (clone := deadlock.Holder.Insts.CoreCloneClone.clone) (by intro x _; rfl))
  simp only [alloc.vec.CloneVec.clone]
  rw [hw]
  exact congrArg ok heq.symm

/-- Positions of a state, as naturals. -/
def positions (s : deadlock.LockState) : List ℕ := s.next.val.map (·.val)

/-- The state after an enabled step: the position advances by one and only the step's
lock changes holder. -/
theorem advance_spec (s : deadlock.LockState) (i : Std.Usize) (m : deadlock.Move) :
    ∃ r, deadlock.advance s i m = ok r ∧
      match r with
      | .Ok t => m.position.val + 1 ≤ U16.max ∧ i.val < s.next.val.length ∧
          m.lock.val < s.holder.val.length ∧
          positions t = (positions s).set i.val (m.position.val + 1) ∧
          t.holder.val = s.holder.val.set m.lock.val m.holder
      | .Err _ => ¬(m.position.val + 1 ≤ U16.max ∧ i.val < s.next.val.length ∧
          m.lock.val < s.holder.val.length) := by
  unfold deadlock.advance
  have hca := U16.checked_add_bv_spec m.position 1#u16
  cases hc : U16.checked_add m.position 1#u16 with
  | none =>
    rw [hc] at hca
    simp only [lift, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp at hca
    omega
  | some following =>
    rw [hc] at hca
    simp at hca
    obtain ⟨hfit, hval, _⟩ := hca
    simp only [lift, bind_tc_ok, clone_u16, clone_holder, alloc.vec.Vec.deref_mut,
      core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, lock_index_eq]
    simp only [uncurry_apply_pair]
    simp only [Slice.getElem?_Usize_eq, from_u16_val]
    by_cases hi : i.val < s.next.val.length
    · by_cases hl : m.lock.val < s.holder.val.length
      · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl]
        refine ⟨_, rfl, by scalar_tac, hi, hl, ?_, ?_⟩
        · simp only [positions, Slice.set_opt, list_set_opt_some, List.map_set, hval]
        · simp only [Slice.set_opt, list_set_opt_some, from_u16_val]
      · simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_none (not_lt.mp hl)]
        exact ⟨_, rfl, fun h => hl h.2.2⟩
    · simp only [List.getElem?_eq_none (not_lt.mp hi)]
      exact ⟨_, rfl, fun h => hi h.2.1⟩

theorem state_ext {a b : deadlock.LockState} (hn : positions a = positions b)
    (hh : a.holder.val = b.holder.val) : a = b := by
  rcases a with ⟨⟨an, ahn⟩, ⟨ah, ahh⟩⟩
  rcases b with ⟨⟨bn, bhn⟩, ⟨bh, bhh⟩⟩
  simp only [positions] at hn hh
  have : an = bn := List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) hn
  subst this; subst hh
  rfl

/-- Thread `i` takes its next operation from `s` to `t`: the operation is enabled, the
position advances by one, and only the operation's lock changes holder. -/
def Moves (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize)
    (t : deadlock.LockState) : Prop :=
  ∃ ops q op, p.threads.val[i.val]? = some ops ∧ s.next.val[i.val]? = some q ∧
    ops.val[q.val]? = some op ∧ q.val + 1 ≤ U16.max ∧
    positions t = (positions s).set i.val (q.val + 1) ∧
    match op with
    | .Acquire l => s.holder.val[l.val]? = some .Free ∧
        t.holder.val = s.holder.val.set l.val (.Held (UScalar.cast .U8 i))
    | .Release l => s.holder.val[l.val]? = some (.Held (UScalar.cast .U8 i)) ∧
        t.holder.val = s.holder.val.set l.val .Free

/-- The slot answer after an advance. -/
def stepOf (i : Std.Usize) :
    core.result.Result deadlock.LockState deadlock.Malformed →
      Result (core.result.Result (kripke.Successor deadlock.LockState deadlock.ThreadId)
        deadlock.Malformed)
  | .Ok t => ok (.Ok (.Step (UScalar.cast .U8 i) t))
  | .Err e => ok (.Err e)

theorem successor_eq (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize) :
    model.successor p s i =
      match p.threads.val[i.val]? with
      | none => ok (.Ok .End)
      | some ops =>
        match fireRef s i ⟨ops.val, ops.property⟩ with
        | .Err e => ok (.Err e)
        | .Ok none => ok (.Ok .Disabled)
        | .Ok (some mv) => Bind.bind (deadlock.advance s i mv) (stepOf i) := by
  simp only [deadlock.Programs.Insts.MinervaKripkeModelLockStateThreadIdMalformed.successor,
    alloc.vec.Vec.deref, slice_get, bind_tc_ok]
  cases p.threads.val[i.val]? with
  | none => rfl
  | some ops =>
    simp only [fire_eq, bind_tc_ok]
    cases fireRef s i ⟨ops.val, ops.property⟩ with
    | Err e => rfl
    | Ok o =>
      cases o with
      | none => rfl
      | some mv =>
        simp only [bind_tc_ok, thread_at_eq]
        congr 1

/-- Past the last thread the row ends. -/
theorem successor_end (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize)
    (hi : p.threads.val.length ≤ i.val) : model.successor p s i = ok (.Ok .End) := by
  rw [successor_eq, List.getElem?_eq_none hi]

private theorem bind_advance_step (s : deadlock.LockState) (i : Std.Usize) (mv : deadlock.Move)
    (a : deadlock.ThreadId) (t : deadlock.LockState) :
    Bind.bind (deadlock.advance s i mv) (stepOf i) = ok (.Ok (.Step a t)) ↔
      a = UScalar.cast .U8 i ∧ mv.position.val + 1 ≤ U16.max ∧ i.val < s.next.val.length ∧
        mv.lock.val < s.holder.val.length ∧
        positions t = (positions s).set i.val (mv.position.val + 1) ∧
        t.holder.val = s.holder.val.set mv.lock.val mv.holder := by
  obtain ⟨r, hr, hp⟩ := advance_spec s i mv
  rw [hr]
  simp only [bind_tc_ok]
  cases r with
  | Err e =>
    simp only [stepOf]
    constructor
    · intro h; cases h
    · rintro ⟨_, h1, h2, h3, _⟩; exact absurd ⟨h1, h2, h3⟩ hp
  | Ok t' =>
    simp only [stepOf]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hp
    constructor
    · intro h
      simp only [ok.injEq, core.result.Result.Ok.injEq, kripke.Successor.Step.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, h1, h2, h3, h4, h5⟩
    · rintro ⟨rfl, -, -, -, h4', h5'⟩
      rw [state_ext (h4.trans h4'.symm) (h5.trans h5'.symm)]

/-- The step data of an enabled thread. -/
theorem fireRef_some (s : deadlock.LockState) (i : Std.Usize) (ops : Slice deadlock.Op)
    (mv : deadlock.Move) :
    fireRef s i ops = .Ok (some mv) ↔
      ∃ q op, s.next.val[i.val]? = some q ∧ ops.val[q.val]? = some op ∧ mv.position = q ∧
        match op with
        | .Acquire l => s.holder.val[l.val]? = some .Free ∧ mv.lock = l ∧
            mv.holder = .Held (UScalar.cast .U8 i)
        | .Release l => s.holder.val[l.val]? = some (.Held (UScalar.cast .U8 i)) ∧
            mv.lock = l ∧ mv.holder = .Free := by
  unfold fireRef
  split
  · rename_i hq
    constructor
    · intro h; cases h
    · rintro ⟨q, op, h, -⟩
      exact absurd (h.symm.trans hq) (by simp)
  · rename_i q hq
    split
    · rename_i hlen
      constructor
      · intro h; cases h
      · rintro ⟨q', op, h, hop, -⟩
        cases (Option.some.inj (h.symm.trans hq))
        have := (List.getElem?_eq_some_iff.mp hop).1
        simp only [Slice.length] at hlen
        omega
    · rename_i hlen
      split
      · rename_i hop
        constructor
        · intro h; cases h
        · rintro ⟨q', op, h, hop', -⟩
          cases (Option.some.inj (h.symm.trans hq))
          exact absurd (hop'.symm.trans hop) (by simp)
      · rename_i l hop
        split
        · rename_i hh
          constructor
          · intro h; cases h
          · rintro ⟨q', op, h, hop', -, hrest⟩
            cases (Option.some.inj (h.symm.trans hq))
            cases (Option.some.inj (hop'.symm.trans hop))
            exact absurd (hrest.1.symm.trans hh) (by simp)
        · rename_i hh
          constructor
          · intro h
            cases h
            exact ⟨q, _, hq, hop, rfl, hh, rfl, rfl⟩
          · rintro ⟨q', op, h, hop', hpos, hrest⟩
            cases (Option.some.inj (h.symm.trans hq))
            cases (Option.some.inj (hop'.symm.trans hop))
            obtain ⟨-, hl, hhold⟩ := hrest
            rcases mv with ⟨mq, ml, mh⟩
            simp only at hpos hl hhold
            subst hpos hl hhold
            rfl
        · rename_i u hh
          constructor
          · intro h; cases h
          · rintro ⟨q', op, h, hop', -, hrest⟩
            cases (Option.some.inj (h.symm.trans hq))
            cases (Option.some.inj (hop'.symm.trans hop))
            exact absurd (hrest.1.symm.trans hh) (by simp)
      · rename_i l hop
        split
        · rename_i hh
          constructor
          · intro h; cases h
          · rintro ⟨q', op, h, hop', -, hrest⟩
            cases (Option.some.inj (h.symm.trans hq))
            cases (Option.some.inj (hop'.symm.trans hop))
            exact absurd (hrest.1.symm.trans hh) (by simp)
        · rename_i hh
          constructor
          · intro h; cases h
          · rintro ⟨q', op, h, hop', -, hrest⟩
            cases (Option.some.inj (h.symm.trans hq))
            cases (Option.some.inj (hop'.symm.trans hop))
            exact absurd (hrest.1.symm.trans hh) (by simp)
        · rename_i u hh
          split
          · rename_i hu
            subst hu
            constructor
            · intro h
              cases h
              exact ⟨q, _, hq, hop, rfl, hh, rfl, rfl⟩
            · rintro ⟨q', op, h, hop', hpos, hrest⟩
              cases (Option.some.inj (h.symm.trans hq))
              cases (Option.some.inj (hop'.symm.trans hop))
              obtain ⟨-, hl, hhold⟩ := hrest
              rcases mv with ⟨mq, ml, mh⟩
              simp only at hpos hl hhold
              subst hpos hl hhold
              rfl
          · rename_i hu
            constructor
            · intro h; cases h
            · rintro ⟨q', op, h, hop', -, hrest⟩
              cases (Option.some.inj (h.symm.trans hq))
              cases (Option.some.inj (hop'.symm.trans hop))
              have := hrest.1.symm.trans hh
              simp only [Option.some.injEq, deadlock.Holder.Held.injEq] at this
              exact absurd this.symm hu

/-- A move is a `fire` result followed by its advance. -/
theorem moves_iff (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize)
    (t : deadlock.LockState) :
    Moves p s i t ↔ ∃ ops mv, p.threads.val[i.val]? = some ops ∧
      fireRef s i ⟨ops.val, ops.property⟩ = .Ok (some mv) ∧ mv.position.val + 1 ≤ U16.max ∧
      positions t = (positions s).set i.val (mv.position.val + 1) ∧
      t.holder.val = s.holder.val.set mv.lock.val mv.holder := by
  constructor
  · rintro ⟨ops, q, op, hops, hq, hop, hfit, hpos, hrest⟩
    cases op with
    | Acquire l =>
      obtain ⟨hh, hth⟩ := hrest
      exact ⟨ops, ⟨q, l, .Held (UScalar.cast .U8 i)⟩, hops,
        (fireRef_some _ _ _ _).mpr ⟨q, _, hq, hop, rfl, hh, rfl, rfl⟩, hfit, hpos, hth⟩
    | Release l =>
      obtain ⟨hh, hth⟩ := hrest
      exact ⟨ops, ⟨q, l, .Free⟩, hops,
        (fireRef_some _ _ _ _).mpr ⟨q, _, hq, hop, rfl, hh, rfl, rfl⟩, hfit, hpos, hth⟩
  · rintro ⟨ops, mv, hops, hf, hfit, hpos, hth⟩
    obtain ⟨q, op, hq, hop, rfl, hrest⟩ := (fireRef_some _ _ _ _).mp hf
    refine ⟨ops, mv.position, op, hops, hq, hop, hfit, hpos, ?_⟩
    cases op with
    | Acquire l =>
      obtain ⟨hh, hl, hholder⟩ := hrest
      exact ⟨hh, by rw [hth, hl, hholder]⟩
    | Release l =>
      obtain ⟨hh, hl, hholder⟩ := hrest
      exact ⟨hh, by rw [hth, hl, hholder]⟩

/-- A slot answers a step exactly when its thread moves. -/
theorem successor_step_iff (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize)
    (a : deadlock.ThreadId) (t : deadlock.LockState) :
    model.successor p s i = ok (.Ok (.Step a t)) ↔ a = UScalar.cast .U8 i ∧ Moves p s i t := by
  rw [successor_eq, moves_iff]
  split
  · rename_i hops
    constructor
    · intro h; cases h
    · rintro ⟨-, ops, mv, h, -⟩
      exact absurd (h.symm.trans hops) (by simp)
  · rename_i ops hops
    split
    · rename_i e hf
      constructor
      · intro h; cases h
      · rintro ⟨-, ops', mv, h, hf', -⟩
        cases (Option.some.inj (h.symm.trans hops))
        exact absurd (hf'.symm.trans hf) (by simp)
    · rename_i hf
      constructor
      · intro h; cases h
      · rintro ⟨-, ops', mv, h, hf', -⟩
        cases (Option.some.inj (h.symm.trans hops))
        exact absurd (hf'.symm.trans hf) (by simp)
    · rename_i mv hf
      rw [bind_advance_step]
      constructor
      · rintro ⟨rfl, h1, -, -, h4, h5⟩
        exact ⟨rfl, ops, mv, hops, hf, h1, h4, h5⟩
      · rintro ⟨rfl, ops', mv', h, hf', h1, h4, h5⟩
        cases (Option.some.inj (h.symm.trans hops))
        cases (Option.some.inj (core.result.Result.Ok.inj (hf'.symm.trans hf)))
        obtain ⟨q, op, hq, hop, hpos, hrest⟩ := (fireRef_some _ _ _ _).mp hf
        refine ⟨rfl, h1, (List.getElem?_eq_some_iff.mp (hpos ▸ hq)).1, ?_, h4, h5⟩
        cases op with
        | Acquire l =>
          obtain ⟨hh, hl, -⟩ := hrest
          exact hl ▸ (List.getElem?_eq_some_iff.mp hh).1
        | Release l =>
          obtain ⟨hh, hl, -⟩ := hrest
          exact hl ▸ (List.getElem?_eq_some_iff.mp hh).1

/-! ## Totality, the root, and finality -/

theorem successor_total (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize) :
    ∃ r, model.successor p s i = ok r := by
  rw [successor_eq]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · rename_i mv _
      obtain ⟨r, hr, -⟩ := advance_spec s i mv
      rw [hr]
      cases r <;> exact ⟨_, rfl⟩

/-- A thread slot below the thread count never ends the row. -/
theorem successor_not_end (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize)
    (hi : i.val < p.threads.val.length) : model.successor p s i ≠ ok (.Ok .End) := by
  rw [successor_eq, List.getElem?_eq_getElem hi]
  simp only
  split
  · simp
  · simp
  · rename_i mv _
    obtain ⟨r, hr, -⟩ := advance_spec s i mv
    rw [hr]
    cases r <;> simp [stepOf]

private theorem from_elem_eq {T : Type} (inst : core.clone.Clone T) (x : T) (n : Std.Usize)
    (h : inst.clone x = ok x) :
    ∃ v : alloc.vec.Vec T, alloc.vec.from_elem inst x n = ok v ∧
      v.val = List.replicate n.val x := by
  obtain ⟨v, hv, hval, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec inst x n h)
  exact ⟨v, hv, hval⟩

/-- The one initial state: every thread at position zero and every lock free. -/
theorem initial_spec (p : deadlock.Programs) (i : Std.Usize) :
    ∃ r, model.initial p i = ok (.Ok r) ∧
      match r with
      | none => i.val ≠ 0
      | some s => i.val = 0 ∧ s.next.val = List.replicate p.threads.val.length 0#u16 ∧
          s.holder.val = List.replicate p.locks.val .Free := by
  simp only [deadlock.Programs.Insts.MinervaKripkeModelLockStateThreadIdMalformed.initial]
  by_cases h0 : i = 0#usize
  · rw [if_pos h0]
    obtain ⟨v, hv, hval⟩ := from_elem_eq core.clone.CloneU16 0#u16
      (alloc.vec.Vec.len p.threads) rfl
    obtain ⟨w, hw, hwval⟩ := from_elem_eq deadlock.Holder.Insts.CoreCloneClone .Free
      (core.convert.num.FromUsizeU16.from p.locks) rfl
    simp only [hv, lift, bind_tc_ok, hw]
    refine ⟨_, rfl, by simp [h0], ?_, ?_⟩
    · rw [hval]; simp
    · rw [hwval]; simp
  · rw [if_neg h0]
    refine ⟨_, rfl, fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))⟩

/-- Thread `k` is at the end of its program. -/
def Finished (threads : List (alloc.vec.Vec deadlock.Op)) (next : List Std.U16) (k : ℕ) : Prop :=
  ∃ ops q, threads[k]? = some ops ∧ next[k]? = some q ∧ q.val = ops.val.length

theorem finished_at_spec (threads : Slice (alloc.vec.Vec deadlock.Op)) (next : Slice Std.U16)
    (k : Std.Usize) :
    ∃ b, deadlock.finished_at threads next k = ok b ∧
      (b = true ↔ Finished threads.val next.val k.val) := by
  unfold deadlock.finished_at
  simp only [length_at_eq, position_at_eq, bind_tc_ok, Finished]
  cases hops : threads.val[k.val]? with
  | none => exact ⟨false, rfl, by simp⟩
  | some ops =>
    cases hq : next.val[k.val]? with
    | none => exact ⟨false, rfl, by simp⟩
    | some q =>
      simp only [Option.map_some, lift, bind_tc_ok, Option.some.injEq]
      refine ⟨_, rfl, ?_⟩
      simp only [decide_eq_true_eq, alloc.vec.Vec.len]
      constructor
      · intro h
        have := congrArg UScalar.val h
        simpa using this
      · intro h
        apply UScalar.eq_of_val_eq
        simpa using h

theorem first_unfinished_spec (threads : Slice (alloc.vec.Vec deadlock.Op))
    (next : Slice Std.U16) :
    ∃ r, deadlock.first_unfinished threads next = ok r ∧
      match r with
      | none => ∀ k < threads.val.length, Finished threads.val next.val k
      | some t => ∃ k : Std.Usize, k.val < threads.val.length ∧ t = UScalar.cast .U8 k ∧
          ¬Finished threads.val next.val k.val ∧ ∀ j < k.val, Finished threads.val next.val j := by
  unfold deadlock.first_unfinished deadlock.first_unfinished_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ threads.val.length ∧
      match q.2 with
      | none => ∀ j < q.1.val, Finished threads.val next.val j
      | some t => ∃ k : Std.Usize, k.val < threads.val.length ∧ t = UScalar.cast .U8 k ∧
          ¬Finished threads.val next.val k.val ∧ ∀ j < k.val, Finished threads.val next.val j)
    (measure := fun q => threads.val.length + 1 - q.1.val - (if q.2.isSome then 1 else 0))
  · rintro ⟨index, found⟩ ⟨hle, hfound⟩
    dsimp only at hle hfound ⊢
    rw [deadlock.first_unfinished_loop.body]
    cases found with
    | some t =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
        spec_ok]
      exact hfound
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      by_cases hlt : index.val < threads.val.length
      · have hn : index < Slice.len threads := by simpa [Slice.len] using hlt
        simp only [hn, if_true]
        obtain ⟨b, hb, hiff⟩ := finished_at_spec threads next index
        rw [hb]
        simp only [bind_tc_ok]
        obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        cases b with
        | true =>
          simp only [if_true, bind_tc_ok, hi1, spec_ok]
          have hv' : index1.val = index.val + 1 := by simpa using hv
          refine ⟨⟨by omega, fun j hj => ?_⟩, by simp; omega⟩
          rcases Nat.lt_or_ge j index.val with h | h
          · exact hfound j h
          · have : j = index.val := by omega
            subst this; exact hiff.mp rfl
        | false =>
          simp only [Bool.false_eq_true, if_false, thread_at_eq, bind_tc_ok, hi1, spec_ok]
          have hv' : index1.val = index.val + 1 := by simpa using hv
          refine ⟨⟨by omega, index, hlt, rfl, fun h => by simpa using hiff.mpr h, hfound⟩, ?_⟩
          simp; omega
      · have hn : ¬index < Slice.len threads := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        exact fun k hk => hfound k (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

theorem accepts_spec (p : deadlock.Programs) (s : deadlock.LockState) :
    ∃ r, final.accepts p s = ok r ∧
      (r = .Ok () ↔ ∀ k < p.threads.val.length, Finished p.threads.val s.next.val k) := by
  simp only [deadlock.Programs.Insts.MinervaKripkeFinalLockStateUnfinished.accepts,
    alloc.vec.Vec.deref]
  obtain ⟨r, hr, hp⟩ := first_unfinished_spec ⟨p.threads.val, p.threads.property⟩
    ⟨s.next.val, s.next.property⟩
  rw [hr]
  simp only [bind_tc_ok]
  cases r with
  | none => exact ⟨_, rfl, by simpa using hp⟩
  | some u =>
    obtain ⟨k, hk, -, hnot, -⟩ := hp
    refine ⟨_, rfl, ?_⟩
    simp only [reduceCtorEq, false_iff, not_forall]
    exact ⟨k.val, hk, hnot⟩

/-- The designation accepts exactly the states where every thread is at its end. -/
theorem accepts_iff (p : deadlock.Programs) (s : deadlock.LockState) :
    Kripke.Accepts final p s ↔ ∀ k < p.threads.val.length, Finished p.threads.val s.next.val k := by
  obtain ⟨r, hr, hiff⟩ := accepts_spec p s
  unfold Kripke.Accepts
  rw [hr, ← hiff]
  simp

theorem final_answers (p : deadlock.Programs) : Kripke.Answers final p := by
  intro s
  obtain ⟨r, hr, -⟩ := accepts_spec p s
  exact ⟨r, hr⟩

theorem callbacks_total (p : deadlock.Programs) : Kripke.Total model invariant p () where
  cancelled := ⟨false, rfl⟩
  holds _ := ⟨_, rfl⟩
  initial i := by
    obtain ⟨r, hr, -⟩ := initial_spec p i
    exact ⟨_, hr⟩
  successor s i := successor_total p s i
  eq a b := by
    obtain ⟨r, hr, -⟩ := state_eq a b
    exact ⟨r, hr⟩

/-- The only root is the state with every thread at position zero and every lock free. -/
theorem root_iff (p : deadlock.Programs) (s : deadlock.LockState) :
    Kripke.Root model p s ↔ s.next.val = List.replicate p.threads.val.length 0#u16 ∧
      s.holder.val = List.replicate p.locks.val .Free := by
  constructor
  · rintro ⟨i, hi, -⟩
    obtain ⟨r, hr, hp⟩ := initial_spec p i
    rw [hr] at hi
    cases Result.ok.inj hi
    exact ⟨hp.2.1, hp.2.2⟩
  · rintro ⟨hn, hh⟩
    obtain ⟨r, hr, hp⟩ := initial_spec p 0#usize
    cases r with
    | none => exact absurd rfl hp
    | some s₀ =>
      obtain ⟨-, hn₀, hh₀⟩ := hp
      have : s₀ = s := state_ext (by simp [positions, hn, hn₀]) (hh₀.trans hh.symm)
      subst this
      exact ⟨0#usize, hr, fun j hj => by simp at hj⟩

/-! ## Validated programs and well-shaped states -/

/-- The lock an operation names. -/
def lockOf : deadlock.Op → Std.U16
  | .Acquire l => l
  | .Release l => l

/-- The bounds and the lock range of stored programs. `Programs::new` establishes
them. -/
structure Valid (p : deadlock.Programs) : Prop where
  threads : p.threads.val.length ≤ 64
  locks : p.locks.val ≤ 4096
  length : ∀ ops ∈ p.threads.val, ops.val.length ≤ 4096
  ranged : ∀ ops ∈ p.threads.val, ∀ op ∈ ops.val, (lockOf op).val < p.locks.val

/-- One position per thread, one holder per lock, and every position within its
program. -/
structure Shaped (p : deadlock.Programs) (s : deadlock.LockState) : Prop where
  next : s.next.val.length = p.threads.val.length
  holder : s.holder.val.length = p.locks.val
  within : ∀ k (h₁ : k < s.next.val.length) (h₂ : k < p.threads.val.length),
    s.next.val[k].val ≤ p.threads.val[k].val.length

private theorem fireRef_ok (s : deadlock.LockState) (i : Std.Usize) (ops : Slice deadlock.Op)
    {q : Std.U16} (hq : s.next.val[i.val]? = some q) (hle : q.val ≤ ops.val.length)
    (hranged : ∀ op ∈ ops.val, (lockOf op).val < s.holder.val.length) :
    ∃ o, fireRef s i ops = .Ok o := by
  unfold fireRef
  split
  · rename_i hq'; exact absurd (hq.symm.trans hq') (by simp)
  · rename_i q' hq'
    cases (Option.some.inj (hq.symm.trans hq'))
    split
    · exact ⟨_, rfl⟩
    · rename_i hlen
      simp only [Slice.length] at hlen
      have hlt : q.val < ops.val.length := by omega
      split
      · rename_i hop; simp [List.getElem?_eq_getElem hlt] at hop
      · rename_i l hop
        have hl := hranged _ (List.mem_of_getElem? hop)
        split
        · rename_i hh
          simp only [lockOf] at hl
          rw [List.getElem?_eq_getElem hl] at hh
          cases hh
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · rename_i l hop
        have hl := hranged _ (List.mem_of_getElem? hop)
        split
        · rename_i hh
          simp only [lockOf] at hl
          rw [List.getElem?_eq_getElem hl] at hh
          cases hh
        · exact ⟨_, rfl⟩
        · split <;> exact ⟨_, rfl⟩

/-- On a well-shaped state of valid programs, every thread slot answers without error
and without ending the row. -/
theorem successor_answers (p : deadlock.Programs) (s : deadlock.LockState) (hv : Valid p)
    (hs : Shaped p s) (i : Std.Usize) (hi : i.val < p.threads.val.length) :
    ∃ x, model.successor p s i = ok (.Ok x) ∧ x ≠ .End := by
  have hops := List.getElem?_eq_getElem hi
  have hin : i.val < s.next.val.length := hs.next ▸ hi
  have hq := List.getElem?_eq_getElem hin
  have hwithin := hs.within i.val hin hi
  obtain ⟨o, ho⟩ := fireRef_ok s i ⟨p.threads.val[i.val].val, p.threads.val[i.val].property⟩ hq
    hwithin (fun op hop => hs.holder ▸ hv.ranged _ (List.getElem_mem hi) op hop)
  rw [successor_eq, hops]
  dsimp only
  rw [ho]
  cases o with
  | none => exact ⟨_, rfl, by simp⟩
  | some mv =>
    obtain ⟨q', op, hq', hop, hpos, hrest⟩ := (fireRef_some _ _ _ _).mp ho
    cases (Option.some.inj (hq.symm.trans hq'))
    show ∃ x, Bind.bind (deadlock.advance s i mv) (stepOf i) = ok (.Ok x) ∧ x ≠ .End
    obtain ⟨r, hr, hp⟩ := advance_spec s i mv
    rw [hr]
    cases r with
    | Ok t => exact ⟨_, rfl, by simp⟩
    | Err e =>
      exfalso
      apply hp
      have hlt : (s.next.val[i.val]).val < p.threads.val[i.val].val.length :=
        (List.getElem?_eq_some_iff.mp hop).1
      have hlen := hv.length _ (List.getElem_mem hi)
      refine ⟨by rw [hpos]; scalar_tac, hin, ?_⟩
      have hl := hv.ranged _ (List.getElem_mem hi) op (List.mem_of_getElem? hop)
      cases op with
      | Acquire l => obtain ⟨-, hml, -⟩ := hrest; rw [hml, hs.holder]; exact hl
      | Release l => obtain ⟨-, hml, -⟩ := hrest; rw [hml, hs.holder]; exact hl

/-- The enumerated step relation over well-shaped states: one thread moves. -/
theorem step_iff (p : deadlock.Programs) (s : deadlock.LockState) (hv : Valid p)
    (hs : Shaped p s) (a : deadlock.ThreadId) (t : deadlock.LockState) :
    (Kripke.enumerated model p).step s a t ↔
      ∃ i : Std.Usize, i.val < p.threads.val.length ∧ a = UScalar.cast .U8 i ∧ Moves p s i t := by
  constructor
  · rintro ⟨i, hslot, -⟩
    obtain ⟨ha, hm⟩ := (successor_step_iff p s i a t).mp hslot
    have hi : i.val < p.threads.val.length := by
      obtain ⟨ops, -, -, hops, -⟩ := hm
      exact (List.getElem?_eq_some_iff.mp hops).1
    exact ⟨i, hi, ha, hm⟩
  · rintro ⟨i, hi, ha, hm⟩
    refine ⟨i, (successor_step_iff p s i a t).mpr ⟨ha, hm⟩, fun j hj => ?_⟩
    obtain ⟨x, hx, hne⟩ := successor_answers p s hv hs j (by omega)
    exact ⟨x, hx, hne⟩

/-- A move keeps the shape. -/
theorem Moves.shaped {p : deadlock.Programs} {s t : deadlock.LockState} {i : Std.Usize}
    (hm : Moves p s i t) (hs : Shaped p s) : Shaped p t := by
  obtain ⟨ops, q, op, hops, hq, hop, hfit, hpos, hrest⟩ := hm
  have hlen_t : t.next.val.length = s.next.val.length := by
    have := congrArg List.length hpos
    simpa [positions] using this
  have hhold : t.holder.val.length = s.holder.val.length := by
    cases op with
    | Acquire l => obtain ⟨-, h⟩ := hrest; rw [h]; simp
    | Release l => obtain ⟨-, h⟩ := hrest; rw [h]; simp
  refine ⟨hlen_t.trans hs.next, hhold.trans hs.holder, fun k h₁ h₂ => ?_⟩
  have hs₁ : k < s.next.val.length := hlen_t ▸ h₁
  have hk := congrArg (fun l => l[k]?) hpos
  simp only [positions, List.getElem?_map, List.getElem?_set, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem hs₁, Option.map_some] at hk
  by_cases hki : i.val = k
  · subst hki
    have hq' : s.next.val[i.val]'hs₁ = q :=
      Option.some.inj ((List.getElem?_eq_getElem hs₁).symm.trans hq)
    have hops' : p.threads.val[i.val]'h₂ = ops :=
      Option.some.inj ((List.getElem?_eq_getElem h₂).symm.trans hops)
    simp at hk
    rw [hk.2, hops']
    have := (List.getElem?_eq_some_iff.mp hop).1
    omega
  · simp [hki] at hk
    rw [hk]
    exact hs.within k hs₁ h₂

theorem root_shaped (p : deadlock.Programs) (s : deadlock.LockState)
    (hr : Kripke.Root model p s) : Shaped p s := by
  obtain ⟨hn, hh⟩ := (root_iff p s).mp hr
  refine ⟨by simp [hn], by simp [hh], fun k h₁ h₂ => ?_⟩
  simp [hn]

/-- An enabled operation moves: when thread `i`'s next operation is enabled and its
position can advance, some state `t` satisfies `Moves p s i t`. -/
theorem moves_exists (p : deadlock.Programs) (s : deadlock.LockState) (i : Std.Usize)
    {ops : alloc.vec.Vec deadlock.Op} {q : Std.U16} {op : deadlock.Op}
    (hops : p.threads.val[i.val]? = some ops) (hq : s.next.val[i.val]? = some q)
    (hop : ops.val[q.val]? = some op) (hfit : q.val + 1 ≤ U16.max)
    (hen : match op with
      | .Acquire l => s.holder.val[l.val]? = some .Free
      | .Release l => s.holder.val[l.val]? = some (.Held (UScalar.cast .U8 i))) :
    ∃ t, Moves p s i t := by
  have hb : q.val + 1 < 2 ^ UScalarTy.U16.numBits := by scalar_tac
  let next : alloc.vec.Vec Std.U16 :=
    ⟨s.next.val.set i.val (UScalar.ofNatCore (q.val + 1) hb), by
      rw [List.length_set]; exact s.next.property⟩
  have hnext : positions ⟨next, s.holder⟩ = (positions s).set i.val (q.val + 1) := by
    simp only [positions, next, List.map_set, UScalar.ofNatCore_val_eq]
  cases op with
  | Acquire l =>
    let holder : alloc.vec.Vec deadlock.Holder :=
      ⟨s.holder.val.set l.val (.Held (UScalar.cast .U8 i)), by
        rw [List.length_set]; exact s.holder.property⟩
    exact ⟨⟨next, holder⟩, ops, q, _, hops, hq, hop, hfit, hnext, hen, rfl⟩
  | Release l =>
    let holder : alloc.vec.Vec deadlock.Holder :=
      ⟨s.holder.val.set l.val .Free, by rw [List.length_set]; exact s.holder.property⟩
    exact ⟨⟨next, holder⟩, ops, q, _, hops, hq, hop, hfit, hnext, hen, rfl⟩

/-! ## The held-set scan -/

/-- The held bitmap after one operation, as `Locks.record` over lock indices. -/
def recordRef (h : List Bool) : deadlock.Op → List Bool
  | .Acquire l => h.set l.val true
  | .Release l => h.set l.val false

/-- The held bitmap after a program prefix, from no lock held. -/
def heldAfter (locks : ℕ) (u : List deadlock.Op) : List Bool :=
  u.foldl recordRef (List.replicate locks false)

theorem heldAfter_length (locks : ℕ) (u : List deadlock.Op) :
    (heldAfter locks u).length = locks := by
  unfold heldAfter
  suffices ∀ (h : List Bool) (u : List deadlock.Op), (u.foldl recordRef h).length = h.length by
    rw [this]; simp
  intro h u
  induction u generalizing h with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases op <;> simp [recordRef]

private theorem heldAfter_take_succ (locks : ℕ) (u : List deadlock.Op) (k : ℕ) (hk : k < u.length) :
    heldAfter locks (u.take (k + 1)) = recordRef (heldAfter locks (u.take k)) u[k] := by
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

private theorem record_eq (held : Slice Bool) (op : deadlock.Op) :
    ∃ h', deadlock.record held op = ok h' ∧ h'.val = recordRef held.val op := by
  unfold deadlock.record
  cases op with
  | Acquire l =>
    simp only [lock_index_eq, bind_tc_ok]
    obtain ⟨h', hh', hv⟩ := set_held_eq held (core.convert.num.FromUsizeU16.from l) true
    exact ⟨h', hh', by simpa [recordRef] using hv⟩
  | Release l =>
    simp only [lock_index_eq, bind_tc_ok]
    obtain ⟨h', hh', hv⟩ := set_held_eq held (core.convert.num.FromUsizeU16.from l) false
    exact ⟨h', hh', by simpa [recordRef] using hv⟩

/-- The rule accepts operation `k` at the held set of the prefix before it. -/
def Passes {R F : Type} (RI : deadlock.Rule R F) (rule : R) (thread : deadlock.ThreadId)
    (ops : List deadlock.Op) (locks : ℕ) (k : Std.Usize) : Prop :=
  ∀ op, ops[k.val]? = some op → ∀ h : Slice Bool, h.val = heldAfter locks (ops.take k.val) →
    RI.check rule ⟨thread, UScalar.cast .U16 k⟩ h op = ok (.Ok ())

/-- The rule refuses operation `k` with `e`, at the held set of the prefix before it. -/
def Refuses {R F : Type} (RI : deadlock.Rule R F) (rule : R) (thread : deadlock.ThreadId)
    (ops : List deadlock.Op) (locks : ℕ) (k : Std.Usize) (e : F) : Prop :=
  ∃ op, ops[k.val]? = some op ∧ ∃ h : Slice Bool, h.val = heldAfter locks (ops.take k.val) ∧
    RI.check rule ⟨thread, UScalar.cast .U16 k⟩ h op = ok (.Err e)

/-- `scan` checks the rule along the program at the held set of each prefix. It returns
the held set after the whole program, or the first refusal. -/
theorem scan_along {R F : Type} (RI : deadlock.Rule R F) (rule : R) (thread : deadlock.ThreadId)
    (ops : Slice deadlock.Op) (locks : Std.U16)
    (answers : ∀ site held op, ∃ r, RI.check rule site held op = ok r) :
    ∃ r, deadlock.scan RI rule thread ops locks = ok r ∧
      match r with
      | .Ok held => held.val = heldAfter locks.val ops.val ∧
          ∀ k : Std.Usize, k.val < ops.val.length → Passes RI rule thread ops.val locks.val k
      | .Err e => ∃ k : Std.Usize, k.val < ops.val.length ∧
          (∀ j : Std.Usize, j.val < k.val → Passes RI rule thread ops.val locks.val j) ∧
          Refuses RI rule thread ops.val locks.val k e := by
  unfold deadlock.scan
  obtain ⟨v, hv, hval⟩ := from_elem_eq core.clone.CloneBool false
    (core.convert.num.FromUsizeU16.from locks) rfl
  simp only [lift, bind_tc_ok, hv]
  have hloop : ∃ q, deadlock.scan_loop RI rule thread ops v 0#usize none = ok q ∧
      match q.2 with
      | none => q.1.val = heldAfter locks.val ops.val ∧
          ∀ k : Std.Usize, k.val < ops.val.length → Passes RI rule thread ops.val locks.val k
      | some e => ∃ k : Std.Usize, k.val < ops.val.length ∧
          (∀ j : Std.Usize, j.val < k.val → Passes RI rule thread ops.val locks.val j) ∧
          Refuses RI rule thread ops.val locks.val k e := by
    unfold deadlock.scan_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.2.1.val ≤ ops.val.length ∧
        match q.2.2 with
        | none => q.1.val = heldAfter locks.val (ops.val.take q.2.1.val) ∧
            ∀ j : Std.Usize, j.val < q.2.1.val → Passes RI rule thread ops.val locks.val j
        | some e => ∃ k : Std.Usize, k.val < ops.val.length ∧
            (∀ j : Std.Usize, j.val < k.val → Passes RI rule thread ops.val locks.val j) ∧
            Refuses RI rule thread ops.val locks.val k e)
      (measure := fun q => ops.val.length + 1 - q.2.1.val)
    · rintro ⟨held, position, failure⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      rw [deadlock.scan_loop.body]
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
          simp only [hn, if_true]
          have hidx : Slice.index_usize ops position = ok ops.val[position.val] := by
            obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec ops position hlt)
            exact hr
          rw [hidx]
          simp only [bind_tc_ok, deadlock.site_at, lift]
          obtain ⟨r, hr⟩ := answers ⟨thread, UScalar.cast .U16 position⟩
            (alloc.vec.Vec.deref held) ops.val[position.val]
          rw [hr]
          simp only [bind_tc_ok]
          obtain ⟨p1, hp1, hpv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac))
          have hp1' : p1.val = position.val + 1 := by simpa using hpv
          have hderef : (alloc.vec.Vec.deref held).val =
              heldAfter locks.val (ops.val.take position.val) :=
            hheld
          cases r with
          | Ok u =>
            obtain ⟨h', hh', hh'v⟩ := record_eq (alloc.vec.Vec.deref held) ops.val[position.val]
            simp only [alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair, hp1]
            have hrec : deadlock.record ⟨held.val, held.property⟩ ops.val[position.val] = ok h' :=
              hh'
            simp only [hrec, bind_tc_ok]
            refine ⟨⟨by show p1.val ≤ ops.val.length; omega, ?_, fun j hj => ?_⟩, ?_⟩
            · show h'.val = heldAfter locks.val (ops.val.take p1.val)
              rw [hp1', heldAfter_take_succ _ _ _ hlt, ← hderef]
              exact hh'v
            · have hj₁ : j.val < p1.val := hj
              rcases Nat.lt_or_ge j.val position.val with h | h
              · exact hpass j h
              · have hj' : j = position := UScalar.eq_of_val_eq (by omega)
                subst hj'
                intro op hop h hh
                rw [List.getElem?_eq_getElem hlt] at hop
                cases (Option.some.inj hop)
                have : h = alloc.vec.Vec.deref held := Subtype.ext (hh.trans hderef.symm)
                subst this
                cases u; exact hr
            · show ops.val.length + 1 - p1.val < ops.val.length + 1 - position.val
              omega
          | Err e =>
            simp only [hp1, bind_tc_ok]
            refine ⟨⟨by show p1.val ≤ ops.val.length; omega, position, hlt, hpass,
              ops.val[position.val],
              List.getElem?_eq_getElem hlt, alloc.vec.Vec.deref held, hderef, hr⟩, ?_⟩
            show ops.val.length + 1 - p1.val < ops.val.length + 1 - position.val
            omega
        · have hn : ¬position < Slice.len ops := by simpa [Slice.len] using hlt
          simp only [hn, if_false, spec_ok]
          have heq : position.val = ops.val.length := by omega
          refine ⟨?_, fun k hk => hpass k (by omega)⟩
          rw [hheld, heq, List.take_length]
    · refine ⟨by simp, ?_, fun j hj => by simp at hj⟩
      rw [hval]
      simp [heldAfter]
  obtain ⟨⟨held1, failure⟩, hq, hpost⟩ := hloop
  rw [hq]
  simp only [bind_tc_ok]
  cases failure with
  | none => exact ⟨_, rfl, hpost⟩
  | some e => exact ⟨_, rfl, hpost⟩

/-! ## Validation -/

abbrev wellFormed := deadlock.WellFormed.Insts.MinervaDeadlockRuleProgramError

/-- `WellFormed` accepts an operation exactly when its lock is in range and a release
finds its lock held. -/
theorem well_formed_ok (locks : Std.U16) (site : deadlock.Site) (held : Slice Bool)
    (op : deadlock.Op) :
    (∃ r, wellFormed.check ⟨locks⟩ site held op = ok r) ∧
      (wellFormed.check ⟨locks⟩ site held op = ok (.Ok ()) ↔
        (lockOf op).val < locks.val ∧
          ∀ l, op = .Release l → held.val[l.val]? = some true) := by
  cases op with
  | Acquire l =>
    simp only [deadlock.WellFormed.Insts.MinervaDeadlockRuleProgramError.check, lockOf]
    by_cases hl : l < locks
    · rw [if_pos hl]
      refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [true_iff]
      exact ⟨by scalar_tac, fun l' h => by cases h⟩
    · rw [if_neg hl]
      exact ⟨⟨_, rfl⟩, ⟨(fun h => by cases h), fun h => absurd h.1 (by scalar_tac)⟩⟩
  | Release l =>
    simp only [deadlock.WellFormed.Insts.MinervaDeadlockRuleProgramError.check, lockOf]
    by_cases hl : l ≥ locks
    · rw [if_pos hl]
      exact ⟨⟨_, rfl⟩, ⟨(fun h => by cases h), fun h => absurd h.1 (by scalar_tac)⟩⟩
    · rw [if_neg hl]
      simp only [lock_index_eq, held_at_eq, bind_tc_ok, from_u16_val]
      have hlt : l.val < locks.val := by scalar_tac
      cases hb : held.val[l.val]? with
      | none =>
        simp only [Option.getD_none, Bool.false_eq_true, if_false]
        refine ⟨⟨_, rfl⟩, ⟨(fun h => by cases h), fun h => ?_⟩⟩
        have := h.2 l rfl; simp [hb] at this
      | some b =>
        cases b with
        | true =>
          simp only [Option.getD_some, if_true]
          refine ⟨⟨_, rfl⟩, ?_⟩
          simp only [true_iff]
          exact ⟨hlt, fun l' h => by cases h; exact hb⟩
        | false =>
          simp only [Option.getD_some, Bool.false_eq_true, if_false]
          refine ⟨⟨_, rfl⟩, ⟨(fun h => by cases h), fun h => ?_⟩⟩
          have := h.2 l rfl; simp [hb] at this

private theorem well_formed_answers (locks : Std.U16) :
    ∀ site held op, ∃ r, wellFormed.check ⟨locks⟩ site held op = ok r :=
  fun site held op => (well_formed_ok locks site held op).1

theorem first_held_spec (held : Slice Bool) (hsmall : held.val.length ≤ 65536) :
    ∃ r, deadlock.first_held held = ok r ∧
      match r with
      | none => ∀ b ∈ held.val, b = false
      | some l => held.val[l.val]? = some true := by
  unfold deadlock.first_held deadlock.first_held_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ held.val.length ∧
      match q.2 with
      | none => ∀ j < q.1.val, held.val[j]? = some false
      | some l => held.val[l.val]? = some true)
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
        simp only [hn, if_true]
        have hidx : Slice.index_usize held index = ok held.val[index.val] := by
          obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec held index hlt)
          exact hr
        rw [hidx]
        simp only [bind_tc_ok]
        obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hv' : index1.val = index.val + 1 := by simpa using hv
        cases hb : held.val[index.val] with
        | true =>
          simp only [if_true, deadlock.lock_at, lift, bind_tc_ok, hi1, spec_ok]
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, ?_⟩, ?_⟩
          · show held.val[(UScalar.cast .U16 index).val]? = some true
            have hc : (UScalar.cast .U16 index).val = index.val := by
              simp only [UScalar.cast_val_eq]
              apply Nat.mod_eq_of_lt
              simp; omega
            rw [hc, List.getElem?_eq_some_iff]
            exact ⟨hlt, hb⟩
          · simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true,
              if_false]
            omega
        | false =>
          simp only [Bool.false_eq_true, if_false, bind_tc_ok, hi1, spec_ok]
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, fun j hj => ?_⟩, ?_⟩
          · have hj' : j < index1.val := hj
            rcases Nat.lt_or_ge j index.val with h | h
            · exact hfound j h
            · have : j = index.val := by omega
              subst this
              rw [List.getElem?_eq_some_iff]
              exact ⟨hlt, hb⟩
          · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
            omega
      · have hn : ¬index < Slice.len held := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        intro b hb
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
        have := hfound j (by omega)
        rw [List.getElem?_eq_getElem hj] at this
        exact Option.some.inj this
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- The `WF` check at operation `k`: the lock is in range, and a release finds its lock
held after the prefix before it. -/
def WellFormedAt (locks : ℕ) (ops : List deadlock.Op) (k : ℕ) : Prop :=
  ∀ op, ops[k]? = some op → (lockOf op).val < locks ∧
    ∀ l, op = .Release l → (heldAfter locks (ops.take k))[l.val]? = some true

/-- The held bitmap after a prefix, as a slice. -/
def heldSlice (locks : Std.U16) (u : List deadlock.Op) : Slice Bool :=
  ⟨heldAfter locks.val u, by rw [heldAfter_length]; scalar_tac⟩

theorem passes_wellFormed {locks : Std.U16} {thread : deadlock.ThreadId} {ops : List deadlock.Op}
    {k : Std.Usize} (h : Passes wellFormed ⟨locks⟩ thread ops locks.val k) :
    WellFormedAt locks.val ops k.val := by
  intro op hop
  exact (well_formed_ok locks _ (heldSlice locks (ops.take k.val)) op).2.mp
    (h op hop (heldSlice locks (ops.take k.val)) rfl)

/-- A small natural is the value of some `usize`. -/
private theorem small_usize (k : ℕ) (hk : k ≤ 65536) : ∃ u : Std.Usize, u.val = k := by
  have hb : k < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h] <;> omega
  exact ⟨UScalar.ofNatCore k hb, UScalar.ofNatCore_val_eq hb⟩

/-- A natural within the `usize` range is the value of some `usize`. -/
private theorem usize_of_le (k : ℕ) (hk : k ≤ Usize.max) : ∃ u : Std.Usize, u.val = k := by
  have hb : k < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  exact ⟨UScalar.ofNatCore k hb, UScalar.ofNatCore_val_eq hb⟩

private theorem max_length_val : deadlock.MAX_LENGTH.val = 4096 := by
  unfold deadlock.MAX_LENGTH; rfl

private theorem max_threads_val : deadlock.MAX_THREADS.val = 64 := by
  unfold deadlock.MAX_THREADS; rfl

private theorem max_locks_val : deadlock.MAX_LOCKS.val = 4096 := by
  unfold deadlock.MAX_LOCKS; rfl

/-- When `validate_thread` accepts, the program has at most 4096 operations and passes
the `WF` check at every operation, and the result names a lock held at the end, if
any. -/
theorem validate_thread_spec (thread : deadlock.ThreadId) (ops : Slice deadlock.Op)
    (locks : Std.U16) :
    ∃ r, deadlock.validate_thread thread ops locks = ok r ∧
      match r with
      | .Ok o => ops.val.length ≤ 4096 ∧
          (∀ k < ops.val.length, WellFormedAt locks.val ops.val k) ∧
          match o with
          | none => ∀ b ∈ heldAfter locks.val ops.val, b = false
          | some l => (heldAfter locks.val ops.val)[l.val]? = some true
      | .Err _ => True := by
  unfold deadlock.validate_thread
  by_cases hlong : Slice.len ops > deadlock.MAX_LENGTH
  · simp only [hlong, if_true]
    exact ⟨_, rfl, trivial⟩
  · simp only [hlong, if_false]
    have hlen : ops.val.length ≤ 4096 := by
      have := max_length_val
      simp only [Slice.len, gt_iff_lt, not_lt] at hlong
      scalar_tac
    obtain ⟨r, hr, hpost⟩ := scan_along wellFormed ⟨locks⟩ thread ops locks
      (well_formed_answers locks)
    rw [hr]
    simp only [bind_tc_ok]
    cases r with
    | Err e => exact ⟨_, rfl, trivial⟩
    | Ok held =>
      obtain ⟨hval, hpass⟩ := hpost
      have hsmall : (alloc.vec.Vec.deref held).val.length ≤ 65536 := by
        show held.val.length ≤ 65536
        rw [hval, heldAfter_length]; scalar_tac
      obtain ⟨o, ho, hopost⟩ := first_held_spec (alloc.vec.Vec.deref held) hsmall
      simp only [ho, bind_tc_ok]
      refine ⟨_, rfl, hlen, fun k hk => ?_, ?_⟩
      · obtain ⟨u, hu⟩ := small_usize k (by omega)
        have := passes_wellFormed (hpass u (by omega))
        rwa [hu] at this
      · have hv : (alloc.vec.Vec.deref held).val = heldAfter locks.val ops.val := hval
        cases o with
        | none => rw [← hv]; exact hopost
        | some l => rw [← hv]; exact hopost

/-- The programs before `m` have at most 4096 operations and pass the `WF` check. -/
def ThreadsWF (locks : ℕ) (threads : List (alloc.vec.Vec deadlock.Op)) (m : ℕ) : Prop :=
  ∀ j < m, ∀ ops, threads[j]? = some ops →
    ops.val.length ≤ 4096 ∧ ∀ k < ops.val.length, WellFormedAt locks ops.val k

/-- The programs before `m` end with no lock held. -/
def Released (locks : ℕ) (threads : List (alloc.vec.Vec deadlock.Op)) (m : ℕ) : Prop :=
  ∀ j < m, ∀ ops, threads[j]? = some ops → ∀ b ∈ heldAfter locks ops.val, b = false

private theorem threadsWF_succ {locks : ℕ} {threads : List (alloc.vec.Vec deadlock.Op)} {m : ℕ}
    (hm : m < threads.length) :
    ThreadsWF locks threads (m + 1) ↔ ThreadsWF locks threads m ∧
      threads[m].val.length ≤ 4096 ∧
        ∀ k < threads[m].val.length, WellFormedAt locks threads[m].val k := by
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

private theorem released_succ {locks : ℕ} {threads : List (alloc.vec.Vec deadlock.Op)} {m : ℕ}
    (hm : m < threads.length) :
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

/-- When `validate` accepts, every program passed `validate_thread`, and the result is
`Balanced` exactly when every program ends with no lock held. -/
theorem validate_spec (threads : Slice (alloc.vec.Vec deadlock.Op)) (locks : Std.U16) :
    ∃ r, deadlock.validate threads locks = ok r ∧
      match r with
      | .Ok b => ThreadsWF locks.val threads.val threads.val.length ∧
          (b = .Balanced ↔ Released locks.val threads.val threads.val.length)
      | .Err _ => True := by
  unfold deadlock.validate
  have hloop : ∃ q, deadlock.validate_loop threads locks .Balanced none 0#usize = ok q ∧
      match q.2 with
      | none => ThreadsWF locks.val threads.val threads.val.length ∧
          (q.1 = .Balanced ↔ Released locks.val threads.val threads.val.length)
      | some _ => True := by
    unfold deadlock.validate_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.2.2.val ≤ threads.val.length ∧
        match q.2.1 with
        | none => ThreadsWF locks.val threads.val q.2.2.val ∧
            (q.1 = .Balanced ↔ Released locks.val threads.val q.2.2.val)
        | some _ => True)
      (measure := fun q => threads.val.length + 1 - q.2.2.val)
    · rintro ⟨balance, failure, index⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      unfold deadlock.validate_loop.body
      cases failure with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
          spec_ok]
      | none =>
        obtain ⟨hwf, hbal⟩ := hinv
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        by_cases hlt : index.val < threads.val.length
        · have hn : index < Slice.len threads := by simpa [Slice.len] using hlt
          have hidx : Slice.index_usize threads index = ok threads.val[index.val] := by
            obtain ⟨_, hr, rfl⟩ := spec_imp_exists (Slice.index_usize_spec threads index hlt)
            exact hr
          obtain ⟨r, hr, hpost⟩ := validate_thread_spec (UScalar.cast .U8 index)
            (alloc.vec.Vec.deref threads.val[index.val]) locks
          obtain ⟨i1, hi1, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have hv' : i1.val = index.val + 1 := by simpa using hv
          have hdec : threads.val.length + 1 - i1.val < threads.val.length + 1 - index.val := by
            omega
          simp only [hn, if_true, thread_at_eq, bind_tc_ok, hidx, hr]
          cases r with
          | Err e =>
            simp only [bind_tc_ok, hi1]
            exact ⟨⟨by show i1.val ≤ _; omega, trivial⟩, hdec⟩
          | Ok o =>
            obtain ⟨hlen, hwfk, ho⟩ := hpost
            have hwf' : ThreadsWF locks.val threads.val i1.val := by
              rw [hv', threadsWF_succ hlt]
              exact ⟨hwf, hlen, hwfk⟩
            cases o with
            | none =>
              simp only [bind_tc_ok, hi1]
              refine ⟨⟨by show i1.val ≤ _; omega, hwf', ?_⟩, hdec⟩
              rw [hv', released_succ hlt, hbal]
              exact ⟨fun h => ⟨h, ho⟩, fun h => h.1⟩
            | some l =>
              have hnot : ¬Released locks.val threads.val i1.val := by
                rw [hv', released_succ hlt]
                rintro ⟨-, hall⟩
                have := hall _ (List.mem_of_getElem? ho)
                cases this
              cases balance with
              | Balanced =>
                simp only [bind_tc_ok, if_true, hi1]
                refine ⟨⟨by show i1.val ≤ _; omega, hwf', ?_⟩, hdec⟩
                exact ⟨(fun h => by cases h), fun h => absurd h hnot⟩
              | Leaks t l' =>
                simp only [bind_tc_ok, Bool.false_eq_true, if_false, hi1]
                refine ⟨⟨by show i1.val ≤ _; omega, hwf', ?_⟩, hdec⟩
                exact ⟨(fun h => by cases h), fun h => absurd h hnot⟩
        · have hn : ¬index < Slice.len threads := by simpa [Slice.len] using hlt
          simp only [hn, if_false, spec_ok]
          have heq : index.val = threads.val.length := by omega
          rw [← heq]
          exact ⟨hwf, hbal⟩
    · refine ⟨by simp, fun j hj => by simp at hj, ?_⟩
      exact ⟨fun _ j hj => by simp at hj, fun _ => rfl⟩
  obtain ⟨⟨balance, failure⟩, hq, hpost⟩ := hloop
  simp only [hq, bind_tc_ok]
  cases failure with
  | none => exact ⟨_, rfl, hpost⟩
  | some e => exact ⟨_, rfl, trivial⟩

/-- What `Programs::new` establishes about the programs it stores. -/
structure Built (p : deadlock.Programs) : Prop where
  valid : Valid p
  wellFormed : ThreadsWF p.locks.val p.threads.val p.threads.val.length
  balanced : p.balance = .Balanced ↔ Released p.locks.val p.threads.val p.threads.val.length

private theorem valid_of_threadsWF {p : deadlock.Programs} (hthreads : p.threads.val.length ≤ 64)
    (hlocks : p.locks.val ≤ 4096) (h : ThreadsWF p.locks.val p.threads.val p.threads.val.length) :
    Valid p := by
  refine ⟨hthreads, hlocks, fun ops hops => ?_, fun ops hops op hop => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hops
    exact (h j hj _ (List.getElem?_eq_getElem hj)).1
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hops
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hop
    exact ((h j hj _ (List.getElem?_eq_getElem hj)).2 k hk _
      (List.getElem?_eq_getElem hk)).1

/-- When `Programs::new` accepts, it stores its input unchanged, and the stored programs
are valid, pass the `WF` check, and carry the balance record. -/
theorem new_spec (locks : Std.Usize) (threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)) :
    ∃ r, deadlock.Programs.new locks threads = ok r ∧
      match r with
      | .Ok p => p.threads = threads ∧ p.locks.val = locks.val ∧ Built p
      | .Err _ => True := by
  unfold deadlock.Programs.new
  by_cases hthreads : alloc.vec.Vec.len threads > deadlock.MAX_THREADS
  · simp only [hthreads, if_true]
    exact ⟨_, rfl, trivial⟩
  · simp only [hthreads, if_false]
    by_cases hlocks : locks > deadlock.MAX_LOCKS
    · simp only [hlocks, if_true]
      exact ⟨_, rfl, trivial⟩
    · simp only [hlocks, if_false, deadlock.lock_count, bind_tc_ok]
      have hn : threads.val.length ≤ 64 := by
        have := max_threads_val
        simp only [alloc.vec.Vec.len, gt_iff_lt, not_lt] at hthreads
        scalar_tac
      have hl : locks.val ≤ 4096 := by
        have := max_locks_val
        simp only [gt_iff_lt, not_lt] at hlocks
        scalar_tac
      have hcount : (UScalar.cast .U16 locks).val = locks.val := by
        simp only [UScalar.cast_val_eq]
        apply Nat.mod_eq_of_lt
        simp; omega
      obtain ⟨r, hr, hpost⟩ := validate_spec (alloc.vec.Vec.deref threads) (UScalar.cast .U16 locks)
      simp only [hr, bind_tc_ok]
      cases r with
      | Err e => exact ⟨_, rfl, trivial⟩
      | Ok b =>
        obtain ⟨hwf, hbal⟩ := hpost
        refine ⟨_, rfl, rfl, hcount, ?_⟩
        exact ⟨valid_of_threadsWF hn (by rw [hcount]; exact hl) hwf, hwf, hbal⟩

/-! ## The lock order check -/

abbrev order := deadlock.Order.Insts.MinervaDeadlockRuleOrderRefusal

private theorem rank_at_eq (ranks : Slice Std.U32) (i : Std.Usize) :
    deadlock.rank_at ranks i = ok ranks.val[i.val]? := by
  unfold deadlock.rank_at
  simp only [slice_get, bind_tc_ok]
  cases ranks.val[i.val]? <;> rfl

/-- Lock `j` is not held, or it is ranked strictly below `rank`. -/
def Below (held : List Bool) (ranks : List Std.U32) (rank : Std.U32) (j : ℕ) : Prop :=
  held[j]? = some true → ∃ r, ranks[j]? = some r ∧ r.val < rank.val

theorem below_at_spec (held : Slice Bool) (ranks : Slice Std.U32) (index : Std.Usize)
    (requested : Std.U32) :
    ∃ b, deadlock.below_at held ranks index requested = ok b ∧
      (b = true ↔ Below held.val ranks.val requested index.val) := by
  unfold deadlock.below_at
  simp only [held_at_eq, bind_tc_ok]
  cases hh : held.val[index.val]? with
  | none =>
    simp only [Option.getD_none, Bool.false_eq_true, if_false]
    exact ⟨_, rfl, by simp [Below, hh]⟩
  | some b =>
    cases b with
    | false =>
      simp only [Option.getD_some, Bool.false_eq_true, if_false]
      exact ⟨_, rfl, by simp [Below, hh]⟩
    | true =>
      simp only [Option.getD_some, if_true, rank_at_eq, bind_tc_ok]
      cases hr : ranks.val[index.val]? with
      | none => exact ⟨_, rfl, by simp [Below, hh, hr]⟩
      | some r =>
        refine ⟨_, rfl, ?_⟩
        simp only [Below, hh, hr, Option.some.injEq, exists_eq_left', forall_const,
          decide_eq_true_eq]
        rfl

/-- `first_unranked` returns no lock when every held lock is ranked below `requested`,
and otherwise a held lock that is not. -/
theorem first_unranked_spec (held : Slice Bool) (ranks : Slice Std.U32) (requested : Std.U32) :
    ∃ r, deadlock.first_unranked held ranks requested = ok r ∧
      match r with
      | none => ∀ j < held.val.length, Below held.val ranks.val requested j
      | some l => ∃ j : Std.Usize, j.val < held.val.length ∧ l = UScalar.cast .U16 j ∧
          ¬Below held.val ranks.val requested j.val := by
  unfold deadlock.first_unranked deadlock.first_unranked_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ held.val.length ∧
      match q.2 with
      | none => ∀ j < q.1.val, Below held.val ranks.val requested j
      | some l => ∃ j : Std.Usize, j.val < held.val.length ∧ l = UScalar.cast .U16 j ∧
          ¬Below held.val ranks.val requested j.val)
    (measure := fun q => held.val.length + 1 - q.1.val - (if q.2.isSome then 1 else 0))
  · rintro ⟨index, found⟩ ⟨hle, hfound⟩
    dsimp only at hle hfound ⊢
    rw [deadlock.first_unranked_loop.body]
    cases found with
    | some l =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
        spec_ok]
      exact hfound
    | none =>
      simp only [core.option.Option.is_none, Option.isNone_none, if_true]
      by_cases hlt : index.val < held.val.length
      · have hn : index < Slice.len held := by simpa [Slice.len] using hlt
        obtain ⟨b, hb, hbiff⟩ := below_at_spec held ranks index requested
        obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have hv' : index1.val = index.val + 1 := by simpa using hv
        simp only [hn, if_true, hb, bind_tc_ok]
        cases b with
        | true =>
          simp only [if_true, bind_tc_ok, hi1, spec_ok]
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, fun j hj => ?_⟩, ?_⟩
          · have hj' : j < index1.val := hj
            rcases Nat.lt_or_ge j index.val with h | h
            · exact hfound j h
            · have : j = index.val := by omega
              subst this
              exact hbiff.mp rfl
          · simp only [Option.isSome_none, Bool.false_eq_true, if_false]
            omega
        | false =>
          simp only [Bool.false_eq_true, if_false, deadlock.lock_at, lift, bind_tc_ok, hi1, spec_ok]
          refine ⟨⟨by show index1.val ≤ held.val.length; omega, index, hlt, rfl,
            fun h => by simpa using hbiff.mpr h⟩, ?_⟩
          simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true,
            if_false]
          omega
      · have hn : ¬index < Slice.len held := by simpa [Slice.len] using hlt
        simp only [hn, if_false, spec_ok]
        exact fun j hj => hfound j (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- The order rule passes a release. It passes an acquire only when the lock has a rank
and every held lock is ranked below it. Each refusal names a reason that holds. -/
theorem order_check_spec (ranks : Slice Std.U32) (site : deadlock.Site) (held : Slice Bool)
    (op : deadlock.Op) :
    ∃ r, order.check ⟨ranks⟩ site held op = ok r ∧
      match r with
      | .Ok () => ∀ l, op = .Acquire l → ∃ rk, ranks.val[l.val]? = some rk ∧
          ∀ j < held.val.length, Below held.val ranks.val rk j
      | .Err (.RankCount _ _) => ∃ l, op = .Acquire l ∧ ranks.val[l.val]? = none
      | .Err (.OutOfOrder s h l) => s = site ∧ op = .Acquire l ∧
          ∃ rk, ranks.val[l.val]? = some rk ∧ ∃ j : Std.Usize, j.val < held.val.length ∧
            h = UScalar.cast .U16 j ∧ ¬Below held.val ranks.val rk j.val
      | .Err (.Unbalanced _ _) => False := by
  cases op with
  | Release l =>
    exact ⟨_, rfl, fun l' h => by cases h⟩
  | Acquire l =>
    simp only [deadlock.Order.Insts.MinervaDeadlockRuleOrderRefusal.check, lock_index_eq,
      rank_at_eq, bind_tc_ok, from_u16_val]
    cases hr : ranks.val[l.val]? with
    | none => exact ⟨_, rfl, l, rfl, hr⟩
    | some rk =>
      obtain ⟨o, ho, hopost⟩ := first_unranked_spec held ranks rk
      simp only [ho, bind_tc_ok]
      cases o with
      | none =>
        refine ⟨_, rfl, fun l' h => ?_⟩
        cases h
        exact ⟨rk, hr, hopost⟩
      | some h => exact ⟨_, rfl, rfl, rfl, rk, hr, hopost⟩

private theorem order_answers (ranks : Slice Std.U32) :
    ∀ site held op, ∃ r, order.check ⟨ranks⟩ site held op = ok r :=
  fun site held op => by
    obtain ⟨r, hr, -⟩ := order_check_spec ranks site held op
    exact ⟨r, hr⟩

/-- The order check at operation `k`: an acquire has a rank, and every lock held after
the prefix before it is ranked strictly below. -/
def OrderedAt (ranks : List Std.U32) (locks : ℕ) (ops : List deadlock.Op) (k : ℕ) : Prop :=
  ∀ l, ops[k]? = some (.Acquire l) → ∃ rk, ranks[l.val]? = some rk ∧
    ∀ j < locks, Below (heldAfter locks (ops.take k)) ranks rk j

/-- An out-of-order acquire at operation `k`: operation `k` acquires `l`, which has a
rank, and lock `h`, held after the prefix before it, is not ranked below `l`. -/
def OutOfOrderAt (ranks : List Std.U32) (locks : ℕ) (ops : List deadlock.Op) (k : ℕ)
    (h l : deadlock.LockId) : Prop :=
  ops[k]? = some (.Acquire l) ∧ ∃ rk, ranks[l.val]? = some rk ∧ h.val < locks ∧
    ¬Below (heldAfter locks (ops.take k)) ranks rk h.val

theorem passes_order {ranks : Slice Std.U32} {locks : Std.U16} {thread : deadlock.ThreadId}
    {ops : List deadlock.Op} {k : Std.Usize}
    (h : Passes order ⟨ranks⟩ thread ops locks.val k) :
    OrderedAt ranks.val locks.val ops k.val := by
  intro l hop
  obtain ⟨r, hr, hpost⟩ := order_check_spec ranks ⟨thread, UScalar.cast .U16 k⟩
    (heldSlice locks (ops.take k.val)) (.Acquire l)
  have hok := h _ hop (heldSlice locks (ops.take k.val)) rfl
  cases ok.inj (hr.symm.trans hok)
  obtain ⟨rk, hrk, hall⟩ := hpost l rfl
  refine ⟨rk, hrk, fun j hj => hall j ?_⟩
  simp only [heldSlice, heldAfter_length]
  exact hj

theorem refuses_order {ranks : Slice Std.U32} {locks : Std.U16} {thread : deadlock.ThreadId}
    {ops : List deadlock.Op} {k : Std.Usize} {e : deadlock.OrderRefusal}
    (h : Refuses order ⟨ranks⟩ thread ops locks.val k e) :
    match e with
    | .RankCount _ _ => ∃ l, ops[k.val]? = some (.Acquire l) ∧ ranks.val[l.val]? = none
    | .OutOfOrder s held l => s = ⟨thread, UScalar.cast .U16 k⟩ ∧
        OutOfOrderAt ranks.val locks.val ops k.val held l
    | .Unbalanced _ _ => False := by
  obtain ⟨op, hop, hs, hhs, hcheck⟩ := h
  obtain ⟨r, hr, hpost⟩ := order_check_spec ranks ⟨thread, UScalar.cast .U16 k⟩ hs op
  cases ok.inj (hr.symm.trans hcheck)
  have hlen : hs.val.length = locks.val := by rw [hhs, heldAfter_length]
  cases e with
  | RankCount a b =>
    obtain ⟨l, rfl, hl⟩ := hpost
    exact ⟨l, hop, hl⟩
  | Unbalanced t l => exact hpost
  | OutOfOrder s held l =>
    obtain ⟨rfl, rfl, rk, hrk, j, hj, rfl, hnot⟩ := hpost
    have hjv : (UScalar.cast .U16 j).val = j.val := by
      simp only [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (lt_trans (by omega) locks.hmax)
    refine ⟨rfl, hop, rk, hrk, by rw [hjv]; omega, ?_⟩
    rw [hjv, ← hhs]
    exact hnot

/-- `order_threads` passes the order check at every operation of every program, or
returns a refusal from some operation of some program. -/
theorem order_threads_spec (p : deadlock.Programs) (ranks : Slice Std.U32) :
    ∃ r, deadlock.order_threads p ranks = ok r ∧
      match r with
      | .Ok () => ∀ j : Std.Usize, j.val < p.threads.val.length → ∀ ops,
          p.threads.val[j.val]? = some ops → ∀ k : Std.Usize, k.val < ops.val.length →
            Passes order ⟨ranks⟩ (UScalar.cast .U8 j) ops.val p.locks.val k
      | .Err e => ∃ j : Std.Usize, j.val < p.threads.val.length ∧ ∃ ops,
          p.threads.val[j.val]? = some ops ∧ ∃ k : Std.Usize, k.val < ops.val.length ∧
            Refuses order ⟨ranks⟩ (UScalar.cast .U8 j) ops.val p.locks.val k e := by
  unfold deadlock.order_threads
  have hloop : ∃ q, deadlock.order_threads_loop p ranks none 0#usize = ok q ∧
      match q with
      | none => ∀ j : Std.Usize, j.val < p.threads.val.length → ∀ ops,
          p.threads.val[j.val]? = some ops → ∀ k : Std.Usize, k.val < ops.val.length →
            Passes order ⟨ranks⟩ (UScalar.cast .U8 j) ops.val p.locks.val k
      | some e => ∃ j : Std.Usize, j.val < p.threads.val.length ∧ ∃ ops,
          p.threads.val[j.val]? = some ops ∧ ∃ k : Std.Usize, k.val < ops.val.length ∧
            Refuses order ⟨ranks⟩ (UScalar.cast .U8 j) ops.val p.locks.val k e := by
    unfold deadlock.order_threads_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.2.val ≤ p.threads.val.length ∧
        match q.1 with
        | none => ∀ j : Std.Usize, j.val < q.2.val → ∀ ops,
            p.threads.val[j.val]? = some ops → ∀ k : Std.Usize, k.val < ops.val.length →
              Passes order ⟨ranks⟩ (UScalar.cast .U8 j) ops.val p.locks.val k
        | some e => ∃ j : Std.Usize, j.val < p.threads.val.length ∧ ∃ ops,
            p.threads.val[j.val]? = some ops ∧ ∃ k : Std.Usize, k.val < ops.val.length ∧
              Refuses order ⟨ranks⟩ (UScalar.cast .U8 j) ops.val p.locks.val k e)
      (measure := fun q => p.threads.val.length + 1 - q.2.val)
    · rintro ⟨failure, index⟩ ⟨hle, hinv⟩
      dsimp only at hle hinv ⊢
      unfold deadlock.order_threads_loop.body
      cases failure with
      | some e =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false,
          spec_ok]
        exact hinv
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        by_cases hlt : index.val < p.threads.val.length
        · have hn : index < alloc.vec.Vec.len p.threads := by
            simpa [alloc.vec.Vec.len] using hlt
          have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              (alloc.vec.Vec deadlock.Op)) p.threads index = ok p.threads.val[index.val] := by
            rw [alloc.vec.Vec.index_slice_index]
            obtain ⟨_, hr, rfl⟩ :=
              spec_imp_exists (alloc.vec.Vec.index_usize_spec p.threads index hlt)
            exact hr
          obtain ⟨r, hr, hpost⟩ := scan_along order ⟨ranks⟩ (UScalar.cast .U8 index)
            (alloc.vec.Vec.deref p.threads.val[index.val]) p.locks (order_answers ranks)
          obtain ⟨i1, hi1, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have hv' : i1.val = index.val + 1 := by simpa using hv
          have hdec :
              p.threads.val.length + 1 - i1.val < p.threads.val.length + 1 - index.val := by
            omega
          simp only [hn, if_true, thread_at_eq, bind_tc_ok, hidx, hr]
          have hops := List.getElem?_eq_getElem hlt
          cases r with
          | Ok held =>
            simp only [bind_tc_ok, hi1]
            refine ⟨⟨by show i1.val ≤ _; omega, fun j hj ops hj' k hk => ?_⟩,
              hdec⟩
            have hj₁ : j.val < index.val + 1 := hv' ▸ hj
            rcases Nat.lt_or_ge j.val index.val with h | h
            · exact hinv j h ops hj' k hk
            · have hji : j = index := UScalar.eq_of_val_eq (by omega)
              subst hji
              rw [hops] at hj'
              cases Option.some.inj hj'
              exact hpost.2 k hk
          | Err e =>
            simp only [bind_tc_ok, hi1]
            obtain ⟨k, hk, -, hk'⟩ := hpost
            exact ⟨⟨by show i1.val ≤ _; omega, index, hlt, _, hops, k, hk, hk'⟩,
              hdec⟩
        · have hn : ¬index < alloc.vec.Vec.len p.threads := by
            simpa [alloc.vec.Vec.len] using hlt
          simp only [hn, if_false, spec_ok]
          exact fun j hj => hinv j (by omega)
    · exact ⟨by simp, fun j hj => by simp at hj⟩
  obtain ⟨q, hq, hpost⟩ := hloop
  simp only [hq, bind_tc_ok]
  cases q with
  | none => exact ⟨_, rfl, hpost⟩
  | some e => exact ⟨_, rfl, hpost⟩

/-- When `check_order` passes, the rank table has one entry per lock, the programs are
balanced, and every acquire is ranked above every lock held before it. Each refusal
names a reason that holds. -/
theorem check_order_spec (p : deadlock.Programs) (ranks : Slice Std.U32) :
    ∃ r, deadlock.check_order p ranks = ok r ∧
      match r with
      | .Ok () => ranks.val.length = p.locks.val ∧ p.balance = .Balanced ∧
          ∀ ops ∈ p.threads.val, ∀ k < ops.val.length, OrderedAt ranks.val p.locks.val ops.val k
      | .Err (.RankCount _ _) => ranks.val.length ≠ p.locks.val ∨
          ∃ ops ∈ p.threads.val, ∃ (k : ℕ) (l : deadlock.LockId),
            ops.val[k]? = some (.Acquire l) ∧ ranks.val[l.val]? = none
      | .Err (.Unbalanced t l) => p.balance = .Leaks t l
      | .Err (.OutOfOrder s h l) => ranks.val.length = p.locks.val ∧
          ∃ j : Std.Usize, j.val < p.threads.val.length ∧
          s.thread = UScalar.cast .U8 j ∧ ∃ ops, p.threads.val[j.val]? = some ops ∧
            ∃ k : Std.Usize, k.val < ops.val.length ∧ s.position = UScalar.cast .U16 k ∧
              OutOfOrderAt ranks.val p.locks.val ops.val k.val h l := by
  unfold deadlock.check_order
  simp only [lift, bind_tc_ok]
  by_cases hcount : Slice.len ranks = core.convert.num.FromUsizeU16.from p.locks
  · have hc : ranks.val.length = p.locks.val := by
      have := congrArg UScalar.val hcount
      simpa [Slice.len] using this
    simp only [hcount, bne_self_eq_false, Bool.false_eq_true, if_false]
    cases hb : p.balance with
    | Leaks t l => exact ⟨.Err (.Unbalanced t l), rfl, rfl⟩
    | Balanced =>
      obtain ⟨r, hr, hpost⟩ := order_threads_spec p ranks
      refine ⟨r, hr, ?_⟩
      cases r with
      | Ok u =>
        refine ⟨hc, rfl, fun ops hops k hk => ?_⟩
        obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hops
        obtain ⟨ju, hju⟩ := usize_of_le j (by have := p.threads.property; omega)
        obtain ⟨ku, hku⟩ := usize_of_le k (by have := ops.property; omega)
        have hops' : p.threads.val[ju.val]? = some ops := by
          rw [hju, List.getElem?_eq_getElem hj, hji]
        have := passes_order (hpost ju (by omega) ops hops' ku (by omega))
        rwa [hku] at this
      | Err e =>
        obtain ⟨j, hj, ops, hops, k, hk, hrefuse⟩ := hpost
        have hout := refuses_order hrefuse
        cases e with
        | RankCount a b =>
          obtain ⟨l, hl, hr⟩ := hout
          exact Or.inr ⟨ops, List.mem_of_getElem? hops, k.val, l, hl, hr⟩
        | Unbalanced t l => exact False.elim hout
        | OutOfOrder s h l =>
          obtain ⟨rfl, hat⟩ := hout
          exact ⟨hc, j, hj, rfl, ops, hops, k, hk, rfl, hat⟩
  · have hne : (Slice.len ranks != core.convert.num.FromUsizeU16.from p.locks) = true := by
      simpa using hcount
    simp only [hne, if_true]
    refine ⟨_, rfl, Or.inl fun h => hcount ?_⟩
    apply UScalar.eq_of_val_eq
    simpa [Slice.len] using h

end Kripke.Locks

/-- info: 'Kripke.Locks.u16_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Locks.u16_eq

/-- info: 'Kripke.Locks.holder_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.holder_eq

/-- info: 'Kripke.Locks.vec_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.vec_eq

/-- info: 'Kripke.Locks.state_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.state_eq

/-- info: 'Kripke.Locks.eq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.eq_sound

/-- info: 'Kripke.Locks.position_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.position_at_eq

/-- info: 'Kripke.Locks.holder_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.holder_at_eq

/-- info: 'Kripke.Locks.op_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.op_at_eq

/-- info: 'Kripke.Locks.length_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.length_at_eq

/-- info: 'Kripke.Locks.held_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.held_at_eq

/-- info: 'Kripke.Locks.thread_at_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Locks.thread_at_eq

/-- info: 'Kripke.Locks.lock_index_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Locks.lock_index_eq

/-- info: 'Kripke.Locks.from_u16_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.from_u16_val

/-- info: 'Kripke.Locks.fire_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.fire_eq

/-- info: 'Kripke.Locks.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.advance_spec

/-- info: 'Kripke.Locks.state_ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Locks.state_ext

/-- info: 'Kripke.Locks.successor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.successor_eq

/-- info: 'Kripke.Locks.successor_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.successor_end

/-- info: 'Kripke.Locks.fireRef_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.fireRef_some

/-- info: 'Kripke.Locks.moves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.moves_iff

/-- info: 'Kripke.Locks.successor_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.successor_step_iff

/-- info: 'Kripke.Locks.successor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.successor_total

/-- info: 'Kripke.Locks.successor_not_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.successor_not_end

/-- info: 'Kripke.Locks.initial_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.initial_spec

/-- info: 'Kripke.Locks.finished_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.finished_at_spec

/-- info: 'Kripke.Locks.first_unfinished_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.first_unfinished_spec

/-- info: 'Kripke.Locks.accepts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.accepts_spec

/-- info: 'Kripke.Locks.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.accepts_iff

/-- info: 'Kripke.Locks.final_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.final_answers

/-- info: 'Kripke.Locks.callbacks_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.callbacks_total

/-- info: 'Kripke.Locks.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.root_iff

/-- info: 'Kripke.Locks.successor_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.successor_answers

/-- info: 'Kripke.Locks.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.step_iff

/-- info: 'Kripke.Locks.Moves.shaped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.Moves.shaped

/-- info: 'Kripke.Locks.root_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.root_shaped

/-- info: 'Kripke.Locks.moves_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.moves_exists

/-- info: 'Kripke.Locks.heldAfter_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Locks.heldAfter_length

/-- info: 'Kripke.Locks.scan_along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.scan_along

/-- info: 'Kripke.Locks.well_formed_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.well_formed_ok

/-- info: 'Kripke.Locks.first_held_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.first_held_spec

/-- info: 'Kripke.Locks.passes_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.passes_wellFormed

/-- info: 'Kripke.Locks.validate_thread_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.validate_thread_spec

/-- info: 'Kripke.Locks.validate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.validate_spec

/-- info: 'Kripke.Locks.new_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.new_spec

/-- info: 'Kripke.Locks.below_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.below_at_spec

/-- info: 'Kripke.Locks.first_unranked_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.first_unranked_spec

/-- info: 'Kripke.Locks.order_check_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.order_check_spec

/-- info: 'Kripke.Locks.passes_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.passes_order

/-- info: 'Kripke.Locks.refuses_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.refuses_order

/-- info: 'Kripke.Locks.order_threads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.order_threads_spec

/-- info: 'Kripke.Locks.check_order_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Locks.check_order_spec
