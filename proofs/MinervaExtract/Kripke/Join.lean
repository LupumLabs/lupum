import Kripke.Locks

/-!
Facts about the generated finite mutex/join model: exact three-field equality,
state validation, callback totality, roots, per-thread steps, and finality.
These facts concern generated code and its carriers. They do not establish a
reading of native Rust waits, spawning, panics, or `JoinHandle` ownership.
-/

open Aeneas Aeneas.Std Result ControlFlow Error WP
open minerva

namespace Kripke.Join

abbrev model := deadlock.join.Programs.Insts.MinervaKripkeModelJoinStateThreadIdMalformed
abbrev invariant := deadlock.join.Programs.Insts.MinervaKripkeInvariantJoinStateMalformed
abbrev final := deadlock.join.Programs.Insts.MinervaKripkeFinalJoinStateFinalRefusal

open Kripke.Locks (Decides u16_eq holder_eq vec_eq position_at_eq holder_at_eq
  thread_at_eq lock_index_eq from_u16_val)

private theorem slice_get {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

private theorem bool_eq : Decides core.cmp.PartialEqBool.eq := by
  intro a b
  exact ⟨decide (a = b), rfl, by simp⟩

/-- Generated equality compares positions, holders, and spent completions exactly. -/
theorem state_eq : Decides model.corecmpEqInst.partialEqInst.eq := by
  intro a b
  simp only [deadlock.join.JoinState.Insts.CoreCmpPartialEqJoinState.eq]
  obtain ⟨r, hr, hiff⟩ := vec_eq core.cmp.PartialEqU16 u16_eq a.next b.next
  rw [hr]
  simp only [bind_tc_ok]
  cases r with
  | false =>
      exact ⟨false, by simp, by
        simp only [Bool.false_eq_true, false_iff]
        intro h; exact absurd (hiff.mpr (h ▸ rfl)) (by simp)⟩
  | true =>
      obtain ⟨r', hr', hiff'⟩ :=
        vec_eq deadlock.Holder.Insts.CoreCmpPartialEqHolder holder_eq a.holder b.holder
      rw [hr']
      simp only [bind_tc_ok]
      cases r' with
      | false =>
          exact ⟨false, by simp, by
            simp only [Bool.false_eq_true, false_iff]
            intro h; exact absurd (hiff'.mpr (h ▸ rfl)) (by simp)⟩
      | true =>
          obtain ⟨r'', hr'', hiff''⟩ := vec_eq core.cmp.PartialEqBool bool_eq a.joined b.joined
          refine ⟨r'', by simpa using hr'', ?_⟩
          rw [hiff'']
          rcases a with ⟨an, ah, aj⟩
          rcases b with ⟨bn, bh, bj⟩
          have hn : an = bn := hiff.mp rfl
          have hh : ah = bh := hiff'.mp rfl
          subst hn; subst hh
          simp

theorem eq_sound : Kripke.EqSound model := by
  intro a b h
  obtain ⟨r, hr, hiff⟩ := state_eq a b
  rw [hr] at h
  exact hiff.mp (ok.inj h)

theorem joined_at_eq (joined : Slice Bool) (i : Std.Usize) :
    deadlock.join.joined_at joined i = ok joined.val[i.val]? := by
  unfold deadlock.join.joined_at
  simp only [slice_get, bind_tc_ok]
  cases joined.val[i.val]? <;> rfl

theorem op_at_eq (ops : Slice deadlock.join.Op) (i : Std.Usize) :
    deadlock.join.op_at ops i = ok ops.val[i.val]? := by
  unfold deadlock.join.op_at
  simp only [slice_get, bind_tc_ok]
  cases ops.val[i.val]? <;> rfl

theorem length_at_eq (threads : Slice (alloc.vec.Vec deadlock.join.Op)) (i : Std.Usize) :
    deadlock.join.length_at threads i = ok (threads.val[i.val]?.map alloc.vec.Vec.len) := by
  unfold deadlock.join.length_at
  simp only [slice_get, bind_tc_ok]
  cases threads.val[i.val]? <;> rfl

theorem target_index_eq (j : deadlock.join.JoinTarget) :
    deadlock.join.JoinTarget.index j = ok (core.convert.num.FromUsizeU8.from j) := rfl

@[simp] theorem from_u8_val (j : Std.U8) : (core.convert.num.FromUsizeU8.from j).val = j.val :=
  core.convert.num.FromUsizeU8.from_val_eq j

/-- Positions of a state, as naturals. -/
def positions (s : deadlock.join.JoinState) : List ℕ := s.next.val.map (·.val)

theorem state_ext {a b : deadlock.join.JoinState} (hn : positions a = positions b)
    (hh : a.holder.val = b.holder.val) (hj : a.joined.val = b.joined.val) : a = b := by
  rcases a with ⟨⟨an, ahn⟩, ⟨ah, ahh⟩, ⟨aj, ahj⟩⟩
  rcases b with ⟨⟨bn, bhn⟩, ⟨bh, bhh⟩, ⟨bj, bhj⟩⟩
  simp only [positions] at hn hh hj
  have : an = bn := List.map_injective_iff.mpr (fun x y h => UScalar.eq_of_val_eq h) hn
  subst this; subst hh; subst hj
  rfl

/-- An operation names a mutex or a completion within the stored resource ranges. -/
def InRange (p : deadlock.join.Programs) : deadlock.join.Op → Prop
  | .Acquire l | .Release l => l.val < p.locks.val
  | .Join j => j.val < p.threads.val.length

/-- Program bounds and raw resource indices; no ownership or join-linearity premise. -/
structure Valid (p : deadlock.join.Programs) : Prop where
  threads : p.threads.val.length ≤ 64
  locks : p.locks.val ≤ 4096
  length : ∀ ops ∈ p.threads.val, ops.val.length ≤ 4096
  ranged : ∀ ops ∈ p.threads.val, ∀ op ∈ ops.val, InRange p op

/-- The stored position of thread `k` equals the length of its stored program. -/
def Finished (threads : List (alloc.vec.Vec deadlock.join.Op)) (next : List Std.U16)
    (k : ℕ) : Prop :=
  ∃ ops q, threads[k]? = some ops ∧ next[k]? = some q ∧ q.val = ops.val.length

/-- Basic vector lengths and bounded positions, factored from ownership and lifetime. -/
structure Shaped (p : deadlock.join.Programs) (s : deadlock.join.JoinState) : Prop where
  next : s.next.val.length = p.threads.val.length
  holder : s.holder.val.length = p.locks.val
  joined : s.joined.val.length = p.threads.val.length
  within : ∀ k (h₁ : k < s.next.val.length) (h₂ : k < p.threads.val.length),
    s.next.val[k].val ≤ p.threads.val[k].val.length

/-- Exactly the runtime state check: shape, holder range, and spent completions
belonging to finished threads. This does not assert reachability. -/
structure Fits (p : deadlock.join.Programs) (s : deadlock.join.JoinState) : Prop where
  shaped : Shaped p s
  owned : ∀ (k : ℕ) (t : deadlock.ThreadId), s.holder.val[k]? = some (deadlock.Holder.Held t) →
    t.val < p.threads.val.length
  joined_finished : ∀ k, s.joined.val[k]? = some true → Finished p.threads.val s.next.val k

/-- The per-thread position and spent-completion check, including missing slots. -/
def PositionFits (p : deadlock.join.Programs) (s : deadlock.join.JoinState) (k : ℕ) : Prop :=
  ∃ ops q joined, p.threads.val[k]? = some ops ∧ s.next.val[k]? = some q ∧
    s.joined.val[k]? = some joined ∧ q.val ≤ ops.val.length ∧
    (joined = true → q.val = ops.val.length)

private theorem fits_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    Fits p s ↔ s.next.val.length = p.threads.val.length ∧
      s.holder.val.length = p.locks.val ∧ s.joined.val.length = p.threads.val.length ∧
      (∀ k < p.threads.val.length, PositionFits p s k) ∧
      (∀ (k : ℕ) (t : deadlock.ThreadId), s.holder.val[k]? = some (deadlock.Holder.Held t) →
        t.val < p.threads.val.length) := by
  constructor
  · intro h
    refine ⟨h.shaped.next, h.shaped.holder, h.shaped.joined, ?_, h.owned⟩
    intro k hk
    have hn : k < s.next.val.length := h.shaped.next ▸ hk
    have hj : k < s.joined.val.length := h.shaped.joined ▸ hk
    refine ⟨p.threads.val[k], s.next.val[k], s.joined.val[k],
      List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hn,
      List.getElem?_eq_getElem hj, h.shaped.within k hn hk, ?_⟩
    intro hjtrue
    obtain ⟨ops, q, hops, hq, hfin⟩ :=
      h.joined_finished k (by rw [List.getElem?_eq_getElem hj, hjtrue])
    cases Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hops)
    cases Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans hq)
    exact hfin
  · rintro ⟨hn, hh, hj, hp, owned⟩
    refine ⟨⟨hn, hh, hj, ?_⟩, owned, ?_⟩
    · intro k h₁ h₂
      obtain ⟨ops, q, joined, hops, hq, -, hle, -⟩ := hp k h₂
      cases Option.some.inj ((List.getElem?_eq_getElem h₂).symm.trans hops)
      cases Option.some.inj ((List.getElem?_eq_getElem h₁).symm.trans hq)
      exact hle
    · intro k htrue
      have hk : k < p.threads.val.length := hj ▸ (List.getElem?_eq_some_iff.mp htrue).1
      obtain ⟨ops, q, joined, hops, hq, hjoined, -, hfin⟩ := hp k hk
      have : joined = true := Option.some.inj (hjoined.symm.trans htrue)
      exact ⟨ops, q, hops, hq, hfin this⟩

/-- The generated per-thread state check answers exactly `PositionFits`. -/
theorem check_position_spec (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (k : Std.Usize) :
    ∃ r, deadlock.join.check_position p s k = ok r ∧
      (r = .Ok () ↔ PositionFits p s k.val) := by
  unfold deadlock.join.check_position
  simp only [alloc.vec.Vec.deref, length_at_eq, position_at_eq, joined_at_eq, bind_tc_ok]
  cases hops : p.threads.val[k.val]? with
  | none => exact ⟨_, rfl, by simp [PositionFits, hops]⟩
  | some ops =>
      cases hq : s.next.val[k.val]? with
      | none => exact ⟨_, rfl, by simp [PositionFits, hq]⟩
      | some q =>
          cases hj : s.joined.val[k.val]? with
          | none => exact ⟨_, rfl, by simp [PositionFits, hj]⟩
          | some joined =>
              simp only [Option.map_some, lift, bind_tc_ok]
              have hle : core.convert.num.FromUsizeU16.from q > alloc.vec.Vec.len ops ↔
                  ops.val.length < q.val := by simp [alloc.vec.Vec.len]
              have heq : core.convert.num.FromUsizeU16.from q = alloc.vec.Vec.len ops ↔
                  q.val = ops.val.length := by
                constructor
                · intro h; simpa using congrArg UScalar.val h
                · intro h; apply UScalar.eq_of_val_eq; simpa using h
              by_cases h : ops.val.length < q.val
              · simp only [hle.mpr h, if_true]
                exact ⟨_, rfl, by simp [PositionFits, hops, hq, hj]; omega⟩
              · simp only [show ¬core.convert.num.FromUsizeU16.from q > alloc.vec.Vec.len ops
                    from fun h' => h (hle.mp h'), if_false]
                cases joined with
                | false =>
                    exact ⟨_, rfl, by
                      simp [PositionFits, hops, hq, hj, show q.val ≤ ops.val.length by omega]⟩
                | true =>
                    by_cases hEq : q.val = ops.val.length <;>
                      simp [PositionFits, hops, hq, hj, heq, hEq,
                        show q.val ≤ ops.val.length by omega]

theorem check_positions_spec (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    ∃ r, deadlock.join.check_positions p s = ok r ∧
      (r = .Ok () ↔ ∀ k < p.threads.val.length, PositionFits p s k) := by
  have scan : ∃ failure, deadlock.join.check_positions_loop p s 0#usize none = ok failure ∧
      match failure with
      | none => ∀ k < p.threads.val.length, PositionFits p s k
      | some _ => ∃ k < p.threads.val.length, ¬PositionFits p s k := by
    unfold deadlock.join.check_positions_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.1.val ≤ p.threads.val.length ∧
        match q.2 with
        | none => ∀ k < q.1.val, PositionFits p s k
        | some _ => ∃ k < q.1.val, ¬PositionFits p s k)
      (measure := fun q => p.threads.val.length + 1 - q.1.val -
        (if q.2.isSome then 1 else 0))
    · rintro ⟨index, failure⟩ ⟨hle, hfailure⟩
      dsimp only at hle hfailure ⊢
      rw [deadlock.join.check_positions_loop.body]
      cases failure with
      | some e =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            if_false, spec_ok]
          obtain ⟨k, hk, hbad⟩ := hfailure
          exact ⟨k, by omega, hbad⟩
      | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, if_true]
          by_cases hlt : index.val < p.threads.val.length
          · have hn : index < alloc.vec.Vec.len p.threads := by
              simpa [alloc.vec.Vec.len] using hlt
            simp only [hn, if_true]
            obtain ⟨r, hr, hiff⟩ := check_position_spec p s index
            rw [hr]
            simp only [bind_tc_ok]
            obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
            have hv' : index1.val = index.val + 1 := by simpa using hv
            cases r with
            | Ok u =>
                cases u
                simp only [bind_tc_ok, hi1, spec_ok]
                refine ⟨⟨by omega, fun k hk => ?_⟩, ?_⟩
                · rcases Nat.lt_or_ge k index.val with h | h
                  · exact hfailure k h
                  · have : k = index.val := by omega
                    subst this; exact hiff.mp rfl
                · simp; omega
            | Err e =>
                simp only [bind_tc_ok, hi1, spec_ok]
                refine ⟨⟨by omega, index.val, by omega, ?_⟩, ?_⟩
                · intro h; cases hiff.mpr h
                · simp; omega
          · have hn : ¬index < alloc.vec.Vec.len p.threads := by
              simpa [alloc.vec.Vec.len] using hlt
            simp only [hn, if_false, spec_ok]
            exact fun k hk => hfailure k (by omega)
    · exact ⟨by simp, fun k hk => by simp at hk⟩
  obtain ⟨failure, hf, hp⟩ := scan
  simp only [deadlock.join.check_positions, hf, bind_tc_ok]
  cases failure with
  | none => exact ⟨_, rfl, ⟨fun _ => hp, fun _ => rfl⟩⟩
  | some e =>
      refine ⟨_, rfl, ?_⟩
      simp only [reduceCtorEq, false_iff]
      rintro hall
      obtain ⟨k, hk, hbad⟩ := hp
      exact hbad (hall k hk)

theorem check_holders_spec (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    ∃ r, deadlock.join.check_holders p s = ok r ∧
      (r = .Ok () ↔ ∀ (k : ℕ) (t : deadlock.ThreadId), s.holder.val[k]? = some (deadlock.Holder.Held t) →
        t.val < p.threads.val.length) := by
  have scan : ∃ failure, deadlock.join.check_holders_loop p s 0#usize none = ok failure ∧
      match failure with
      | none => ∀ (k : ℕ) (t : deadlock.ThreadId), s.holder.val[k]? = some (deadlock.Holder.Held t) →
          t.val < p.threads.val.length
      | some _ => ∃ (k : ℕ) (t : deadlock.ThreadId), s.holder.val[k]? = some (deadlock.Holder.Held t) ∧
          p.threads.val.length ≤ t.val := by
    unfold deadlock.join.check_holders_loop
    apply spec_imp_exists
    apply loop.spec_decr_nat
      (inv := fun q => q.1 = p ∧ q.2.1.val ≤ s.holder.val.length ∧
        match q.2.2 with
        | none => ∀ k < q.2.1.val, ∀ t : deadlock.ThreadId, s.holder.val[k]? = some (deadlock.Holder.Held t) →
            t.val < p.threads.val.length
        | some _ => ∃ k < q.2.1.val, ∃ t : deadlock.ThreadId, s.holder.val[k]? = some (deadlock.Holder.Held t) ∧
            p.threads.val.length ≤ t.val)
      (measure := fun q => s.holder.val.length + 1 - q.2.1.val -
        (if q.2.2.isSome then 1 else 0))
    · rintro ⟨p, index, failure⟩ ⟨rfl, hle, hfailure⟩
      dsimp only at hle hfailure ⊢
      rw [deadlock.join.check_holders_loop.body]
      cases failure with
      | some e =>
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
            if_false, spec_ok]
          obtain ⟨k, -, t, ht, hbad⟩ := hfailure
          exact ⟨k, t, ht, hbad⟩
      | none =>
          simp only [core.option.Option.is_none, Option.isNone_none, if_true]
          by_cases hlt : index.val < s.holder.val.length
          · have hn : index < alloc.vec.Vec.len s.holder := by
              simpa [alloc.vec.Vec.len] using hlt
            simp only [hn, if_true, alloc.vec.Vec.deref, holder_at_eq, bind_tc_ok]
            obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
            have hv' : index1.val = index.val + 1 := by simpa using hv
            have extend (good : ∀ t : deadlock.ThreadId,
                s.holder.val[index.val]? = some (deadlock.Holder.Held t) →
                t.val < p.threads.val.length) :
                ∀ k < index1.val, ∀ t : deadlock.ThreadId, s.holder.val[k]? = some (deadlock.Holder.Held t) →
                  t.val < p.threads.val.length := by
              intro k hk t ht
              rcases Nat.lt_or_ge k index.val with h | h
              · exact hfailure k h t ht
              · have : k = index.val := by omega
                subst this; exact good t ht
            cases hh : s.holder.val[index.val]? with
            | none => simp [List.getElem?_eq_getElem hlt] at hh
            | some owner =>
                cases owner with
                | Free =>
                    simp only [bind_tc_ok, hi1]
                    dsimp! only
                    refine ⟨⟨rfl, by change index1.val ≤ s.holder.val.length; omega,
                      extend ?_⟩, ?_⟩
                    · intro t ht; simp [hh] at ht
                    · simp; omega
                | Held t =>
                    simp only [deadlock.ThreadId.index, bind_tc_ok]
                    by_cases ht : p.threads.val.length ≤ t.val
                    · have hc : core.convert.num.FromUsizeU8.from t ≥ alloc.vec.Vec.len p.threads := by
                        simpa [alloc.vec.Vec.len] using ht
                      simp only [hc, if_true, bind_tc_ok, hi1]
                      dsimp! only
                      refine ⟨⟨rfl, by change index1.val ≤ s.holder.val.length; omega,
                        index.val, by change index.val < index1.val; omega, t, hh, ht⟩, ?_⟩
                      simp; omega
                    · have hc : ¬core.convert.num.FromUsizeU8.from t ≥ alloc.vec.Vec.len p.threads := by
                        simpa [alloc.vec.Vec.len] using ht
                      simp only [hc, if_false, bind_tc_ok, hi1]
                      dsimp! only
                      refine ⟨⟨rfl, by change index1.val ≤ s.holder.val.length; omega,
                        extend ?_⟩, ?_⟩
                      · intro t' ht'
                        have := deadlock.Holder.Held.inj (Option.some.inj (hh.symm.trans ht'))
                        subst t'; omega
                      · simp; omega
          · have hn : ¬index < alloc.vec.Vec.len s.holder := by
              simpa [alloc.vec.Vec.len] using hlt
            simp only [hn, if_false, spec_ok]
            intro k t ht
            exact hfailure k (by have := (List.getElem?_eq_some_iff.mp ht).1; omega) t ht
    · exact ⟨rfl, by simp, fun k hk => by simp at hk⟩
  obtain ⟨failure, hf, hp⟩ := scan
  simp only [deadlock.join.check_holders, hf, bind_tc_ok]
  cases failure with
  | none => exact ⟨_, rfl, ⟨fun _ => hp, fun _ => rfl⟩⟩
  | some e =>
      refine ⟨_, rfl, ?_⟩
      simp only [reduceCtorEq, false_iff]
      intro hall
      obtain ⟨k, t, ht, hbad⟩ := hp
      have := hall k t ht
      omega

/-- The generated state validator answers, accepting exactly the complete `Fits` predicate. -/
theorem validate_state_spec (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    ∃ r, deadlock.join.validate_state p s = ok r ∧ (r = .Ok () ↔ Fits p s) := by
  obtain ⟨rp, hp, hpos⟩ := check_positions_spec p s
  obtain ⟨rh, hh, hholders⟩ := check_holders_spec p s
  simp only [deadlock.join.validate_state, lift, bind_tc_ok]
  have eqNext : alloc.vec.Vec.len s.next = alloc.vec.Vec.len p.threads ↔
      s.next.val.length = p.threads.val.length := by
    constructor
    · intro h; simpa using congrArg UScalar.val h
    · intro h; apply UScalar.eq_of_val_eq; simpa using h
  have eqJoined : alloc.vec.Vec.len s.joined = alloc.vec.Vec.len p.threads ↔
      s.joined.val.length = p.threads.val.length := by
    constructor
    · intro h; simpa using congrArg UScalar.val h
    · intro h; apply UScalar.eq_of_val_eq; simpa using h
  have eq16 : alloc.vec.Vec.len s.holder =
      core.convert.num.FromUsizeU16.from p.locks ↔ s.holder.val.length = p.locks.val := by
    constructor
    · intro h; simpa using congrArg UScalar.val h
    · intro h; apply UScalar.eq_of_val_eq; simpa using h
  by_cases hn : s.next.val.length = p.threads.val.length
  · by_cases hhold : s.holder.val.length = p.locks.val
    · by_cases hj : s.joined.val.length = p.threads.val.length
      · simp only [eqNext.mpr hn, eq16.mpr hhold, eqJoined.mpr hj, bne_iff_ne,
          ne_eq, not_true_eq_false, if_false, hp, bind_tc_ok]
        cases rp with
        | Err e =>
            refine ⟨_, rfl, ?_⟩
            simp only [reduceCtorEq, false_iff]
            intro fits
            cases hpos.mpr ((fits_iff p s).mp fits).2.2.2.1
        | Ok u =>
            cases u
            rw [hh]
            refine ⟨_, rfl, ?_⟩
            rw [fits_iff]
            simp only [hn, hhold, hj, true_and]
            exact ⟨fun h => ⟨hpos.mp rfl, hholders.mp h⟩, fun h => hholders.mpr h.2⟩
      · have hne := mt eqJoined.mp hj
        simp [eqNext.mpr hn, eq16.mpr hhold, hne, fits_iff, hj]
    · have hne := mt eq16.mp hhold
      simp [eqNext.mpr hn, hne, fits_iff, hhold]
  · have hne := mt eqNext.mp hn
    simp [hne, fits_iff, hn]

theorem validate_state_ok (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (hs : Fits p s) : deadlock.join.validate_state p s = ok (.Ok ()) := by
  obtain ⟨r, hr, hiff⟩ := validate_state_spec p s
  rw [hiff.mpr hs] at hr
  exact hr

theorem holds_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    Kripke.Holds invariant p s ↔ Fits p s := by
  obtain ⟨r, hr, hiff⟩ := validate_state_spec p s
  simp only [Kripke.Holds, deadlock.join.Programs.Insts.MinervaKripkeInvariantJoinStateMalformed.holds,
    hr, ok.injEq, hiff]

/-! ## Firing and state updates -/

/-- The exact enabled-operation data, including malformed and disabled cases. -/
def fireRef (p : deadlock.join.Programs) (s : deadlock.join.JoinState) (i : Std.Usize)
    (ops : Slice deadlock.join.Op) :
    core.result.Result (Option deadlock.join.Move) deadlock.join.Malformed :=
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
            | some .Free => .Ok (some (.Mutex q l (.Held (UScalar.cast .U8 i))))
            | some (.Held _) => .Ok none
        | some (.Release l) =>
            match s.holder.val[l.val]? with
            | none => .Err ()
            | some .Free => .Ok none
            | some (.Held t) => if t = UScalar.cast .U8 i then .Ok (some (.Mutex q l .Free))
                else .Ok none
        | some (.Join j) =>
            match p.threads.val[j.val]?, s.next.val[j.val]?, s.joined.val[j.val]? with
            | some target, some next, some false =>
                if next.val = target.val.length then .Ok (some (.Join q j)) else .Ok none
            | some _, some _, some true => .Ok none
            | _, _, _ => .Err ()

theorem fire_eq (p : deadlock.join.Programs) (s : deadlock.join.JoinState) (i : Std.Usize)
    (ops : Slice deadlock.join.Op) : deadlock.join.fire p s i ops = ok (fireRef p s i ops) := by
  unfold deadlock.join.fire fireRef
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
            | Join j =>
                simp only [target_index_eq, from_u8_val, length_at_eq,
                  joined_at_eq, bind_tc_ok]
                cases ht : p.threads.val[j.val]? with
                | none => rfl
                | some target =>
                    cases hn : s.next.val[j.val]? with
                    | none => rfl
                    | some next =>
                        cases hj : s.joined.val[j.val]? with
                        | none => rfl
                        | some joined =>
                            cases joined with
                            | true => rfl
                            | false =>
                                simp only [Option.map_some, Bool.false_eq_true, if_false]
                                have heq : core.convert.num.FromUsizeU16.from next =
                                    alloc.vec.Vec.len target ↔ next.val = target.val.length := by
                                  constructor
                                  · intro h; simpa using congrArg UScalar.val h
                                  · intro h; apply UScalar.eq_of_val_eq; simpa using h
                                simp only [heq]
                                split <;> rfl

private theorem list_set_opt_some {α : Type} :
    ∀ (l : List α) (i : ℕ) (x : α), List.set_opt l i (some x) = l.set i x
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | y :: ys, i + 1, x => by
      simp only [List.set_opt, Nat.add_one_ne_zero, if_false, List.set_cons_succ,
        Nat.add_sub_cancel]
      rw [list_set_opt_some ys i x]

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

private theorem clone_bool (v : alloc.vec.Vec Bool) :
    alloc.vec.CloneVec.clone core.clone.CloneBool v = ok v := by
  obtain ⟨w, hw, heq⟩ := spec_imp_exists (Slice.clone_spec (s := v)
    (clone := core.clone.CloneBool.clone) (by intro x _; rfl))
  simp only [alloc.vec.CloneVec.clone]
  rw [hw]
  exact congrArg ok heq.symm

def movePosition : deadlock.join.Move → Std.U16
  | .Mutex q _ _ | .Join q _ => q

/-- The bounds checked by `advance`, independent of whether an operation is enabled. -/
def Advanceable (s : deadlock.join.JoinState) (i : Std.Usize) (mv : deadlock.join.Move) : Prop :=
  (movePosition mv).val + 1 ≤ U16.max ∧ i.val < s.next.val.length ∧
    match mv with
    | .Mutex _ l _ => l.val < s.holder.val.length
    | .Join _ j => j.val < s.joined.val.length

/-- The complete three-field update of an advance. -/
def Advanced (s : deadlock.join.JoinState) (i : Std.Usize) (mv : deadlock.join.Move)
    (t : deadlock.join.JoinState) : Prop :=
  positions t = (positions s).set i.val ((movePosition mv).val + 1) ∧
    match mv with
    | .Mutex _ l h => t.holder.val = s.holder.val.set l.val h ∧ t.joined.val = s.joined.val
    | .Join _ j => t.holder.val = s.holder.val ∧ t.joined.val = s.joined.val.set j.val true

/-- `advance` answers and succeeds exactly within its scalar and vector bounds. -/
theorem advance_spec (s : deadlock.join.JoinState) (i : Std.Usize) (mv : deadlock.join.Move) :
    ∃ r, deadlock.join.advance s i mv = ok r ∧
      match r with
      | .Ok t => Advanceable s i mv ∧ Advanced s i mv t
      | .Err _ => ¬Advanceable s i mv := by
  cases mv with
  | Mutex q l owner =>
      unfold deadlock.join.advance
      simp only [bind_tc_ok]
      have hca := U16.checked_add_bv_spec q 1#u16
      cases hc : U16.checked_add q 1#u16 with
      | none =>
          rw [hc] at hca
          simp only [lift, bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          simp only [Advanceable, movePosition]
          simp at hca
          omega
      | some following =>
          rw [hc] at hca
          simp at hca
          obtain ⟨hfit, hval, _⟩ := hca
          simp only [lift, bind_tc_ok, clone_u16, clone_holder, clone_bool,
            alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut,
            core.slice.index.Usize.get_mut, lock_index_eq,
            uncurry_apply_pair, Slice.getElem?_Usize_eq, from_u16_val]
          by_cases hi : i.val < s.next.val.length
          · simp only [List.getElem?_eq_getElem hi]
            by_cases hl : l.val < s.holder.val.length
            · simp only [List.getElem?_eq_getElem hl]
              refine ⟨_, rfl, ⟨?_, ?_⟩⟩
              · exact ⟨by simpa [movePosition] using
                  (by scalar_tac : q.val + 1 ≤ U16.max), hi, hl⟩
              · simp only [Advanced, movePosition, positions, Slice.set_opt,
                  list_set_opt_some, List.map_set, hval]
                simp
            · simp only [List.getElem?_eq_none (not_lt.mp hl)]
              exact ⟨_, rfl, fun h => hl h.2.2⟩
          · simp only [List.getElem?_eq_none (not_lt.mp hi)]
            exact ⟨_, rfl, fun h => hi h.2.1⟩
  | Join q l =>
      unfold deadlock.join.advance
      simp only [bind_tc_ok]
      have hca := U16.checked_add_bv_spec q 1#u16
      cases hc : U16.checked_add q 1#u16 with
      | none =>
          rw [hc] at hca
          simp only [lift, bind_tc_ok]
          refine ⟨_, rfl, ?_⟩
          simp only [Advanceable, movePosition]
          simp at hca
          omega
      | some following =>
          rw [hc] at hca
          simp at hca
          obtain ⟨hfit, hval, _⟩ := hca
          simp only [lift, bind_tc_ok, clone_u16, clone_holder, clone_bool,
            alloc.vec.Vec.deref_mut, core.slice.Slice.get_mut,
            core.slice.index.Usize.get_mut, target_index_eq,
            uncurry_apply_pair, Slice.getElem?_Usize_eq, from_u8_val]
          by_cases hi : i.val < s.next.val.length
          · simp only [List.getElem?_eq_getElem hi]
            by_cases hl : l.val < s.joined.val.length
            · simp only [List.getElem?_eq_getElem hl]
              refine ⟨_, rfl, ⟨?_, ?_⟩⟩
              · exact ⟨by simpa [movePosition] using
                  (by scalar_tac : q.val + 1 ≤ U16.max), hi, hl⟩
              · simp only [Advanced, movePosition, positions, Slice.set_opt,
                  list_set_opt_some, List.map_set, hval]
                simp
            · simp only [List.getElem?_eq_none (not_lt.mp hl)]
              exact ⟨_, rfl, fun h => hl h.2.2⟩
          · simp only [List.getElem?_eq_none (not_lt.mp hi)]
            exact ⟨_, rfl, fun h => hi h.2.1⟩
/-- The enabledness test reads only the resource named by the next operation. -/
def Enabled (p : deadlock.join.Programs) (s : deadlock.join.JoinState) (i : Std.Usize) :
    deadlock.join.Op → Prop
  | .Acquire l => s.holder.val[l.val]? = some .Free
  | .Release l => s.holder.val[l.val]? = some (.Held (UScalar.cast .U8 i))
  | .Join j => Finished p.threads.val s.next.val j.val ∧ s.joined.val[j.val]? = some false

/-- The advance data selected by an enabled operation. -/
def fired (i : Std.Usize) (q : Std.U16) : deadlock.join.Op → deadlock.join.Move
  | .Acquire l => .Mutex q l (.Held (UScalar.cast .U8 i))
  | .Release l => .Mutex q l .Free
  | .Join j => .Join q j

theorem fireRef_of_op (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (ops : Slice deadlock.join.Op) {q : Std.U16} {op : deadlock.join.Op}
    (hq : s.next.val[i.val]? = some q) (hop : ops.val[q.val]? = some op)
    (mv : deadlock.join.Move) :
    fireRef p s i ops = .Ok (some mv) ↔ Enabled p s i op ∧ mv = fired i q op := by
  have hlt := (List.getElem?_eq_some_iff.mp hop).1
  have hne : q.val ≠ ops.length := by simpa only [Slice.length] using Nat.ne_of_lt hlt
  simp only [fireRef, hq, hne, if_false, hop]
  cases op with
  | Acquire l =>
      cases hh : s.holder.val[l.val]? with
      | none => simp [Enabled, hh]
      | some h => cases h <;> simp [Enabled, fired, hh, eq_comm]
  | Release l =>
      cases hh : s.holder.val[l.val]? with
      | none => simp [Enabled, hh]
      | some h =>
          cases h with
          | Free => simp [Enabled, hh]
          | Held t =>
              by_cases ht : t = UScalar.cast .U8 i <;>
                simp [Enabled, fired, hh, ht, eq_comm]
  | Join j =>
      cases ht : p.threads.val[j.val]? with
      | none => simp [Enabled, Finished, ht]
      | some target =>
          cases hn : s.next.val[j.val]? with
          | none => simp [Enabled, Finished, hn]
          | some next =>
              cases hj : s.joined.val[j.val]? with
              | none => simp [Enabled, hj]
              | some joined =>
                  cases joined with
                  | true => simp [Enabled, ht, hn, hj]
                  | false =>
                      by_cases hfin : next.val = target.val.length <;>
                        simp [Enabled, Finished, fired, ht, hn, hj, hfin]
                      exact eq_comm

/-- Enabled firing identifies the stored position, operation, and exact resource effect. -/
theorem fireRef_some (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (ops : Slice deadlock.join.Op) (mv : deadlock.join.Move) :
    fireRef p s i ops = .Ok (some mv) ↔ ∃ q op, s.next.val[i.val]? = some q ∧
      ops.val[q.val]? = some op ∧ Enabled p s i op ∧ mv = fired i q op := by
  constructor
  · intro hf
    cases hq : s.next.val[i.val]? with
    | none => simp [fireRef, hq] at hf
    | some q =>
        by_cases hend : q.val = ops.length
        · simp [fireRef, hq, hend] at hf
        · cases hop : ops.val[q.val]? with
          | none => simp [fireRef, hq, hend, hop] at hf
          | some op =>
              obtain ⟨hen, heq⟩ := (fireRef_of_op p s i ops hq hop mv).mp hf
              exact ⟨q, op, rfl, hop, hen, heq⟩
  · rintro ⟨q, op, hq, hop, hen, heq⟩
    exact (fireRef_of_op p s i ops hq hop mv).mpr ⟨hen, heq⟩

/-- One stored thread operation advances the caller and changes exactly its named resource. -/
def Moves (p : deadlock.join.Programs) (s : deadlock.join.JoinState) (i : Std.Usize)
    (t : deadlock.join.JoinState) : Prop :=
  ∃ ops q op, p.threads.val[i.val]? = some ops ∧ s.next.val[i.val]? = some q ∧
    ops.val[q.val]? = some op ∧ q.val + 1 ≤ U16.max ∧
    positions t = (positions s).set i.val (q.val + 1) ∧
    match op with
    | .Acquire l => s.holder.val[l.val]? = some .Free ∧
        t.holder.val = s.holder.val.set l.val (.Held (UScalar.cast .U8 i)) ∧
        t.joined.val = s.joined.val
    | .Release l => s.holder.val[l.val]? = some (.Held (UScalar.cast .U8 i)) ∧
        t.holder.val = s.holder.val.set l.val .Free ∧ t.joined.val = s.joined.val
    | .Join j => Finished p.threads.val s.next.val j.val ∧ s.joined.val[j.val]? = some false ∧
        t.holder.val = s.holder.val ∧ t.joined.val = s.joined.val.set j.val true

theorem moves_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState) (i : Std.Usize)
    (t : deadlock.join.JoinState) :
    Moves p s i t ↔ ∃ ops mv, p.threads.val[i.val]? = some ops ∧
      fireRef p s i ⟨ops.val, ops.property⟩ = .Ok (some mv) ∧
      (movePosition mv).val + 1 ≤ U16.max ∧ Advanced s i mv t := by
  constructor
  · rintro ⟨ops, q, op, hops, hq, hop, hfit, hpos, hrest⟩
    refine ⟨ops, fired i q op, hops, (fireRef_some p s i _ _).mpr ?_, ?_, ?_⟩
    · refine ⟨q, op, hq, hop, ?_, rfl⟩
      cases op with
      | Acquire l => exact hrest.1
      | Release l => exact hrest.1
      | Join j => exact ⟨hrest.1, hrest.2.1⟩
    · cases op <;> exact hfit
    · cases op with
      | Acquire l => exact ⟨hpos, hrest.2⟩
      | Release l => exact ⟨hpos, hrest.2⟩
      | Join j => exact ⟨hpos, hrest.2.2⟩
  · rintro ⟨ops, mv, hops, hf, hfit, hadvanced⟩
    obtain ⟨q, op, hq, hop, hen, rfl⟩ := (fireRef_some p s i _ _).mp hf
    refine ⟨ops, q, op, hops, hq, hop, ?_, ?_, ?_⟩
    · cases op <;> exact hfit
    · cases op <;> exact hadvanced.1
    · cases op with
      | Acquire l => exact ⟨hen, hadvanced.2⟩
      | Release l => exact ⟨hen, hadvanced.2⟩
      | Join j => exact ⟨hen.1, hen.2, hadvanced.2⟩

private theorem fired_advanceable {p : deadlock.join.Programs} {s : deadlock.join.JoinState}
    {i : Std.Usize} {ops : Slice deadlock.join.Op} {mv : deadlock.join.Move}
    (hf : fireRef p s i ops = .Ok (some mv)) (hfit : (movePosition mv).val + 1 ≤ U16.max) :
    Advanceable s i mv := by
  obtain ⟨q, op, hq, -, hen, rfl⟩ := (fireRef_some p s i ops mv).mp hf
  refine ⟨hfit, (List.getElem?_eq_some_iff.mp hq).1, ?_⟩
  cases op with
  | Acquire l => exact (List.getElem?_eq_some_iff.mp hen).1
  | Release l => exact (List.getElem?_eq_some_iff.mp hen).1
  | Join j => exact (List.getElem?_eq_some_iff.mp hen.2).1

def stepOf (i : Std.Usize) :
    core.result.Result deadlock.join.JoinState deadlock.join.Malformed →
      Result (core.result.Result (kripke.Successor deadlock.join.JoinState deadlock.ThreadId)
        deadlock.join.Malformed)
  | .Ok t => ok (.Ok (.Step (UScalar.cast .U8 i) t))
  | .Err e => ok (.Err e)

/-- On an admitted state, a slot runs its stored thread or ends past the thread count. -/
theorem successor_eq (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (hs : Fits p s) :
    model.successor p s i =
      match p.threads.val[i.val]? with
      | none => ok (.Ok .End)
      | some ops =>
          match fireRef p s i ⟨ops.val, ops.property⟩ with
          | .Err e => ok (.Err e)
          | .Ok none => ok (.Ok .Disabled)
          | .Ok (some mv) => Bind.bind (deadlock.join.advance s i mv) (stepOf i) := by
  simp only [deadlock.join.Programs.Insts.MinervaKripkeModelJoinStateThreadIdMalformed.successor,
    validate_state_ok p s hs, bind_tc_ok, alloc.vec.Vec.deref, slice_get]
  cases p.threads.val[i.val]? with
  | none => rfl
  | some ops =>
      simp only [fire_eq, bind_tc_ok]
      cases fireRef p s i ⟨ops.val, ops.property⟩ with
      | Err e => rfl
      | Ok o =>
          cases o with
          | none => rfl
          | some mv =>
              simp only [bind_tc_ok, thread_at_eq]
              congr 1

/-- Unsupported states refuse every successor slot, including an end slot. -/
theorem successor_refuses (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (hs : ¬Fits p s) : model.successor p s i = ok (.Err ()) := by
  obtain ⟨r, hr, hiff⟩ := validate_state_spec p s
  cases r with
  | Ok u => cases u; exact absurd (hiff.mp rfl) hs
  | Err e =>
      cases e
      simp [deadlock.join.Programs.Insts.MinervaKripkeModelJoinStateThreadIdMalformed.successor, hr]

/-- An admitted state's row ends past its last thread. -/
theorem successor_end (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (hs : Fits p s) (hi : p.threads.val.length ≤ i.val) :
    model.successor p s i = ok (.Ok .End) := by
  rw [successor_eq p s i hs, List.getElem?_eq_none hi]

private theorem advanced_unique {s t u : deadlock.join.JoinState} {i : Std.Usize}
    {mv : deadlock.join.Move} (ht : Advanced s i mv t) (hu : Advanced s i mv u) : t = u := by
  apply state_ext (ht.1.trans hu.1.symm)
  · cases mv <;> exact ht.2.1.trans hu.2.1.symm
  · cases mv <;> exact ht.2.2.trans hu.2.2.symm

private theorem bind_advance_step (s : deadlock.join.JoinState) (i : Std.Usize)
    (mv : deadlock.join.Move) (a : deadlock.ThreadId) (t : deadlock.join.JoinState) :
    Bind.bind (deadlock.join.advance s i mv) (stepOf i) = ok (.Ok (.Step a t)) ↔
      a = UScalar.cast .U8 i ∧ Advanceable s i mv ∧ Advanced s i mv t := by
  obtain ⟨r, hr, hp⟩ := advance_spec s i mv
  rw [hr]
  simp only [bind_tc_ok]
  cases r with
  | Err e =>
      simp only [stepOf]
      constructor
      · intro h; cases h
      · rintro ⟨-, bounds, -⟩; exact absurd bounds hp
  | Ok t' =>
      simp only [stepOf]
      constructor
      · intro h
        simp only [ok.injEq, core.result.Result.Ok.injEq, kripke.Successor.Step.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, hp⟩
      · rintro ⟨rfl, -, hupdate⟩
        rw [advanced_unique hp.2 hupdate]

/-- A slot answers a step exactly when the source state fits and that thread moves. -/
theorem successor_step_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (a : deadlock.ThreadId) (t : deadlock.join.JoinState) :
    model.successor p s i = ok (.Ok (.Step a t)) ↔
      Fits p s ∧ a = UScalar.cast .U8 i ∧ Moves p s i t := by
  by_cases hs : Fits p s
  · rw [successor_eq p s i hs]
    simp only [hs, true_and, moves_iff]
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
          cases Option.some.inj (h.symm.trans hops)
          exact absurd (hf'.symm.trans hf) (by simp)
      · rename_i hf
        constructor
        · intro h; cases h
        · rintro ⟨-, ops', mv, h, hf', -⟩
          cases Option.some.inj (h.symm.trans hops)
          exact absurd (hf'.symm.trans hf) (by simp)
      · rename_i mv hf
        rw [bind_advance_step]
        constructor
        · rintro ⟨rfl, hbounds, hupdate⟩
          exact ⟨rfl, ops, mv, hops, hf, hbounds.1, hupdate⟩
        · rintro ⟨rfl, ops', mv', h, hf', hfit, hupdate⟩
          cases Option.some.inj (h.symm.trans hops)
          cases Option.some.inj (core.result.Result.Ok.inj (hf'.symm.trans hf))
          exact ⟨rfl, fired_advanceable hf hfit, hupdate⟩
  · rw [successor_refuses p s i hs]
    simp [hs]

theorem successor_total (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) : ∃ r, model.successor p s i = ok r := by
  by_cases hs : Fits p s
  · rw [successor_eq p s i hs]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rename_i mv _
        obtain ⟨r, hr, -⟩ := advance_spec s i mv
        rw [hr]
        cases r <;> exact ⟨_, rfl⟩
  · exact ⟨_, successor_refuses p s i hs⟩

/-- Every in-range thread slot either steps, disables, or refuses; it never ends. -/
theorem successor_not_end (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (hi : i.val < p.threads.val.length) :
    model.successor p s i ≠ ok (.Ok .End) := by
  by_cases hs : Fits p s
  · rw [successor_eq p s i hs, List.getElem?_eq_getElem hi]
    simp only
    split
    · simp
    · simp
    · rename_i mv _
      obtain ⟨r, hr, -⟩ := advance_spec s i mv
      rw [hr]
      cases r <;> simp [stepOf]
  · rw [successor_refuses p s i hs]
    simp

theorem successor_end_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) : model.successor p s i = ok (.Ok .End) ↔
      Fits p s ∧ p.threads.val.length ≤ i.val := by
  constructor
  · intro h
    have hs : Fits p s := by
      by_contra hn
      rw [successor_refuses p s i hn] at h
      cases h
    exact ⟨hs, by by_contra hn; exact successor_not_end p s i (by omega) h⟩
  · rintro ⟨hs, hi⟩
    exact successor_end p s i hs hi

/-! ## Roots and finality -/

private theorem from_elem_eq {T : Type} (inst : core.clone.Clone T) (x : T) (n : Std.Usize)
    (h : inst.clone x = ok x) :
    ∃ v : alloc.vec.Vec T, alloc.vec.from_elem inst x n = ok v ∧
      v.val = List.replicate n.val x := by
  obtain ⟨v, hv, hval, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec inst x n h)
  exact ⟨v, hv, hval⟩

/-- The sole initial state has zero positions, free mutexes, and unspent completions. -/
theorem initial_spec (p : deadlock.join.Programs) (i : Std.Usize) :
    ∃ r, model.initial p i = ok (.Ok r) ∧
      match r with
      | none => i.val ≠ 0
      | some s => i.val = 0 ∧ s.next.val = List.replicate p.threads.val.length 0#u16 ∧
          s.holder.val = List.replicate p.locks.val .Free ∧
          s.joined.val = List.replicate p.threads.val.length false := by
  simp only [deadlock.join.Programs.Insts.MinervaKripkeModelJoinStateThreadIdMalformed.initial]
  by_cases h0 : i = 0#usize
  · rw [if_pos h0]
    obtain ⟨v, hv, hval⟩ := from_elem_eq core.clone.CloneU16 0#u16
      (alloc.vec.Vec.len p.threads) rfl
    obtain ⟨w, hw, hwval⟩ := from_elem_eq deadlock.Holder.Insts.CoreCloneClone .Free
      (core.convert.num.FromUsizeU16.from p.locks) rfl
    obtain ⟨z, hz, hzval⟩ := from_elem_eq core.clone.CloneBool false
      (alloc.vec.Vec.len p.threads) rfl
    simp only [hv, lift, bind_tc_ok, hw, hz]
    refine ⟨_, rfl, by simp [h0], ?_, ?_, ?_⟩
    · rw [hval]; simp
    · rw [hwval]; simp
    · rw [hzval]; simp
  · rw [if_neg h0]
    refine ⟨_, rfl, fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))⟩

theorem root_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    Kripke.Root model p s ↔ s.next.val = List.replicate p.threads.val.length 0#u16 ∧
      s.holder.val = List.replicate p.locks.val .Free ∧
      s.joined.val = List.replicate p.threads.val.length false := by
  constructor
  · rintro ⟨i, hi, -⟩
    obtain ⟨r, hr, hp⟩ := initial_spec p i
    rw [hr] at hi
    cases Result.ok.inj hi
    exact hp.2
  · rintro ⟨hn, hh, hj⟩
    obtain ⟨r, hr, hp⟩ := initial_spec p 0#usize
    cases r with
    | none => exact absurd rfl hp
    | some s₀ =>
        obtain ⟨-, hn₀, hh₀, hj₀⟩ := hp
        have : s₀ = s := state_ext (by simp [positions, hn, hn₀])
          (hh₀.trans hh.symm) (hj₀.trans hj.symm)
        subst this
        exact ⟨0#usize, hr, fun j hj => by simp at hj⟩

theorem root_shaped (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (hr : Kripke.Root model p s) : Shaped p s := by
  obtain ⟨hn, hh, hj⟩ := (root_iff p s).mp hr
  refine ⟨by simp [hn], by simp [hh], by simp [hj], fun k h₁ h₂ => ?_⟩
  simp [hn]

theorem root_fits (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (hr : Kripke.Root model p s) : Fits p s := by
  obtain ⟨-, hh, hj⟩ := (root_iff p s).mp hr
  refine ⟨root_shaped p s hr, ?_, ?_⟩
  · intro k t ht
    rw [hh, List.getElem?_replicate] at ht
    split at ht <;> cases ht
  · intro k hjoined
    rw [hj, List.getElem?_replicate] at hjoined
    split at hjoined <;> cases hjoined

/-- The finality scan answers and identifies the first thread that is unfinished. -/
theorem first_unfinished_spec (threads : Slice (alloc.vec.Vec deadlock.join.Op))
    (next : Slice Std.U16) :
    ∃ r, deadlock.join.first_unfinished threads next = ok r ∧
      match r with
      | none => ∀ k < threads.val.length, Finished threads.val next.val k
      | some t => ∃ k : Std.Usize, k.val < threads.val.length ∧ t = UScalar.cast .U8 k ∧
          ¬Finished threads.val next.val k.val ∧
          ∀ j < k.val, Finished threads.val next.val j := by
  unfold Slice at threads next
  unfold deadlock.join.first_unfinished deadlock.join.first_unfinished_loop
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (inv := fun q => q.1.val ≤ threads.val.length ∧
      match q.2 with
      | none => ∀ j < q.1.val, Finished threads.val next.val j
      | some t => ∃ k : Std.Usize, k.val < threads.val.length ∧ t = UScalar.cast .U8 k ∧
          ¬Finished threads.val next.val k.val ∧
          ∀ j < k.val, Finished threads.val next.val j)
    (measure := fun q => threads.val.length + 1 - q.1.val -
      (if q.2.isSome then 1 else 0))
  · rintro ⟨index, found⟩ ⟨hle, hfound⟩
    dsimp only at hle hfound ⊢
    rw [deadlock.join.first_unfinished_loop.body]
    cases found with
    | some t =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
          if_false, spec_ok]
        exact hfound
    | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, if_true]
        by_cases hlt : index.val < threads.val.length
        · have hn : index < Slice.len threads := by simpa [Slice.len] using hlt
          obtain ⟨ops, hops⟩ : ∃ ops, threads.val[index.val]? = some ops :=
            ⟨threads.val[index.val], List.getElem?_eq_getElem hlt⟩
          simp only [hn, if_true, length_at_eq, position_at_eq,
            hops, Option.map_some, bind_tc_ok]
          obtain ⟨index1, hi1, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
          have hv' : index1.val = index.val + 1 := by simpa using hv
          have bad (hbad : ¬Finished threads.val next.val index.val) :
              index1.val ≤ threads.val.length ∧
              (∃ k : Std.Usize, k.val < threads.val.length ∧ UScalar.cast .U8 index =
                  UScalar.cast .U8 k ∧ ¬Finished threads.val next.val k.val ∧
                  ∀ j < k.val, Finished threads.val next.val j) :=
            ⟨by omega, index, hlt, rfl, hbad, hfound⟩
          cases hq : next.val[index.val]? with
          | none =>
              simp only [thread_at_eq, bind_tc_ok, hi1, spec_ok]
              refine ⟨bad (by simp [Finished, hq]), ?_⟩
              simp; omega
          | some q =>
              simp only [lift, bind_tc_ok]
              have heq : core.convert.num.FromUsizeU16.from q =
                  alloc.vec.Vec.len ops ↔ q.val = ops.val.length := by
                constructor
                · intro h; simpa using congrArg UScalar.val h
                · intro h; apply UScalar.eq_of_val_eq; simpa using h
              by_cases hfin : q.val = ops.val.length
              · have hb : (core.convert.num.FromUsizeU16.from q !=
                    alloc.vec.Vec.len ops) = false := by
                  simp [heq.mpr hfin]
                simp only [hb, Bool.false_eq_true, if_false, bind_tc_ok, hi1, spec_ok]
                refine ⟨⟨by omega, fun j hj => ?_⟩, ?_⟩
                · rcases Nat.lt_or_ge j index.val with h | h
                  · exact hfound j h
                  · have : j = index.val := by omega
                    subst this
                    exact ⟨ops, q, hops, hq, hfin⟩
                · simp; omega
              · have hne := mt heq.mp hfin
                have hb : (core.convert.num.FromUsizeU16.from q !=
                    alloc.vec.Vec.len ops) = true := by simp [hne]
                simp only [hb, if_true, thread_at_eq, bind_tc_ok, hi1, spec_ok]
                refine ⟨bad ?_, ?_⟩
                · simpa [Finished, hops, hq] using hfin
                · simp; omega
        · have hn : ¬index < Slice.len threads := by simpa [Slice.len] using hlt
          simp only [hn, if_false, spec_ok]
          exact fun k hk => hfound k (by omega)
  · exact ⟨by simp, fun j hj => by simp at hj⟩

/-- Finality accepts exactly fitting states whose scripts are all finished. -/
theorem accepts_spec (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    ∃ r, final.accepts p s = ok r ∧
      (r = .Ok () ↔ Fits p s ∧ ∀ k < p.threads.val.length,
        Finished p.threads.val s.next.val k) := by
  obtain ⟨rv, hv, hfits⟩ := validate_state_spec p s
  simp only [deadlock.join.Programs.Insts.MinervaKripkeFinalJoinStateFinalRefusal.accepts,
    hv, bind_tc_ok]
  cases rv with
  | Err e =>
      refine ⟨_, rfl, ?_⟩
      simp only [reduceCtorEq, false_iff]
      intro h
      cases hfits.mpr h.1
  | Ok u =>
      cases u
      obtain ⟨r, hr, hp⟩ := first_unfinished_spec ⟨p.threads.val, p.threads.property⟩
        ⟨s.next.val, s.next.property⟩
      simp only [alloc.vec.Vec.deref, hr, bind_tc_ok]
      cases r with
      | none => exact ⟨_, rfl, ⟨fun _ => ⟨hfits.mp rfl, hp⟩, fun _ => rfl⟩⟩
      | some t =>
          refine ⟨_, rfl, ?_⟩
          simp only [reduceCtorEq, false_iff]
          rintro ⟨-, hall⟩
          obtain ⟨k, hk, -, hbad, -⟩ := hp
          exact hbad (hall k.val hk)

theorem accepts_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState) :
    Kripke.Accepts final p s ↔ Fits p s ∧ ∀ k < p.threads.val.length,
      Finished p.threads.val s.next.val k := by
  obtain ⟨r, hr, hiff⟩ := accepts_spec p s
  unfold Kripke.Accepts
  rw [hr, ← hiff]
  simp

theorem final_answers (p : deadlock.join.Programs) : Kripke.Answers final p := by
  intro s
  obtain ⟨r, hr, -⟩ := accepts_spec p s
  exact ⟨r, hr⟩

/-- Every callback answers, including typed malformed-state refusals. -/
theorem callbacks_total (p : deadlock.join.Programs) : Kripke.Total model invariant p p where
  cancelled := ⟨false, rfl⟩
  holds s := by
    obtain ⟨r, hr, -⟩ := validate_state_spec p s
    exact ⟨r, hr⟩
  initial i := by
    obtain ⟨r, hr, -⟩ := initial_spec p i
    exact ⟨_, hr⟩
  successor s i := successor_total p s i
  eq a b := by
    obtain ⟨r, hr, -⟩ := state_eq a b
    exact ⟨r, hr⟩

/-- A move preserves vector lengths and keeps every position within its script. -/
theorem Moves.shaped {p : deadlock.join.Programs} {s t : deadlock.join.JoinState}
    {i : Std.Usize} (hm : Moves p s i t) (hs : Shaped p s) : Shaped p t := by
  obtain ⟨ops, q, op, hops, hq, hop, -, hpos, hrest⟩ := hm
  have hlen_t : t.next.val.length = s.next.val.length := by
    have := congrArg List.length hpos
    simpa [positions] using this
  have hhold : t.holder.val.length = s.holder.val.length := by
    cases op with
    | Acquire l => rw [hrest.2.1]; simp
    | Release l => rw [hrest.2.1]; simp
    | Join j => rw [hrest.2.2.1]
  have hjoined : t.joined.val.length = s.joined.val.length := by
    cases op with
    | Acquire l => rw [hrest.2.2]
    | Release l => rw [hrest.2.2]
    | Join j => rw [hrest.2.2.2]; simp
  refine ⟨hlen_t.trans hs.next, hhold.trans hs.holder, hjoined.trans hs.joined,
    fun k h₁ h₂ => ?_⟩
  have hs₁ : k < s.next.val.length := hlen_t ▸ h₁
  have hk := congrArg (fun l => l[k]?) hpos
  simp only [positions, List.getElem?_map, List.getElem?_set, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem hs₁, Option.map_some] at hk
  by_cases hki : i.val = k
  · subst hki
    have hops' : p.threads.val[i.val]'h₂ = ops :=
      Option.some.inj ((List.getElem?_eq_getElem h₂).symm.trans hops)
    simp at hk
    rw [hk.2, hops']
    have := (List.getElem?_eq_some_iff.mp hop).1
    omega
  · simp [hki] at hk
    rw [hk]
    exact hs.within k hs₁ h₂

private theorem running_not_finished {p : deadlock.join.Programs}
    {s : deadlock.join.JoinState} {i : Std.Usize} {ops : alloc.vec.Vec deadlock.join.Op}
    {q : Std.U16} {op : deadlock.join.Op}
    (hops : p.threads.val[i.val]? = some ops) (hq : s.next.val[i.val]? = some q)
    (hop : ops.val[q.val]? = some op) : ¬Finished p.threads.val s.next.val i.val := by
  rintro ⟨ops', q', hops', hq', hfin⟩
  cases Option.some.inj (hops'.symm.trans hops)
  cases Option.some.inj (hq'.symm.trans hq)
  have := (List.getElem?_eq_some_iff.mp hop).1
  omega

private theorem finished_away {p : deadlock.join.Programs} {s t : deadlock.join.JoinState}
    {i : Std.Usize} {n k : ℕ} (hpos : positions t = (positions s).set i.val n)
    (hki : i.val ≠ k) (hfin : Finished p.threads.val s.next.val k) :
    Finished p.threads.val t.next.val k := by
  obtain ⟨ops, q, hops, hq, heq⟩ := hfin
  have hlen : t.next.val.length = s.next.val.length := by
    have := congrArg List.length hpos
    simpa [positions] using this
  have hs : k < s.next.val.length := (List.getElem?_eq_some_iff.mp hq).1
  have ht : k < t.next.val.length := hlen ▸ hs
  have hk := congrArg (fun l => l[k]?) hpos
  simp only [positions, List.getElem?_map, List.getElem?_set, hki, if_false,
    List.getElem?_eq_getElem ht, hq, Option.map_some, Option.some.injEq] at hk
  exact ⟨ops, t.next.val[k], hops, List.getElem?_eq_getElem ht, hk.trans heq⟩

/-- A move preserves the runtime state invariant, including holder range and
completion lifetime, without script ownership or join-linearity assumptions. -/
theorem Moves.fits {p : deadlock.join.Programs} {s t : deadlock.join.JoinState}
    {i : Std.Usize} (hv : Valid p) (hm : Moves p s i t) (hs : Fits p s) : Fits p t := by
  have ht := hm.shaped hs.shaped
  obtain ⟨ops, q, op, hops, hq, hop, -, hpos, hrest⟩ := hm
  have hrun := running_not_finished hops hq hop
  have keep {k : ℕ} (hfin : Finished p.threads.val s.next.val k) :
      Finished p.threads.val t.next.val k := by
    apply finished_away hpos _ hfin
    intro h; subst h; exact hrun hfin
  have hi : i.val < p.threads.val.length := (List.getElem?_eq_some_iff.mp hops).1
  have hcast : (UScalar.cast .U8 i).val = i.val := by
    simp only [UScalar.cast_val_eq]
    have hb : i.val < 2 ^ UScalarTy.U8.numBits := by
      have := hv.threads
      scalar_tac
    exact Nat.mod_eq_of_lt hb
  refine ⟨ht, ?_, ?_⟩
  · intro k owner howner
    cases op with
    | Acquire l =>
        rw [hrest.2.1, List.getElem?_set] at howner
        by_cases hlk : l.val = k
        · simp only [hlk, if_true] at howner
          split at howner
          · have heq : owner = UScalar.cast .U8 i := by
              cases Option.some.inj howner; rfl
            rw [heq, hcast]; exact hi
          · cases howner
        · simp only [hlk, if_false] at howner
          exact hs.owned k owner howner
    | Release l =>
        rw [hrest.2.1, List.getElem?_set] at howner
        by_cases hlk : l.val = k
        · simp only [hlk, if_true] at howner
          split at howner <;> cases howner
        · simp only [hlk, if_false] at howner
          exact hs.owned k owner howner
    | Join j =>
        rw [hrest.2.2.1] at howner
        exact hs.owned k owner howner
  · intro k htrue
    cases op with
    | Acquire l =>
        rw [hrest.2.2] at htrue
        exact keep (hs.joined_finished k htrue)
    | Release l =>
        rw [hrest.2.2] at htrue
        exact keep (hs.joined_finished k htrue)
    | Join j =>
        rw [hrest.2.2.2, List.getElem?_set] at htrue
        by_cases hjk : j.val = k
        · subst hjk
          exact keep hrest.1
        · simp only [hjk, if_false] at htrue
          exact keep (hs.joined_finished k htrue)

/-- An enabled stored operation has a successor. Its position bound follows from
the admitted program length. -/
theorem moves_exists (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (hv : Valid p) (hs : Fits p s)
    {ops : alloc.vec.Vec deadlock.join.Op} {q : Std.U16} {op : deadlock.join.Op}
    (hops : p.threads.val[i.val]? = some ops) (hq : s.next.val[i.val]? = some q)
    (hop : ops.val[q.val]? = some op) (hen : Enabled p s i op) :
    ∃ t, Moves p s i t := by
  have hlen := hv.length ops (List.mem_of_getElem? hops)
  have hlt := (List.getElem?_eq_some_iff.mp hop).1
  have hfit : (movePosition (fired i q op)).val + 1 ≤ U16.max := by
    cases op <;> simp only [fired, movePosition] <;> scalar_tac
  have hf := (fireRef_of_op p s i ⟨ops.val, ops.property⟩ hq hop (fired i q op)).mpr
    ⟨hen, rfl⟩
  have ha : Advanceable s i (fired i q op) := by
    have hi := (List.getElem?_eq_some_iff.mp hops).1
    have hn : i.val < s.next.val.length := hs.shaped.next ▸ hi
    exact ⟨hfit, hn, (fired_advanceable hf hfit).2.2⟩
  obtain ⟨r, hr, hp⟩ := advance_spec s i (fired i q op)
  cases r with
  | Err e => exact False.elim (hp ha)
  | Ok t =>
      exact ⟨t, (moves_iff p s i t).mpr ⟨ops, fired i q op, hops, hf, hfit, hp.2⟩⟩

private theorem fireRef_ok (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (i : Std.Usize) (ops : Slice deadlock.join.Op) {q : Std.U16}
    (hq : s.next.val[i.val]? = some q) (hle : q.val ≤ ops.val.length)
    (hs : Shaped p s) (hranged : ∀ op ∈ ops.val, InRange p op) :
    ∃ o, fireRef p s i ops = .Ok o := by
  simp only [fireRef, hq]
  by_cases hend : q.val = ops.length
  · simp only [hend, if_true]
    exact ⟨_, rfl⟩
  · simp only [hend, if_false]
    have hne : q.val ≠ ops.val.length := hend
    have hlt : q.val < ops.val.length := by omega
    obtain ⟨op, hop⟩ : ∃ op, ops.val[q.val]? = some op :=
      ⟨ops.val[q.val], List.getElem?_eq_getElem hlt⟩
    simp only [hop]
    have hr := hranged op (List.mem_of_getElem? hop)
    cases op with
    | Acquire l =>
        have hl : l.val < s.holder.val.length := hs.holder ▸ hr
        obtain ⟨h, hh⟩ : ∃ h, s.holder.val[l.val]? = some h :=
          ⟨s.holder.val[l.val], List.getElem?_eq_getElem hl⟩
        simp only [hh]
        cases h <;> exact ⟨_, rfl⟩
    | Release l =>
        have hl : l.val < s.holder.val.length := hs.holder ▸ hr
        obtain ⟨h, hh⟩ : ∃ h, s.holder.val[l.val]? = some h :=
          ⟨s.holder.val[l.val], List.getElem?_eq_getElem hl⟩
        simp only [hh]
        cases h with
        | Free => exact ⟨_, rfl⟩
        | Held owner => simp only; split <;> exact ⟨_, rfl⟩
    | Join j =>
        have ht : j.val < p.threads.val.length := hr
        have hn : j.val < s.next.val.length := hs.next ▸ ht
        have hj : j.val < s.joined.val.length := hs.joined ▸ ht
        simp only [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hn,
          List.getElem?_eq_getElem hj]
        cases s.joined.val[j.val] <;> simp only
        · split <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩

/-- On admitted programs and states, every stored thread slot answers successfully
without ending the successor row. -/
theorem successor_answers (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (hv : Valid p) (hs : Fits p s) (i : Std.Usize) (hi : i.val < p.threads.val.length) :
    ∃ x, model.successor p s i = ok (.Ok x) ∧ x ≠ .End := by
  have hops := List.getElem?_eq_getElem hi
  have hin : i.val < s.next.val.length := hs.shaped.next ▸ hi
  have hq := List.getElem?_eq_getElem hin
  have hwithin := hs.shaped.within i.val hin hi
  obtain ⟨o, ho⟩ := fireRef_ok p s i
    ⟨p.threads.val[i.val].val, p.threads.val[i.val].property⟩ hq hwithin hs.shaped
    (fun op hop => hv.ranged _ (List.getElem_mem hi) op hop)
  rw [successor_eq p s i hs, hops]
  dsimp only
  rw [ho]
  cases o with
  | none => exact ⟨_, rfl, by simp⟩
  | some mv =>
      simp only
      obtain ⟨q, op, hq', hop, -, rfl⟩ := (fireRef_some p s i _ mv).mp ho
      have hlt := (List.getElem?_eq_some_iff.mp hop).1
      have hlen := hv.length _ (List.getElem_mem hi)
      have hfit : (movePosition (fired i q op)).val + 1 ≤ U16.max := by
        cases op <;> simp only [fired, movePosition] <;> scalar_tac
      obtain ⟨r, hr, hp⟩ := advance_spec s i (fired i q op)
      rw [hr]
      cases r with
      | Ok t => exact ⟨_, rfl, by simp⟩
      | Err e => exact False.elim (hp (fired_advanceable ho hfit))

/-- The enumerated relation chooses precisely one enabled stored thread operation. -/
theorem step_iff (p : deadlock.join.Programs) (s : deadlock.join.JoinState)
    (hv : Valid p) (hs : Fits p s) (a : deadlock.ThreadId) (t : deadlock.join.JoinState) :
    (Kripke.enumerated model p).step s a t ↔
      ∃ i : Std.Usize, i.val < p.threads.val.length ∧ a = UScalar.cast .U8 i ∧ Moves p s i t := by
  constructor
  · rintro ⟨i, hslot, -⟩
    obtain ⟨-, ha, hm⟩ := (successor_step_iff p s i a t).mp hslot
    have hi : i.val < p.threads.val.length := by
      obtain ⟨ops, -, -, hops, -⟩ := hm
      exact (List.getElem?_eq_some_iff.mp hops).1
    exact ⟨i, hi, ha, hm⟩
  · rintro ⟨i, hi, ha, hm⟩
    refine ⟨i, (successor_step_iff p s i a t).mpr ⟨hs, ha, hm⟩, fun j hj => ?_⟩
    obtain ⟨x, hx, hne⟩ := successor_answers p s hv hs j (by omega)
    exact ⟨x, hx, hne⟩

end Kripke.Join

/-! ## Public axiom inventory -/

/-- info: 'Kripke.Join.state_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.state_eq

/-- info: 'Kripke.Join.eq_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.eq_sound

/-- info: 'Kripke.Join.joined_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.joined_at_eq

/-- info: 'Kripke.Join.op_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.op_at_eq

/-- info: 'Kripke.Join.length_at_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.length_at_eq

/-- info: 'Kripke.Join.target_index_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Join.target_index_eq

/-- info: 'Kripke.Join.from_u8_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.from_u8_val

/-- info: 'Kripke.Join.state_ext' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Join.state_ext

/-- info: 'Kripke.Join.check_position_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.check_position_spec

/-- info: 'Kripke.Join.check_positions_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.check_positions_spec

/-- info: 'Kripke.Join.check_holders_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.check_holders_spec

/-- info: 'Kripke.Join.validate_state_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.validate_state_spec

/-- info: 'Kripke.Join.validate_state_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.validate_state_ok

/-- info: 'Kripke.Join.holds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.holds_iff

/-- info: 'Kripke.Join.fire_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.fire_eq

/-- info: 'Kripke.Join.advance_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.advance_spec

/-- info: 'Kripke.Join.fireRef_of_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.fireRef_of_op

/-- info: 'Kripke.Join.fireRef_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.fireRef_some

/-- info: 'Kripke.Join.moves_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.moves_iff

/-- info: 'Kripke.Join.successor_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_eq

/-- info: 'Kripke.Join.successor_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_refuses

/-- info: 'Kripke.Join.successor_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_end

/-- info: 'Kripke.Join.successor_step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_step_iff

/-- info: 'Kripke.Join.successor_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_total

/-- info: 'Kripke.Join.successor_not_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_not_end

/-- info: 'Kripke.Join.successor_end_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_end_iff

/-- info: 'Kripke.Join.initial_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.initial_spec

/-- info: 'Kripke.Join.root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.root_iff

/-- info: 'Kripke.Join.root_shaped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.root_shaped

/-- info: 'Kripke.Join.root_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.root_fits

/-- info: 'Kripke.Join.first_unfinished_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.first_unfinished_spec

/-- info: 'Kripke.Join.accepts_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.accepts_spec

/-- info: 'Kripke.Join.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.accepts_iff

/-- info: 'Kripke.Join.final_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.final_answers

/-- info: 'Kripke.Join.callbacks_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.callbacks_total

/-- info: 'Kripke.Join.Moves.shaped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Moves.shaped

/-- info: 'Kripke.Join.Moves.fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.Moves.fits

/-- info: 'Kripke.Join.moves_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.moves_exists

/-- info: 'Kripke.Join.successor_answers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.successor_answers

/-- info: 'Kripke.Join.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Join.step_iff
