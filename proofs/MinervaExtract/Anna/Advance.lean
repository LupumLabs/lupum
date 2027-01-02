import Anna.Tiles

/-! A short run may straddle a scalar immediately. A longer run
    offers a least usable width or requires bytewise matching. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.classes Anna.Classes

namespace Anna.Bulk

def Least (s : Widths) (w : Nat) := Has s w ∧ ∀ k, Has s k → w ≤ k

def Decision (s : Widths) (bound : Nat) : Advance → Prop
  | .Bytewise => bound < 4 ∨ ∀ w, ¬ Has s w
  | .Branch w => 4 ≤ bound ∧ Least s w.val ∧ bound < 12 + w.val
  | .Bulk bytes => ∃ w, Least s w ∧ 0 < bytes.val ∧
      bytes.val = (bound - 12) / w * w ∧ Skip s bound bytes.val

private theorem zero {w n : Nat} (pos : 0 < w) (eq : (n - 12) / w * w = 0) :
    n < 12 + w := by
  have lt : (n - 12) / w < 1 := by
    have := (Nat.mul_eq_zero.mp eq).resolve_right pos.ne'
    omega
  rw [Nat.div_lt_iff_lt_mul pos] at lt
  omega

theorem advance {a : Class} {s : Widths} (valid : Realizes a s)
    (run remaining : Std.Usize) :
    ∃ step, a.advance run remaining = ok step ∧ Decision s (min run.val remaining.val) step := by
  obtain ⟨bound, init, size⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec run remaining)
  have limit : bound.val = min run.val remaining.val := by simp [size]
  simp only [Class.advance, init, bind_tc_ok, ← limit]
  by_cases small : bound < 4#usize
  · exact ⟨.Bytewise, if_pos small, .inl ((UScalar.lt_equiv _ _).mp small)⟩
  have fits : 4 ≤ bound.val := by simpa using small
  rw [if_neg small]
  let inv := fun w : Std.Usize => 2 ≤ w.val ∧ ∀ k, Has s k → w.val ≤ k
  suffices result : Class.advance_loop a bound 2#usize
      ⦃ z => Decision s bound.val z ⦄ from spec_imp_exists result
  unfold Class.advance_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun w => 5 - w.val)
  · rintro w ⟨low, first⟩
    simp only [Class.advance_loop.body]
    by_cases within : w ≤ 4#usize
    · have le : w.val ≤ 4 := (UScalar.le_equiv _ _).mp within
      obtain ⟨yes, call, test⟩ := scalar a w
      have supported : yes = true ↔ Has s w.val := test.trans (valid _).symm
      simp only [within, ite_true, call, bind_tc_ok]
      by_cases found : yes = true
      · have member := supported.mp found
        obtain ⟨bytes, compute, exact_, val⟩ := bulk_exact bound w member
        simp only [found, ite_true, compute, bind_tc_ok]
        split
        next eq =>
          rw [spec_ok]
          exact ⟨fits, ⟨member, first⟩, zero (by omega) (val.symm.trans eq)⟩
        next ne =>
          rw [spec_ok]
          exact ⟨w.val, ⟨member, first⟩, Nat.pos_of_ne_zero ne, val, exact_⟩
      · obtain ⟨next, inc, val⟩ := spec_imp_exists
          (UScalar.add_spec (x := w) (y := 1#usize) (by scalar_tac))
        have step : next.val = w.val + 1 := by simpa using val
        simp only [found, Bool.false_eq_true, ite_false, inc, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k h
        have prev := first k h
        have ne : w.val ≠ k := fun eq => found (supported.mpr (eq.symm ▸ h))
        omega
    · have high : 4 < w.val := by simpa using within
      simp only [within, ite_false, spec_ok]
      right
      intro k h
      have ge := first k h
      have le := available h
      omega
  · exact ⟨le_rfl, fun k h => (available h).1⟩

/-- info: 'Anna.Bulk.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms advance

/-- A bulk decision preserves the set of all prefix lengths with the
    same remaining-distance continuation, including crossing a field. -/
theorem concrete {a : Class} (no : NonAscii a) {run remaining bytes : Std.Usize}
    (h : a.advance run remaining = ok (.Bulk bytes)) :
    let bound := min run.val remaining.val
    0 < bytes.val ∧ bytes.val ≤ bound - 12 ∧ Writes a bytes.val ∧
      (∀ k, bound ≤ k + 6 → bytes.val ≤ k ∧ (Writes a k ↔ Writes a (k - bytes.val))) ∧
      ∀ finish length, MatchLength (Writes a) finish bound length ↔
        MatchLength (Writes a) finish (bound - bytes.val) (length - bytes.val) := by
  obtain ⟨s, valid⟩ := widths a
  obtain ⟨_, call, step⟩ := advance valid run remaining
  rw [h] at call
  cases call
  obtain ⟨w, least, pos, _, skip⟩ := step
  have eq : Writes a = Reach s := funext fun n => propext (reach_exact valid no n).symm
  rw [eq]
  exact ⟨pos, skip.room, skip.complete, skip.cancel, preserves least.1 skip⟩

/-- info: 'Anna.Bulk.concrete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms concrete

end Anna.Bulk
