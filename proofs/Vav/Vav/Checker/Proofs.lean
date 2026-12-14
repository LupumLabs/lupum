import Vav.Checker.Semantics

/-! Representation, entry conditions, and returned-state obligations. -/

namespace Vav.Checker

open Aeneas Aeneas.Std Result vav_core

theorem byte_limit : check.MAX_ENCODING_BYTES = ok 262144#usize := by
  obtain ⟨value, result, exactValue⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := 256#usize) (y := 1024#usize) (by scalar_tac))
  have : value = 262144#usize := by scalar_tac
  simpa [check.MAX_ENCODING_BYTES, this] using result

theorem whitespace_exact (byte : U8) :
    check.whitespace byte =
      ok (decide (byte = 32#u8 ∨ byte = 10#u8 ∨ byte = 13#u8 ∨ byte = 9#u8)) := by
  simp only [check.whitespace]
  split_ifs <;> simp_all

theorem oversized_refused (term : core.Term) (scope arity : Usize) (bytes : Slice U8)
    (oversized : Slice.len bytes > 262144#usize) :
    check.validate term scope arity bytes =
      ok (.Err { kind := .ByteLimit, offset := 0#usize }) := by
  simp only [check.validate, byte_limit, bind_tc_ok, oversized, ↓reduceIte,
    check.EncodingError.new]

theorem arity_refused (term : core.Term) (scope arity : Usize) (bytes : Slice U8)
    (bounded : Slice.len bytes ≤ 262144#usize) (different : arity ≠ scope) :
    check.validate term scope arity bytes =
      ok (.Err { kind := .Arity, offset := 0#usize }) := by
  simp only [check.validate, byte_limit, bind_tc_ok, not_lt_of_ge bounded, ↓reduceIte]
  simp [check.EncodingError.new, different]

theorem validate_accepts_iff (term : core.Term) (scope arity : Usize) (bytes : Slice U8) :
    check.validate term scope arity bytes = ok (.Ok ()) ↔
      Slice.len bytes ≤ 262144#usize ∧ arity = scope ∧ AcceptedState term bytes := by
  simp only [check.validate, byte_limit, bind_tc_ok, check.EncodingError.new]
  by_cases bound : Slice.len bytes > 262144#usize
  · simp [bound, not_le_of_gt bound]
  · simp only [bound, ↓reduceIte]
    by_cases same : arity = scope
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases parsed : check.Cursor.term { bytes, offset := 0#usize } term with
      | fail error => simp [parsed, AcceptedState]
      | div => simp [parsed, AcceptedState]
      | ok result =>
        obtain ⟨result, cursor⟩ := result
        cases result with
        | Err error =>
          simp [parsed, AcceptedState,
            Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch,
            Aeneas.Std.core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
        | Ok value =>
          cases value
          simp only [bind_tc_ok,
            Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
          cases finished : check.Cursor.whitespace cursor <;>
            simp_all [AcceptedState]
          constructor
          · intro consumed
            apply UScalar.eq_of_val_eq
            simpa using consumed
          · intro consumed
            simpa using congrArg UScalar.val consumed
    · simp [same]

theorem trailing_refused (term : core.Term) (arity : Usize) (bytes : Slice U8)
    (parsed finished : check.Cursor)
    (bounded : Slice.len bytes ≤ 262144#usize)
    (matched : check.Cursor.term { bytes, offset := 0#usize } term = ok (.Ok (), parsed))
    (skipped : check.Cursor.whitespace parsed = ok finished)
    (trailing : finished.offset ≠ Slice.len bytes) :
    check.validate term arity arity bytes =
      ok (.Err { kind := .TrailingInput, offset := finished.offset }) := by
  simp only [check.validate, byte_limit, bind_tc_ok, not_lt_of_ge bounded, ↓reduceIte,
    bne_self_eq_false, Bool.false_eq_true, matched,
    Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch]
  simp [skipped, check.EncodingError.new]
  intro consumed
  apply trailing
  apply UScalar.eq_of_val_eq
  simpa using consumed

end Vav.Checker

/-- info: 'Vav.Checker.byte_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.byte_limit
/-- info: 'Vav.Checker.whitespace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.whitespace_exact
/-- info: 'Vav.Checker.validate_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_accepts_iff
/-- info: 'Vav.Checker.oversized_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.oversized_refused
/-- info: 'Vav.Checker.arity_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.arity_refused
/-- info: 'Vav.Checker.trailing_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.trailing_refused
