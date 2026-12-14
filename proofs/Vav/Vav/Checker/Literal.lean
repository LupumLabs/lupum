import Vav.Checker.Lexical
import Vav.Checker.Traversal

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

theorem literal_spells (cursor : check.Cursor) (value : Bool)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor (.Literal value) ⦃ result => result.1 = .Ok () →
      LiteralSpells cursor.bytes.val cursor.offset.val value result.2.offset.val ⦄ := by
  rw [check.Cursor.term]
  simp only [lift, bind_tc_ok]
  step with expect_step cursor _ _ bounded as ⟨result, afterOpen, openStep, opened⟩
  cases hResult : result <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · have opened := opened hResult
    step with expect_step afterOpen _ _ openStep.returned_bound
      as ⟨result, afterName, nameStep, named⟩
    cases hResult : result <;> simp only [bind_tc_ok]
    · have named := named hResult
      cases hValue : value <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        step with expect_step afterName _ _ nameStep.returned_bound
          as ⟨result, afterValue, valueStep, literal⟩
        cases hResult : result <;> simp only [bind_tc_ok]
        · have literal := literal hResult
          step with expect_step afterValue _ _ valueStep.returned_bound
            as ⟨result, _finishStep, closes, accepted⟩
          have closed := closes accepted
          simp only [valueStep.bytes_eq, nameStep.bytes_eq, openStep.bytes_eq] at named literal closed
          exact ⟨afterOpen.offset.val, afterName.offset.val, afterValue.offset.val,
            opened, named, literal, closed⟩
        · simp
    · simp
  · simp

theorem accepted_literal_spells (value : Bool) (scope arity : Usize) (bytes : Slice U8)
    (accepted : check.validate (.Literal value) scope arity bytes = ok (.Ok ())) :
    ∃ parsed, LiteralSpells bytes.val 0 value parsed ∧
      MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  obtain ⟨parsed, finished, matched, skipped, path, _, consumed⟩ :=
    accepted_cursor_path (.Literal value) scope arity bytes accepted
  obtain ⟨actual, returned, spelling⟩ := spec_imp_exists
    (literal_spells { bytes, offset := 0#usize } value (by simp))
  rw [matched] at returned
  cases returned
  have spelling := spelling rfl
  obtain ⟨actual, returned, _, trailing⟩ := spec_imp_exists
    (whitespace_cursor_run parsed path.returned_bound)
  rw [skipped] at returned
  cases returned
  rw [path.bytes_eq, consumed] at trailing
  exact ⟨parsed.offset.val, spelling, trailing⟩

theorem literal_complete (cursor : check.Cursor) (value : Bool) (finish : Usize)
    (spelling : LiteralSpells cursor.bytes.val cursor.offset.val value finish.val) :
    check.Cursor.term cursor (.Literal value) ⦃ result =>
      result = (.Ok (), { bytes := cursor.bytes, offset := finish }) ⦄ := by
  obtain ⟨afterOpen, afterName, afterValue, opened, named, literal, closed⟩ := spelling
  let openOffset := Usize.ofNatCore afterOpen (by have := opened.bounds.2; scalar_tac)
  let nameOffset := Usize.ofNatCore afterName (by have := named.bounds.2; scalar_tac)
  let valueOffset := Usize.ofNatCore afterValue (by have := literal.bounds.2; scalar_tac)
  rw [check.Cursor.term]
  simp only [lift, bind_tc_ok]
  step with expect_complete cursor (Array.to_slice (Array.make 1#usize [40#u8])) _ openOffset
    (by simpa only [openOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using opened)
    as ⟨result, after, exactResult⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with expect_complete { bytes := cursor.bytes, offset := openOffset }
    (Array.to_slice (Array.make 3#usize [108#u8, 105#u8, 116#u8])) _ nameOffset
    (by simpa only [openOffset, nameOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using named)
    as ⟨result, after, exactResult⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
  simp only [bind_tc_ok]
  have literalStep := expect_complete { bytes := cursor.bytes, offset := nameOffset }
    (if value then Array.to_slice (Array.make 4#usize [116#u8, 114#u8, 117#u8, 101#u8])
     else Array.to_slice (Array.make 5#usize [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]))
    .Literal valueOffset
    (by cases value <;> simpa [nameOffset, valueOffset, Array.to_slice, Array.make] using literal)
  cases value <;> simp only [Bool.false_eq_true, ↓reduceIte] at literalStep ⊢
  all_goals
    step with literalStep as ⟨result, after, exactResult⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
    simp only [bind_tc_ok]
    exact expect_complete { bytes := cursor.bytes, offset := valueOffset }
      (Array.to_slice (Array.make 1#usize [41#u8])) _ finish
      (by simpa only [valueOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using closed)

theorem literal_accepts_iff (cursor : check.Cursor) (value : Bool) (finish : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor (.Literal value) =
      ok (.Ok (), { bytes := cursor.bytes, offset := finish }) ↔
      LiteralSpells cursor.bytes.val cursor.offset.val value finish.val := by
  constructor
  · intro accepted
    obtain ⟨actual, returned, spelling⟩ := spec_imp_exists (literal_spells cursor value bounded)
    rw [accepted] at returned
    cases returned
    exact spelling rfl
  · intro spelling
    obtain ⟨actual, returned, exactResult⟩ := spec_imp_exists
      (literal_complete cursor value finish spelling)
    simpa only [exactResult] using returned

theorem validate_literal_iff (value : Bool) (scope arity : Usize) (bytes : Slice U8) :
    check.validate (.Literal value) scope arity bytes = ok (.Ok ()) ↔
      Slice.len bytes ≤ 262144#usize ∧ arity = scope ∧
        ∃ parsed, LiteralSpells bytes.val 0 value parsed ∧
          MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  constructor
  · intro accepted
    obtain ⟨bounded, sameArity, _⟩ :=
      (validate_accepts_iff (.Literal value) scope arity bytes).mp accepted
    exact ⟨bounded, sameArity, accepted_literal_spells value scope arity bytes accepted⟩
  · rintro ⟨bounded, sameArity, parsed, spelling, trailing⟩
    let offset := Usize.ofNatCore parsed (by have := trailing.lower; scalar_tac)
    have matched := (literal_accepts_iff { bytes, offset := 0#usize } value offset (by simp)).mpr
      (by simpa [offset] using spelling)
    have skipped : check.Cursor.whitespace { bytes, offset } =
        ok { bytes, offset := Slice.len bytes } := by
      unfold check.Cursor.whitespace
      rw [(whitespace_run_iff bytes offset (Slice.len bytes)
        (by have := trailing.lower; simp only [offset, Usize.ofNatCore_val_eq]; exact this)).mpr
        (by simpa only [offset, Usize.ofNatCore_val_eq] using trailing)]
      rfl
    apply (validate_accepts_iff (.Literal value) scope arity bytes).mpr
    exact ⟨bounded, sameArity, { bytes, offset }, { bytes, offset := Slice.len bytes },
      matched, skipped, rfl⟩

end Vav.Checker

/-- info: 'Vav.Checker.literal_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.literal_spells

/-- info: 'Vav.Checker.accepted_literal_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.accepted_literal_spells

/-- info: 'Vav.Checker.literal_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.literal_complete

/-- info: 'Vav.Checker.literal_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.literal_accepts_iff

/-- info: 'Vav.Checker.validate_literal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_literal_iff
