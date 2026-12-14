import Vav.Checker.Cursor

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

attribute [local step] expect_cursor

theorem index_prefix_cursor (cursor : check.Cursor) (remaining : Usize)
    (result : core.result.Result Unit check.EncodingError)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index_loop0 cursor.bytes cursor.offset remaining result
      ⦃ (bytes, offset, _) => CursorStep cursor { bytes, offset } ⦄ := by
  unfold check.Cursor.index_loop0
  apply loop.spec_decr_nat (fun (_, _, count, _) => count.val)
    (fun (bytes, offset, _, _) => CursorStep cursor { bytes, offset })
  · rintro ⟨bytes, offset, count, outcome⟩ transition
    dsimp only at transition ⊢
    have inBounds := transition.returned_bound
    unfold check.Cursor.index_loop0.body
    split
    · cases hOutcome : outcome <;>
        simp only [core.result.Result.is_ok, lift, bind_tc_ok, ↓reduceIte]
      · step with expect_cursor { bytes, offset } _ _ inBounds as ⟨firstResult, first, firstStep⟩
        have firstBounds := firstStep.returned_bound
        have fromStart := transition.trans firstStep
        cases hFirst : firstResult <;> simp only [bind_tc_ok]
        · step with expect_cursor first _ _ firstBounds as ⟨second, secondStep⟩
          obtain ⟨secondResult, finish⟩ := second
          simp only [Aeneas.Std.uncurry, bind_tc_ok]
          step as ⟨decreased, countDown, _⟩
          exact ⟨fromStart.trans secondStep, by scalar_tac⟩
        · step as ⟨decreased, countDown, _⟩
          exact ⟨fromStart, by scalar_tac⟩
      · exact transition
    · exact transition
  · exact CursorStep.refl cursor bounded

theorem index_suffix_cursor (cursor : check.Cursor) (remaining : Usize)
    (result : core.result.Result Unit check.EncodingError)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index_loop1 cursor remaining result
      ⦃ (bytes, offset, _) => CursorStep cursor { bytes, offset } ⦄ := by
  unfold check.Cursor.index_loop1
  apply loop.spec_decr_nat (fun (_, count, _) => count.val)
    (fun (next, _, _) => CursorStep cursor next)
  · rintro ⟨next, count, outcome⟩ transition
    dsimp only at transition ⊢
    have inBounds := transition.returned_bound
    unfold check.Cursor.index_loop1.body
    split
    · cases hOutcome : outcome <;>
        simp only [core.result.Result.is_ok, lift, bind_tc_ok, ↓reduceIte]
      · step with expect_cursor next _ _ inBounds as ⟨result, finish, advanced⟩
        step as ⟨decreased, countDown, _⟩
        exact ⟨transition.trans advanced, by scalar_tac⟩
      · exact transition
    · exact transition
  · exact CursorStep.refl cursor bounded

theorem index_cursor (cursor : check.Cursor) (index : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.index cursor index ⦃ result => CursorStep cursor result.2 ⦄ := by
  unfold check.Cursor.index
  step with index_prefix_cursor cursor index (.Ok ()) bounded as ⟨bytes, offset, result, prefixStep⟩
  have inBounds := prefixStep.returned_bound
  cases hResult : result <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · step with expect_cursor { bytes, offset } _ _ inBounds as ⟨result, next, advanced⟩
    have nextBounds := advanced.returned_bound
    have fromStart := prefixStep.trans advanced
    cases hResult : result <;> simp only [bind_tc_ok]
    · step with index_suffix_cursor next index _ nextBounds as ⟨bytes, offset, result, suffix⟩
      exact fromStart.trans suffix
    · exact fromStart
  · exact prefixStep

private theorem continue_cursor {α : Type} {before current : check.Cursor}
    {call : Result (α × check.Cursor)} (carried : CursorStep before current)
    (checked : call ⦃ result => CursorStep current result.2 ⦄) :
    call ⦃ result => CursorStep before result.2 ⦄ :=
  spec_mono checked (fun _ transition => carried.trans transition)

set_option maxHeartbeats 1000000 in
theorem term_cursor (cursor : check.Cursor) (expected : core.Term)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor expected ⦃ result => CursorStep cursor result.2 ⦄ := by
  induction expected generalizing cursor with
  | Literal value =>
    rw [check.Cursor.term]
    simp only [lift, bind_tc_ok]
    step with expect_cursor cursor _ _ bounded as ⟨result, next, carried⟩
    cases hResult : result <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · step with continue_cursor carried
        (expect_cursor next _ _ carried.returned_bound) as ⟨result, next, carried⟩
      cases hResult : result <;> simp only [bind_tc_ok]
      · cases hValue : value <;> simp only [Bool.false_eq_true, ↓reduceIte]
        all_goals
          step with continue_cursor carried
            (expect_cursor next _ _ carried.returned_bound) as ⟨result, next, carried⟩
          cases hResult : result <;> simp only [bind_tc_ok]
          · exact continue_cursor carried (expect_cursor next _ _ carried.returned_bound)
          · exact carried
      · exact carried
    · exact carried
  | Parameter index =>
    rw [check.Cursor.term]
    simp only [lift, bind_tc_ok]
    step with expect_cursor cursor _ _ bounded as ⟨result, next, carried⟩
    cases hResult : result <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · step with continue_cursor carried
        (expect_cursor next _ _ carried.returned_bound) as ⟨result, next, carried⟩
      cases hResult : result <;> simp only [bind_tc_ok]
      · step with continue_cursor carried
          (index_cursor next index carried.returned_bound) as ⟨result, next, carried⟩
        cases hResult : result <;> simp only [bind_tc_ok]
        · exact continue_cursor carried (expect_cursor next _ _ carried.returned_bound)
        · exact carried
      · exact carried
    · exact carried
  | Choose condition yes no conditionProof yesProof noProof =>
    rw [check.Cursor.term]
    simp only [lift, bind_tc_ok]
    step with expect_cursor cursor _ _ bounded as ⟨result, next, carried⟩
    cases hResult : result <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · step with continue_cursor carried
        (expect_cursor next _ _ carried.returned_bound) as ⟨result, next, carried⟩
      cases hResult : result <;> simp only [bind_tc_ok]
      · step with continue_cursor carried
          (conditionProof next carried.returned_bound) as ⟨result, next, carried⟩
        cases hResult : result <;> simp only [bind_tc_ok]
        · step with continue_cursor carried
            (yesProof next carried.returned_bound) as ⟨result, next, carried⟩
          cases hResult : result <;> simp only [bind_tc_ok]
          · step with continue_cursor carried
              (noProof next carried.returned_bound) as ⟨result, next, carried⟩
            cases hResult : result <;> simp only [bind_tc_ok]
            · exact continue_cursor carried (expect_cursor next _ _ carried.returned_bound)
            · exact carried
          · exact carried
        · exact carried
      · exact carried
    · exact carried

/-- Every finite generated input returns a domain result, including refusals. -/
theorem validate_total (expected : core.Term) (scope arity : Usize) (bytes : Slice U8) :
    ∃ result, check.validate expected scope arity bytes = ok result := by
  suffices checked : check.validate expected scope arity bytes ⦃ _ => True ⦄ by
    obtain ⟨result, returned, _⟩ := spec_imp_exists checked
    exact ⟨result, returned⟩
  unfold check.validate
  rw [byte_limit]
  simp only [bind_tc_ok, check.EncodingError.new]
  split
  · simp
  · split
    · simp
    · step with term_cursor { bytes, offset := 0#usize } expected (by simp)
        as ⟨result, parsed, transition⟩
      cases hResult : result <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      · step with whitespace_cursor parsed transition.returned_bound
          as ⟨finished, skipped⟩
        split <;> simp
      · simp

/-- Acceptance retains a bounded path through the cursors returned by the actual calls. -/
theorem accepted_cursor_path (expected : core.Term) (scope arity : Usize) (bytes : Slice U8)
    (accepted : check.validate expected scope arity bytes = ok (.Ok ())) :
    ∃ parsed finished,
      check.Cursor.term { bytes, offset := 0#usize } expected = ok (.Ok (), parsed) ∧
      check.Cursor.whitespace parsed = ok finished ∧
      CursorStep { bytes, offset := 0#usize } parsed ∧ CursorStep parsed finished ∧
      finished.offset = Slice.len bytes := by
  obtain ⟨_, _, parsed, finished, matched, skipped, consumed⟩ :=
    (validate_accepts_iff expected scope arity bytes).mp accepted
  obtain ⟨actual, returned, path⟩ := spec_imp_exists
    (term_cursor { bytes, offset := 0#usize } expected (by simp))
  rw [matched] at returned
  cases returned
  obtain ⟨actual, returned, tail⟩ := spec_imp_exists
    (whitespace_cursor parsed path.returned_bound)
  rw [skipped] at returned
  cases returned
  exact ⟨parsed, finished, matched, skipped, path, tail, consumed⟩

end Vav.Checker

/-- info: 'Vav.Checker.index_prefix_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_prefix_cursor
/-- info: 'Vav.Checker.index_suffix_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_suffix_cursor
/-- info: 'Vav.Checker.index_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.index_cursor

/-- info: 'Vav.Checker.term_cursor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.term_cursor

/-- info: 'Vav.Checker.validate_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_total
/-- info: 'Vav.Checker.accepted_cursor_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.accepted_cursor_path
