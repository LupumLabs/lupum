import Vav.Checker.Literal
import Vav.Checker.Parameter

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

private theorem end_bound {bytes : List U8} {start finish : Nat} {expected : core.Term}
    (spelling : TermSpells bytes start expected finish) : finish ≤ bytes.length := by
  cases expected with
  | Literal value =>
    obtain ⟨_, _, _, _, _, _, closed⟩ := spelling
    exact closed.bounds.2
  | Parameter index =>
    obtain ⟨_, _, _, _, _, _, closed⟩ := spelling
    exact closed.bounds.2
  | Choose condition yes no =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, closed⟩ := spelling
    exact closed.bounds.2

theorem term_spells (cursor : check.Cursor) (expected : core.Term)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor expected ⦃ result => CursorStep cursor result.2 ∧
      (result.1 = .Ok () → TermSpells cursor.bytes.val cursor.offset.val expected result.2.offset.val) ⦄ := by
  induction expected generalizing cursor with
  | Literal value =>
    exact MinervaExtract.ResultModel.spec_and
      (term_cursor cursor (.Literal value) bounded) (literal_spells cursor value bounded)
  | Parameter index =>
    exact MinervaExtract.ResultModel.spec_and
      (term_cursor cursor (.Parameter index) bounded) (parameter_spells cursor index bounded)
  | Choose condition yes no conditionProof yesProof noProof =>
    rw [check.Cursor.term]
    simp only [lift, bind_tc_ok]
    step with expect_step cursor _ _ bounded as ⟨result, afterOpen, openStep, opens⟩
    cases hResult : result <;>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    · have opened := opens hResult
      step with expect_step afterOpen _ _ openStep.returned_bound
        as ⟨result, afterName, nameStep, names⟩
      have namedStep := openStep.trans nameStep
      cases hResult : result <;> simp only [bind_tc_ok]
      · have named := names hResult
        step with conditionProof afterName nameStep.returned_bound
          as ⟨result, afterCondition, conditionStep, conditions⟩
        have testedStep := namedStep.trans conditionStep
        cases hResult : result <;> simp only [bind_tc_ok]
        · have tested := conditions hResult
          step with yesProof afterCondition conditionStep.returned_bound
            as ⟨result, afterYes, yesStep, yeses⟩
          have chosenStep := testedStep.trans yesStep
          cases hResult : result <;> simp only [bind_tc_ok]
          · have chosen := yeses hResult
            step with noProof afterYes yesStep.returned_bound
              as ⟨result, afterNo, noStep, nos⟩
            have alternateStep := chosenStep.trans noStep
            cases hResult : result <;> simp only [bind_tc_ok]
            · have alternate := nos hResult
              apply spec_mono (expect_step afterNo
                (Array.to_slice (Array.make 1#usize [41#u8])) .Syntax noStep.returned_bound)
              intro result checked
              obtain ⟨finishStep, closes⟩ := checked
              refine ⟨alternateStep.trans finishStep, ?_⟩
              intro accepted
              have closed := closes accepted
              simp only [noStep.bytes_eq, yesStep.bytes_eq, conditionStep.bytes_eq,
                nameStep.bytes_eq, openStep.bytes_eq] at named tested chosen alternate closed
              exact ⟨afterOpen.offset.val, afterName.offset.val, afterCondition.offset.val,
                afterYes.offset.val, afterNo.offset.val, opened, named, tested, chosen, alternate, closed⟩
            · exact ⟨alternateStep, by simp⟩
          · exact ⟨chosenStep, by simp⟩
        · exact ⟨testedStep, by simp⟩
      · exact ⟨namedStep, by simp⟩
    · exact ⟨openStep, by simp⟩

theorem term_complete (cursor : check.Cursor) (expected : core.Term) (finish : Usize)
    (spelling : TermSpells cursor.bytes.val cursor.offset.val expected finish.val) :
    check.Cursor.term cursor expected ⦃ result =>
      result = (.Ok (), { bytes := cursor.bytes, offset := finish }) ⦄ := by
  induction expected generalizing cursor finish with
  | Literal value => exact literal_complete cursor value finish spelling
  | Parameter index => exact parameter_complete cursor index finish spelling
  | Choose condition yes no conditionProof yesProof noProof =>
    obtain ⟨afterOpen, afterName, afterCondition, afterYes, afterNo,
      opened, named, tested, chosen, alternate, closed⟩ := spelling
    let openOffset := Usize.ofNatCore afterOpen (by have := opened.bounds.2; scalar_tac)
    let nameOffset := Usize.ofNatCore afterName (by have := named.bounds.2; scalar_tac)
    let conditionOffset := Usize.ofNatCore afterCondition (by have := end_bound tested; scalar_tac)
    let yesOffset := Usize.ofNatCore afterYes (by have := end_bound chosen; scalar_tac)
    let noOffset := Usize.ofNatCore afterNo (by have := end_bound alternate; scalar_tac)
    rw [check.Cursor.term]
    simp only [lift, bind_tc_ok]
    step with expect_complete cursor (Array.to_slice (Array.make 1#usize [40#u8])) _ openOffset
      (by simpa only [openOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using opened)
      as ⟨result, after, exactResult⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with expect_complete { bytes := cursor.bytes, offset := openOffset }
      (Array.to_slice (Array.make 6#usize [98#u8, 114#u8, 97#u8, 110#u8, 99#u8, 104#u8])) _ nameOffset
      (by simpa only [openOffset, nameOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using named)
      as ⟨result, after, exactResult⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
    simp only [bind_tc_ok]
    step with conditionProof { bytes := cursor.bytes, offset := nameOffset } conditionOffset
      (by simpa only [nameOffset, conditionOffset, Usize.ofNatCore_val_eq] using tested)
      as ⟨result, after, exactResult⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
    simp only [bind_tc_ok]
    step with yesProof { bytes := cursor.bytes, offset := conditionOffset } yesOffset
      (by simpa only [conditionOffset, yesOffset, Usize.ofNatCore_val_eq] using chosen)
      as ⟨result, after, exactResult⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
    simp only [bind_tc_ok]
    step with noProof { bytes := cursor.bytes, offset := yesOffset } noOffset
      (by simpa only [yesOffset, noOffset, Usize.ofNatCore_val_eq] using alternate)
      as ⟨result, after, exactResult⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
    simp only [bind_tc_ok]
    exact expect_complete { bytes := cursor.bytes, offset := noOffset }
      (Array.to_slice (Array.make 1#usize [41#u8])) _ finish
      (by simpa only [noOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using closed)

theorem term_accepts_iff (cursor : check.Cursor) (expected : core.Term) (finish : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor expected =
      ok (.Ok (), { bytes := cursor.bytes, offset := finish }) ↔
      TermSpells cursor.bytes.val cursor.offset.val expected finish.val := by
  constructor
  · intro accepted
    obtain ⟨actual, returned, _, spelling⟩ := spec_imp_exists (term_spells cursor expected bounded)
    rw [accepted] at returned
    cases returned
    exact spelling rfl
  · intro spelling
    obtain ⟨actual, returned, exactResult⟩ := spec_imp_exists (term_complete cursor expected finish spelling)
    simpa only [exactResult] using returned

theorem accepted_term_spells (expected : core.Term) (scope arity : Usize) (bytes : Slice U8)
    (accepted : check.validate expected scope arity bytes = ok (.Ok ())) :
    ∃ parsed, TermSpells bytes.val 0 expected parsed ∧
      MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  obtain ⟨parsed, finished, matched, skipped, path, _, consumed⟩ :=
    accepted_cursor_path expected scope arity bytes accepted
  obtain ⟨actual, returned, _, spelling⟩ := spec_imp_exists
    (term_spells { bytes, offset := 0#usize } expected (by simp))
  rw [matched] at returned
  cases returned
  have spelling := spelling rfl
  obtain ⟨actual, returned, _, trailing⟩ := spec_imp_exists
    (whitespace_cursor_run parsed path.returned_bound)
  rw [skipped] at returned
  cases returned
  rw [path.bytes_eq, consumed] at trailing
  exact ⟨parsed.offset.val, spelling, trailing⟩

theorem validate_term_iff (expected : core.Term) (scope arity : Usize) (bytes : Slice U8) :
    check.validate expected scope arity bytes = ok (.Ok ()) ↔
      Slice.len bytes ≤ 262144#usize ∧ arity = scope ∧
        ∃ parsed, TermSpells bytes.val 0 expected parsed ∧
          MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  constructor
  · intro accepted
    obtain ⟨bounded, sameArity, _⟩ := (validate_accepts_iff expected scope arity bytes).mp accepted
    exact ⟨bounded, sameArity, accepted_term_spells expected scope arity bytes accepted⟩
  · rintro ⟨bounded, sameArity, parsed, spelling, trailing⟩
    let offset := Usize.ofNatCore parsed (by have := trailing.lower; scalar_tac)
    have matched := (term_accepts_iff { bytes, offset := 0#usize } expected offset (by simp)).mpr
      (by simpa [offset] using spelling)
    have skipped : check.Cursor.whitespace { bytes, offset } =
        ok { bytes, offset := Slice.len bytes } := by
      unfold check.Cursor.whitespace
      rw [(whitespace_run_iff bytes offset (Slice.len bytes)
        (by have := trailing.lower; simp only [offset, Usize.ofNatCore_val_eq]; exact this)).mpr
        (by simpa only [offset, Usize.ofNatCore_val_eq] using trailing)]
      rfl
    apply (validate_accepts_iff expected scope arity bytes).mpr
    exact ⟨bounded, sameArity, { bytes, offset }, { bytes, offset := Slice.len bytes },
      matched, skipped, rfl⟩

end Vav.Checker

/-- info: 'Vav.Checker.term_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.term_spells

/-- info: 'Vav.Checker.term_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.term_complete

/-- info: 'Vav.Checker.term_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.term_accepts_iff

/-- info: 'Vav.Checker.accepted_term_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.accepted_term_spells

/-- info: 'Vav.Checker.validate_term_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_term_iff
