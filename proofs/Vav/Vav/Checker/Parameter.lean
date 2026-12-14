import Vav.Checker.Index
import Vav.Checker.Traversal

namespace Vav.Checker

open Aeneas Aeneas.Std Result WP vav_core

theorem parameter_spells (cursor : check.Cursor) (index : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor (.Parameter index) ⦃ result => result.1 = .Ok () →
      ParameterSpells cursor.bytes.val cursor.offset.val index.val result.2.offset.val ⦄ := by
  rw [check.Cursor.term]
  simp only [lift, bind_tc_ok]
  step with expect_step cursor _ _ bounded as ⟨result, afterOpen, openStep, opens⟩
  cases hResult : result <;>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · have opened := opens hResult
    step with expect_step afterOpen _ _ openStep.returned_bound
      as ⟨result, afterName, nameStep, names⟩
    cases hResult : result <;> simp only [bind_tc_ok]
    · have named := names hResult
      step with index_spells afterName index nameStep.returned_bound
        as ⟨result, afterIndex, indexStep, indices⟩
      cases hResult : result <;> simp only [bind_tc_ok]
      · have indexed := indices hResult
        step with expect_step afterIndex _ _ indexStep.returned_bound
          as ⟨result, _finishStep, closes, accepted⟩
        have closed := closes accepted
        simp only [indexStep.bytes_eq, nameStep.bytes_eq, openStep.bytes_eq] at named indexed closed
        exact ⟨afterOpen.offset.val, afterName.offset.val, afterIndex.offset.val,
          opened, named, indexed, closed⟩
      · simp
    · simp
  · simp

theorem parameter_complete (cursor : check.Cursor) (index finish : Usize)
    (spelling : ParameterSpells cursor.bytes.val cursor.offset.val index.val finish.val) :
    check.Cursor.term cursor (.Parameter index) ⦃ result =>
      result = (.Ok (), { bytes := cursor.bytes, offset := finish }) ⦄ := by
  obtain ⟨afterOpen, afterName, afterIndex, opened, named, indexed, closed⟩ := spelling
  let openOffset := Usize.ofNatCore afterOpen (by have := opened.bounds.2; scalar_tac)
  let nameOffset := Usize.ofNatCore afterName (by have := named.bounds.2; scalar_tac)
  let indexOffset := Usize.ofNatCore afterIndex
    (by have := closed.bounds.1; have := closed.bounds.2; scalar_tac)
  rw [check.Cursor.term]
  simp only [lift, bind_tc_ok]
  step with expect_complete cursor (Array.to_slice (Array.make 1#usize [40#u8])) _ openOffset
    (by simpa only [openOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using opened)
    as ⟨result, after, exactResult⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with expect_complete { bytes := cursor.bytes, offset := openOffset }
    (Array.to_slice (Array.make 5#usize [112#u8, 97#u8, 114#u8, 97#u8, 109#u8])) _ nameOffset
    (by simpa only [openOffset, nameOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using named)
    as ⟨result, after, exactResult⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
  simp only [bind_tc_ok]
  step with index_complete { bytes := cursor.bytes, offset := nameOffset } index indexOffset
    (by simpa only [nameOffset, indexOffset, Usize.ofNatCore_val_eq] using indexed)
    as ⟨result, after, exactResult⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactResult
  simp only [bind_tc_ok]
  exact expect_complete { bytes := cursor.bytes, offset := indexOffset }
    (Array.to_slice (Array.make 1#usize [41#u8])) _ finish
    (by simpa only [indexOffset, Usize.ofNatCore_val_eq, Array.to_slice, Array.make] using closed)

theorem parameter_accepts_iff (cursor : check.Cursor) (index finish : Usize)
    (bounded : cursor.offset.val ≤ cursor.bytes.length) :
    check.Cursor.term cursor (.Parameter index) =
      ok (.Ok (), { bytes := cursor.bytes, offset := finish }) ↔
      ParameterSpells cursor.bytes.val cursor.offset.val index.val finish.val := by
  constructor
  · intro accepted
    obtain ⟨actual, returned, spelling⟩ := spec_imp_exists (parameter_spells cursor index bounded)
    rw [accepted] at returned
    cases returned
    exact spelling rfl
  · intro spelling
    obtain ⟨actual, returned, exactResult⟩ := spec_imp_exists (parameter_complete cursor index finish spelling)
    simpa only [exactResult] using returned

theorem accepted_parameter_spells (index scope arity : Usize) (bytes : Slice U8)
    (accepted : check.validate (.Parameter index) scope arity bytes = ok (.Ok ())) :
    ∃ parsed, ParameterSpells bytes.val 0 index.val parsed ∧
      MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  obtain ⟨parsed, finished, matched, skipped, path, _, consumed⟩ :=
    accepted_cursor_path (.Parameter index) scope arity bytes accepted
  obtain ⟨actual, returned, spelling⟩ := spec_imp_exists
    (parameter_spells { bytes, offset := 0#usize } index (by simp))
  rw [matched] at returned
  cases returned
  have spelling := spelling rfl
  obtain ⟨actual, returned, _, trailing⟩ := spec_imp_exists
    (whitespace_cursor_run parsed path.returned_bound)
  rw [skipped] at returned
  cases returned
  rw [path.bytes_eq, consumed] at trailing
  exact ⟨parsed.offset.val, spelling, trailing⟩

theorem validate_parameter_iff (index scope arity : Usize) (bytes : Slice U8) :
    check.validate (.Parameter index) scope arity bytes = ok (.Ok ()) ↔
      Slice.len bytes ≤ 262144#usize ∧ arity = scope ∧
        ∃ parsed, ParameterSpells bytes.val 0 index.val parsed ∧
          MaximalRun IsWhitespace bytes.val parsed bytes.length := by
  constructor
  · intro accepted
    obtain ⟨bounded, sameArity, _⟩ :=
      (validate_accepts_iff (.Parameter index) scope arity bytes).mp accepted
    exact ⟨bounded, sameArity, accepted_parameter_spells index scope arity bytes accepted⟩
  · rintro ⟨bounded, sameArity, parsed, spelling, trailing⟩
    let offset := Usize.ofNatCore parsed (by have := trailing.lower; scalar_tac)
    have matched := (parameter_accepts_iff { bytes, offset := 0#usize } index offset (by simp)).mpr
      (by simpa [offset] using spelling)
    have skipped : check.Cursor.whitespace { bytes, offset } =
        ok { bytes, offset := Slice.len bytes } := by
      unfold check.Cursor.whitespace
      rw [(whitespace_run_iff bytes offset (Slice.len bytes)
        (by have := trailing.lower; simp only [offset, Usize.ofNatCore_val_eq]; exact this)).mpr
        (by simpa only [offset, Usize.ofNatCore_val_eq] using trailing)]
      rfl
    apply (validate_accepts_iff (.Parameter index) scope arity bytes).mpr
    exact ⟨bounded, sameArity, { bytes, offset }, { bytes, offset := Slice.len bytes },
      matched, skipped, rfl⟩

end Vav.Checker

/-- info: 'Vav.Checker.parameter_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.parameter_spells

/-- info: 'Vav.Checker.parameter_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.parameter_complete

/-- info: 'Vav.Checker.parameter_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.parameter_accepts_iff

/-- info: 'Vav.Checker.accepted_parameter_spells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.accepted_parameter_spells

/-- info: 'Vav.Checker.validate_parameter_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Checker.validate_parameter_iff
