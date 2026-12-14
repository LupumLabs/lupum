import Belle.NamedFormula.Funs

/-! Ordered interval lookup and its comparison charges. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result WP
open belle_named_formula

def LookupOutcome (names : Slice Str) (text : Str) (start stop before : Usize)
    (result : belle.interpretation.AtomLookup) (after : Usize) : Prop :=
  after.val ≤ before.val ∧
    match result with
    | .Found position => start.val ≤ position.val ∧ position.val < stop.val ∧
        names.val[position.val]? = some text ∧
        after.val + (position.val - start.val + 1) = before.val
    | .Unknown => (∀ i, start.val ≤ i → i < stop.val → names.val[i]? ≠ some text) ∧
        after.val + (stop.val - start.val) = before.val
    | .Refused => after.val = 0

theorem atom_matches_run (names : Slice Str) (text : Str) (position : Usize)
    (bound : position.val < names.val.length) :
    belle.interpretation.atom_matches names text position =
      ok (decide (text = names.val[position.val])) := by
  obtain ⟨entry, run, same⟩ := spec_imp_exists (Slice.index_usize_spec names position bound)
  simp only [belle.interpretation.atom_matches, run, bind_tc_ok,
    Str.Insts.CoreCmpPartialEqStr.eq, same]

theorem atom_position_exact (names : Slice Str) (text : Str) (start stop remaining : Usize)
    (ordered : start.val ≤ stop.val) (capacity : stop.val ≤ names.val.length) :
    ∃ result after, belle.interpretation.atom_position names text start stop remaining =
      ok (result, after) ∧ LookupOutcome names text start stop remaining result after := by
  generalize extent : stop.val - start.val = width
  induction width using Nat.strong_induction_on generalizing start stop remaining with
  | h width ih =>
    rw [belle.interpretation.atom_position]
    by_cases empty : start = stop
    · subst stop
      simp only [ite_true]
      refine ⟨.Unknown, remaining, rfl, le_rfl, ?_, ?_⟩
      · intro i hi hj; omega
      · simp
    · simp only [empty, ite_false]
      obtain ⟨length, lengthRun, lengthValue, _⟩ := spec_imp_exists
        (Usize.sub_spec (x := stop) (y := start) ordered)
      rw [lengthRun]
      simp only [bind_tc_ok]
      have positive : 0 < length.val := by
        have different : start.val ≠ stop.val := by
          intro equal
          exact empty (UScalar.eq_of_val_eq equal)
        omega
      by_cases single : length = 1#usize
      · simp only [single, ite_true]
        have singleValue : stop.val = start.val + 1 := by scalar_tac
        by_cases exhausted : remaining = 0#usize
        · subst remaining
          simp only [ite_true]
          exact ⟨.Refused, 0#usize, rfl, le_rfl, rfl⟩
        · simp only [exhausted, ite_false]
          have charged : 1 ≤ remaining.val := by scalar_tac
          obtain ⟨after, afterRun, afterValue, _⟩ := spec_imp_exists
            (Usize.sub_spec (x := remaining) (y := 1#usize) charged)
          rw [atom_matches_run names text start (by omega)]
          simp only [bind_tc_ok, belle.interpretation.atom_match_result]
          by_cases matched : text = names.val[start.val]'(by omega)
          · simp only [matched, decide_true, ite_true, bind_tc_ok, afterRun]
            refine ⟨.Found start, after, rfl, by omega, le_rfl, by omega, ?_, by scalar_tac⟩
            simp [List.getElem?_eq_getElem (by omega : start.val < names.val.length)]
          · simp only [matched, decide_false, bind_tc_ok, afterRun]
            refine ⟨.Unknown, after, rfl, by omega, ?_, by scalar_tac⟩
            intro i hi hj equal
            have index : i = start.val := by omega
            subst i
            have same : names.val[start.val]'(by omega) = text := by
              rw [List.getElem?_eq_getElem (by omega : start.val < names.val.length)] at equal
              exact Option.some.inj equal
            exact matched same.symm
      · simp only [single, ite_false]
        obtain ⟨half, halfRun, halfValue⟩ := spec_imp_exists (Usize.div_spec length (y := 2#usize) (by simp))
        obtain ⟨middle, middleRun, middleValue⟩ := spec_imp_exists
          (Usize.add_spec (x := start) (y := half) (by
            have := Slice.length_ineq names
            scalar_tac))
        rw [halfRun]
        simp only [bind_tc_ok]
        rw [middleRun]
        simp only [bind_tc_ok]
        have leftOrder : start.val < middle.val := by scalar_tac
        have rightOrder : middle.val < stop.val := by scalar_tac
        obtain ⟨left, leftAfter, leftRun, leftMeaning⟩ := ih (middle.val - start.val) (by omega)
          start middle remaining (by omega) (by omega) rfl
        rw [leftRun]
        simp only [bind_tc_ok]
        cases left with
        | Found position =>
          refine ⟨.Found position, leftAfter, rfl, leftMeaning.1, ?_⟩
          obtain ⟨lo, hi, same, cost⟩ := leftMeaning.2
          exact ⟨lo, by omega, same, cost⟩
        | Refused => exact ⟨.Refused, leftAfter, rfl, leftMeaning⟩
        | Unknown =>
          obtain ⟨right, after, rightRun, rightMeaning⟩ := ih (stop.val - middle.val) (by omega)
            middle stop leftAfter (by omega) capacity rfl
          change ∃ result after,
            belle.interpretation.atom_position names text middle stop leftAfter = ok (result, after) ∧
              LookupOutcome names text start stop remaining result after
          rw [rightRun]
          refine ⟨right, after, rfl, le_trans rightMeaning.1 leftMeaning.1, ?_⟩
          obtain ⟨absentLeft, leftCost⟩ := leftMeaning.2
          cases right with
          | Found position =>
            obtain ⟨lo, hi, same, cost⟩ := rightMeaning.2
            exact ⟨by omega, hi, same, by omega⟩
          | Refused => exact rightMeaning.2
          | Unknown =>
            obtain ⟨absentRight, rightCost⟩ := rightMeaning.2
            refine ⟨?_, by omega⟩
            intro i hi hj
            by_cases earlier : i < middle.val
            · exact absentLeft i hi earlier
            · exact absentRight i (by omega) hj

theorem atom_position_returned (names : Slice Str) (text : Str) (start stop remaining : Usize)
    (ordered : start.val ≤ stop.val) (capacity : stop.val ≤ names.val.length)
    (result : belle.interpretation.AtomLookup) (after : Usize)
    (returned : belle.interpretation.atom_position names text start stop remaining = ok (result, after)) :
    LookupOutcome names text start stop remaining result after := by
  obtain ⟨actual, actualAfter, run, meaning⟩ := atom_position_exact names text start stop remaining ordered capacity
  have equal := Result.ok.inj (run.symm.trans returned)
  cases equal
  exact meaning

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.atom_matches_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.atom_matches_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.atom_position_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.atom_position_exact

/-- info: 'Minerva.Verification.Belle.NamedFormula.atom_position_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.atom_position_returned
