import Intuit.Cnf.Spec

/-! The generated clause writer fills one exact range after capacity admission. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result WP intuit

theorem write_clause (clause : cnf.Clause) (cursor : cnf.Cursor)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (endCapacity : cursor.clause.val < ends.val.length)
    (literalCapacity : cursor.literal.val + (clauseValues clause).length ≤ literals.val.length) :
    ∃ next afterEnds afterLiterals,
      cnf.write_clause clause cursor ends literals = ok (next, afterEnds, afterLiterals) ∧
      Emitted cursor ends literals [(clauseValues clause).map decode] next afterEnds afterLiterals := by
  have endsBound := Slice.length_ineq ends
  have literalsBound := Slice.length_ineq literals
  obtain ⟨nextClause, clauseRun, clauseIndex⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := cursor.clause) (y := 1#usize) (by scalar_tac))
  have clauseValue : nextClause.val = cursor.clause.val + 1 := by simpa using clauseIndex
  cases clause with
  | Unit a =>
    simp only [clauseValues, List.length_cons, List.length_nil] at literalCapacity
    obtain ⟨last, lastRun, lastIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cursor.literal) (y := 1#usize) (by scalar_tac))
    have lastValue : last.val = cursor.literal.val + 1 := by simpa using lastIndex
    simp only [cnf.write_clause, slice_update literals cursor.literal a (by omega), lastRun,
      bind_tc_ok, clauseRun]
    refine ⟨{ clause := nextClause, literal := last }, ends.setAtNat cursor.clause.val last,
      literals.setAtNat cursor.literal.val a, ?_, ?_, ?_, [last], [a], ?_, rfl, rfl, rfl⟩
    · change (do let e ← Slice.update ends cursor.clause last
                 ok (({ clause := nextClause, literal := last } : cnf.Cursor), e, literals.setAtNat cursor.literal.val a)) = _
      rw [slice_update ends cursor.clause last endCapacity]
      rfl
    · simpa only [List.length_cons, List.length_nil] using clauseValue
    · simpa only [clauseValues, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_cons, List.length_nil] using lastValue
    · simp [positions, clauseValues, lastValue]
  | Binary a b =>
    simp only [clauseValues, List.length_cons, List.length_nil] at literalCapacity
    obtain ⟨second, secondRun, secondIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cursor.literal) (y := 1#usize) (by scalar_tac))
    obtain ⟨last, lastRun, lastIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cursor.literal) (y := 2#usize) (by scalar_tac))
    have secondValue : second.val = cursor.literal.val + 1 := by simpa using secondIndex
    have lastValue : last.val = cursor.literal.val + 2 := by simpa using lastIndex
    simp only [cnf.write_clause, slice_update literals cursor.literal a (by omega), secondRun, bind_tc_ok,
      slice_update (literals.setAtNat cursor.literal.val a) second b (by
        simp only [Slice.setAtNat, List.length_set]; omega), lastRun,
      clauseRun]
    refine ⟨{ clause := nextClause, literal := last }, ends.setAtNat cursor.clause.val last,
      (literals.setAtNat cursor.literal.val a).setAtNat second.val b, ?_, ?_, ?_, [last], [a, b], ?_, rfl, rfl, ?_⟩
    · change (do let e ← Slice.update ends cursor.clause last
                 ok (({ clause := nextClause, literal := last } : cnf.Cursor), e, (literals.setAtNat cursor.literal.val a).setAtNat second.val b)) = _
      rw [slice_update ends cursor.clause last endCapacity]
      rfl
    · simpa only [List.length_cons, List.length_nil] using clauseValue
    · simpa only [clauseValues, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_cons, List.length_nil] using lastValue
    · simp [positions, clauseValues, lastValue]
    · simp only [patch, secondValue]
  | Ternary a b c =>
    simp only [clauseValues, List.length_cons, List.length_nil] at literalCapacity
    obtain ⟨second, secondRun, secondIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cursor.literal) (y := 1#usize) (by scalar_tac))
    obtain ⟨third, thirdRun, thirdIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cursor.literal) (y := 2#usize) (by scalar_tac))
    obtain ⟨last, lastRun, lastIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := cursor.literal) (y := 3#usize) (by scalar_tac))
    have secondValue : second.val = cursor.literal.val + 1 := by simpa using secondIndex
    have thirdValue : third.val = cursor.literal.val + 2 := by simpa using thirdIndex
    have lastValue : last.val = cursor.literal.val + 3 := by simpa using lastIndex
    simp only [cnf.write_clause, slice_update literals cursor.literal a (by omega), secondRun, bind_tc_ok,
      slice_update (literals.setAtNat cursor.literal.val a) second b (by
        simp only [Slice.setAtNat, List.length_set]; omega), thirdRun,
      slice_update ((literals.setAtNat cursor.literal.val a).setAtNat second.val b) third c (by
        simp only [Slice.setAtNat, List.length_set]; omega), lastRun,
      clauseRun]
    refine ⟨{ clause := nextClause, literal := last }, ends.setAtNat cursor.clause.val last,
      ((literals.setAtNat cursor.literal.val a).setAtNat second.val b).setAtNat third.val c, ?_, ?_, ?_, [last], [a, b, c], ?_, rfl, rfl, ?_⟩
    · change (do let e ← Slice.update ends cursor.clause last
                 ok (({ clause := nextClause, literal := last } : cnf.Cursor), e, ((literals.setAtNat cursor.literal.val a).setAtNat second.val b).setAtNat third.val c)) = _
      rw [slice_update ends cursor.clause last endCapacity]
      rfl
    · simpa only [List.length_cons, List.length_nil] using clauseValue
    · simpa only [clauseValues, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.length_cons, List.length_nil] using lastValue
    · simp [positions, clauseValues, lastValue]
    · simp only [patch, secondValue, thirdValue, Nat.add_assoc]

end Intuit.Cnf

/-- info: 'Intuit.Cnf.write_clause' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.write_clause
