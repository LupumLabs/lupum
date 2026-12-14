import Intuit.Cnf.Clause
import Intuit.Cnf.Gates

/-! Each generated gate composes the bounded clause writer in specification order. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result WP intuit

def runClauses : List cnf.Clause → cnf.Cursor → Slice Std.Usize → Slice cnf.Literal →
    Result (cnf.Cursor × Slice Std.Usize × Slice cnf.Literal)
  | [], cursor, ends, literals => ok (cursor, ends, literals)
  | clause :: rest, cursor, ends, literals => do
    let (next, afterEnds, afterLiterals) ← cnf.write_clause clause cursor ends literals
    runClauses rest next afterEnds afterLiterals

def decodeClauses (clauses : List cnf.Clause) : Clauses :=
  clauses.map (fun clause => (clauseValues clause).map decode)

theorem run_clauses (clauses : List cnf.Clause) (cursor : cnf.Cursor)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (endCapacity : cursor.clause.val + clauses.length ≤ ends.val.length)
    (literalCapacity : cursor.literal.val + (decodeClauses clauses).flatten.length ≤ literals.val.length) :
    ∃ next afterEnds afterLiterals, runClauses clauses cursor ends literals = ok (next, afterEnds, afterLiterals) ∧
      Emitted cursor ends literals (decodeClauses clauses) next afterEnds afterLiterals := by
  induction clauses generalizing cursor ends literals with
  | nil => exact ⟨_, _, _, rfl, emitted_empty ..⟩
  | cons clause rest ih =>
    have literalSize : cursor.literal.val + (clauseValues clause).length ≤ literals.val.length := by
      simp only [decodeClauses, List.map_cons, List.flatten_cons, List.length_append, List.length_map] at literalCapacity
      omega
    obtain ⟨middle, middleEnds, middleLiterals, firstRun, first⟩ :=
      write_clause clause cursor ends literals (by simp only [List.length_cons] at endCapacity; omega) literalSize
    have endNext := first.clause
    have literalNext := first.literal
    have lengths := first.lengths
    simp only [List.length_cons, List.length_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.length_map] at endNext literalNext
    obtain ⟨next, afterEnds, afterLiterals, restRun, restWritten⟩ := ih middle middleEnds middleLiterals
      (by simp only [List.length_cons] at endCapacity; omega)
      (by simp only [decodeClauses, List.map_cons, List.flatten_cons, List.length_append, List.length_map] at literalCapacity; dsimp only [decodeClauses]; omega)
    refine ⟨next, afterEnds, afterLiterals, ?_, ?_⟩
    · rw [runClauses, firstRun]
      exact restRun
    · exact first.append restWritten

theorem run_clauses_step (first second : cnf.Clause) (rest : List cnf.Clause) (cursor : cnf.Cursor)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal) :
    runClauses (first :: second :: rest) cursor ends literals = (do
      let (next, afterEnds, afterLiterals) ← cnf.write_clause first cursor ends literals
      runClauses (second :: rest) next afterEnds afterLiterals) := rfl

theorem run_clauses_single (clause : cnf.Clause) (cursor : cnf.Cursor)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal) :
    runClauses [clause] cursor ends literals = cnf.write_clause clause cursor ends literals := by
  simp only [runClauses]
  cases cnf.write_clause clause cursor ends literals <;> rfl

theorem write_node (node : formula.Node) (position atoms : Std.Usize) (cursor : cnf.Cursor)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (valid : Formula.NodeValid atoms.val position.val node)
    (variableCapacity : atoms.val + position.val ≤ Usize.max)
    (endCapacity : cursor.clause.val + (nodeSize node).1 ≤ ends.val.length)
    (literalCapacity : cursor.literal.val + (nodeSize node).2 ≤ literals.val.length) :
    ∃ next afterEnds afterLiterals, cnf.write_node node position atoms cursor ends literals =
      ok (next, afterEnds, afterLiterals) ∧
      Emitted cursor ends literals (gate atoms.val position.val node) next afterEnds afterLiterals := by
  obtain ⟨output, outputRun, outputIndex⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := atoms) (y := position) variableCapacity)
  have outputValue : output.val = atoms.val + position.val := outputIndex
  rw [cnf.write_node, outputRun]
  simp only [bind_tc_ok]
  cases node with
  | Atom atom =>
    let clauses := [cnf.Clause.Binary (.Negative output) (.Positive atom),
      cnf.Clause.Binary (.Positive output) (.Negative atom)]
    obtain ⟨next, afterEnds, afterLiterals, run, written⟩ := run_clauses clauses cursor ends literals
      endCapacity literalCapacity
    refine ⟨next, afterEnds, afterLiterals, ?_, ?_⟩
    · simpa only [clauses, run_clauses_step, run_clauses_single] using run
    · simpa only [clauses, decodeClauses, clauseValues, List.map_cons, List.map_nil, decode,
        outputValue, gate] using written
  | Bottom =>
    obtain ⟨next, afterEnds, afterLiterals, run, written⟩ :=
      write_clause (.Unit (.Negative output)) cursor ends literals (by dsimp [nodeSize] at endCapacity; omega) literalCapacity
    exact ⟨next, afterEnds, afterLiterals, run, by simpa [clauseValues, decode, outputValue, gate] using written⟩
  | Top =>
    obtain ⟨next, afterEnds, afterLiterals, run, written⟩ :=
      write_clause (.Unit (.Positive output)) cursor ends literals (by dsimp [nodeSize] at endCapacity; omega) literalCapacity
    exact ⟨next, afterEnds, afterLiterals, run, by simpa [clauseValues, decode, outputValue, gate] using written⟩
  | And left right =>
    obtain ⟨a, aRun, aIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := atoms) (y := left) (by dsimp [Formula.NodeValid] at valid; omega))
    obtain ⟨b, bRun, bIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := atoms) (y := right) (by dsimp [Formula.NodeValid] at valid; omega))
    simp only [aRun, bRun, bind_tc_ok]
    have aValue : a.val = atoms.val + left.val := aIndex
    have bValue : b.val = atoms.val + right.val := bIndex
    let clauses := [cnf.Clause.Binary (.Negative output) (.Positive a),
      cnf.Clause.Binary (.Negative output) (.Positive b), cnf.Clause.Ternary (.Positive output) (.Negative a) (.Negative b)]
    obtain ⟨next, afterEnds, afterLiterals, run, written⟩ := run_clauses clauses cursor ends literals endCapacity literalCapacity
    refine ⟨next, afterEnds, afterLiterals, ?_, ?_⟩
    · simpa only [clauses, run_clauses_step, run_clauses_single] using run
    · simpa only [clauses, decodeClauses, clauseValues, List.map_cons, List.map_nil, decode,
        outputValue, aValue, bValue, gate] using written
  | Or left right =>
    obtain ⟨a, aRun, aIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := atoms) (y := left) (by dsimp [Formula.NodeValid] at valid; omega))
    obtain ⟨b, bRun, bIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := atoms) (y := right) (by dsimp [Formula.NodeValid] at valid; omega))
    simp only [aRun, bRun, bind_tc_ok]
    have aValue : a.val = atoms.val + left.val := aIndex
    have bValue : b.val = atoms.val + right.val := bIndex
    let clauses := [cnf.Clause.Binary (.Positive output) (.Negative a),
      cnf.Clause.Binary (.Positive output) (.Negative b), cnf.Clause.Ternary (.Negative output) (.Positive a) (.Positive b)]
    obtain ⟨next, afterEnds, afterLiterals, run, written⟩ := run_clauses clauses cursor ends literals endCapacity literalCapacity
    refine ⟨next, afterEnds, afterLiterals, ?_, ?_⟩
    · simpa only [clauses, run_clauses_step, run_clauses_single] using run
    · simpa only [clauses, decodeClauses, clauseValues, List.map_cons, List.map_nil, decode,
        outputValue, aValue, bValue, gate] using written
  | Imp left right =>
    obtain ⟨a, aRun, aIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := atoms) (y := left) (by dsimp [Formula.NodeValid] at valid; omega))
    obtain ⟨b, bRun, bIndex⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := atoms) (y := right) (by dsimp [Formula.NodeValid] at valid; omega))
    simp only [aRun, bRun, bind_tc_ok]
    have aValue : a.val = atoms.val + left.val := aIndex
    have bValue : b.val = atoms.val + right.val := bIndex
    let clauses := [cnf.Clause.Binary (.Positive output) (.Positive a),
      cnf.Clause.Binary (.Positive output) (.Negative b), cnf.Clause.Ternary (.Negative output) (.Negative a) (.Positive b)]
    obtain ⟨next, afterEnds, afterLiterals, run, written⟩ := run_clauses clauses cursor ends literals endCapacity literalCapacity
    refine ⟨next, afterEnds, afterLiterals, ?_, ?_⟩
    · simpa only [clauses, run_clauses_step, run_clauses_single] using run
    · simpa only [clauses, decodeClauses, clauseValues, List.map_cons, List.map_nil, decode,
        outputValue, aValue, bValue, gate] using written

end Intuit.Cnf

/-- info: 'Intuit.Cnf.run_clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.run_clauses

/-- info: 'Intuit.Cnf.run_clauses_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.run_clauses_step

/-- info: 'Intuit.Cnf.run_clauses_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.run_clauses_single

/-- info: 'Intuit.Cnf.write_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.write_node
