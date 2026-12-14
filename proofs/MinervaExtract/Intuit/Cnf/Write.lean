import Intuit.Cnf.Node

/-! The generated loop fills all gate definitions before appending the root assertion. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def origin : cnf.Cursor := { clause := 0#usize, literal := 0#usize }

theorem write_loop (atoms : Std.Usize) (nodes : Slice formula.Node)
    (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (valid : Formula.Valid atoms.val nodes)
    (variableCapacity : atoms.val + nodes.val.length ≤ Usize.max)
    (endCapacity : total nodes.val Prod.fst ≤ ends.val.length)
    (literalCapacity : total nodes.val Prod.snd ≤ literals.val.length) :
    ∃ afterEnds afterLiterals cursor,
      cnf.write_loop atoms nodes ends literals origin 0#usize = ok (afterEnds, afterLiterals, cursor) ∧
      Emitted origin ends literals (gates atoms.val nodes nodes.val.length) cursor afterEnds afterLiterals := by
  let inv := fun state : Slice Std.Usize × Slice cnf.Literal × cnf.Cursor × Std.Usize =>
    state.2.2.2.val ≤ nodes.val.length ∧
      Emitted origin ends literals (gates atoms.val nodes state.2.2.2.val) state.2.2.1 state.1 state.2.1
  suffices result : ∃ output, cnf.write_loop atoms nodes ends literals origin 0#usize = ok output ∧
      Emitted origin ends literals (gates atoms.val nodes nodes.val.length) output.2.2 output.1 output.2.1 by
    obtain ⟨⟨e, l, c⟩, run, written⟩ := result
    exact ⟨e, l, c, run, written⟩
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun state => nodes.val.length - state.2.2.2.val)
  · rintro ⟨currentEnds, currentLiterals, cursor, position⟩ ⟨bounded, written⟩
    change position.val ≤ nodes.val.length at bounded
    change Emitted origin ends literals (gates atoms.val nodes position.val) cursor currentEnds currentLiterals at written
    change cnf.write_loop.body atoms nodes currentEnds currentLiterals cursor position ⦃ _ ⦄
    rw [cnf.write_loop.body]
    by_cases more : position.val < nodes.val.length
    · have inside : position < Slice.len nodes := by simpa using more
      simp only [inside, ite_true, slice_index nodes position .Bottom more, bind_tc_ok]
      have accounted := gates_accounted atoms.val nodes position.val bounded
      have cs := total_step nodes Prod.fst position.val more
      have ls := total_step nodes Prod.snd position.val more
      have clauseIndex := written.clause
      have literalIndex := written.literal
      have lengths := written.lengths
      change cursor.clause.val = 0 + (gates atoms.val nodes position.val).length at clauseIndex
      change cursor.literal.val = 0 + (gates atoms.val nodes position.val).flatten.length at literalIndex
      simp only [Nat.zero_add] at clauseIndex literalIndex
      have nodeValid : Formula.NodeValid atoms.val position.val (nodes.val.getD position.val .Bottom) := by
        have h := valid ⟨position.val, more⟩
        simpa only [List.getD, List.getElem?_eq_getElem more, Option.getD_some] using h
      obtain ⟨nextCursor, nextEnds, nextLiterals, run, emitted⟩ :=
        write_node (nodes.val.getD position.val .Bottom) position atoms cursor currentEnds currentLiterals
          nodeValid (by omega) (by omega) (by omega)
      obtain ⟨next, nextRun, nextIndex⟩ := spec_imp_exists
        (Std.Usize.add_spec (x := position) (y := 1#usize) (by have := Slice.length_ineq nodes; scalar_tac))
      have nextValue : next.val = position.val + 1 := by simpa using nextIndex
      rw [run]
      simp only [bind_tc_ok]
      change (do let next ← position + 1#usize
                 ok (cont (nextEnds, nextLiterals, nextCursor, next))) ⦃ _ ⦄
      rw [nextRun]
      simp only [bind_tc_ok, spec_ok]
      change (next.val ≤ nodes.val.length ∧
        Emitted origin ends literals (gates atoms.val nodes next.val) nextCursor nextEnds nextLiterals) ∧
          nodes.val.length - next.val < nodes.val.length - position.val
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [nextValue, gates_succ]
      exact written.append emitted
    · have outside : ¬position < Slice.len nodes := by simpa using more
      have last : position.val = nodes.val.length := by omega
      simp only [outside, ite_false, spec_ok]
      exact last ▸ written
  · exact ⟨by simp, emitted_empty ..⟩

theorem write (F : formula.Formula) (ends : Slice Std.Usize) (literals : Slice cnf.Literal)
    (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length)
    (variableCapacity : F.atoms.val + F.nodes.val.length ≤ Usize.max)
    (endCapacity : 1 + total F.nodes.val Prod.fst ≤ ends.val.length)
    (literalCapacity : 1 + total F.nodes.val Prod.snd ≤ literals.val.length) :
    ∃ afterEnds afterLiterals cursor,
      cnf.write F ends literals = ok (afterEnds, afterLiterals) ∧
      Emitted origin ends literals (asserted F) cursor afterEnds afterLiterals := by
  obtain ⟨middleEnds, middleLiterals, middle, loopRun, written⟩ :=
    write_loop F.atoms F.nodes ends literals valid variableCapacity (by omega) (by omega)
  obtain ⟨last, lastRun, lastIndex⟩ := spec_imp_exists
    (Std.Usize.sub_spec (x := Slice.len F.nodes) (y := 1#usize) (by scalar_tac))
  have lastValue : last.val = F.nodes.val.length - 1 := by simpa using lastIndex.1
  obtain ⟨root, rootRun, rootIndex⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := F.atoms) (y := last) (by omega))
  have rootValue : root.val = F.atoms.val + (F.nodes.val.length - 1) := by omega
  have clauseIndex := written.clause
  have literalIndex := written.literal
  have sizes := gates_size F.atoms.val F.nodes
  have lengths := written.lengths
  change middle.clause.val = 0 + (gates F.atoms.val F.nodes F.nodes.val.length).length at clauseIndex
  change middle.literal.val = 0 + (gates F.atoms.val F.nodes F.nodes.val.length).flatten.length at literalIndex
  simp only [Nat.zero_add] at clauseIndex literalIndex
  obtain ⟨cursor, afterEnds, afterLiterals, rootRunWrite, rootWritten⟩ :=
    write_clause (.Unit (.Positive root)) middle middleEnds middleLiterals (by omega)
      (by simp only [clauseValues, List.length_cons, List.length_nil]; omega)
  refine ⟨afterEnds, afterLiterals, cursor, ?_, ?_⟩
  · simp only [origin] at loopRun
    rw [cnf.write, loopRun]
    change (do let last ← Slice.len F.nodes - 1#usize
               let root ← F.atoms + last
               let (_, e, l) ← cnf.write_clause (.Unit (.Positive root)) middle middleEnds middleLiterals
               ok (e, l)) = _
    rw [lastRun]
    simp only [bind_tc_ok, rootRun, rootRunWrite]
  · have complete := written.append rootWritten
    simpa only [asserted, clauseValues, List.map_cons, List.map_nil, decode, rootValue] using complete

end Intuit.Cnf

/-- info: 'Intuit.Cnf.write_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.write_loop

/-- info: 'Intuit.Cnf.write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.write
