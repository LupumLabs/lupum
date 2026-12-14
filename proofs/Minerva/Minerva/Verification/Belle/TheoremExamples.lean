import Minerva.Verification.Belle.Examples
import Minerva.Verification.Belle.TheoremInterpretation

/-! Concrete generated theorem-subject returns under `Examples.examplePrimitives`.
The records below carry no native constructor provenance; successful interpretation
alone is not derivability. Native foreign effects and translation adequacy remain
separate obligations. -/

namespace Minerva.Verification.Belle.NamedFormula.TheoremExamples

open Aeneas Aeneas.Std Result
open belle_named_formula Examples

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

def vocabulary : belle.interpretation.Vocabulary := columnVocabulary pText qText 0#usize

def qSource : belle.formula.Formula := .mk (.Atom "Q") 1#usize 1#usize

def emptyTheorem : belle.kernel.Theorem :=
  ⟨alloc.vec.Vec.with_capacity belle.formula.Formula 0#usize, repeatedSource⟩

def emptyOwner : belle.interpretation.Interpretation :=
  ⟨.Theorem emptyTheorem, vocabulary, ⟨2#usize, productionNodes⟩,
    alloc.vec.Vec.with_capacity Usize 0#usize, 8#usize⟩

/-- An arbitrary generated record, not an assertion about safe native construction. -/
def atomicTheorem : belle.kernel.Theorem :=
  ⟨alloc.vec.Vec.with_capacity belle.formula.Formula 0#usize, pSource⟩

def atomicStorage : Slice intuit.formula.Node := ⟨[.Top, .Bottom], by scalar_tac⟩
def atomicNodes : Slice intuit.formula.Node := ⟨[.Atom 0#usize], by scalar_tac⟩
def atomicAfter : Slice intuit.formula.Node := ⟨[.Atom 0#usize, .Bottom], by scalar_tac⟩
def atomicOwner : belle.interpretation.Interpretation :=
  ⟨.Theorem atomicTheorem, vocabulary, ⟨2#usize, atomicNodes⟩,
    alloc.vec.Vec.with_capacity Usize 0#usize, 3#usize⟩

def manyTheorem : belle.kernel.Theorem :=
  ⟨⟨[pSource, repeatedSource, qSource], by scalar_tac⟩, repeatedSource⟩

def manyStorage : Slice intuit.formula.Node :=
  ⟨[.Top, .Top, .Top, .Top, .Top, .Top, .Top, .Top, .Bottom], by scalar_tac⟩

def manyNodes : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Atom 0#usize, .Atom 0#usize, .Imp 1#usize 2#usize,
    .Atom 1#usize, .Atom 0#usize, .Atom 0#usize, .Imp 5#usize 6#usize], by scalar_tac⟩

def manyAfter : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Atom 0#usize, .Atom 0#usize, .Imp 1#usize 2#usize,
    .Atom 1#usize, .Atom 0#usize, .Atom 0#usize, .Imp 5#usize 6#usize, .Bottom], by scalar_tac⟩

def manyLimits : intuit.error.Limits :=
  ⟨8#usize, 2#usize, 255#usize, 64#usize, 40#usize⟩

def manyRoots : alloc.vec.Vec Usize := ⟨[0#usize, 3#usize, 4#usize], by scalar_tac⟩

def manyOwner : belle.interpretation.Interpretation :=
  ⟨.Theorem manyTheorem, vocabulary, ⟨2#usize, manyNodes⟩, manyRoots, 23#usize⟩

theorem sub_run (left right result : Usize)
    (ordered : right.val ≤ left.val) (value : result.val = left.val - right.val) :
    left - right = ok result := by
  obtain ⟨actual, run, computed, _⟩ := WP.spec_imp_exists (Usize.sub_spec ordered)
  have equal : actual = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [equal] using run

theorem add_run (left right result : Usize)
    (bounded : left.val + right.val ≤ Usize.max) (value : result.val = left.val + right.val) :
    left + right = ok result := by
  obtain ⟨actual, run, computed⟩ := WP.spec_imp_exists (Usize.add_spec bounded)
  have equal : actual = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [equal] using run

theorem div_run (left right result : Usize)
    (nonzero : right.val ≠ 0) (value : result.val = left.val / right.val) :
    left / right = ok result := by
  obtain ⟨actual, run, computed⟩ := WP.spec_imp_exists (Usize.div_spec left nonzero)
  have equal : actual = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [equal] using run

theorem columns_length : Slice.len (columns pText qText) = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [columns]

theorem empty_required (conclusion : belle.formula.Formula) :
    belle.interpretation.Subject.required_nodes
      (.Theorem ⟨alloc.vec.Vec.with_capacity belle.formula.Formula 0#usize, conclusion⟩) =
      ok conclusion.nodes := by
  have done : belle.interpretation.Subject.required_nodes_loop
      (alloc.vec.Vec.deref (alloc.vec.Vec.with_capacity belle.formula.Formula 0#usize)) 0#usize 0#usize =
      ok 0#usize := by
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp [belle.interpretation.Subject.required_nodes_loop.body, alloc.vec.Vec.with_capacity,
      alloc.vec.Vec.deref, Slice.len]
  rw [belle.interpretation.Subject.required_nodes]
  simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok, done,
    belle.kernel.Theorem.impl.conclusion, belle.formula.Formula.node_count]
  exact add_run 0#usize conclusion.nodes conclusion.nodes (by scalar_tac) (by simp)

theorem lower_p_actual (before : Slice intuit.formula.Node) (role : belle.interpretation.Role)
    (written next budget spent looked : Usize)
    (capacity : written.val < before.val.length) (positive : budget ≠ 0#usize) (available : spent ≠ 0#usize)
    (spentRun : budget - 1#usize = ok spent) (lookupRun : spent - 1#usize = ok looked)
    (nextRun : written + 1#usize = ok next) :
    belle.formula.Formula.lower pSource (columns pText qText) before ⟨written, ⟨budget⟩⟩ role =
      ok (.Ok written, before.setAtNat written.val (.Atom 0#usize),
        (⟨next, ⟨looked⟩⟩ : belle.interpretation.Compiler)) := by
  rw [belle.formula.Formula.lower]
  simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
    positive, ite_false, spentRun, bind_tc_ok, uncurry, pSource, belle.formula.Formula.node,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, p_occurrence]
  simp only [belle.interpretation.Compiler.atom, columns_length,
    lookup_p_actual spent looked available lookupRun, bind_tc_ok, uncurry]
  simp only [belle.interpretation.Compiler.emit, Intuit.slice_update before written (.Atom 0#usize) capacity,
    nextRun, bind_tc_ok, uncurry]

theorem lower_repeated_actual (before : Slice intuit.formula.Node) (role : belle.interpretation.Role)
    (written firstNext secondNext finalWritten budget spent leftSpent leftRest rightSpent remaining : Usize)
    (capacity : written.val + 3 ≤ before.val.length)
    (firstValue : firstNext.val = written.val + 1)
    (secondValue : secondNext.val = firstNext.val + 1)
    (finalValue : finalWritten.val = secondNext.val + 1)
    (budgetValue : budget.val = remaining.val + 5)
    (spentValue : spent.val = remaining.val + 4)
    (leftSpentValue : leftSpent.val = remaining.val + 3)
    (leftRestValue : leftRest.val = remaining.val + 2)
    (rightSpentValue : rightSpent.val = remaining.val + 1) :
    belle.formula.Formula.lower repeatedSource (columns pText qText) before ⟨written, ⟨budget⟩⟩ role =
      ok (.Ok secondNext,
        ((before.setAtNat written.val (.Atom 0#usize)).setAtNat firstNext.val (.Atom 0#usize)).setAtNat
          secondNext.val (.Imp written firstNext),
        (⟨finalWritten, ⟨remaining⟩⟩ : belle.interpretation.Compiler)) := by
  have spendInitial : belle.interpretation.Compiler.spend ⟨written, ⟨budget⟩⟩ =
      ok (.Ok (), (⟨written, ⟨spent⟩⟩ : belle.interpretation.Compiler)) := by
    simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend]
    have positive : budget ≠ 0#usize := by scalar_tac
    simp only [positive, ite_false,
      sub_run budget 1#usize spent (by scalar_tac) (by scalar_tac), bind_tc_ok, uncurry]
  have left := lower_p_actual before role written firstNext spent leftSpent leftRest
    (by omega) (by scalar_tac) (by scalar_tac)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  have right := lower_p_actual (before.setAtNat written.val (.Atom 0#usize)) role
    firstNext secondNext leftRest rightSpent remaining
    (by simp; omega) (by scalar_tac) (by scalar_tac)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  rw [belle.formula.Formula.lower, spendInitial]
  simp only [bind_tc_ok, uncurry, repeatedSource, belle.formula.Formula.node]
  rw [left]
  simp only [bind_tc_ok, uncurry]
  rw [right]
  simp only [bind_tc_ok, uncurry, belle.interpretation.Compiler.emit,
    Intuit.slice_update
      ((before.setAtNat written.val (.Atom 0#usize)).setAtNat firstNext.val (.Atom 0#usize))
      secondNext (intuit.formula.Node.Imp written firstNext) (by simp; omega),
    add_run secondNext 1#usize finalWritten (by scalar_tac) (by scalar_tac)]

theorem empty_lower_actual :
    belle.interpretation.Subject.lower (.Theorem emptyTheorem) (columns pText qText)
      (nodePrefix productionStorage (3#usize).val) ⟨0#usize, ⟨20#usize⟩⟩
      (alloc.vec.Vec.with_capacity Usize 0#usize) =
      ok (.Ok 2#usize, productionNodes, (⟨3#usize, ⟨15#usize⟩⟩ : belle.interpretation.Compiler),
        alloc.vec.Vec.with_capacity Usize 0#usize) := by
  have lowered := lower_repeated_actual (nodePrefix productionStorage (3#usize).val) .Conclusion
    0#usize 1#usize 2#usize 3#usize 20#usize 19#usize 18#usize 17#usize 16#usize 15#usize
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  rw [belle.interpretation.Subject.lower]
  simp only [emptyTheorem, belle.kernel.Theorem.impl.hypotheses, alloc.vec.Vec.deref,
    alloc.vec.Vec.with_capacity, bind_tc_ok, core.slice.Slice.is_empty, Slice.length,
    List.length_nil, decide_true, ite_true, belle.kernel.Theorem.impl.conclusion]
  rw [lowered]
  rfl

theorem empty_finish_actual :
    belle.interpretation.finish_lowering (.Ok 2#usize) (.Theorem emptyTheorem) vocabulary productionNodes
      (alloc.vec.Vec.with_capacity Usize 0#usize) productionLimits 15#usize = ok (.Ok emptyOwner) := by
  have valid : Intuit.Formula.Valid 2 productionNodes := by
    intro index
    have bound : index.val < 3 := index.isLt
    have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
    rcases positions with zero | one | two <;> simp [productionNodes, Intuit.Formula.NodeValid, *]
  have constructed : intuit.formula.Formula.new 2#usize productionNodes
      { productionLimits with work := 15#usize } = ok (.Ok ⟨2#usize, productionNodes⟩) := by
    apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by refine ⟨by decide, by decide, by decide, valid, by decide⟩⟩
  have length : Slice.len productionNodes = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [productionNodes]
  rw [belle.interpretation.finish_lowering]
  simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
    bind_tc_ok, Bool.false_eq_true, ite_false, vocabulary, columnVocabulary, columns_length]
  rw [constructed]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, productionLimits, length,
    sub_run 20#usize 15#usize 5#usize (by scalar_tac) (by scalar_tac),
    add_run 5#usize 3#usize 8#usize (by scalar_tac) (by scalar_tac)]
  rfl

/-- The complete empty-hypothesis theorem branch lowers an implication. -/
theorem empty_interpret_actual :
    belle.interpretation.Subject.interpret (.Theorem emptyTheorem) vocabulary productionStorage productionLimits =
      ok (.Ok emptyOwner, productionAfter) := by
  have required : belle.interpretation.Subject.required_nodes (.Theorem emptyTheorem) = ok 3#usize :=
    empty_required repeatedSource
  have storageLength : Slice.len productionStorage = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [productionStorage]
  rw [belle.interpretation.Subject.interpret]
  simp only [vocabulary, columnVocabulary, columns_length, productionLimits, belle.interpretation.bound,
    show ¬(2#usize : Usize) > 2#usize from by decide, show ¬(3#usize : Usize) > 255#usize from by decide,
    show ¬(4#usize : Usize) < 3#usize from by decide, ite_false, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, required, storageLength]
  rw [borrow_prefix_exact productionStorage 3#usize (by decide)]
  simp only [bind_tc_ok, uncurry, emptyTheorem, belle.kernel.Theorem.impl.hypotheses,
    alloc.vec.Vec.deref, alloc.vec.Vec.with_capacity]
  have lowered := empty_lower_actual
  have finished := empty_finish_actual
  simp only [emptyTheorem, alloc.vec.Vec.with_capacity] at lowered
  simp only [vocabulary, columnVocabulary, productionLimits, emptyTheorem,
    alloc.vec.Vec.with_capacity] at finished
  rw [lowered]
  simp only [bind_tc_ok, uncurry]
  rw [finished]
  rfl

theorem finish_actual (subject : belle.interpretation.Subject) (nodes : Slice intuit.formula.Node)
    (roots : alloc.vec.Vec Usize) (limits : intuit.error.Limits) (root remaining used total : Usize)
    (constructed : intuit.formula.Formula.new 2#usize nodes { limits with work := remaining } =
      ok (.Ok ⟨2#usize, nodes⟩))
    (usedRun : limits.work - remaining = ok used)
    (totalRun : used + Slice.len nodes = ok total) :
    belle.interpretation.finish_lowering (.Ok root) subject vocabulary nodes roots limits remaining =
      ok (.Ok ⟨subject, vocabulary, ⟨2#usize, nodes⟩, roots, total⟩) := by
  rw [belle.interpretation.finish_lowering]
  simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
    bind_tc_ok, Bool.false_eq_true, ite_false, vocabulary, columnVocabulary, columns_length]
  rw [constructed]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, usedRun, totalRun]

theorem interpret_actual (actual : belle.kernel.Theorem) (before nodes : Slice intuit.formula.Node)
    (limits : intuit.error.Limits) (owner : belle.interpretation.Interpretation)
    (required root : Usize) (final : belle.interpretation.Compiler) (roots : alloc.vec.Vec Usize)
    (requiredRun : belle.interpretation.Subject.required_nodes (.Theorem actual) = ok required)
    (atomBound : ¬(2#usize : Usize) > limits.atoms) (nodeBound : ¬required > limits.nodes)
    (capacity : required.val ≤ before.val.length)
    (lowered : belle.interpretation.Subject.lower (.Theorem actual) (columns pText qText)
      (nodePrefix before required.val) ⟨0#usize, ⟨limits.work⟩⟩
      (alloc.vec.Vec.with_capacity Usize (Slice.len (alloc.vec.Vec.deref actual.hypotheses))) =
      ok (.Ok root, nodes, final, roots))
    (finished : belle.interpretation.finish_lowering (.Ok root) (.Theorem actual) vocabulary nodes roots
      limits final.budget.remaining = ok (.Ok owner)) :
    belle.interpretation.Subject.interpret (.Theorem actual) vocabulary before limits =
      ok (.Ok owner, before.setSlice! 0 nodes.val) := by
  have enough : ¬Slice.len before < required := by simpa using capacity
  rw [belle.interpretation.Subject.interpret]
  simp only [vocabulary, columnVocabulary, columns_length, belle.interpretation.bound,
    atomBound, nodeBound, enough, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    requiredRun]
  rw [borrow_prefix_exact before required capacity]
  simp only [bind_tc_ok, uncurry, belle.kernel.Theorem.impl.hypotheses]
  rw [lowered]
  simp only [bind_tc_ok, uncurry]
  have finish := finished
  simp only [vocabulary, columnVocabulary] at finish
  rw [finish]
  rfl

theorem atomic_valid : Intuit.Formula.Valid 2 atomicNodes := by
  intro index
  simp [atomicNodes, Intuit.Formula.NodeValid]

theorem atomic_lower_actual :
    belle.interpretation.Subject.lower (.Theorem atomicTheorem) (columns pText qText)
      (nodePrefix atomicStorage (1#usize).val) ⟨0#usize, ⟨20#usize⟩⟩
      (alloc.vec.Vec.with_capacity Usize 0#usize) =
      ok (.Ok 0#usize, atomicNodes, (⟨1#usize, ⟨18#usize⟩⟩ : belle.interpretation.Compiler),
        alloc.vec.Vec.with_capacity Usize 0#usize) := by
  have lowered := lower_p_actual (nodePrefix atomicStorage (1#usize).val) .Conclusion
    0#usize 1#usize 20#usize 19#usize 18#usize (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  rw [belle.interpretation.Subject.lower]
  simp only [atomicTheorem, belle.kernel.Theorem.impl.hypotheses, alloc.vec.Vec.deref,
    alloc.vec.Vec.with_capacity, bind_tc_ok, core.slice.Slice.is_empty, Slice.length,
    List.length_nil, decide_true, ite_true, belle.kernel.Theorem.impl.conclusion]
  rw [lowered]
  rfl

/-- The generated interpreter accepts this arbitrary atomic record. -/
theorem atomic_interpret_actual :
    belle.interpretation.Subject.interpret (.Theorem atomicTheorem) vocabulary atomicStorage productionLimits =
      ok (.Ok atomicOwner, atomicAfter) := by
  have constructed : intuit.formula.Formula.new 2#usize atomicNodes
      { productionLimits with work := 18#usize } = ok (.Ok ⟨2#usize, atomicNodes⟩) := by
    apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by refine ⟨by decide, by decide, by decide, atomic_valid, by decide⟩⟩
  have length : Slice.len atomicNodes = 1#usize := by
    apply UScalar.eq_of_val_eq
    simp [atomicNodes]
  have finished := finish_actual (.Theorem atomicTheorem) atomicNodes
    (alloc.vec.Vec.with_capacity Usize 0#usize) productionLimits 0#usize 18#usize 2#usize 3#usize
    constructed (sub_run _ _ _ (by simp [productionLimits]) (by simp [productionLimits]))
    (by rw [length]; exact add_run _ _ _ (by scalar_tac) (by scalar_tac))
  have actual := interpret_actual atomicTheorem atomicStorage atomicNodes productionLimits atomicOwner
    1#usize 0#usize ⟨1#usize, ⟨18#usize⟩⟩ (alloc.vec.Vec.with_capacity Usize 0#usize)
    (empty_required pSource) (by decide) (by decide) (by decide) atomic_lower_actual finished
  exact actual

def falseModel : MinervaOrder.Intuitionistic.Model Nat (Fin 2) := ⟨fun _ => ⊥⟩

/-- Compiler success does not force the emitted conclusion, even with no hypotheses. -/
theorem atomic_conclusion_unforced :
    ¬falseModel.Forces 0
      ((Intuit.Formula.program atomicOwner.formula.nodes atomic_valid 1 (by decide)).formulas ⟨0, by decide⟩) := by
  change ¬falseModel.Forces 0 (.atom (0 : Fin 2))
  simp [falseModel, MinervaOrder.Intuitionistic.Model.Forces]

/-- A complete successful return and empty roots coexist with an unforced conclusion. -/
theorem atomic_success_unforced :
    belle.interpretation.Subject.interpret (.Theorem atomicTheorem) vocabulary atomicStorage productionLimits =
      ok (.Ok atomicOwner, atomicAfter) ∧ atomicOwner.roots.val = [] ∧
    ¬falseModel.Forces 0
      ((Intuit.Formula.program atomicOwner.formula.nodes atomic_valid 1 (by decide)).formulas ⟨0, by decide⟩) :=
  ⟨atomic_interpret_actual, rfl, atomic_conclusion_unforced⟩

theorem lookup_q_actual (remaining firstRest finalRest : Usize)
    (positive : remaining ≠ 0#usize) (available : firstRest ≠ 0#usize)
    (firstCharge : remaining - 1#usize = ok firstRest)
    (finalCharge : firstRest - 1#usize = ok finalRest) :
    belle.interpretation.atom_position (columns pText qText) qText 0#usize 2#usize remaining =
      ok (.Found 1#usize, finalRest) := by
  have differenceTwo := sub_run 2#usize 0#usize 2#usize (by scalar_tac) (by scalar_tac)
  have differenceOne := sub_run 1#usize 0#usize 1#usize (by scalar_tac) (by scalar_tac)
  have differenceRight := sub_run 2#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac)
  have half := div_run 2#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac)
  have middle := add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac)
  have mismatch : belle.interpretation.atom_matches (columns pText qText) qText 0#usize = ok false := by
    simpa [columns, Ne.symm vocabulary_distinct] using
      atom_matches_run (columns pText qText) qText 0#usize (by decide)
  have matched : belle.interpretation.atom_matches (columns pText qText) qText 1#usize = ok true := by
    simpa [columns] using atom_matches_run (columns pText qText) qText 1#usize (by decide)
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 2#usize from by decide, ite_false,
    differenceTwo, bind_tc_ok, show (2#usize : Usize) ≠ 1#usize from by decide, half, middle]
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 1#usize from by decide, ite_false,
    differenceOne, bind_tc_ok, ite_true, positive, mismatch,
    belle.interpretation.atom_match_result, Bool.false_eq_true, firstCharge]
  change belle.interpretation.atom_position (columns pText qText) qText 1#usize 2#usize firstRest =
    ok (.Found 1#usize, finalRest)
  rw [belle.interpretation.atom_position]
  simp only [show (1#usize : Usize) ≠ 2#usize from by decide, ite_false,
    differenceRight, bind_tc_ok, ite_true, available, matched,
    belle.interpretation.atom_match_result, finalCharge]

theorem lower_q_actual (before : Slice intuit.formula.Node) (role : belle.interpretation.Role)
    (written next budget spent firstRest looked : Usize)
    (capacity : written.val < before.val.length)
    (positive : budget ≠ 0#usize) (available : spent ≠ 0#usize) (lastAvailable : firstRest ≠ 0#usize)
    (spentRun : budget - 1#usize = ok spent) (firstRun : spent - 1#usize = ok firstRest)
    (lookupRun : firstRest - 1#usize = ok looked) (nextRun : written + 1#usize = ok next) :
    belle.formula.Formula.lower qSource (columns pText qText) before ⟨written, ⟨budget⟩⟩ role =
      ok (.Ok written, before.setAtNat written.val (.Atom 1#usize),
        (⟨next, ⟨looked⟩⟩ : belle.interpretation.Compiler)) := by
  rw [belle.formula.Formula.lower]
  simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
    positive, ite_false, spentRun, bind_tc_ok, uncurry, qSource, belle.formula.Formula.node,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, q_occurrence]
  simp only [belle.interpretation.Compiler.atom, columns_length,
    lookup_q_actual spent firstRest looked available lastAvailable firstRun lookupRun, bind_tc_ok, uncurry]
  simp only [belle.interpretation.Compiler.emit, Intuit.slice_update before written (.Atom 1#usize) capacity,
    nextRun, bind_tc_ok, uncurry]

def manyPrefix : Slice intuit.formula.Node := nodePrefix manyStorage (8#usize).val
def manyOne : Slice intuit.formula.Node := manyPrefix.setAtNat (0#usize).val (.Atom 0#usize)
def manyFour : Slice intuit.formula.Node :=
  ((manyOne.setAtNat (1#usize).val (.Atom 0#usize)).setAtNat (2#usize).val (.Atom 0#usize)).setAtNat
    (3#usize).val (.Imp 1#usize 2#usize)
def manyFive : Slice intuit.formula.Node := manyFour.setAtNat (4#usize).val (.Atom 1#usize)
def oneRoot : alloc.vec.Vec Usize := ⟨[0#usize], by scalar_tac⟩
def twoRoots : alloc.vec.Vec Usize := ⟨[0#usize, 3#usize], by scalar_tac⟩

theorem slice_index_run {α : Type} (values : Slice α) (position : Usize) (value : α)
    (bound : position.val < values.val.length) (equal : values.val[position.val] = value) :
    Slice.index_usize values position = ok value := by
  obtain ⟨actual, run, actualValue⟩ := WP.spec_imp_exists (Slice.index_usize_spec values position bound)
  simpa only [actualValue, equal] using run

theorem push_run (before after : alloc.vec.Vec Usize) (root : Usize)
    (contents : after.val = before.val ++ [root]) (within : before.val.length < Usize.max) :
    alloc.vec.Vec.push before root = ok after := by
  obtain ⟨actual, run, actualValue⟩ := WP.spec_imp_exists (alloc.vec.Vec.push_spec before root within)
  have equal : actual = after := Subtype.ext (actualValue.trans contents.symm)
  simpa only [equal] using run

theorem many_required_actual :
    belle.interpretation.Subject.required_nodes (.Theorem manyTheorem) = ok 8#usize := by
  let hypotheses := alloc.vec.Vec.deref manyTheorem.hypotheses
  have length : Slice.len hypotheses = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [hypotheses, manyTheorem, alloc.vec.Vec.deref]
  have first : belle.interpretation.Subject.required_nodes_loop.body hypotheses 0#usize 0#usize =
      ok (.cont (1#usize, 1#usize)) := by
    rw [belle.interpretation.Subject.required_nodes_loop.body]
    simp only [length, show (0#usize : Usize) < 3#usize from by decide, ite_true,
      slice_index_run hypotheses 0#usize pSource (by decide)
        (by simp [hypotheses, manyTheorem, alloc.vec.Vec.deref]), bind_tc_ok,
      belle.formula.Formula.node_count, pSource, belle.formula.Formula.nodes,
      add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac)]
  have second : belle.interpretation.Subject.required_nodes_loop.body hypotheses 1#usize 1#usize =
      ok (.cont (4#usize, 2#usize)) := by
    rw [belle.interpretation.Subject.required_nodes_loop.body]
    simp only [length, show (1#usize : Usize) < 3#usize from by decide, ite_true,
      slice_index_run hypotheses 1#usize repeatedSource (by decide)
        (by simp [hypotheses, manyTheorem, alloc.vec.Vec.deref]), bind_tc_ok,
      belle.formula.Formula.node_count, repeatedSource, belle.formula.Formula.nodes,
      add_run 1#usize 3#usize 4#usize (by scalar_tac) (by scalar_tac),
      add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac)]
  have third : belle.interpretation.Subject.required_nodes_loop.body hypotheses 4#usize 2#usize =
      ok (.cont (5#usize, 3#usize)) := by
    rw [belle.interpretation.Subject.required_nodes_loop.body]
    simp only [length, show (2#usize : Usize) < 3#usize from by decide, ite_true,
      slice_index_run hypotheses 2#usize qSource (by decide)
        (by simp [hypotheses, manyTheorem, alloc.vec.Vec.deref]), bind_tc_ok,
      belle.formula.Formula.node_count, qSource, belle.formula.Formula.nodes,
      add_run 4#usize 1#usize 5#usize (by scalar_tac) (by scalar_tac),
      add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac)]
  have done : belle.interpretation.Subject.required_nodes_loop.body hypotheses 5#usize 3#usize =
      ok (.done 5#usize) := by
    simp [belle.interpretation.Subject.required_nodes_loop.body, length]
  have counted : belle.interpretation.Subject.required_nodes_loop hypotheses 0#usize 0#usize = ok 5#usize := by
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [first]
    change belle.interpretation.Subject.required_nodes_loop hypotheses 1#usize 1#usize = ok 5#usize
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [second]
    change belle.interpretation.Subject.required_nodes_loop hypotheses 4#usize 2#usize = ok 5#usize
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [third]
    change belle.interpretation.Subject.required_nodes_loop hypotheses 5#usize 3#usize = ok 5#usize
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [done]
  rw [belle.interpretation.Subject.required_nodes]
  simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok]
  change (do
    let required ← belle.interpretation.Subject.required_nodes_loop hypotheses 0#usize 0#usize
    required + 3#usize) = ok 8#usize
  rw [counted]
  simp only [bind_tc_ok, add_run 5#usize 3#usize 8#usize (by scalar_tac) (by scalar_tac)]

theorem hypothesis_single_actual (hypotheses : Slice belle.formula.Formula)
    (source : belle.formula.Formula) (before after : Slice intuit.formula.Node)
    (initial final : belle.interpretation.Compiler) (roots newRoots : alloc.vec.Vec Usize)
    (start stop root : Usize)
    (difference : stop - start = ok 1#usize)
    (indexed : Slice.index_usize hypotheses start = ok source)
    (lowered : belle.formula.Formula.lower source (columns pText qText) before initial (.Hypothesis start) =
      ok (.Ok root, after, final))
    (pushed : alloc.vec.Vec.push roots root = ok newRoots) :
    belle.interpretation.lower_hypotheses hypotheses (columns pText qText) before initial roots start stop =
      ok (.Ok root, after, final, newRoots) := by
  rw [belle.interpretation.lower_hypotheses]
  simp only [difference, bind_tc_ok, ite_true, indexed, lowered, uncurry,
    belle.interpretation.record_hypothesis, pushed]

/-- The three ordered hypotheses split as one, then two, without sharing atom slots. -/
theorem many_hypotheses_actual :
    belle.interpretation.lower_hypotheses (alloc.vec.Vec.deref manyTheorem.hypotheses) (columns pText qText)
      manyPrefix ⟨0#usize, ⟨40#usize⟩⟩ (alloc.vec.Vec.with_capacity Usize 3#usize) 0#usize 3#usize =
      ok (.Ok 4#usize, manyFive, (⟨5#usize, ⟨30#usize⟩⟩ : belle.interpretation.Compiler), manyRoots) := by
  have firstSource := lower_p_actual manyPrefix (.Hypothesis 0#usize)
    0#usize 1#usize 40#usize 39#usize 38#usize (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  have secondSource := lower_repeated_actual manyOne (.Hypothesis 1#usize)
    1#usize 2#usize 3#usize 4#usize 38#usize 37#usize 36#usize 35#usize 34#usize 33#usize
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have thirdSource := lower_q_actual manyFour (.Hypothesis 2#usize)
    4#usize 5#usize 33#usize 32#usize 31#usize 30#usize (by decide) (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  have first := hypothesis_single_actual (alloc.vec.Vec.deref manyTheorem.hypotheses)
    pSource manyPrefix manyOne ⟨0#usize, ⟨40#usize⟩⟩ ⟨1#usize, ⟨38#usize⟩⟩
    (alloc.vec.Vec.with_capacity Usize 3#usize) oneRoot 0#usize 1#usize 0#usize
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (slice_index_run _ _ _ (by decide) (by simp [manyTheorem, alloc.vec.Vec.deref])) firstSource
    (push_run _ _ _ (by rfl) (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]; scalar_tac))
  have second := hypothesis_single_actual (alloc.vec.Vec.deref manyTheorem.hypotheses)
    repeatedSource manyOne manyFour ⟨1#usize, ⟨38#usize⟩⟩ ⟨4#usize, ⟨33#usize⟩⟩
    oneRoot twoRoots 1#usize 2#usize 3#usize
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (slice_index_run _ _ _ (by decide) (by simp [manyTheorem, alloc.vec.Vec.deref])) secondSource
    (push_run _ _ _ (by rfl) (by simp [oneRoot]; scalar_tac))
  have third := hypothesis_single_actual (alloc.vec.Vec.deref manyTheorem.hypotheses)
    qSource manyFour manyFive ⟨4#usize, ⟨33#usize⟩⟩ ⟨5#usize, ⟨30#usize⟩⟩
    twoRoots manyRoots 2#usize 3#usize 4#usize
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (slice_index_run _ _ _ (by decide) (by simp [manyTheorem, alloc.vec.Vec.deref])) thirdSource
    (push_run _ _ _ (by rfl) (by simp [twoRoots]; scalar_tac))
  rw [belle.interpretation.lower_hypotheses]
  simp only [sub_run 3#usize 0#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (3#usize : Usize) ≠ 1#usize from by decide, ite_false,
    div_run 3#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), first, uncurry,
    belle.interpretation.lowering_failed, belle.interpretation.lowering_status, Bool.false_eq_true]
  rw [belle.interpretation.lower_hypotheses]
  simp only [sub_run 3#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (2#usize : Usize) ≠ 1#usize from by decide, ite_false,
    div_run 2#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), second, uncurry,
    belle.interpretation.lowering_failed, belle.interpretation.lowering_status, Bool.false_eq_true, third]

theorem many_lower_actual :
    belle.interpretation.Subject.lower (.Theorem manyTheorem) (columns pText qText) manyPrefix
      ⟨0#usize, ⟨40#usize⟩⟩ (alloc.vec.Vec.with_capacity Usize 3#usize) =
      ok (.Ok 7#usize, manyNodes, (⟨8#usize, ⟨25#usize⟩⟩ : belle.interpretation.Compiler), manyRoots) := by
  have concluded := lower_repeated_actual manyFive .Conclusion
    5#usize 6#usize 7#usize 8#usize 30#usize 29#usize 28#usize 27#usize 26#usize 25#usize
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have length : Slice.len (alloc.vec.Vec.deref manyTheorem.hypotheses) = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [manyTheorem, alloc.vec.Vec.deref]
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref manyTheorem.hypotheses) = ok false := by
    simp [core.slice.Slice.is_empty, manyTheorem, alloc.vec.Vec.deref, Slice.length]
  rw [belle.interpretation.Subject.lower]
  simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok, nonempty, Bool.false_eq_true,
    ite_false, length, many_hypotheses_actual, uncurry, belle.interpretation.lowering_failed,
    belle.interpretation.lowering_status, belle.kernel.Theorem.impl.conclusion]
  change (do
    let (result, output, compiler) ← belle.formula.Formula.lower repeatedSource (columns pText qText)
      manyFive ⟨5#usize, ⟨30#usize⟩⟩ .Conclusion
    ok (result, output, compiler, manyRoots)) = _
  rw [concluded]
  rfl

theorem many_valid : Intuit.Formula.Valid 2 manyNodes := by
  intro index
  have bound : index.val < 8 := index.isLt
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 ∨
      index.val = 4 ∨ index.val = 5 ∨ index.val = 6 ∨ index.val = 7 := by omega
  rcases positions with zero | one | two | three | four | five | six | seven <;>
    simp [manyNodes, Intuit.Formula.NodeValid, *]

/-- The complete return retains all three roots, the shared P/Q vocabulary,
the eight occurrence slots, work 23, and the sentinel at storage index eight. -/
theorem many_interpret_actual :
    belle.interpretation.Subject.interpret (.Theorem manyTheorem) vocabulary manyStorage manyLimits =
      ok (.Ok manyOwner, manyAfter) := by
  have constructed : intuit.formula.Formula.new 2#usize manyNodes
      { manyLimits with work := 25#usize } = ok (.Ok ⟨2#usize, manyNodes⟩) := by
    apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by refine ⟨by decide, by decide, by decide, many_valid, by decide⟩⟩
  have length : Slice.len manyNodes = 8#usize := by
    apply UScalar.eq_of_val_eq
    simp [manyNodes]
  have finished := finish_actual (.Theorem manyTheorem) manyNodes manyRoots manyLimits
    7#usize 25#usize 15#usize 23#usize constructed
    (sub_run _ _ _ (by simp [manyLimits]) (by simp [manyLimits]))
    (by rw [length]; exact add_run _ _ _ (by scalar_tac) (by scalar_tac))
  exact interpret_actual manyTheorem manyStorage manyNodes manyLimits manyOwner
    8#usize 7#usize ⟨8#usize, ⟨25#usize⟩⟩ manyRoots many_required_actual
    (by decide) (by decide) (by decide) many_lower_actual finished

/-- Every occurrence has its own contiguous segment in the complete returned DAG. -/
theorem many_whole_postorder :
    Postorder manyOwner.formula.nodes 0 (.atom (0 : Fin 2)) 1 ∧
    Postorder manyOwner.formula.nodes 1 repeatedFormula 4 ∧
    Postorder manyOwner.formula.nodes 4 (.atom (1 : Fin 2)) 5 ∧
    Postorder manyOwner.formula.nodes 5 repeatedFormula 8 := by
  refine ⟨.atom 0#usize (by decide) (by rfl), ?_, .atom 1#usize (by decide) (by rfl), ?_⟩
  · exact .implication (.atom 0#usize (by decide) (by rfl)) (.atom 0#usize (by decide) (by rfl))
      1#usize 2#usize (by decide) (by decide) (by rfl)
  · exact .implication (.atom 0#usize (by decide) (by rfl)) (.atom 0#usize (by decide) (by rfl))
      5#usize 6#usize (by decide) (by decide) (by rfl)

theorem many_exact_fields :
    manyOwner.subject = .Theorem manyTheorem ∧ manyOwner.vocabulary = vocabulary ∧
    manyOwner.formula.nodes = manyNodes ∧ manyOwner.roots.val = [0#usize, 3#usize, 4#usize] ∧
    manyOwner.work.val = 23 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  simp [manyOwner]

theorem preserved_sentinels :
    productionAfter.val[3]? = productionStorage.val[3]? ∧
    manyAfter.val[8]? = manyStorage.val[8]? ∧
    atomicAfter.val[1]? = atomicStorage.val[1]? := by
  exact ⟨rfl, rfl, rfl⟩

def shortStorage : Slice intuit.formula.Node :=
  ⟨[.Bottom, .Top, .Top, .Top, .Top, .Top, .Bottom], by scalar_tac⟩

/-- Storage refusal reports the complete aggregate requirement and preserves storage. -/
theorem many_storage_refusal_actual :
    belle.interpretation.Subject.interpret (.Theorem manyTheorem) vocabulary shortStorage manyLimits =
      ok (.Err (.Refused (.Storage 8#usize 7#usize)), shortStorage) := by
  have length : Slice.len shortStorage = 7#usize := by
    apply UScalar.eq_of_val_eq
    simp [shortStorage]
  rw [belle.interpretation.Subject.interpret]
  simp only [vocabulary, columnVocabulary, columns_length, manyLimits, belle.interpretation.bound,
    show ¬(2#usize : Usize) > 2#usize from by decide, show ¬(8#usize : Usize) > 255#usize from by decide,
    show (7#usize : Usize) < 8#usize from by decide, ite_false, ite_true, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, many_required_actual, length,
    core.convert.IntoFrom.into, belle.interpretation.Error.Insts.CoreConvertFromRefusal.from]

/-- Work exhaustion in the first hypothesis stops both the remaining hypotheses
and the conclusion; the full caller-owned storage is preserved. -/
theorem many_work_refusal_actual :
    belle.interpretation.Subject.interpret (.Theorem manyTheorem) vocabulary manyStorage
      { manyLimits with work := 0#usize } =
      ok (.Err (.Refused (.Budget .Work)), manyStorage) := by
  let initial : belle.interpretation.Compiler := ⟨0#usize, ⟨0#usize⟩⟩
  let roots := alloc.vec.Vec.with_capacity Usize 3#usize
  have failed : belle.formula.Formula.lower pSource (columns pText qText) manyPrefix initial (.Hypothesis 0#usize) =
      ok (.Err (.Refused (.Budget .Work)), manyPrefix, initial) := by
    rw [belle.formula.Formula.lower]
    simp [initial, belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
      core.convert.IntoFrom.into, belle.interpretation.Error.Insts.CoreConvertFromRefusal.from]
  have first : belle.interpretation.lower_hypotheses (alloc.vec.Vec.deref manyTheorem.hypotheses)
      (columns pText qText) manyPrefix initial roots 0#usize 1#usize =
      ok (.Err (.Refused (.Budget .Work)), manyPrefix, initial, roots) := by
    rw [belle.interpretation.lower_hypotheses]
    simp only [sub_run 1#usize 0#usize 1#usize (by scalar_tac) (by scalar_tac), bind_tc_ok, ite_true,
      slice_index_run (alloc.vec.Vec.deref manyTheorem.hypotheses) 0#usize pSource (by decide)
        (by simp [manyTheorem, alloc.vec.Vec.deref]), failed, uncurry, belle.interpretation.record_hypothesis]
  have hypotheses : belle.interpretation.lower_hypotheses (alloc.vec.Vec.deref manyTheorem.hypotheses)
      (columns pText qText) manyPrefix initial roots 0#usize 3#usize =
      ok (.Err (.Refused (.Budget .Work)), manyPrefix, initial, roots) := by
    rw [belle.interpretation.lower_hypotheses]
    simp only [sub_run 3#usize 0#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
      show (3#usize : Usize) ≠ 1#usize from by decide, ite_false,
      div_run 3#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
      add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), first, uncurry,
      belle.interpretation.lowering_failed, belle.interpretation.lowering_status, ite_true]
  have length : Slice.len (alloc.vec.Vec.deref manyTheorem.hypotheses) = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [manyTheorem, alloc.vec.Vec.deref]
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref manyTheorem.hypotheses) = ok false := by
    simp [core.slice.Slice.is_empty, manyTheorem, alloc.vec.Vec.deref, Slice.length]
  have lowered : belle.interpretation.Subject.lower (.Theorem manyTheorem) (columns pText qText)
      manyPrefix initial roots = ok (.Err (.Refused (.Budget .Work)), manyPrefix, initial, roots) := by
    rw [belle.interpretation.Subject.lower]
    simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok, nonempty, Bool.false_eq_true,
      ite_false, length, hypotheses, uncurry, belle.interpretation.lowering_failed,
      belle.interpretation.lowering_status, ite_true]
  have storageLength : Slice.len manyStorage = 9#usize := by
    apply UScalar.eq_of_val_eq
    simp [manyStorage]
  rw [belle.interpretation.Subject.interpret]
  simp only [vocabulary, columnVocabulary, columns_length, manyLimits, belle.interpretation.bound,
    show ¬(2#usize : Usize) > 2#usize from by decide, show ¬(8#usize : Usize) > 255#usize from by decide,
    show ¬(9#usize : Usize) < 8#usize from by decide, ite_false, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, many_required_actual, storageLength]
  rw [borrow_prefix_exact manyStorage 8#usize (by decide)]
  simp only [bind_tc_ok, uncurry, belle.kernel.Theorem.impl.hypotheses, length]
  change (do
    let (result, output, compiler, roots) ← belle.interpretation.Subject.lower (.Theorem manyTheorem)
      (columns pText qText) manyPrefix initial roots
    let finished ← belle.interpretation.finish_lowering result (.Theorem manyTheorem)
      { names := columns pText qText, work := 0#usize } output roots
      { manyLimits with work := 0#usize } compiler.budget.remaining
    ok (finished, manyStorage.setSlice! 0 output.val)) = _
  rw [lowered]
  simp only [bind_tc_ok, belle.interpretation.finish_lowering,
    belle.interpretation.lowering_failed, belle.interpretation.lowering_status, ite_true,
    belle.interpretation.into_lowering_error, core.result.Result.err, core.option.Option.unwrap]
  rfl

theorem p_admitted : Admitted pSource := by
  simp only [Admitted, pSource, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .atom "P"

theorem q_admitted : Admitted qSource := by
  simp only [Admitted, qSource, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .atom "Q"

theorem p_resolved :
    Resolved _root_.Belle.NamedFormula.Primitives.deref (columns pText qText)
      (decoded pSource) (.atom (0 : Fin 2)) 2 := by
  simp only [pSource, decoded_atom]
  exact Resolved.atom (names := columns pText qText) "P" (0 : Fin 2) (by simpa [columns] using p_occurrence)

theorem q_resolved :
    Resolved _root_.Belle.NamedFormula.Primitives.deref (columns pText qText)
      (decoded qSource) (.atom (1 : Fin 2)) 3 := by
  simp only [qSource, decoded_atom]
  exact Resolved.atom (names := columns pText qText) "Q" (1 : Fin 2) (by simpa [columns] using q_occurrence)

theorem repeated_resolved :
    Resolved _root_.Belle.NamedFormula.Primitives.deref (columns pText qText)
      (decoded repeatedSource) repeatedFormula 5 := by
  have resolved := columns_resolved pText qText p_occurrence q_occurrence repeatedFormula
  rw [← source_names] at resolved
  exact resolved

theorem many_resolved :
    ResolvedFormulas _root_.Belle.NamedFormula.Primitives.deref vocabulary.names manyTheorem.hypotheses.val
      [.atom (0 : Fin 2), repeatedFormula, .atom (1 : Fin 2)] :=
  .cons ⟨p_admitted, 2, p_resolved⟩
    (.cons ⟨repeated_admitted, 5, repeated_resolved⟩ (.cons ⟨q_admitted, 3, q_resolved⟩ .nil))

/-- The complete empty return instantiates the theorem-subject correspondence. -/
theorem empty_packet :
    TheoremInterpretation emptyTheorem vocabulary productionStorage productionAfter productionLimits
      [] repeatedFormula emptyOwner :=
  interpret_theorem_returned emptyTheorem vocabulary productionStorage productionAfter productionLimits
    [] repeatedFormula 5 emptyOwner (columns_unique pText qText vocabulary_distinct) .nil
    repeated_admitted repeated_resolved empty_interpret_actual

/-- Hypothesis meanings and their exact cumulative roots follow from the full return. -/
theorem many_packet :
    TheoremInterpretation manyTheorem vocabulary manyStorage manyAfter manyLimits
      [.atom (0 : Fin 2), repeatedFormula, .atom (1 : Fin 2)] repeatedFormula manyOwner :=
  interpret_theorem_returned manyTheorem vocabulary manyStorage manyAfter manyLimits
    [.atom (0 : Fin 2), repeatedFormula, .atom (1 : Fin 2)] repeatedFormula 5 manyOwner
    (columns_unique pText qText vocabulary_distinct) many_resolved
    repeated_admitted repeated_resolved many_interpret_actual

/-- An arbitrary atomic generated record receives faithful interpretation;
this packet supplies no kernel provenance. -/
theorem atomic_packet :
    TheoremInterpretation atomicTheorem vocabulary atomicStorage atomicAfter productionLimits
      [] (.atom (0 : Fin 2)) atomicOwner :=
  interpret_theorem_returned atomicTheorem vocabulary atomicStorage atomicAfter productionLimits
    [] (.atom (0 : Fin 2)) 2 atomicOwner (columns_unique pText qText vocabulary_distinct) .nil
    p_admitted p_resolved atomic_interpret_actual

end Minerva.Verification.Belle.NamedFormula.TheoremExamples

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.sub_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.sub_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.add_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.add_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.div_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.div_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.columns_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.columns_length

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_required

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.lower_p_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.lower_p_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.lower_repeated_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.lower_repeated_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_lower_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_lower_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_finish_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_finish_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_interpret_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_interpret_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.finish_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.finish_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.interpret_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.interpret_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_valid

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_lower_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_lower_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_interpret_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_interpret_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_conclusion_unforced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_conclusion_unforced

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_success_unforced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_success_unforced

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.lookup_q_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.lookup_q_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.lower_q_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.lower_q_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.slice_index_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.slice_index_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.push_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.push_run

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_required_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_required_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.hypothesis_single_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.hypothesis_single_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_hypotheses_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_hypotheses_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_lower_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_lower_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_valid

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_interpret_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_interpret_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_whole_postorder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_whole_postorder

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_exact_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_exact_fields

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.preserved_sentinels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.preserved_sentinels

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_storage_refusal_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_storage_refusal_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_work_refusal_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_work_refusal_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.p_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.p_admitted

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.q_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.q_admitted

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.p_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.p_resolved

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.q_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.q_resolved

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.repeated_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.repeated_resolved

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_resolved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_resolved

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.empty_packet

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.many_packet

/-- info: 'Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TheoremExamples.atomic_packet
