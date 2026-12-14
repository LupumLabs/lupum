import Minerva.Verification.Belle.Observer

/-! Concrete successful returns keep repeated atoms, prior roots, and the tail. -/

namespace Minerva.Verification.Belle.NamedFormula.Examples

open Aeneas Aeneas.Std Result
open belle_named_formula

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

def pText : Str := ⟨[80#u8], by scalar_tac⟩
def qText : Str := ⟨[81#u8], by scalar_tac⟩

/-- A concrete interpretation of the two foreign effects for these examples. -/
instance examplePrimitives : _root_.Belle.NamedFormula.Primitives where
  deref text := if text = "P" then ok pText else if text = "Q" then ok qText else fail .panic
  fromStr text := if text = pText then ok "P" else ok "Q"

def pSource : belle.formula.Formula := .mk (.Atom "P") 1#usize 1#usize

def repeatedSource : belle.formula.Formula :=
  .mk (.Implication pSource pSource) 3#usize 2#usize

def repeatedFormula : Minerva.Issy.Formula (Fin 2) := .imp (.atom 0) (.atom 0)

def prefixStorage : Slice intuit.formula.Node :=
  ⟨[.Atom 1#usize, .Top, .Top, .Top, .Bottom], by scalar_tac⟩

def prefixOutput : Slice intuit.formula.Node :=
  ⟨[.Atom 1#usize, .Atom 0#usize, .Atom 0#usize, .Imp 1#usize 2#usize, .Bottom], by scalar_tac⟩

def prefixInitial : belle.interpretation.Compiler :=
  ⟨1#usize, ⟨20#usize⟩⟩

def prefixFinal : belle.interpretation.Compiler :=
  ⟨4#usize, ⟨15#usize⟩⟩

theorem repeated_admitted : Admitted repeatedSource := by
  simp only [Admitted, repeatedSource, pSource, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .implication (.atom "P") (.atom "P") (by decide) (by decide) (by decide) (by decide)

theorem source_names : decoded repeatedSource = namedColumns repeatedFormula := by
  simp [repeatedSource, pSource, decoded_implication, decoded_atom, namedColumns,
    repeatedFormula, Minerva.Issy.Formula.substitute, columnName]

theorem p_occurrence : _root_.Belle.NamedFormula.Primitives.deref "P" = ok pText := by
  rfl

theorem q_occurrence : _root_.Belle.NamedFormula.Primitives.deref "Q" = ok qText := by
  rfl

theorem vocabulary_distinct : pText ≠ qText := by decide

theorem prior_valid : PrefixValid 2 prefixStorage 1 := by
  refine ⟨by decide, ?_⟩
  intro index
  have bound : index.val < 1 := index.isLt
  have zero : index.val = 0 := by omega
  simp [nodePrefix, prefixStorage, Intuit.Formula.NodeValid]

private theorem sub_run (left right result : Usize)
    (ordered : right.val ≤ left.val) (value : result.val = left.val - right.val) :
    left - right = ok result := by
  obtain ⟨actual, run, computed, _⟩ := WP.spec_imp_exists (Usize.sub_spec ordered)
  have equal : actual = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [equal] using run

private theorem add_run (left right result : Usize)
    (bounded : left.val + right.val ≤ Usize.max) (value : result.val = left.val + right.val) :
    left + right = ok result := by
  obtain ⟨actual, run, computed⟩ := WP.spec_imp_exists (Usize.add_spec bounded)
  have equal : actual = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [equal] using run

private theorem div_run (left right result : Usize)
    (nonzero : right.val ≠ 0) (value : result.val = left.val / right.val) :
    left / right = ok result := by
  obtain ⟨actual, run, computed⟩ := WP.spec_imp_exists (Usize.div_spec left nonzero)
  have equal : actual = result := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [equal] using run

theorem lookup_p_actual (remaining rest : Usize) (positive : remaining ≠ 0#usize)
    (charged : remaining - 1#usize = ok rest) :
    belle.interpretation.atom_position (columns pText qText) pText 0#usize 2#usize remaining =
      ok (.Found 0#usize, rest) := by
  have differenceTwo := sub_run 2#usize 0#usize 2#usize (by scalar_tac) (by scalar_tac)
  have differenceOne := sub_run 1#usize 0#usize 1#usize (by scalar_tac) (by scalar_tac)
  have half := div_run 2#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac)
  have middle := add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac)
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 2#usize from by decide, ite_false,
    differenceTwo, bind_tc_ok, show (2#usize : Usize) ≠ 1#usize from by decide, half, middle]
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 1#usize from by decide, ite_false,
    differenceOne, bind_tc_ok, ite_true, positive]
  have matched : belle.interpretation.atom_matches (columns pText qText) pText 0#usize = ok true := by
    simpa [columns] using atom_matches_run (columns pText qText) pText 0#usize (by decide)
  rw [matched]
  simp only [bind_tc_ok, belle.interpretation.atom_match_result, ite_true, charged]
  rfl

private theorem lower_p_actual (before : Slice intuit.formula.Node) (written next budget spent looked : Usize)
    (capacity : written.val < before.val.length) (positive : budget ≠ 0#usize) (available : spent ≠ 0#usize)
    (spentRun : budget - 1#usize = ok spent) (lookupRun : spent - 1#usize = ok looked)
    (nextRun : written + 1#usize = ok next) :
    belle.formula.Formula.lower pSource (columns pText qText) before
      ⟨written, ⟨budget⟩⟩ .Conclusion =
      ok (.Ok written, before.setAtNat written.val (.Atom 0#usize), (⟨next, ⟨looked⟩⟩ : belle.interpretation.Compiler)) := by
  rw [belle.formula.Formula.lower]
  simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
    positive, ite_false, spentRun, bind_tc_ok, uncurry, pSource, belle.formula.Formula.node,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, p_occurrence]
  have length : Slice.len (columns pText qText) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [columns]
  simp only [belle.interpretation.Compiler.atom, length,
    lookup_p_actual spent looked available lookupRun, bind_tc_ok, uncurry]
  simp only [belle.interpretation.Compiler.emit, Intuit.slice_update before written (.Atom 0#usize) capacity,
    nextRun, bind_tc_ok, uncurry]

/-- Both P occurrences are emitted; the implication points to distinct roots. -/
theorem prefix_lower_actual :
    belle.formula.Formula.lower repeatedSource (columns pText qText) prefixStorage prefixInitial .Conclusion =
      ok (.Ok 3#usize, prefixOutput, prefixFinal) := by
  have spendInitial : belle.interpretation.Compiler.spend prefixInitial =
      ok (.Ok (), (⟨1#usize, ⟨19#usize⟩⟩ : belle.interpretation.Compiler)) := by
    simp [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend, prefixInitial,
      sub_run 20#usize 1#usize 19#usize (by scalar_tac) (by scalar_tac)]
  have left := lower_p_actual prefixStorage 1#usize 2#usize 19#usize 18#usize 17#usize
    (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  have right := lower_p_actual (prefixStorage.setAtNat (1#usize).val (.Atom 0#usize)) 2#usize 3#usize 17#usize 16#usize 15#usize
    (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  rw [belle.formula.Formula.lower, spendInitial]
  simp only [bind_tc_ok, uncurry, repeatedSource, belle.formula.Formula.node]
  rw [left]
  simp only [bind_tc_ok, uncurry]
  rw [right]
  simp only [bind_tc_ok, uncurry]
  simp only [belle.interpretation.Compiler.emit,
    Intuit.slice_update ((prefixStorage.setAtNat (1#usize).val (.Atom 0#usize)).setAtNat (2#usize).val (.Atom 0#usize))
      3#usize (intuit.formula.Node.Imp 1#usize 2#usize) (by decide),
    add_run 3#usize 1#usize 4#usize (by scalar_tac) (by scalar_tac), bind_tc_ok, uncurry]
  rfl


theorem prefix_lowered :
    Lowered 2 prefixStorage prefixOutput prefixInitial prefixFinal 3#usize 3 5 repeatedFormula := by
  have resolved := columns_resolved pText qText p_occurrence q_occurrence repeatedFormula
  rw [← source_names] at resolved
  exact lower_returned repeatedSource (columns pText qText) repeatedFormula 5
    prefixStorage prefixOutput prefixInitial prefixFinal 3#usize .Conclusion
    (columns_unique pText qText vocabulary_distinct) repeated_admitted resolved prior_valid
    (by decide) prefix_lower_actual

theorem prefix_postorder : Postorder prefixOutput 1 repeatedFormula 4 :=
  prefix_lowered.layout

/-- The earlier root's meaning and the actual storage outside the append survive. -/
theorem prefix_preserved :
    meaning prefix_lowered.valid ⟨0, by decide⟩ = meaning prior_valid ⟨0, by decide⟩ ∧
    prefixOutput.val[0]? = prefixStorage.val[0]? ∧
    prefixOutput.val[4]? = prefixStorage.val[4]? := by
  exact ⟨lower_preserves_prior prior_valid prefix_lowered ⟨0, by decide⟩,
    prefix_lowered.outside.2 0 (Or.inl (by decide)),
    prefix_lowered.outside.2 4 (Or.inr (by decide))⟩

def missingOccurrence : Slice intuit.formula.Node :=
  ⟨[.Atom 1#usize, .Atom 0#usize, .Top, .Imp 1#usize 1#usize, .Bottom], by scalar_tac⟩

def sharedOperand : Slice intuit.formula.Node :=
  ⟨[.Atom 1#usize, .Atom 0#usize, .Atom 0#usize, .Imp 1#usize 1#usize, .Bottom], by scalar_tac⟩

/-- Equal root meaning does not permit dropping the second source occurrence. -/
theorem missing_occurrence_rejected : ¬Postorder missingOccurrence 1 repeatedFormula 4 := by
  intro layout
  cases layout with
  | implication left right leftRoot rightRoot leftIndex rightIndex stored =>
    cases left
    cases right with
    | atom actual positionEqual stored => simp [missingOccurrence] at stored

/-- Even with both atom slots, the second operand must be the second root. -/
theorem shared_operand_rejected : ¬Postorder sharedOperand 1 repeatedFormula 4 := by
  intro layout
  cases layout with
  | implication left right leftRoot rightRoot leftIndex rightIndex stored =>
    cases left
    cases right
    simp [sharedOperand] at stored
    rcases stored with ⟨leftEqual, rightEqual⟩
    subst leftRoot rightRoot
    scalar_tac


def productionStorage : Slice intuit.formula.Node :=
  ⟨[.Top, .Top, .Top, .Bottom], by scalar_tac⟩

def productionNodes : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Atom 0#usize, .Imp 0#usize 1#usize], by scalar_tac⟩

def productionAfter : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Atom 0#usize, .Imp 0#usize 1#usize, .Bottom], by scalar_tac⟩

def productionLimits : intuit.error.Limits :=
  ⟨8#usize, 2#usize, 255#usize, 64#usize, 20#usize⟩

def productionOwner : belle.interpretation.Interpretation :=
  ⟨.Formula repeatedSource, columnVocabulary pText qText 0#usize,
    ⟨2#usize, productionNodes⟩, alloc.vec.Vec.with_capacity Usize 0#usize, 8#usize⟩

private theorem production_lower_actual :
    belle.formula.Formula.lower repeatedSource (columns pText qText)
      (nodePrefix productionStorage (3#usize).val) ⟨0#usize, ⟨20#usize⟩⟩ .Conclusion =
      ok (.Ok 2#usize, productionNodes, (⟨3#usize, ⟨15#usize⟩⟩ : belle.interpretation.Compiler)) := by
  have spendInitial : belle.interpretation.Compiler.spend ⟨0#usize, ⟨20#usize⟩⟩ =
      ok (.Ok (), (⟨0#usize, ⟨19#usize⟩⟩ : belle.interpretation.Compiler)) := by
    simp [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
      sub_run 20#usize 1#usize 19#usize (by scalar_tac) (by scalar_tac)]
  have left := lower_p_actual (nodePrefix productionStorage (3#usize).val) 0#usize 1#usize 19#usize 18#usize 17#usize
    (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  have right := lower_p_actual ((nodePrefix productionStorage (3#usize).val).setAtNat (0#usize).val (.Atom 0#usize))
    1#usize 2#usize 17#usize 16#usize 15#usize
    (by decide) (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (add_run _ _ _ (by scalar_tac) (by scalar_tac))
  rw [belle.formula.Formula.lower, spendInitial]
  simp only [bind_tc_ok, uncurry, repeatedSource, belle.formula.Formula.node]
  rw [left]
  simp only [bind_tc_ok, uncurry]
  rw [right]
  simp only [bind_tc_ok, uncurry]
  simp only [belle.interpretation.Compiler.emit,
    Intuit.slice_update (((nodePrefix productionStorage (3#usize).val).setAtNat (0#usize).val (.Atom 0#usize)).setAtNat
      (1#usize).val (.Atom 0#usize)) 2#usize (intuit.formula.Node.Imp 0#usize 1#usize) (by decide),
    add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok, uncurry]
  rfl

private theorem production_valid : Intuit.Formula.Valid 2 productionNodes := by
  intro index
  have bound : index.val < 3 := index.isLt
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases positions with zero | one | two <;>
    simp [productionNodes, Intuit.Formula.NodeValid, *]

private theorem columns_length : Slice.len (columns pText qText) = 2#usize := by
  apply UScalar.eq_of_val_eq
  simp [columns]

private theorem production_finish_actual :
    belle.interpretation.finish_lowering (.Ok 2#usize) (.Formula repeatedSource)
      (columnVocabulary pText qText 0#usize) productionNodes (alloc.vec.Vec.with_capacity Usize 0#usize)
      productionLimits 15#usize = ok (.Ok productionOwner) := by
  have constructed : intuit.formula.Formula.new 2#usize productionNodes
      { productionLimits with work := 15#usize } = ok (.Ok ⟨2#usize, productionNodes⟩) := by
    apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by
      refine ⟨by decide, by decide, by decide, production_valid, by decide⟩⟩
  have nodeLength : Slice.len productionNodes = 3#usize := by
    apply UScalar.eq_of_val_eq
    simp [productionNodes]
  rw [belle.interpretation.finish_lowering]
  simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
    bind_tc_ok, Bool.false_eq_true, ite_false, columnVocabulary, columns_length]
  rw [constructed]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, productionLimits, nodeLength,
    sub_run 20#usize 15#usize 5#usize (by scalar_tac) (by scalar_tac),
    add_run 5#usize 3#usize 8#usize (by scalar_tac) (by scalar_tac)]
  rfl

/-- A complete generated production return, including the retained owner and tail. -/
theorem production_interpret_actual :
    belle.interpretation.Subject.interpret (.Formula repeatedSource) (columnVocabulary pText qText 0#usize)
      productionStorage productionLimits = ok (.Ok productionOwner, productionAfter) := by
  have required : belle.interpretation.Subject.required_nodes (.Formula repeatedSource) = ok 3#usize := rfl
  have storageLength : Slice.len productionStorage = 4#usize := by
    apply UScalar.eq_of_val_eq
    simp [productionStorage]
  rw [belle.interpretation.Subject.interpret]
  simp only [columnVocabulary, columns_length, productionLimits, belle.interpretation.bound,
    show ¬(2#usize : Usize) > 2#usize from by decide, show ¬(3#usize : Usize) > 255#usize from by decide,
    show ¬(4#usize : Usize) < 3#usize from by decide, ite_false, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, required, storageLength]
  rw [borrow_prefix_exact productionStorage 3#usize (by decide)]
  simp only [bind_tc_ok, uncurry, belle.interpretation.Subject.lower, production_lower_actual]
  have finished := production_finish_actual
  simp only [columnVocabulary, productionLimits] at finished
  rw [finished]
  simp only [bind_tc_ok]
  rfl

/-- The existing observer contact follows from that complete successful return. -/
theorem production_contact :
    Minerva.Verification.Issy.SharedBoundsNativeObservation.CanonicalFormulaContact productionOwner.formula.nodes
      (Minerva.Integration.IssyIntuit.embed repeatedFormula) :=
  columns_formula_contact repeatedSource pText qText 0#usize productionStorage productionAfter productionLimits
    repeatedFormula productionOwner vocabulary_distinct repeated_admitted source_names p_occurrence q_occurrence
    production_interpret_actual

theorem production_packet :
    FormulaInterpretation repeatedSource (columnVocabulary pText qText 0#usize) productionStorage productionAfter
      repeatedFormula 5 productionOwner :=
  columns_interpret_returned repeatedSource pText qText 0#usize productionStorage productionAfter productionLimits
    repeatedFormula productionOwner vocabulary_distinct repeated_admitted source_names p_occurrence q_occurrence
    production_interpret_actual

end Minerva.Verification.Belle.NamedFormula.Examples

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.lookup_p_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.lookup_p_actual
/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.prefix_lower_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.prefix_lower_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.repeated_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.repeated_admitted

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.source_names' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.source_names

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.p_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.p_occurrence

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.q_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.q_occurrence

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.vocabulary_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.vocabulary_distinct

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.prior_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.prior_valid

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.prefix_lowered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.prefix_lowered

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.prefix_postorder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.prefix_postorder

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.prefix_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.prefix_preserved

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.missing_occurrence_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.missing_occurrence_rejected

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.shared_operand_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.shared_operand_rejected

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.production_interpret_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.production_interpret_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.production_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.production_contact

/-- info: 'Minerva.Verification.Belle.NamedFormula.Examples.production_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.Examples.production_packet
