import Minerva.Verification.Belle.TheoremExamples
import Minerva.Verification.Belle.TheoremSemantics
import Minerva.Verification.Belle.KernelTransport
import Minerva.Verification.Belle.KernelHistory

/-! The public implication-chain workflow has ordered context `[Q → R, P → Q]`.
The explicit generated record below is independently useful for interpretation;
kernel provenance is established separately by captured rule-return histories.
Foreign effects, native compilation and borrow-translation adequacy remain
explicit boundaries. -/

namespace Minerva.Verification.Belle.NamedFormula.KernelExamples

open Aeneas Aeneas.Std Result
open belle_named_formula
open TheoremExamples (sub_run add_run div_run slice_index_run)

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

universe u

def pText : Str := Examples.pText
def qText : Str := Examples.qText
def rText : Str := ⟨[82#u8], by scalar_tac⟩

/-- These examples interpret precisely the three successful foreign atom calls. -/
local instance chainPrimitives : _root_.Belle.NamedFormula.Primitives where
  deref text :=
    if text = "P" then ok pText else if text = "Q" then ok qText
    else if text = "R" then ok rText else fail .panic
  fromStr text := if text = pText then ok "P" else if text = qText then ok "Q" else ok "R"

def names : Slice Str := ⟨[pText, qText, rText], by scalar_tac⟩
def vocabulary : belle.interpretation.Vocabulary := ⟨names, 0#usize⟩

def p : belle.formula.Formula := .mk (.Atom "P") 1#usize 1#usize
def q : belle.formula.Formula := .mk (.Atom "Q") 1#usize 1#usize
def r : belle.formula.Formula := .mk (.Atom "R") 1#usize 1#usize
def pToQ : belle.formula.Formula := .mk (.Implication p q) 3#usize 2#usize
def qToR : belle.formula.Formula := .mk (.Implication q r) 3#usize 2#usize
def pToR : belle.formula.Formula := .mk (.Implication p r) 3#usize 2#usize

/-- The ordered record is not itself evidence of native construction. -/
def chain : belle.kernel.Theorem := ⟨⟨[qToR, pToQ], by scalar_tac⟩, pToR⟩

def targets : List (Minerva.Issy.Formula (Fin 3)) :=
  [.imp (.atom 1) (.atom 2), .imp (.atom 0) (.atom 1)]
def conclusion : Minerva.Issy.Formula (Fin 3) := .imp (.atom 0) (.atom 2)

def storage : Slice intuit.formula.Node :=
  ⟨List.replicate 11 .Bottom, by scalar_tac⟩
def nodes : Slice intuit.formula.Node :=
  ⟨[.Atom 1#usize, .Atom 2#usize, .Imp 0#usize 1#usize,
    .Atom 0#usize, .Atom 1#usize, .Imp 3#usize 4#usize,
    .Atom 0#usize, .Atom 2#usize, .Imp 6#usize 7#usize], by scalar_tac⟩
def after : Slice intuit.formula.Node :=
  ⟨nodes.val ++ [.Bottom, .Bottom], by
    simp only [List.length_append, nodes, List.length_cons, List.length_nil]
    scalar_tac⟩
def roots : alloc.vec.Vec Usize := ⟨[2#usize, 5#usize], by scalar_tac⟩
def limits : intuit.error.Limits := ⟨2#usize, 3#usize, 9#usize, 18#usize, 30#usize⟩
def owner : belle.interpretation.Interpretation :=
  ⟨.Theorem chain, vocabulary, ⟨3#usize, nodes⟩, roots, 30#usize⟩

private theorem names_length : Slice.len names = 3#usize := by
  apply UScalar.eq_of_val_eq
  simp [names]

private theorem lookup_one (text : Str) (matched : Bool) (start stop remaining rest : Usize)
    (different : start ≠ stop) (difference : stop - start = ok 1#usize)
    (matchRun : belle.interpretation.atom_matches names text start = ok matched)
    (positive : remaining ≠ 0#usize)
    (charged : remaining - 1#usize = ok rest) :
    belle.interpretation.atom_position names text start stop remaining =
      ok ((if matched then .Found start else .Unknown), rest) := by
  rw [belle.interpretation.atom_position]
  simp only [different, ite_false, difference, bind_tc_ok, ite_true, positive,
    matchRun, belle.interpretation.atom_match_result, charged]
  cases matched <;> rfl

private theorem lookup_p (remaining rest : Usize) (positive : remaining ≠ 0#usize)
    (charged : remaining - 1#usize = ok rest) :
    belle.interpretation.atom_position names pText 0#usize 3#usize remaining = ok (.Found 0#usize, rest) := by
  have first := lookup_one pText true 0#usize 1#usize remaining rest (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (by simpa [names] using atom_matches_run names pText 0#usize (by decide)) positive charged
  simp only [ite_true] at first
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 3#usize from by decide, ite_false,
    sub_run 3#usize 0#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (3#usize : Usize) ≠ 1#usize from by decide,
    div_run 3#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), first, uncurry]

private theorem lookup_q (remaining firstRest rest : Usize)
    (positive : remaining ≠ 0#usize) (available : firstRest ≠ 0#usize)
    (firstCharge : remaining - 1#usize = ok firstRest) (charged : firstRest - 1#usize = ok rest) :
    belle.interpretation.atom_position names qText 0#usize 3#usize remaining = ok (.Found 1#usize, rest) := by
  have first := lookup_one qText false 0#usize 1#usize remaining firstRest (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (by simpa [names, show qText ≠ pText from by decide] using atom_matches_run names qText 0#usize (by decide))
    positive firstCharge
  have second := lookup_one qText true 1#usize 2#usize firstRest rest (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (by simpa [names] using atom_matches_run names qText 1#usize (by decide)) available charged
  simp only [Bool.false_eq_true, ite_false] at first
  simp only [ite_true] at second
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 3#usize from by decide, ite_false,
    sub_run 3#usize 0#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (3#usize : Usize) ≠ 1#usize from by decide,
    div_run 3#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), first, uncurry]
  rw [belle.interpretation.atom_position]
  simp only [show (1#usize : Usize) ≠ 3#usize from by decide, ite_false,
    sub_run 3#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (2#usize : Usize) ≠ 1#usize from by decide,
    div_run 2#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), second, uncurry]

private theorem lookup_r (remaining firstRest secondRest rest : Usize)
    (positive : remaining ≠ 0#usize) (available : firstRest ≠ 0#usize) (lastAvailable : secondRest ≠ 0#usize)
    (firstCharge : remaining - 1#usize = ok firstRest) (secondCharge : firstRest - 1#usize = ok secondRest)
    (charged : secondRest - 1#usize = ok rest) :
    belle.interpretation.atom_position names rText 0#usize 3#usize remaining = ok (.Found 2#usize, rest) := by
  have first := lookup_one rText false 0#usize 1#usize remaining firstRest (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (by simpa [names, show rText ≠ pText from by decide] using atom_matches_run names rText 0#usize (by decide))
    positive firstCharge
  have second := lookup_one rText false 1#usize 2#usize firstRest secondRest (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (by simpa [names, show rText ≠ qText from by decide] using atom_matches_run names rText 1#usize (by decide))
    available secondCharge
  have third := lookup_one rText true 2#usize 3#usize secondRest rest (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (by simpa [names] using atom_matches_run names rText 2#usize (by decide)) lastAvailable charged
  simp only [Bool.false_eq_true, ite_false] at first second
  simp only [ite_true] at third
  rw [belle.interpretation.atom_position]
  simp only [show (0#usize : Usize) ≠ 3#usize from by decide, ite_false,
    sub_run 3#usize 0#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (3#usize : Usize) ≠ 1#usize from by decide,
    div_run 3#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), first, uncurry]
  rw [belle.interpretation.atom_position]
  simp only [show (1#usize : Usize) ≠ 3#usize from by decide, ite_false,
    sub_run 3#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (2#usize : Usize) ≠ 1#usize from by decide,
    div_run 2#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), second, uncurry, third]

private theorem lower_atom (text : String) (atom : Str) (position : Usize)
    (before : Slice intuit.formula.Node) (role : belle.interpretation.Role)
    (written next budget spent rest : Usize)
    (capacity : written.val < before.val.length) (positive : budget ≠ 0#usize)
    (spentRun : budget - 1#usize = ok spent)
    (foreign : _root_.Belle.NamedFormula.Primitives.deref text = ok atom)
    (lookup : belle.interpretation.atom_position names atom 0#usize 3#usize spent = ok (.Found position, rest))
    (nextRun : written + 1#usize = ok next) :
    belle.formula.Formula.lower (.mk (.Atom text) 1#usize 1#usize) names before ⟨written, ⟨budget⟩⟩ role =
      ok (.Ok written, before.setAtNat written.val (.Atom position),
        (⟨next, ⟨rest⟩⟩ : belle.interpretation.Compiler)) := by
  rw [belle.formula.Formula.lower]
  simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
    positive, ite_false, spentRun, bind_tc_ok, uncurry, belle.formula.Formula.node,
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref, foreign,
    belle.interpretation.Compiler.atom, names_length, lookup,
    belle.interpretation.Compiler.emit, Intuit.slice_update before written (.Atom position) capacity,
    nextRun]

private def AtomLowering (source : belle.formula.Formula) (position cost : Usize) : Prop :=
  ∀ (before : Slice intuit.formula.Node) (role : belle.interpretation.Role)
    (written next budget remaining : Usize),
    written.val < before.val.length → next.val = written.val + 1 →
    budget.val = remaining.val + cost.val →
    belle.formula.Formula.lower source names before ⟨written, ⟨budget⟩⟩ role =
      ok (.Ok written, before.setAtNat written.val (.Atom position),
        (⟨next, ⟨remaining⟩⟩ : belle.interpretation.Compiler))

private theorem lower_p : AtomLowering p 0#usize 2#usize := by
  intro before role written next budget remaining capacity nextValue budgetValue
  obtain ⟨spent, spentRun, spentValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
  exact lower_atom "P" pText 0#usize before role written next budget spent remaining
    capacity (by scalar_tac) spentRun (by rfl)
    (lookup_p spent remaining (by scalar_tac)
      (sub_run _ _ _ (by scalar_tac) (by scalar_tac)))
    (add_run _ _ _ (by scalar_tac) nextValue)

private theorem lower_q : AtomLowering q 1#usize 3#usize := by
  intro before role written next budget remaining capacity nextValue budgetValue
  obtain ⟨spent, spentRun, spentValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
  obtain ⟨firstRest, firstRun, firstValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := spent) (y := 1#usize) (by scalar_tac))
  exact lower_atom "Q" qText 1#usize before role written next budget spent remaining
    capacity (by scalar_tac) spentRun (by rfl)
    (lookup_q spent firstRest remaining (by scalar_tac) (by scalar_tac) firstRun
      (sub_run _ _ _ (by scalar_tac) (by scalar_tac)))
    (add_run _ _ _ (by scalar_tac) nextValue)

private theorem lower_r : AtomLowering r 2#usize 4#usize := by
  intro before role written next budget remaining capacity nextValue budgetValue
  obtain ⟨spent, spentRun, spentValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
  obtain ⟨firstRest, firstRun, firstValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := spent) (y := 1#usize) (by scalar_tac))
  obtain ⟨secondRest, secondRun, secondValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := firstRest) (y := 1#usize) (by scalar_tac))
  exact lower_atom "R" rText 2#usize before role written next budget spent remaining
    capacity (by scalar_tac) spentRun (by rfl)
    (lookup_r spent firstRest secondRest remaining (by scalar_tac) (by scalar_tac)
      (by scalar_tac) firstRun secondRun
      (sub_run _ _ _ (by scalar_tac) (by scalar_tac)))
    (add_run _ _ _ (by scalar_tac) nextValue)

private theorem lower_pair (left right : belle.formula.Formula)
    (leftPosition rightPosition leftCost rightCost : Usize)
    (leftLowered : AtomLowering left leftPosition leftCost)
    (rightLowered : AtomLowering right rightPosition rightCost)
    (before : Slice intuit.formula.Node) (role : belle.interpretation.Role)
    (written firstNext secondNext finalWritten budget remaining : Usize)
    (capacity : written.val + 3 ≤ before.val.length)
    (firstValue : firstNext.val = written.val + 1)
    (secondValue : secondNext.val = firstNext.val + 1)
    (finalValue : finalWritten.val = secondNext.val + 1)
    (budgetValue : budget.val = remaining.val + 1 + leftCost.val + rightCost.val) :
    belle.formula.Formula.lower (.mk (.Implication left right) 3#usize 2#usize)
      names before ⟨written, ⟨budget⟩⟩ role =
      ok (.Ok secondNext,
        ((before.setAtNat written.val (.Atom leftPosition)).setAtNat firstNext.val (.Atom rightPosition)).setAtNat
          secondNext.val (.Imp written firstNext),
        (⟨finalWritten, ⟨remaining⟩⟩ : belle.interpretation.Compiler)) := by
  obtain ⟨spent, spentRun, spentValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := budget) (y := 1#usize) (by scalar_tac))
  obtain ⟨leftRest, leftRun, leftValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := spent) (y := leftCost) (by scalar_tac))
  have spendInitial : belle.interpretation.Compiler.spend ⟨written, ⟨budget⟩⟩ =
      ok (.Ok (), (⟨written, ⟨spent⟩⟩ : belle.interpretation.Compiler)) := by
    have positive : budget ≠ 0#usize := by scalar_tac
    simp only [belle.interpretation.Compiler.spend, belle.interpretation.Budget.spend,
      positive, ite_false, spentRun, bind_tc_ok, uncurry]
  have first := leftLowered before role written firstNext spent leftRest (by omega)
    firstValue (by scalar_tac)
  have second := rightLowered (before.setAtNat written.val (.Atom leftPosition)) role
    firstNext secondNext leftRest remaining (by simp; omega) secondValue (by scalar_tac)
  rw [belle.formula.Formula.lower, spendInitial]
  simp only [bind_tc_ok, uncurry, belle.formula.Formula.node]
  rw [first]
  simp only [bind_tc_ok, uncurry]
  rw [second]
  simp only [bind_tc_ok, uncurry, belle.interpretation.Compiler.emit,
    Intuit.slice_update
      ((before.setAtNat written.val (.Atom leftPosition)).setAtNat firstNext.val (.Atom rightPosition))
      secondNext (.Imp written firstNext) (by simp; omega),
    add_run secondNext 1#usize finalWritten (by scalar_tac) finalValue]

private theorem required_actual :
    belle.interpretation.Subject.required_nodes (.Theorem chain) = ok 9#usize := by
  let hypotheses := alloc.vec.Vec.deref chain.hypotheses
  have length : Slice.len hypotheses = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [hypotheses, chain, alloc.vec.Vec.deref]
  have first : belle.interpretation.Subject.required_nodes_loop.body hypotheses 0#usize 0#usize =
      ok (.cont (3#usize, 1#usize)) := by
    rw [belle.interpretation.Subject.required_nodes_loop.body]
    simp only [length, show (0#usize : Usize) < 2#usize from by decide, ite_true,
      slice_index_run hypotheses 0#usize qToR (by decide)
        (by simp [hypotheses, chain, alloc.vec.Vec.deref]), bind_tc_ok,
      belle.formula.Formula.node_count, qToR, belle.formula.Formula.nodes,
      add_run 0#usize 3#usize 3#usize (by scalar_tac) (by scalar_tac),
      add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac)]
  have second : belle.interpretation.Subject.required_nodes_loop.body hypotheses 3#usize 1#usize =
      ok (.cont (6#usize, 2#usize)) := by
    rw [belle.interpretation.Subject.required_nodes_loop.body]
    simp only [length, show (1#usize : Usize) < 2#usize from by decide, ite_true,
      slice_index_run hypotheses 1#usize pToQ (by decide)
        (by simp [hypotheses, chain, alloc.vec.Vec.deref]), bind_tc_ok,
      belle.formula.Formula.node_count, pToQ, belle.formula.Formula.nodes,
      add_run 3#usize 3#usize 6#usize (by scalar_tac) (by scalar_tac),
      add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac)]
  have done : belle.interpretation.Subject.required_nodes_loop.body hypotheses 6#usize 2#usize =
      ok (.done 6#usize) := by
    simp [belle.interpretation.Subject.required_nodes_loop.body, length]
  have counted : belle.interpretation.Subject.required_nodes_loop hypotheses 0#usize 0#usize = ok 6#usize := by
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [first]
    change belle.interpretation.Subject.required_nodes_loop hypotheses 3#usize 1#usize = ok 6#usize
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [second]
    change belle.interpretation.Subject.required_nodes_loop hypotheses 6#usize 2#usize = ok 6#usize
    rw [belle.interpretation.Subject.required_nodes_loop, loop.eq_1]
    simp only [done]
  rw [belle.interpretation.Subject.required_nodes]
  simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok]
  change (do
    let required ← belle.interpretation.Subject.required_nodes_loop hypotheses 0#usize 0#usize
    required + 3#usize) = ok 9#usize
  rw [counted]
  simp only [bind_tc_ok, add_run 6#usize 3#usize 9#usize (by scalar_tac) (by scalar_tac)]

private def chainPrefix : Slice intuit.formula.Node := nodePrefix storage (9#usize).val
private def firstThree : Slice intuit.formula.Node :=
  ((chainPrefix.setAtNat 0 (.Atom 1#usize)).setAtNat 1 (.Atom 2#usize)).setAtNat 2 (.Imp 0#usize 1#usize)
private def firstSix : Slice intuit.formula.Node :=
  ((firstThree.setAtNat 3 (.Atom 0#usize)).setAtNat 4 (.Atom 1#usize)).setAtNat 5 (.Imp 3#usize 4#usize)
private def firstRoot : alloc.vec.Vec Usize := ⟨[2#usize], by scalar_tac⟩

private theorem hypothesis_single (source : belle.formula.Formula)
    (before after : Slice intuit.formula.Node) (initial final : belle.interpretation.Compiler)
    (beforeRoots afterRoots : alloc.vec.Vec Usize) (start stop root : Usize)
    (difference : stop - start = ok 1#usize)
    (indexed : Slice.index_usize (alloc.vec.Vec.deref chain.hypotheses) start = ok source)
    (lowered : belle.formula.Formula.lower source names before initial (.Hypothesis start) =
      ok (.Ok root, after, final))
    (pushed : alloc.vec.Vec.push beforeRoots root = ok afterRoots) :
    belle.interpretation.lower_hypotheses (alloc.vec.Vec.deref chain.hypotheses)
      names before initial beforeRoots start stop = ok (.Ok root, after, final, afterRoots) := by
  rw [belle.interpretation.lower_hypotheses]
  simp only [difference, bind_tc_ok, ite_true, indexed, lowered, uncurry,
    belle.interpretation.record_hypothesis, pushed]

private theorem lower_sequence (before middle later : Slice intuit.formula.Node)
    (budget afterFirst afterSecond remaining : Usize)
    (firstSource : belle.formula.Formula.lower qToR names before
      ⟨0#usize, ⟨budget⟩⟩ (.Hypothesis 0#usize) =
      ok (.Ok 2#usize, middle, (⟨3#usize, ⟨afterFirst⟩⟩ : belle.interpretation.Compiler)))
    (secondSource : belle.formula.Formula.lower pToQ names middle
      ⟨3#usize, ⟨afterFirst⟩⟩ (.Hypothesis 1#usize) =
      ok (.Ok 5#usize, later, (⟨6#usize, ⟨afterSecond⟩⟩ : belle.interpretation.Compiler)))
    (concluded : belle.formula.Formula.lower pToR names later
      ⟨6#usize, ⟨afterSecond⟩⟩ .Conclusion =
      ok (.Ok 8#usize, nodes, (⟨9#usize, ⟨remaining⟩⟩ : belle.interpretation.Compiler))) :
    belle.interpretation.Subject.lower (.Theorem chain) names before ⟨0#usize, ⟨budget⟩⟩
      (alloc.vec.Vec.with_capacity Usize 2#usize) =
      ok (.Ok 8#usize, nodes, (⟨9#usize, ⟨remaining⟩⟩ : belle.interpretation.Compiler), roots) := by
  have first := hypothesis_single qToR before middle
    ⟨0#usize, ⟨budget⟩⟩ ⟨3#usize, ⟨afterFirst⟩⟩
    (alloc.vec.Vec.with_capacity Usize 2#usize) firstRoot 0#usize 1#usize 2#usize
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (slice_index_run _ _ _ (by decide) (by simp [chain, alloc.vec.Vec.deref])) firstSource
    (TheoremExamples.push_run _ _ _ rfl (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  have second := hypothesis_single pToQ middle later
    ⟨3#usize, ⟨afterFirst⟩⟩ ⟨6#usize, ⟨afterSecond⟩⟩ firstRoot roots 1#usize 2#usize 5#usize
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac))
    (slice_index_run _ _ _ (by decide) (by simp [chain, alloc.vec.Vec.deref])) secondSource
    (TheoremExamples.push_run _ _ _ rfl (by simp [firstRoot]; scalar_tac))
  have hypotheses : belle.interpretation.lower_hypotheses (alloc.vec.Vec.deref chain.hypotheses)
      names before ⟨0#usize, ⟨budget⟩⟩ (alloc.vec.Vec.with_capacity Usize 2#usize) 0#usize 2#usize =
      ok (.Ok 5#usize, later, (⟨6#usize, ⟨afterSecond⟩⟩ : belle.interpretation.Compiler), roots) := by
    rw [belle.interpretation.lower_hypotheses]
    simp only [sub_run 2#usize 0#usize 2#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
      show (2#usize : Usize) ≠ 1#usize from by decide, ite_false,
      div_run 2#usize 2#usize 1#usize (by scalar_tac) (by scalar_tac),
      add_run 0#usize 1#usize 1#usize (by scalar_tac) (by scalar_tac), first, uncurry,
      belle.interpretation.lowering_failed, belle.interpretation.lowering_status, Bool.false_eq_true, second]
  have length : Slice.len (alloc.vec.Vec.deref chain.hypotheses) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [chain, alloc.vec.Vec.deref]
  have nonempty : core.slice.Slice.is_empty (alloc.vec.Vec.deref chain.hypotheses) = ok false := by
    simp [core.slice.Slice.is_empty, chain, alloc.vec.Vec.deref, Slice.length]
  rw [belle.interpretation.Subject.lower]
  simp only [belle.kernel.Theorem.impl.hypotheses, bind_tc_ok, nonempty, Bool.false_eq_true,
    ite_false, length, hypotheses, uncurry, belle.interpretation.lowering_failed,
    belle.interpretation.lowering_status, belle.kernel.Theorem.impl.conclusion]
  change (do
    let (result, output, compiler) ← belle.formula.Formula.lower pToR names later
      ⟨6#usize, ⟨afterSecond⟩⟩ .Conclusion
    ok (result, output, compiler, roots)) = _
  rw [concluded]
  rfl

private theorem lower_actual (budget remaining : Usize)
    (budgetValue : budget.val = remaining.val + 21) :
    belle.interpretation.Subject.lower (.Theorem chain) names chainPrefix ⟨0#usize, ⟨budget⟩⟩
      (alloc.vec.Vec.with_capacity Usize 2#usize) =
      ok (.Ok 8#usize, nodes, (⟨9#usize, ⟨remaining⟩⟩ : belle.interpretation.Compiler), roots) := by
  obtain ⟨afterFirst, firstRun, firstValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := budget) (y := 8#usize) (by scalar_tac))
  obtain ⟨afterSecond, secondRun, secondValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := afterFirst) (y := 6#usize) (by scalar_tac))
  have firstSource := lower_pair q r 1#usize 2#usize 3#usize 4#usize lower_q lower_r
    chainPrefix (.Hypothesis 0#usize) 0#usize 1#usize 2#usize 3#usize budget afterFirst
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have secondSource := lower_pair p q 0#usize 1#usize 2#usize 3#usize lower_p lower_q
    firstThree (.Hypothesis 1#usize) 3#usize 4#usize 5#usize 6#usize afterFirst afterSecond
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have concluded := lower_pair p r 0#usize 2#usize 2#usize 4#usize lower_p lower_r
    firstSix .Conclusion 6#usize 7#usize 8#usize 9#usize afterSecond remaining
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  exact lower_sequence chainPrefix firstThree firstSix budget afterFirst afterSecond remaining
    firstSource secondSource concluded

private theorem lower_existing (budget remaining : Usize)
    (budgetValue : budget.val = remaining.val + 21) :
    belle.interpretation.Subject.lower (.Theorem chain) names nodes ⟨0#usize, ⟨budget⟩⟩
      (alloc.vec.Vec.with_capacity Usize 2#usize) =
      ok (.Ok 8#usize, nodes, (⟨9#usize, ⟨remaining⟩⟩ : belle.interpretation.Compiler), roots) := by
  obtain ⟨afterFirst, firstRun, firstValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := budget) (y := 8#usize) (by scalar_tac))
  obtain ⟨afterSecond, secondRun, secondValue, _⟩ := WP.spec_imp_exists
    (Usize.sub_spec (x := afterFirst) (y := 6#usize) (by scalar_tac))
  have firstSource := lower_pair q r 1#usize 2#usize 3#usize 4#usize lower_q lower_r
    nodes (.Hypothesis 0#usize) 0#usize 1#usize 2#usize 3#usize budget afterFirst
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have secondSource := lower_pair p q 0#usize 1#usize 2#usize 3#usize lower_p lower_q
    nodes (.Hypothesis 1#usize) 3#usize 4#usize 5#usize 6#usize afterFirst afterSecond
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  have concluded := lower_pair p r 0#usize 2#usize 2#usize 4#usize lower_p lower_r
    nodes .Conclusion 6#usize 7#usize 8#usize 9#usize afterSecond remaining
    (by decide) (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  exact lower_sequence nodes nodes nodes budget afterFirst afterSecond remaining
    firstSource secondSource concluded

private theorem nodes_valid : Intuit.Formula.Valid 3 nodes := by
  intro index
  have bound : index.val < 9 := index.isLt
  have positions : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 ∨
      index.val = 4 ∨ index.val = 5 ∨ index.val = 6 ∨ index.val = 7 ∨ index.val = 8 := by omega
  rcases positions with zero | one | two | three | four | five | six | seven | eight <;>
    simp [nodes, Intuit.Formula.NodeValid, *]

private theorem nodes_length : Slice.len nodes = 9#usize := by
  apply UScalar.eq_of_val_eq
  simp [nodes]

private theorem finish_actual :
    belle.interpretation.finish_lowering (.Ok 8#usize) (.Theorem chain) vocabulary nodes roots limits 9#usize =
      ok (.Ok owner) := by
  have constructed : intuit.formula.Formula.new 3#usize nodes
      { limits with work := 9#usize } = ok (.Ok ⟨3#usize, nodes⟩) := by
    apply (Intuit.Formula.new_eq_ok_iff _ _ _ _).mpr
    exact ⟨rfl, by refine ⟨by decide, by decide, by decide, nodes_valid, by decide⟩⟩
  rw [belle.interpretation.finish_lowering]
  simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
    bind_tc_ok, Bool.false_eq_true, ite_false, vocabulary, names_length]
  rw [constructed]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, limits, nodes_length,
    sub_run 30#usize 9#usize 21#usize (by scalar_tac) (by scalar_tac),
    add_run 21#usize 9#usize 30#usize (by scalar_tac) (by scalar_tac)]
  rfl

private theorem interpret_from (before : Slice intuit.formula.Node) (actualLimits : intuit.error.Limits)
    (result : core.result.Result belle.interpretation.Interpretation belle.interpretation.Error)
    (remaining : Usize)
    (atoms : ¬(3#usize : Usize) > actualLimits.atoms)
    (nodeBound : ¬(9#usize : Usize) > actualLimits.nodes)
    (storageLength : Slice.len before = 11#usize)
    (capacity : (9#usize).val ≤ before.val.length)
    (lowered : belle.interpretation.Subject.lower (.Theorem chain) names (nodePrefix before (9#usize).val)
      ⟨0#usize, ⟨actualLimits.work⟩⟩ (alloc.vec.Vec.with_capacity Usize 2#usize) =
      ok (.Ok 8#usize, nodes, (⟨9#usize, ⟨remaining⟩⟩ : belle.interpretation.Compiler), roots))
    (finished : belle.interpretation.finish_lowering (.Ok 8#usize) (.Theorem chain)
      vocabulary nodes roots actualLimits remaining = ok result)
    (written : before.setSlice! 0 nodes.val = after) :
    belle.interpretation.Subject.interpret (.Theorem chain) vocabulary before actualLimits =
      ok (result, after) := by
  rw [belle.interpretation.Subject.interpret]
  simp only [vocabulary, names_length, belle.interpretation.bound, atoms, nodeBound,
    show ¬(11#usize : Usize) < 9#usize from by decide, ite_false, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch, required_actual, storageLength]
  rw [borrow_prefix_exact before 9#usize capacity]
  simp only [bind_tc_ok, uncurry, belle.kernel.Theorem.impl.hypotheses]
  have length : Slice.len (alloc.vec.Vec.deref chain.hypotheses) = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [chain, alloc.vec.Vec.deref]
  rw [length]
  rw [lowered]
  simp only [bind_tc_ok, uncurry]
  have finish := finished
  simp only [vocabulary] at finish
  rw [finish]
  simp only [bind_tc_ok, written]

private theorem interpret_actual (actualLimits : intuit.error.Limits)
    (result : core.result.Result belle.interpretation.Interpretation belle.interpretation.Error)
    (remaining : Usize)
    (atoms : ¬(3#usize : Usize) > actualLimits.atoms)
    (nodeBound : ¬(9#usize : Usize) > actualLimits.nodes)
    (budget : actualLimits.work.val = remaining.val + 21)
    (finished : belle.interpretation.finish_lowering (.Ok 8#usize) (.Theorem chain)
      vocabulary nodes roots actualLimits remaining = ok result) :
    belle.interpretation.Subject.interpret (.Theorem chain) vocabulary storage actualLimits =
      ok (result, after) := by
  have storageLength : Slice.len storage = 11#usize := by
    apply UScalar.eq_of_val_eq
    simp [storage]
  exact interpret_from storage actualLimits result remaining atoms nodeBound storageLength (by decide)
    (lower_actual actualLimits.work remaining budget) finished rfl

/-- The public chain's explicit record succeeds with the complete work allowance. -/
theorem chain_interpret_actual :
    belle.interpretation.Subject.interpret (.Theorem chain) vocabulary storage limits = ok (.Ok owner, after) :=
  interpret_actual limits (.Ok owner) 9#usize (by decide) (by decide) (by decide) finish_actual

private theorem validation_step (position next remaining rest : Usize)
    (inside : position.val < nodes.val.length) (positive : remaining ≠ 0#usize)
    (charged : remaining - 1#usize = ok rest) (advanced : position + 1#usize = ok next) :
    intuit.formula.Formula.check_loop 3#usize nodes ⟨remaining⟩ position =
      intuit.formula.Formula.check_loop 3#usize nodes ⟨rest⟩ next := by
  obtain ⟨checked, checkedRun, checkedValid, _⟩ :=
    Intuit.Formula.check_node 3#usize position nodes.val[position.val]
  have accepted : checked = .Ok () := checkedValid.mpr (nodes_valid ⟨position.val, inside⟩)
  rw [accepted] at checkedRun
  have bounded : position < Slice.len nodes := by simpa using inside
  have step : intuit.formula.Formula.check_loop.body 3#usize nodes ⟨remaining⟩ position =
      ok (.cont ((⟨rest⟩ : intuit.error.Budget), next)) := by
    rw [intuit.formula.Formula.check_loop.body]
    simp only [bounded, ite_true, intuit.error.Budget.spend, positive, ite_false,
      charged, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
    rw [slice_index_run nodes position nodes.val[position.val] inside rfl]
    simp only [bind_tc_ok]
    erw [checkedRun]
    simp only [bind_tc_ok, advanced]
  rw [intuit.formula.Formula.check_loop, loop.eq_1]
  simp only [step]
  rfl

private theorem validation_refusal :
    intuit.formula.Formula.check 3#usize nodes ⟨8#usize⟩ = ok (.Err (.Refused (.Budget .Work))) := by
  rw [intuit.formula.Formula.check]
  rw [validation_step 0#usize 1#usize 8#usize 7#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 1#usize 2#usize 7#usize 6#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 2#usize 3#usize 6#usize 5#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 3#usize 4#usize 5#usize 4#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 4#usize 5#usize 4#usize 3#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 5#usize 6#usize 3#usize 2#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 6#usize 7#usize 2#usize 1#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [validation_step 7#usize 8#usize 1#usize 0#usize (by decide) (by decide)
    (sub_run _ _ _ (by scalar_tac) (by scalar_tac)) (add_run _ _ _ (by scalar_tac) (by scalar_tac))]
  rw [intuit.formula.Formula.check_loop, loop.eq_1]
  simp only [intuit.formula.Formula.check_loop.body, nodes_length,
    show (8#usize : Usize) < 9#usize from by decide, ite_true, intuit.error.Budget.spend,
    bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    intuit.error.Error.Insts.CoreConvertFromRefusal.from]

private theorem finish_refusal :
    belle.interpretation.finish_lowering (.Ok 8#usize) (.Theorem chain) vocabulary nodes roots
      { limits with work := 29#usize } 8#usize = ok (.Err (.Refused (.Budget .Work))) := by
  have nonempty : core.slice.Slice.is_empty nodes = ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, nodes]
  have constructed : intuit.formula.Formula.new 3#usize nodes
      { limits with work := 8#usize } = ok (.Err (.Refused (.Budget .Work))) := by
    rw [intuit.formula.Formula.new]
    simp only [limits, intuit.error.bound, nodes_length,
      show ¬(3#usize : Usize) > 3#usize from by decide,
      show ¬(9#usize : Usize) > 9#usize from by decide, ite_false, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch, nonempty, Bool.false_eq_true, validation_refusal,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  rw [belle.interpretation.finish_lowering]
  simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
    bind_tc_ok, Bool.false_eq_true, ite_false, vocabulary, names_length]
  rw [constructed]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    belle.interpretation.Error.Insts.CoreConvertFromError.from]

/-- Work 29 emits the whole prefix, then refuses the final validation traversal.
Only the excess tail is preserved; the active prefix has already been written. -/
theorem chain_work_refusal_actual :
    belle.interpretation.Subject.interpret (.Theorem chain) vocabulary storage { limits with work := 29#usize } =
      ok (.Err (.Refused (.Budget .Work)), after) :=
  interpret_actual { limits with work := 29#usize } (.Err (.Refused (.Budget .Work))) 8#usize
    (by decide) (by decide) (by decide) finish_refusal

/-- The retry uses the buffer returned by work 29, including its written prefix. -/
theorem chain_retry_actual :
    belle.interpretation.Subject.interpret (.Theorem chain) vocabulary after limits = ok (.Ok owner, after) := by
  have storageLength : Slice.len after = 11#usize := by
    apply UScalar.eq_of_val_eq
    simp [after, nodes]
  have lowered := lower_existing 30#usize 9#usize (by decide)
  change belle.interpretation.Subject.lower (.Theorem chain) names (nodePrefix after (9#usize).val)
    ⟨0#usize, ⟨limits.work⟩⟩ (alloc.vec.Vec.with_capacity Usize 2#usize) =
    ok (.Ok 8#usize, nodes, (⟨9#usize, ⟨9#usize⟩⟩ : belle.interpretation.Compiler), roots) at lowered
  exact interpret_from after limits (.Ok owner) 9#usize (by decide) (by decide) storageLength (by decide)
    lowered finish_actual rfl

/-- The runnable sequence retains the refused call's writeback and retries on
that same returned storage; it asserts no active-prefix rollback. -/
theorem chain_refusal_retry_actual :
    (do
      let (refusal, written) ← belle.interpretation.Subject.interpret (.Theorem chain) vocabulary storage
        { limits with work := 29#usize }
      let (success, final) ← belle.interpretation.Subject.interpret (.Theorem chain) vocabulary written limits
      ok (refusal, written, success, final)) =
      ok (.Err (.Refused (.Budget .Work)), after, .Ok owner, after) := by
  rw [chain_work_refusal_actual]
  simp only [bind_tc_ok, uncurry]
  rw [chain_retry_actual]
  rfl

/-- Nine occurrence slots, two ordered roots, and the last node as conclusion. -/
theorem chain_exact_fields :
    owner.subject = .Theorem chain ∧ owner.vocabulary = vocabulary ∧ owner.formula.nodes = nodes ∧
    owner.formula.nodes.val.length = 9 ∧ owner.roots.val = [2#usize, 5#usize] ∧
    owner.formula.nodes.val[8]? = some (.Imp 6#usize 7#usize) ∧ owner.work.val = 30 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both complete returns retain the two caller-owned excess slots. -/
theorem chain_excess_tail_preserved : after.val.drop 9 = storage.val.drop 9 := rfl

theorem chain_whole_postorder :
    Postorder nodes 0 (.imp (.atom (1 : Fin 3)) (.atom 2)) 3 ∧
    Postorder nodes 3 (.imp (.atom (0 : Fin 3)) (.atom 1)) 6 ∧
    Postorder nodes 6 conclusion 9 := by
  refine ⟨?_, ?_, ?_⟩
  · exact .implication (.atom 1#usize (by decide) rfl) (.atom 2#usize (by decide) rfl)
      0#usize 1#usize (by decide) (by decide) rfl
  · exact .implication (.atom 0#usize (by decide) rfl) (.atom 1#usize (by decide) rfl)
      3#usize 4#usize (by decide) (by decide) rfl
  · exact .implication (.atom 0#usize (by decide) rfl) (.atom 2#usize (by decide) rfl)
      6#usize 7#usize (by decide) (by decide) rfl

private theorem p_admitted : Admitted p := by
  simp only [Admitted, p, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .atom "P"

private theorem q_admitted : Admitted q := by
  simp only [Admitted, q, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .atom "Q"

private theorem r_admitted : Admitted r := by
  simp only [Admitted, r, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .atom "R"

private theorem pToQ_admitted : Admitted pToQ := by
  simp only [Admitted, pToQ, p, q, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .implication (.atom "P") (.atom "Q") (by decide) (by decide) (by decide) (by decide)

private theorem qToR_admitted : Admitted qToR := by
  simp only [Admitted, qToR, q, r, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .implication (.atom "Q") (.atom "R") (by decide) (by decide) (by decide) (by decide)

private theorem pToR_admitted : Admitted pToR := by
  simp only [Admitted, pToR, p, r, _root_.Belle.NamedFormula.Source.toCanonicalFormula]
  exact .implication (.atom "P") (.atom "R") (by decide) (by decide) (by decide) (by decide)

private theorem p_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref names
    (decoded p) (.atom (0 : Fin 3)) 2 := by
  simp only [p, decoded_atom]
  exact Resolved.atom (names := names) "P" (0 : Fin 3) rfl

private theorem q_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref names
    (decoded q) (.atom (1 : Fin 3)) 3 := by
  simp only [q, decoded_atom]
  exact Resolved.atom (names := names) "Q" (1 : Fin 3) rfl

private theorem r_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref names
    (decoded r) (.atom (2 : Fin 3)) 4 := by
  simp only [r, decoded_atom]
  exact Resolved.atom (names := names) "R" (2 : Fin 3) rfl

private theorem chain_inputs : ResolvedFormulas _root_.Belle.NamedFormula.Primitives.deref
    vocabulary.names chain.hypotheses.val targets := by
  refine .cons ⟨qToR_admitted, 8, ?_⟩ (.cons ⟨pToQ_admitted, 6, ?_⟩ .nil)
  · simp only [vocabulary, qToR, decoded_implication]
    exact Resolved.implication q_resolved r_resolved
  · simp only [vocabulary, pToQ, decoded_implication]
    exact Resolved.implication p_resolved q_resolved

private theorem chain_conclusion_resolved : Resolved _root_.Belle.NamedFormula.Primitives.deref
    vocabulary.names (decoded chain.conclusion) conclusion 7 := by
  simp only [vocabulary, chain, pToR, conclusion, decoded_implication]
  exact Resolved.implication p_resolved r_resolved

/-- The full returned record supplies the existing interpretation correspondence;
kernel provenance is a separate obligation. -/
theorem chain_packet : TheoremInterpretation chain vocabulary storage after limits targets conclusion owner :=
  interpret_theorem_returned chain vocabulary storage after limits targets conclusion 7 owner
    (by decide) chain_inputs pToR_admitted chain_conclusion_resolved chain_interpret_actual

private def largest : Usize := Usize.ofNatCore Usize.max (by scalar_tac)
private def maximumCachedP : belle.formula.Formula := .mk (.Atom "P") largest 1#usize
private def oversizedP : belle.formula.Formula := .mk (.Atom "P") 256#usize 1#usize
private def differentCachedP : belle.formula.Formula := .mk (.Atom "P") 2#usize 1#usize
private def malformed : belle.formula.Formula :=
  .mk (.Implication differentCachedP maximumCachedP) 4#usize 7#usize
private def rawR : belle.kernel.Theorem := ⟨⟨[], by simp⟩, r⟩

private theorem largest_add_refusal : 1#usize + largest = fail .integerOverflow := by
  have overflow : ¬1 + largest.val < 2 ^ System.Platform.numBits := by
    simp only [largest, Usize.ofNatCore_val_eq]
    scalar_tac
  change UScalar.tryMk .Usize (1 + largest.val) = _
  simp [UScalar.tryMk, UScalar.tryMkOpt, UScalar.check_bounds, overflow, Result.ofOption]

/-- A maximum cached premise fails the first checked addition in the outer layer. -/
theorem maximum_cached_premise_overflows :
    belle.kernel.Theorem.introduce rawR maximumCachedP = fail .integerOverflow := by
  rw [belle.kernel.Theorem.introduce, belle.formula.Formula.implies]
  simp only [rawR, maximumCachedP, belle.formula.Formula.nodes, largest_add_refusal, bind_tc_fail]

/-- Representable arithmetic above the formula limit reaches the inner rule error. -/
theorem representable_cached_nodes_refused :
    belle.kernel.Theorem.introduce rawR oversizedP = ok (.Err (.FormulaLimit .Nodes)) := by
  rw [belle.kernel.Theorem.introduce, belle.formula.Formula.implies]
  simp only [rawR, oversizedP, r, belle.formula.Formula.nodes, belle.formula.Formula.depth,
    add_run 1#usize 256#usize 257#usize (by scalar_tac) (by scalar_tac),
    add_run 257#usize 1#usize 258#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
    show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
    add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac), belle.formula.MAX_NODES,
    show (258#usize : Usize) > 255#usize from by decide]

/-- Actual formula cloning retains malformed outer and nested cache fields. -/
theorem clone_preserves_malformed_caches :
    belle.formula.Formula.Insts.CoreCloneClone.clone malformed = ok malformed :=
  KernelTransport.formula_clone_exact malformed

private theorem different_cache_comparison :
    belle.formula.Formula.same_tree p differentCachedP = ok false := by
  rw [belle.formula.Formula.same_tree]
  simp only [p, differentCachedP, belle.formula.Formula.node, belle.formula.Formula.nodes,
    belle.formula.Formula.depth, alloc.string.String.Insts.CoreCmpPartialEqString.eq, bind_tc_ok,
    show (1#usize : Usize) ≠ 2#usize from by decide, ite_false]
  rfl

/-- Equal decoded syntax with different caches cannot serve as a matching premise. -/
theorem same_syntax_different_caches_mismatch :
    decoded p = decoded differentCachedP ∧
    belle.formula.Formula.same_tree p differentCachedP = ok false ∧
    belle.kernel.Theorem.eliminate ⟨⟨[pToQ], by scalar_tac⟩, pToQ⟩
      ⟨⟨[differentCachedP], by scalar_tac⟩, differentCachedP⟩ = ok (.Err .PremiseMismatch) := by
  refine ⟨?_, different_cache_comparison, ?_⟩
  · simp only [p, differentCachedP, decoded_atom]
  · rw [belle.kernel.Theorem.eliminate, belle.formula.Formula.apply]
    simp only [pToQ, belle.formula.Formula.node, different_cache_comparison, bind_tc_ok,
      Bool.false_eq_true, ite_false]

/-- Expected records for the captured calls; their histories use the returns below. -/
def assumedP : belle.kernel.Theorem := ⟨⟨[p], by scalar_tac⟩, p⟩
def assumedPToQ : belle.kernel.Theorem := ⟨⟨[pToQ], by scalar_tac⟩, pToQ⟩
def assumedQToR : belle.kernel.Theorem := ⟨⟨[qToR], by scalar_tac⟩, qToR⟩
def provedQ : belle.kernel.Theorem := ⟨⟨[pToQ, p], by scalar_tac⟩, q⟩
def provedR : belle.kernel.Theorem := ⟨⟨[qToR, pToQ, p], by scalar_tac⟩, r⟩

private theorem assume_p_actual : belle.kernel.Theorem.assume p = ok assumedP := by
  simp only [belle.kernel.Theorem.assume, KernelTransport.formula_clone_exact, bind_tc_ok]
  rfl

private theorem assume_pToQ_actual : belle.kernel.Theorem.assume pToQ = ok assumedPToQ := by
  simp only [belle.kernel.Theorem.assume, KernelTransport.formula_clone_exact, bind_tc_ok]
  rfl

private theorem assume_qToR_actual : belle.kernel.Theorem.assume qToR = ok assumedQToR := by
  simp only [belle.kernel.Theorem.assume, KernelTransport.formula_clone_exact, bind_tc_ok]
  rfl

private theorem implications_actual :
    belle.formula.Formula.implies p q = ok (.Ok pToQ) ∧
    belle.formula.Formula.implies q r = ok (.Ok qToR) ∧
    belle.formula.Formula.implies p r = ok (.Ok pToR) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [belle.formula.Formula.implies]
    simp only [p, q, r, belle.formula.Formula.nodes, belle.formula.Formula.depth,
      add_run 1#usize 1#usize 2#usize (by scalar_tac) (by scalar_tac),
      add_run 2#usize 1#usize 3#usize (by scalar_tac) (by scalar_tac), bind_tc_ok,
      show (1#usize : Usize) ≥ 1#usize from by decide, ite_true,
      belle.formula.MAX_NODES, belle.formula.MAX_DEPTH,
      show ¬(3#usize : Usize) > 255#usize from by decide,
      show ¬(2#usize : Usize) > 32#usize from by decide, ite_false,
      KernelTransport.formula_clone_exact]
    rfl

private theorem canonical_pToR :
    issy_core.formula.Formula.implies (_root_.Belle.NamedFormula.Source.toCanonicalFormula p)
      (_root_.Belle.NamedFormula.Source.toCanonicalFormula r) =
      ok (.Ok (_root_.Belle.NamedFormula.Source.toCanonicalFormula pToR)) := by
  have translated := KernelTransport.implies_result p r
  rw [implications_actual.2.2] at translated
  exact translated.symm

private theorem canonical_provedQ :
    issy_core.eliminate (_root_.Belle.NamedFormula.Source.toCanonicalTheorem assumedPToQ)
      (_root_.Belle.NamedFormula.Source.toCanonicalTheorem assumedP) =
      ok (.Ok (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ)) := by
  obtain ⟨outcome, returned, contract⟩ := Issy.eliminate_total
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem assumedPToQ)
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem assumedP)
    (by simp [assumedPToQ, _root_.Belle.NamedFormula.Source.toCanonicalTheorem])
  simp only [assumedPToQ, assumedP, _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
    pToQ, _root_.Belle.NamedFormula.Source.toCanonicalFormula] at contract
  cases outcome with
  | Err error =>
    cases error <;> simp [p, q, Issy.stableUnion, _root_.Belle.NamedFormula.Source.toCanonicalFormula] at contract
  | Ok output =>
    have context : output.hypotheses.val =
        (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ).hypotheses.val := by
      simpa [provedQ, pToQ, p, q, Issy.stableUnion, _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
        _root_.Belle.NamedFormula.Source.toCanonicalFormula] using contract.2.2.1
    have result : output.conclusion =
        (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ).conclusion := by
      simpa [provedQ, _root_.Belle.NamedFormula.Source.toCanonicalTheorem] using contract.2.1
    have same : output = _root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ := by
      cases output
      apply congrArg₂ issy_core.kernel.Theorem.mk
      · exact Subtype.ext context
      · exact result
    simpa only [same] using returned

private theorem canonical_provedR :
    issy_core.eliminate (_root_.Belle.NamedFormula.Source.toCanonicalTheorem assumedQToR)
      (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ) =
      ok (.Ok (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR)) := by
  obtain ⟨outcome, returned, contract⟩ := Issy.eliminate_total
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem assumedQToR)
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedQ)
    (by simp [assumedQToR, _root_.Belle.NamedFormula.Source.toCanonicalTheorem])
  simp only [assumedQToR, provedQ, _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
    qToR, _root_.Belle.NamedFormula.Source.toCanonicalFormula] at contract
  cases outcome with
  | Err error =>
    cases error <;> simp [p, q, r, pToQ, Issy.stableUnion,
      _root_.Belle.NamedFormula.Source.toCanonicalFormula] at contract
  | Ok output =>
    have context : output.hypotheses.val =
        (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR).hypotheses.val := by
      simpa [provedR, pToQ, qToR, p, q, r, Issy.stableUnion,
        _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
        _root_.Belle.NamedFormula.Source.toCanonicalFormula] using contract.2.2.1
    have result : output.conclusion =
        (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR).conclusion := by
      simpa [provedR, _root_.Belle.NamedFormula.Source.toCanonicalTheorem] using contract.2.1
    have same : output = _root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR := by
      cases output
      apply congrArg₂ issy_core.kernel.Theorem.mk
      · exact Subtype.ext context
      · exact result
    simpa only [same] using returned

private theorem canonical_chain :
    issy_core.introduce (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR)
      (_root_.Belle.NamedFormula.Source.toCanonicalFormula p) =
      ok (.Ok (_root_.Belle.NamedFormula.Source.toCanonicalTheorem chain)) := by
  obtain ⟨hypotheses, filtered, returned⟩ := Issy.introduce_exact
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR)
    (_root_.Belle.NamedFormula.Source.toCanonicalFormula p)
    (by simp [provedR, _root_.Belle.NamedFormula.Source.toCanonicalTheorem])
  have context : hypotheses.val =
      (_root_.Belle.NamedFormula.Source.toCanonicalTheorem chain).hypotheses.val := by
    simpa [provedR, chain, pToQ, qToR, p, q, r, _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
      _root_.Belle.NamedFormula.Source.toCanonicalFormula] using filtered
  have output : (⟨hypotheses, _root_.Belle.NamedFormula.Source.toCanonicalFormula pToR⟩ : issy_core.kernel.Theorem) =
      _root_.Belle.NamedFormula.Source.toCanonicalTheorem chain := by
    apply congrArg₂ issy_core.kernel.Theorem.mk
    · exact Subtype.ext context
    · rfl
  change issy_core.introduce (_root_.Belle.NamedFormula.Source.toCanonicalTheorem provedR)
    (_root_.Belle.NamedFormula.Source.toCanonicalFormula p) =
    (do
      let conclusion ← issy_core.formula.Formula.implies (_root_.Belle.NamedFormula.Source.toCanonicalFormula p)
        (_root_.Belle.NamedFormula.Source.toCanonicalFormula r)
      match conclusion with
      | .Ok proposition => ok (.Ok ⟨hypotheses, proposition⟩)
      | .Err error => ok (.Err (.FormulaLimit error))) at returned
  rw [canonical_pToR] at returned
  simpa only [bind_tc_ok, output] using returned

private def dischargeSource : belle.kernel.Theorem :=
  ⟨⟨[p, q, p, differentCachedP, p, q], by scalar_tac⟩, r⟩
private def dischargeOutput : belle.kernel.Theorem :=
  ⟨⟨[q, differentCachedP, q], by scalar_tac⟩, pToR⟩

private theorem canonical_discharge :
    issy_core.introduce (_root_.Belle.NamedFormula.Source.toCanonicalTheorem dischargeSource)
      (_root_.Belle.NamedFormula.Source.toCanonicalFormula p) =
      ok (.Ok (_root_.Belle.NamedFormula.Source.toCanonicalTheorem dischargeOutput)) := by
  obtain ⟨hypotheses, filtered, returned⟩ := Issy.introduce_exact
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem dischargeSource)
    (_root_.Belle.NamedFormula.Source.toCanonicalFormula p)
    (by simp [dischargeSource, _root_.Belle.NamedFormula.Source.toCanonicalTheorem])
  have context : hypotheses.val =
      (_root_.Belle.NamedFormula.Source.toCanonicalTheorem dischargeOutput).hypotheses.val := by
    simpa [dischargeSource, dischargeOutput, differentCachedP, p, q,
      _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
      _root_.Belle.NamedFormula.Source.toCanonicalFormula] using filtered
  have output : (⟨hypotheses, _root_.Belle.NamedFormula.Source.toCanonicalFormula pToR⟩ : issy_core.kernel.Theorem) =
      _root_.Belle.NamedFormula.Source.toCanonicalTheorem dischargeOutput := by
    apply congrArg₂ issy_core.kernel.Theorem.mk
    · exact Subtype.ext context
    · rfl
  change issy_core.introduce (_root_.Belle.NamedFormula.Source.toCanonicalTheorem dischargeSource)
    (_root_.Belle.NamedFormula.Source.toCanonicalFormula p) =
    (do
      let conclusion ← issy_core.formula.Formula.implies (_root_.Belle.NamedFormula.Source.toCanonicalFormula p)
        (_root_.Belle.NamedFormula.Source.toCanonicalFormula r)
      match conclusion with
      | .Ok proposition => ok (.Ok ⟨hypotheses, proposition⟩)
      | .Err error => ok (.Err (.FormulaLimit error))) at returned
  rw [canonical_pToR] at returned
  simpa only [bind_tc_ok, output] using returned

private def mergeFunction : belle.kernel.Theorem := ⟨⟨[q, pToQ, q], by scalar_tac⟩, pToR⟩
private def mergeArgument : belle.kernel.Theorem :=
  ⟨⟨[pToQ, differentCachedP, p, q, differentCachedP, r], by scalar_tac⟩, p⟩
private def mergeOutput : belle.kernel.Theorem :=
  ⟨⟨[q, pToQ, q, differentCachedP, p, r], by scalar_tac⟩, r⟩

private theorem canonical_ordered_merge :
    issy_core.eliminate (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeFunction)
      (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeArgument) =
      ok (.Ok (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeOutput)) := by
  obtain ⟨outcome, returned, contract⟩ := Issy.eliminate_total
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeFunction)
    (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeArgument)
    (by simp [mergeFunction, _root_.Belle.NamedFormula.Source.toCanonicalTheorem])
  simp only [mergeFunction, mergeArgument, _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
    pToR, _root_.Belle.NamedFormula.Source.toCanonicalFormula] at contract
  cases outcome with
  | Err error =>
    cases error <;> simp [differentCachedP, p, q, r, pToQ, Issy.stableUnion,
      _root_.Belle.NamedFormula.Source.toCanonicalFormula] at contract
  | Ok output =>
    have context : output.hypotheses.val =
        (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeOutput).hypotheses.val := by
      simpa [mergeOutput, differentCachedP, pToQ, p, q, r, Issy.stableUnion,
        _root_.Belle.NamedFormula.Source.toCanonicalTheorem,
        _root_.Belle.NamedFormula.Source.toCanonicalFormula] using contract.2.2.1
    have result : output.conclusion =
        (_root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeOutput).conclusion := by
      simpa [mergeOutput, _root_.Belle.NamedFormula.Source.toCanonicalTheorem] using contract.2.1
    have same : output = _root_.Belle.NamedFormula.Source.toCanonicalTheorem mergeOutput := by
      cases output
      apply congrArg₂ issy_core.kernel.Theorem.mk
      · exact Subtype.ext context
      · exact result
    simpa only [same] using returned

private theorem eliminate_pToQ_actual :
    belle.kernel.Theorem.eliminate assumedPToQ assumedP = ok (.Ok provedQ) := by
  apply (KernelTransport.eliminate_result_iff assumedPToQ assumedP (ok (.Ok provedQ))).mpr
  exact canonical_provedQ

private theorem eliminate_qToR_actual :
    belle.kernel.Theorem.eliminate assumedQToR provedQ = ok (.Ok provedR) := by
  apply (KernelTransport.eliminate_result_iff assumedQToR provedQ (ok (.Ok provedR))).mpr
  exact canonical_provedR

private theorem introduce_p_actual :
    belle.kernel.Theorem.introduce provedR p = ok (.Ok chain) := by
  apply (KernelTransport.introduce_result_iff provedR p (ok (.Ok chain))).mpr
  exact canonical_chain

/-- The six selected captured calls produce the implication chain with its exact
ordered contexts: `[P → Q, P]`, then `[Q → R, P → Q, P]`, then `[Q → R, P → Q]`. -/
theorem chain_rule_returns :
    belle.kernel.Theorem.assume qToR = ok assumedQToR ∧
    belle.kernel.Theorem.assume pToQ = ok assumedPToQ ∧
    belle.kernel.Theorem.assume p = ok assumedP ∧
    belle.kernel.Theorem.eliminate assumedPToQ assumedP = ok (.Ok provedQ) ∧
    belle.kernel.Theorem.eliminate assumedQToR provedQ = ok (.Ok provedR) ∧
    belle.kernel.Theorem.introduce provedR p = ok (.Ok chain) :=
  ⟨assume_qToR_actual, assume_pToQ_actual, assume_p_actual,
    eliminate_pToQ_actual, eliminate_qToR_actual, introduce_p_actual⟩

/-- Discharge removes every exact `P`, retaining both `Q` occurrences and the
syntactically equal atom whose cached node count differs. -/
theorem discharge_removes_all_exact_occurrences :
    belle.kernel.Theorem.introduce dischargeSource p = ok (.Ok dischargeOutput) := by
  apply (KernelTransport.introduce_result_iff dischargeSource p (ok (.Ok dischargeOutput))).mpr
  exact canonical_discharge

/-- Merge retains left duplicates and appends new right entries in order.
The two cache-distinct `P` records remain separate; repeated exact entries are skipped. -/
theorem ordered_merge_deduplicates_exact_caches :
    belle.kernel.Theorem.eliminate mergeFunction mergeArgument = ok (.Ok mergeOutput) := by
  apply (KernelTransport.eliminate_result_iff mergeFunction mergeArgument (ok (.Ok mergeOutput))).mpr
  exact canonical_ordered_merge

/-- Provenance uses the selected actual rule returns, including the final order. -/
theorem chain_history : KernelHistory chain :=
  .introduce
    (.eliminate (.assume qToR_admitted assume_qToR_actual)
      (.eliminate (.assume pToQ_admitted assume_pToQ_actual)
        (.assume p_admitted assume_p_actual) eliminate_pToQ_actual)
      eliminate_qToR_actual)
    p_admitted introduce_p_actual

/-- The actual history supplies derivability; successful interpretation and
occurrence-local atom resolution connect it to the emitted program roots. -/
theorem chain_history_forcing {W : Type u} [Preorder W] :
    ∃ verified : TheoremInterpretation chain vocabulary storage after limits targets conclusion owner,
      ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin 3)) (world : W),
        (∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨root.val, bound⟩)) →
        model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
          le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) :=
  interpret_kernel_history_forcing chain vocabulary storage after limits targets conclusion 7 owner
    chain_history (by decide) chain_inputs chain_conclusion_resolved chain_interpret_actual

end Minerva.Verification.Belle.NamedFormula.KernelExamples

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_interpret_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_interpret_actual
/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_work_refusal_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_work_refusal_actual
/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_exact_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_exact_fields
/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_excess_tail_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_excess_tail_preserved
/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_whole_postorder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_whole_postorder
/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_packet

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.maximum_cached_premise_overflows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.maximum_cached_premise_overflows

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.representable_cached_nodes_refused' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.representable_cached_nodes_refused

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.clone_preserves_malformed_caches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.clone_preserves_malformed_caches

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.same_syntax_different_caches_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.same_syntax_different_caches_mismatch

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_rule_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_rule_returns

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.discharge_removes_all_exact_occurrences' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.discharge_removes_all_exact_occurrences

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.ordered_merge_deduplicates_exact_caches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.ordered_merge_deduplicates_exact_caches

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_history

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_history_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_history_forcing

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_retry_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_retry_actual

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_refusal_retry_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelExamples.chain_refusal_retry_actual
