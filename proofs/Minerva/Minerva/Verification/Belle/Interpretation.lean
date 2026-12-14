import Minerva.Verification.Belle.Lowering

/-! Production Formula-subject success retains the compiler's program meaning. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula

structure Finished (subject : belle.interpretation.Subject)
    (vocabulary : belle.interpretation.Vocabulary) (nodes : Slice intuit.formula.Node)
    (roots : alloc.vec.Vec Usize) (limits : intuit.error.Limits) (remaining : Usize)
    (result : core.result.Result Usize belle.interpretation.Error)
    (owner : belle.interpretation.Interpretation) : Prop where
  completed : ∃ root, result = .Ok root
  subjectEqual : owner.subject = subject
  vocabularyEqual : owner.vocabulary = vocabulary
  formulaEqual : owner.formula = ⟨Slice.len vocabulary.names, nodes⟩
  rootsEqual : owner.roots = roots
  ready : Intuit.Formula.Ready (Slice.len vocabulary.names) nodes { limits with work := remaining }
  charged : owner.work.val + remaining.val = limits.work.val + nodes.val.length

/-- Every Result layer is read from the actual finalizer return. -/
theorem finish_returned (subject : belle.interpretation.Subject)
    (vocabulary : belle.interpretation.Vocabulary) (nodes : Slice intuit.formula.Node)
    (roots : alloc.vec.Vec Usize) (limits : intuit.error.Limits) (remaining : Usize)
    (result : core.result.Result Usize belle.interpretation.Error)
    (owner : belle.interpretation.Interpretation)
    (returned : belle.interpretation.finish_lowering result subject vocabulary nodes roots limits remaining =
      ok (.Ok owner)) : Finished subject vocabulary nodes roots limits remaining result owner := by
  rw [belle.interpretation.finish_lowering] at returned
  cases result with
  | Err error =>
    simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
      bind_tc_ok, ite_true, belle.interpretation.into_lowering_error, core.result.Result.err,
      core.option.Option.unwrap] at returned
    cases returned
  | Ok root =>
    simp only [belle.interpretation.lowering_failed, belle.interpretation.lowering_status,
      bind_tc_ok] at returned
    obtain ⟨constructed, constructedRun, rest⟩ := bind_success _ _ _ returned
    cases constructed with
    | Err error =>
      cases error <;>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          belle.interpretation.Error.Insts.CoreConvertFromError.from] at rest
      all_goals cases rest
    | Ok formula =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok] at rest
      obtain ⟨used, usedRun, rest⟩ := bind_success _ _ _ rest
      obtain ⟨total, totalRun, rest⟩ := bind_success _ _ _ rest
      have equal := core.result.Result.Ok.inj (Result.ok.inj rest)
      subst owner
      have constructed := (Intuit.Formula.new_eq_ok_iff _ _ _ _).mp constructedRun
      have usedValue := UScalar.sub_equiv limits.work remaining
      rw [usedRun] at usedValue
      have totalValue := UScalar.add_equiv used (Slice.len nodes)
      rw [totalRun] at totalValue
      refine ⟨⟨root, rfl⟩, rfl, rfl, constructed.1, rfl, constructed.2, ?_⟩
      simp only
      have nodeLength : (Slice.len nodes).val = nodes.val.length := by simp
      omega

structure FormulaInterpretation (source : belle.formula.Formula)
    (vocabulary : belle.interpretation.Vocabulary) (before after : Slice intuit.formula.Node)
    (target : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation) : Prop where
  subjectEqual : owner.subject = .Formula source
  vocabularyEqual : owner.vocabulary = vocabulary
  atomsEqual : owner.formula.atoms = Slice.len vocabulary.names
  nodeLength : owner.formula.nodes.val.length = source.nodes.val
  nonempty : owner.formula.nodes.val.length ≠ 0
  valid : Intuit.Formula.Valid vocabulary.names.val.length owner.formula.nodes
  rootMeaning : (Intuit.Formula.program owner.formula.nodes valid owner.formula.nodes.val.length le_rfl).formulas
    ⟨owner.formula.nodes.val.length - 1, by omega⟩ = Minerva.Integration.IssyIntuit.embed target
  writeback : nodePrefix after source.nodes.val = owner.formula.nodes
  outside : Outside before after 0 source.nodes.val
  rootsEmpty : owner.roots.val = []
  charged : owner.work.val = work + source.nodes.val
  layout : Postorder owner.formula.nodes 0 target source.nodes.val

/-- Cache and atom admission concern the actual transported source. No program
meaning is assumed: it is obtained from the complete production return. -/
theorem interpret_formula_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.formula.Formula) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (target : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation)
    (unique : vocabulary.names.val.Nodup) (admitted : Admitted source)
    (resolved : Resolved primitives.deref vocabulary.names (decoded source) target work)
    (returned : belle.interpretation.Subject.interpret (.Formula source) vocabulary before limits =
      ok (.Ok owner, after)) :
    FormulaInterpretation source vocabulary before after target work owner := by
  rw [belle.interpretation.Subject.interpret, belle.interpretation.bound] at returned
  by_cases atomOver : Slice.len vocabulary.names > limits.atoms
  · simp only [atomOver, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      belle.interpretation.Error.Insts.CoreConvertFromRefusal.from] at returned
    cases returned
  · simp only [atomOver, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      belle.interpretation.Subject.required_nodes, belle.formula.Formula.node_count] at returned
    rw [belle.interpretation.bound] at returned
    by_cases nodeOver : source.nodes > limits.nodes
    · simp only [nodeOver, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        belle.interpretation.Error.Insts.CoreConvertFromRefusal.from] at returned
      cases returned
    · simp only [nodeOver, ite_false, bind_tc_ok] at returned
      by_cases short : Slice.len before < source.nodes
      · simp only [short, ite_true, core.convert.IntoFrom.into,
          belle.interpretation.Error.Insts.CoreConvertFromRefusal.from, bind_tc_ok] at returned
        cases returned
      · have capacity : source.nodes.val ≤ before.val.length := by simpa using le_of_not_gt short
        rw [if_neg short, borrow_prefix_exact before source.nodes capacity] at returned
        simp only [bind_tc_ok] at returned
        obtain ⟨⟨result, output, compiler, roots⟩, subjectRun, rest⟩ := bind_success _ _ _ returned
        rw [belle.interpretation.Subject.lower] at subjectRun
        obtain ⟨⟨actualResult, actualOutput, actualCompiler⟩, lowerRun, subjectReturn⟩ :=
          bind_success _ _ _ subjectRun
        have subjectEqual := Result.ok.inj subjectReturn
        have resultEqual := (Prod.mk.inj subjectEqual).1
        have outputEqual := (Prod.mk.inj ((Prod.mk.inj subjectEqual).2)).1
        have compilerEqual := (Prod.mk.inj ((Prod.mk.inj ((Prod.mk.inj subjectEqual).2)).2)).1
        have rootsEqual := (Prod.mk.inj ((Prod.mk.inj ((Prod.mk.inj subjectEqual).2)).2)).2
        subst actualResult actualOutput actualCompiler
        obtain ⟨finished, finishRun, finalReturn⟩ := bind_success _ _ _ rest
        have equal := Prod.mk.inj (Result.ok.inj finalReturn)
        rw [equal.1, ← rootsEqual] at finishRun
        have finished := finish_returned (.Formula source) vocabulary output
          (alloc.vec.Vec.with_capacity Usize 0#usize) limits compiler.budget.remaining result owner finishRun
        obtain ⟨root, rootEqual⟩ := finished.completed
        rw [rootEqual] at lowerRun
        let initial : belle.interpretation.Compiler :=
          { written := 0#usize, budget := { remaining := limits.work } }
        have lowered := lower_returned source vocabulary.names target work
          (nodePrefix before source.nodes.val) output initial compiler root .Conclusion unique admitted resolved
          (prefix_valid_zero _ _) (by
            simp only [initial]
            rw [prefix_length before source.nodes.val capacity]
            simp) lowerRun
        have written : compiler.written.val = source.nodes.val := by simpa [initial] using lowered.written
        have outputLength : output.val.length = source.nodes.val :=
          lowered.outside.1.trans (prefix_length before source.nodes.val capacity)
        have outputValid : Intuit.Formula.Valid vocabulary.names.val.length output := by
          have valid := lowered.valid.2
          rw [written, ← outputLength, node_prefix_self] at valid
          exact valid
        have nonempty : output.val.length ≠ 0 := by
          rw [outputLength]
          exact Nat.ne_of_gt (admitted_nodes_positive source admitted)
        have full : PrefixValid vocabulary.names.val.length output output.val.length :=
          ⟨le_rfl, by simpa only [node_prefix_self] using outputValid⟩
        have rootIndex : root.val = output.val.length - 1 := by
          have := lowered.lastRoot
          omega
        have aligned := meaning_congr lowered.valid full (written.trans outputLength.symm)
          ⟨root.val, lowered.rootBound⟩ ⟨output.val.length - 1, by omega⟩ rootIndex
        have semantic := (meaning_complete output outputValid ⟨output.val.length - 1, by omega⟩).symm.trans
          (aligned.symm.trans lowered.semantic)
        have ownerLength : owner.formula.nodes.val.length = source.nodes.val := by
          simpa only [finished.formulaEqual] using outputLength
        have ownerNonempty : owner.formula.nodes.val.length ≠ 0 := by
          simpa only [finished.formulaEqual] using nonempty
        have ownerValid : Intuit.Formula.Valid vocabulary.names.val.length owner.formula.nodes := by
          simpa only [finished.formulaEqual] using outputValid
        refine ⟨finished.subjectEqual, finished.vocabularyEqual, ?_, ownerLength, ownerNonempty,
          ownerValid, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [finished.formulaEqual]
        · exact (program_root_congr owner.formula.nodes output ownerValid outputValid ownerNonempty nonempty
            (congrArg intuit.formula.Formula.nodes finished.formulaEqual)).trans semantic
        · rw [← equal.2, ← outputLength, writeback_prefix before output (by omega)]
          simp only [finished.formulaEqual]
        · rw [← equal.2, ← outputLength]
          exact writeback_outside before output
        · rw [finished.rootsEqual]
          rfl
        · have := lowered.charged
          have := finished.charged
          simp only [initial] at *
          omega
        · simpa [finished.formulaEqual, written, initial] using lowered.layout

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.finish_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.finish_returned
/-- info: 'Minerva.Verification.Belle.NamedFormula.interpret_formula_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.interpret_formula_returned
