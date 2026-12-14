import Minerva.Verification.Belle.TheoremLowering
import Minerva.Verification.Belle.Interpretation

/-! The actual Theorem-subject return retains its ordered open sequent. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula

def ProgramRoots {atoms : Nat} (nodes : Slice intuit.formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes)
    (targets : List (Minerva.Issy.Formula (Fin atoms))) (roots : List Usize) : Prop :=
  List.Forall₂ (fun target root => ∃ bound : root.val < nodes.val.length,
    (Intuit.Formula.program nodes valid nodes.val.length le_rfl).formulas ⟨root.val, bound⟩ =
      Minerva.Integration.IssyIntuit.embed target) targets roots

theorem root_meanings_complete {atoms stop : Nat} {nodes : Slice intuit.formula.Node}
    {targets : List (Minerva.Issy.Formula (Fin atoms))} {roots : List Usize}
    (prior : PrefixValid atoms nodes stop) (valid : Intuit.Formula.Valid atoms nodes)
    (length : stop = nodes.val.length) (meanings : RootMeanings prior targets roots) :
    ProgramRoots nodes valid targets roots := by
  apply meanings.imp
  rintro formula root ⟨bound, semantic⟩
  have full : PrefixValid atoms nodes nodes.val.length :=
    ⟨le_rfl, by simpa only [node_prefix_self] using valid⟩
  have indexBound : root.val < nodes.val.length := by omega
  refine ⟨indexBound, ?_⟩
  exact (meaning_complete nodes valid ⟨root.val, indexBound⟩).symm.trans
    ((meaning_congr prior full length ⟨root.val, bound⟩ ⟨root.val, indexBound⟩ rfl).symm.trans semantic)

structure TheoremInterpretation [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length))
    (owner : belle.interpretation.Interpretation) : Prop where
  subjectEqual : owner.subject = .Theorem source
  vocabularyEqual : owner.vocabulary = vocabulary
  atomsEqual : owner.formula.atoms = Slice.len vocabulary.names
  nodeLength : owner.formula.nodes.val.length = theoremNodes source
  nonempty : owner.formula.nodes.val.length ≠ 0
  valid : Intuit.Formula.Valid vocabulary.names.val.length owner.formula.nodes
  rootMeaning : (Intuit.Formula.program owner.formula.nodes valid owner.formula.nodes.val.length le_rfl).formulas
    ⟨owner.formula.nodes.val.length - 1, by omega⟩ = Minerva.Integration.IssyIntuit.embed conclusion
  hypothesisLayout : HypothesisLayout owner.formula.nodes 0 source.hypotheses.val targets owner.roots.val
    (sourceNodes source.hypotheses.val)
  hypothesisMeanings : ProgramRoots owner.formula.nodes valid targets owner.roots.val
  rootCoordinates : owner.roots.val.map (fun root => root.val) = hypothesisRoots 0 source.hypotheses.val
  rootCount : owner.roots.val.length = source.hypotheses.val.length
  conclusionLayout : Postorder owner.formula.nodes (sourceNodes source.hypotheses.val) conclusion (theoremNodes source)
  writeback : nodePrefix after (theoremNodes source) = owner.formula.nodes
  outside : Outside before after 0 (theoremNodes source)
  charged : owner.work.val = 2 * theoremNodes source + comparisonSum targets + comparisonWork conclusion
  lowering : ∃ root compiler,
    belle.interpretation.Subject.lower (.Theorem source) vocabulary.names
      (nodePrefix before (theoremNodes source))
      { written := 0#usize, budget := { remaining := limits.work } }
      (alloc.vec.Vec.with_capacity Usize (Slice.len (alloc.vec.Vec.deref source.hypotheses))) =
        ok (.Ok root, owner.formula.nodes, compiler, owner.roots) ∧
    TheoremLowered source vocabulary.names targets conclusion (nodePrefix before (theoremNodes source))
      owner.formula.nodes { written := 0#usize, budget := { remaining := limits.work } } compiler root
      (alloc.vec.Vec.with_capacity Usize (Slice.len (alloc.vec.Vec.deref source.hypotheses))) owner.roots

/-- Required nodes, lowering, final validation, and writeback all come from the
captured production return. Derivability is a separate semantic premise. -/
theorem interpret_theorem_returned [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation)
    (unique : vocabulary.names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref vocabulary.names source.hypotheses.val targets)
    (admitted : Admitted source.conclusion)
    (resolved : Resolved primitives.deref vocabulary.names (decoded source.conclusion) conclusion work)
    (returned : belle.interpretation.Subject.interpret (.Theorem source) vocabulary before limits =
      ok (.Ok owner, after)) :
    TheoremInterpretation source vocabulary before after limits targets conclusion owner := by
  rw [belle.interpretation.Subject.interpret, belle.interpretation.bound] at returned
  by_cases atomOver : Slice.len vocabulary.names > limits.atoms
  · simp only [atomOver, ite_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      belle.interpretation.Error.Insts.CoreConvertFromRefusal.from] at returned
    cases returned
  · simp only [atomOver, ite_false, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at returned
    obtain ⟨required, requiredRun, rest⟩ := bind_success _ _ _ returned
    have requiredValue := theorem_required_nodes_returned source required requiredRun
    rw [belle.interpretation.bound] at rest
    by_cases nodeOver : required > limits.nodes
    · simp only [nodeOver, ite_true, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        belle.interpretation.Error.Insts.CoreConvertFromRefusal.from] at rest
      cases rest
    · simp only [nodeOver, ite_false, bind_tc_ok] at rest
      by_cases short : Slice.len before < required
      · simp only [short, ite_true, core.convert.IntoFrom.into,
          belle.interpretation.Error.Insts.CoreConvertFromRefusal.from, bind_tc_ok] at rest
        cases rest
      · have capacity : required.val ≤ before.val.length := by simpa using le_of_not_gt short
        rw [if_neg short, borrow_prefix_exact before required capacity] at rest
        simp only [bind_tc_ok, belle.kernel.Theorem.impl.hypotheses] at rest
        obtain ⟨⟨result, output, compiler, roots⟩, subjectRun, rest⟩ := bind_success _ _ _ rest
        obtain ⟨finishedResult, finishRun, finalReturn⟩ := bind_success _ _ _ rest
        have equal := Prod.mk.inj (Result.ok.inj finalReturn)
        rw [equal.1] at finishRun
        have finished := finish_returned (.Theorem source) vocabulary output roots limits
          compiler.budget.remaining result owner finishRun
        obtain ⟨root, rootEqual⟩ := finished.completed
        rw [rootEqual, requiredValue] at subjectRun
        let initial : belle.interpretation.Compiler :=
          { written := 0#usize, budget := { remaining := limits.work } }
        let initialRoots := alloc.vec.Vec.with_capacity Usize (Slice.len (alloc.vec.Vec.deref source.hypotheses))
        have lowered := lower_theorem_returned source vocabulary.names targets conclusion work
          (nodePrefix before (theoremNodes source)) output initial compiler root initialRoots roots unique inputs
          admitted resolved (prefix_valid_zero _ _) (by
            simp only [initial]
            rw [prefix_length before (theoremNodes source) (by omega)]
            simp) subjectRun
        have written : compiler.written.val = theoremNodes source := by simpa [initial] using lowered.written
        have outputLength : output.val.length = theoremNodes source :=
          lowered.outside.1.trans (prefix_length before (theoremNodes source) (by omega))
        have outputValid : Intuit.Formula.Valid vocabulary.names.val.length output := by
          have valid := lowered.valid.2
          rw [written, ← outputLength, node_prefix_self] at valid
          exact valid
        have nonempty : output.val.length ≠ 0 := by
          have positive := admitted_nodes_positive source.conclusion admitted
          rw [outputLength, theoremNodes]
          omega
        have full : PrefixValid vocabulary.names.val.length output output.val.length :=
          ⟨le_rfl, by simpa only [node_prefix_self] using outputValid⟩
        have rootIndex : root.val = output.val.length - 1 := by
          have := lowered.lastRoot
          omega
        have aligned := meaning_congr lowered.valid full (written.trans outputLength.symm)
          ⟨root.val, lowered.rootBound⟩ ⟨output.val.length - 1, by omega⟩ rootIndex
        have semantic := (meaning_complete output outputValid ⟨output.val.length - 1, by omega⟩).symm.trans
          (aligned.symm.trans lowered.conclusionMeaning)
        obtain ⟨recordedRoots, rootsEqual, layout, meanings, calls⟩ := lowered.hypotheses
        have rootsValue : roots.val = recordedRoots := by simpa [initialRoots, alloc.vec.Vec.with_capacity] using rootsEqual
        have finalLayout : HypothesisLayout output 0 source.hypotheses.val targets roots.val
            (sourceNodes source.hypotheses.val) := by simpa [initial, rootsValue] using layout
        have finalMeanings : ProgramRoots output outputValid targets roots.val := by
          rw [rootsValue]
          exact root_meanings_complete lowered.valid outputValid (written.trans outputLength.symm) meanings
        have finalRoots := hypothesis_layout_roots finalLayout
        have finalRootCount : roots.val.length = source.hypotheses.val.length := by
          have count := congrArg List.length finalRoots
          simpa only [List.length_map, hypothesis_roots_length] using count
        have ownerNodes := congrArg intuit.formula.Formula.nodes finished.formulaEqual
        have ownerLength : owner.formula.nodes.val.length = theoremNodes source := by
          simpa only [finished.formulaEqual] using outputLength
        have ownerNonempty : owner.formula.nodes.val.length ≠ 0 := by
          simpa only [finished.formulaEqual] using nonempty
        have ownerValid : Intuit.Formula.Valid vocabulary.names.val.length owner.formula.nodes := by
          simpa only [finished.formulaEqual] using outputValid
        refine ⟨finished.subjectEqual, finished.vocabularyEqual, ?_, ownerLength, ownerNonempty,
          ownerValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [finished.formulaEqual]
        · exact (program_root_congr owner.formula.nodes output ownerValid outputValid ownerNonempty nonempty ownerNodes).trans semantic
        · simpa only [finished.formulaEqual, finished.rootsEqual] using finalLayout
        · simpa only [finished.formulaEqual, finished.rootsEqual] using finalMeanings
        · simpa only [finished.rootsEqual] using finalRoots
        · simpa only [finished.rootsEqual] using finalRootCount
        · simpa [finished.formulaEqual, written, initial] using lowered.conclusionLayout
        · rw [← equal.2, ← outputLength, writeback_prefix before output (by omega)]
          simp only [finished.formulaEqual]
        · rw [← equal.2, ← outputLength]
          exact writeback_outside before output
        · have cost := lowered.charged
          have finalCost := finished.charged
          simp only [initial] at cost
          omega
        · refine ⟨root, compiler, ?_, ?_⟩
          · simpa only [finished.formulaEqual, finished.rootsEqual, initial, initialRoots] using subjectRun
          · simpa only [finished.formulaEqual, finished.rootsEqual, initial, initialRoots] using lowered

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.root_meanings_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.root_meanings_complete
/-- info: 'Minerva.Verification.Belle.NamedFormula.interpret_theorem_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.interpret_theorem_returned
