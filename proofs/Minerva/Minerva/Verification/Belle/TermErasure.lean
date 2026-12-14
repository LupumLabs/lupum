import Minerva.Verification.Belle.KernelHistory
import Issy.Inference

/-! Successful captured scoped erasure retains its advertised conclusion and
justifies its hypotheses in the supplied scope. Typing is not a totality premise. -/

namespace Minerva.Verification.Belle.NamedFormula.TermErasure

open Aeneas Aeneas.Std Result
open belle_named_formula
open _root_.Belle.NamedFormula.Source

universe u

/-- Slot association and cached rule equations, on the actual native carriers.
No erasure result, kernel history or per-subtree support bound is assumed. -/
inductive TreeTyping : List belle.formula.Formula → belle.term.Tree → Prop where
  | hypothesis {scope slot conclusion nodes depth}
      (lookup : scope[slot.val]? = some conclusion) (admitted : Admitted conclusion) :
      TreeTyping scope (.mk (.Variable slot) conclusion nodes depth)
  | introduce {scope domain body conclusion nodes depth}
      (typed : TreeTyping (domain :: scope) body) (admitted : Admitted domain)
      (cached : domain.implies body.conclusion = ok (.Ok conclusion)) :
      TreeTyping scope (.mk (.Introduce domain body) conclusion nodes depth)
  | eliminate {scope function argument conclusion nodes depth}
      (typedFunction : TreeTyping scope function) (typedArgument : TreeTyping scope argument)
      (cached : function.conclusion.apply argument.conclusion = ok (.Ok conclusion)) :
      TreeTyping scope (.mk (.Eliminate function argument) conclusion nodes depth)

/-- Complete actual output, with logical provenance and source association. -/
structure Erased (scope : List belle.formula.Formula) (tree : belle.term.Tree)
    (output : belle.kernel.Theorem) : Prop where
  history : KernelHistory output
  conclusion : output.conclusion = tree.conclusion
  hypotheses : ∀ proposition ∈ output.hypotheses.val, proposition ∈ scope

/-- All raw inner and outer result channels retain their actual branch order. -/
theorem introduce_result (domain : belle.formula.Formula) (body : belle.term.Tree)
    (conclusion : belle.formula.Formula) (nodes depth : Usize) :
    belle.term.Tree.erase (.mk (.Introduce domain body) conclusion nodes depth) = (do
      let result ← belle.term.Tree.erase body
      match result with
      | .Ok output => belle.kernel.Theorem.introduce output domain
      | .Err error => ok (.Err error)) := by
  rw [belle.term.Tree.erase]
  simp only [belle.term.Tree.node]
  cases returned : belle.term.Tree.erase body with
  | fail error => simp
  | div => simp
  | ok result => cases result <;> simp [
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem eliminate_result (function argument : belle.term.Tree)
    (conclusion : belle.formula.Formula) (nodes depth : Usize) :
    belle.term.Tree.erase (.mk (.Eliminate function argument) conclusion nodes depth) = (do
      let first ← belle.term.Tree.erase function
      match first with
      | .Err error => ok (.Err error)
      | .Ok left =>
          let second ← belle.term.Tree.erase argument
          match second with
          | .Ok right => belle.kernel.Theorem.eliminate left right
          | .Err error => ok (.Err error)) := by
  rw [belle.term.Tree.erase]
  simp only [belle.term.Tree.node]
  cases first : belle.term.Tree.erase function with
  | fail error => simp
  | div => simp
  | ok result => cases result with
    | Err error => simp [
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok left =>
      cases second : belle.term.Tree.erase argument with
      | fail error => simp [core.result.Result.Insts.CoreOpsTry.branch]
      | div => simp [core.result.Result.Insts.CoreOpsTry.branch]
      | ok answer => cases answer <;> simp [
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Public erasure preserves outer failures/divergence and turns a raw inner
refusal into the source's panic. This does not exhibit a reachable native refusal. -/
theorem term_result (source : belle.term.Term) :
    belle.term.Term.erase source = (do
      let result ← belle.term.Tree.erase source.tree
      match result with
      | .Ok output => ok output
      | .Err _ => fail .panic) := rfl

private theorem introduce_fields (self output : belle.kernel.Theorem)
    (premise conclusion : belle.formula.Formula) (history : KernelHistory self)
    (cached : premise.implies self.conclusion = ok (.Ok conclusion))
    (returned : belle.kernel.Theorem.introduce self premise = ok (.Ok output)) :
    output.conclusion = conclusion ∧
      ∀ proposition ∈ output.hypotheses.val,
        proposition ∈ self.hypotheses.val ∧ proposition ≠ premise := by
  have actual := (KernelTransport.introduce_result_iff self premise (ok (.Ok output))).mp returned
  have compiled := (KernelTransport.implies_result_iff premise self.conclusion (ok (.Ok conclusion))).mp cached
  change (toCanonicalFormula premise).implies (toCanonicalTheorem self).conclusion =
    ok (.Ok (toCanonicalFormula conclusion)) at compiled
  obtain ⟨hypotheses, filtered, equation⟩ :=
    Issy.introduce_exact (toCanonicalTheorem self) (toCanonicalFormula premise) history.valid.context.bounded
  rw [equation] at actual
  rw [compiled] at actual
  simp only [bind_tc_ok, KernelTransport.toCanonicalRuleResult,
    KernelTransport.toCanonicalRuleOutcome, Result.ok.injEq, core.result.Result.Ok.injEq] at actual
  have conclusionEq := congrArg issy_core.kernel.Theorem.conclusion actual
  have hypothesesEq := congrArg (fun result => result.hypotheses.val) actual
  refine ⟨(KernelTransport.formula_eq_iff output.conclusion conclusion).mp conclusionEq.symm, ?_⟩
  intro proposition member
  have included : toCanonicalFormula proposition ∈ (toCanonicalTheorem output).hypotheses.val := by
    exact List.mem_map.mpr ⟨proposition, member, rfl⟩
  rw [← hypothesesEq, filtered] at included
  obtain ⟨present, different⟩ := List.mem_filter.mp included
  obtain ⟨original, originalMember, same⟩ := List.mem_map.mp present
  have equal := (KernelTransport.formula_eq_iff original proposition).mp same
  refine ⟨equal ▸ originalMember, ?_⟩
  intro equalPremise
  simp [equalPremise] at different

private theorem eliminate_fields (self argument output : belle.kernel.Theorem)
    (conclusion : belle.formula.Formula) (history : KernelHistory self)
    (cached : self.conclusion.apply argument.conclusion = ok (.Ok conclusion))
    (returned : belle.kernel.Theorem.eliminate self argument = ok (.Ok output)) :
    output.conclusion = conclusion ∧
      ∀ proposition ∈ output.hypotheses.val,
        proposition ∈ self.hypotheses.val ∨ proposition ∈ argument.hypotheses.val := by
  have actual := (KernelTransport.eliminate_result_iff self argument (ok (.Ok output))).mp returned
  have compiled := (KernelTransport.apply_result_iff self.conclusion argument.conclusion (ok (.Ok conclusion))).mp cached
  change (toCanonicalTheorem self).conclusion.apply (toCanonicalTheorem argument).conclusion =
    ok (.Ok (toCanonicalFormula conclusion)) at compiled
  obtain ⟨merged, _, spec, equation⟩ :=
    Issy.eliminate_exact (toCanonicalTheorem self) (toCanonicalTheorem argument) history.valid.context.bounded
  rw [equation] at actual
  rw [compiled] at actual
  cases merged with
  | Err error => simp [KernelTransport.toCanonicalRuleResult,
      KernelTransport.toCanonicalRuleOutcome] at actual
  | Ok hypotheses =>
    simp only [bind_tc_ok, KernelTransport.toCanonicalRuleResult,
      KernelTransport.toCanonicalRuleOutcome, Result.ok.injEq, core.result.Result.Ok.injEq] at actual
    have conclusionEq := congrArg issy_core.kernel.Theorem.conclusion actual
    have hypothesesEq := congrArg (fun result => result.hypotheses.val) actual
    refine ⟨(KernelTransport.formula_eq_iff output.conclusion conclusion).mp conclusionEq.symm, ?_⟩
    intro proposition member
    have included : toCanonicalFormula proposition ∈ (toCanonicalTheorem output).hypotheses.val :=
      List.mem_map.mpr ⟨proposition, member, rfl⟩
    rw [← hypothesesEq, spec.1] at included
    have choice := (Issy.stableUnion.member _ _ _).mp included
    rcases choice with left | right
    · obtain ⟨original, present, same⟩ := List.mem_map.mp left
      exact Or.inl ((KernelTransport.formula_eq_iff original proposition).mp same ▸ present)
    · obtain ⟨original, present, same⟩ := List.mem_map.mp right
      exact Or.inr ((KernelTransport.formula_eq_iff original proposition).mp same ▸ present)

/-- Success inversion follows each actual recursive return; raw failure and
refusal are never replaced by an assumed successful replay. -/
theorem tree_returned {scope tree output} (typed : TreeTyping scope tree)
    (returned : belle.term.Tree.erase tree = ok (.Ok output)) : Erased scope tree output := by
  induction typed generalizing output with
  | @hypothesis scope slot conclusion nodes depth lookup admitted =>
    simp only [belle.term.Tree.erase, belle.term.Tree.node, belle.term.Tree.conclusion,
      KernelTransport.formula_clone_exact, bind_tc_ok] at returned
    have assumed : belle.kernel.Theorem.assume conclusion = ok output := by
      cases equation : belle.kernel.Theorem.assume conclusion <;> simp_all
    have history : KernelHistory output := .assume admitted assumed
    have exactAssumption : belle.kernel.Theorem.assume conclusion =
        ok ⟨⟨[conclusion], by simp; scalar_tac⟩, conclusion⟩ := by
      simp only [belle.kernel.Theorem.assume, KernelTransport.formula_clone_exact, bind_tc_ok]
      rfl
    rw [exactAssumption] at assumed
    cases Result.ok.inj assumed
    refine ⟨history, rfl, ?_⟩
    intro proposition member
    simp only [List.mem_singleton] at member
    cases member
    exact List.mem_of_getElem? lookup
  | @introduce scope domain body conclusion nodes depth typed admitted cached ih =>
    rw [introduce_result] at returned
    cases child : belle.term.Tree.erase body with
    | fail error => simp [child] at returned
    | div => simp [child] at returned
    | ok result => cases result with
      | Err error => simp [child] at returned
      | Ok prior =>
        simp only [child, bind_tc_ok] at returned
        have erased := ih child
        have history : KernelHistory output := .introduce erased.history admitted returned
        obtain ⟨concluded, included⟩ := introduce_fields prior output domain conclusion erased.history
          (by simpa only [erased.conclusion] using cached) returned
        refine ⟨history, concluded, ?_⟩
        intro proposition member
        obtain ⟨present, different⟩ := included proposition member
        exact (List.mem_cons.mp (erased.hypotheses proposition present)).resolve_left different
  | @eliminate scope function argument conclusion nodes depth typedF typedA cached ihf iha =>
    rw [eliminate_result] at returned
    cases first : belle.term.Tree.erase function with
    | fail error => simp [first] at returned
    | div => simp [first] at returned
    | ok result => cases result with
      | Err error => simp [first] at returned
      | Ok left =>
        cases second : belle.term.Tree.erase argument with
        | fail error => simp [first, second] at returned
        | div => simp [first, second] at returned
        | ok result => cases result with
          | Err error => simp [first, second] at returned
          | Ok right =>
            simp only [first, second, bind_tc_ok] at returned
            have erasedF := ihf first
            have erasedA := iha second
            have history : KernelHistory output := .eliminate erasedF.history erasedA.history returned
            obtain ⟨concluded, included⟩ := eliminate_fields left right output conclusion erasedF.history
              (by simpa only [erasedF.conclusion, erasedA.conclusion] using cached) returned
            refine ⟨history, concluded, ?_⟩
            intro proposition member
            rcases included proposition member with fromF | fromA
            · exact erasedF.hypotheses proposition fromF
            · exact erasedA.hypotheses proposition fromA

theorem term_returned (source : belle.term.Term) (output : belle.kernel.Theorem)
    (typed : TreeTyping source.scope.val source.tree)
    (returned : belle.term.Term.erase source = ok output) :
    Erased source.scope.val source.tree output := by
  rw [term_result] at returned
  cases inner : belle.term.Tree.erase source.tree with
  | fail error => simp [inner] at returned
  | div => simp [inner] at returned
  | ok result => cases result with
    | Err error => simp [inner] at returned
    | Ok proved =>
      simp only [inner, bind_tc_ok, Result.ok.injEq] at returned
      cases returned
      exact tree_returned typed inner

/-- The exact erased output supplies provenance to the existing interpretation
contract. Forcing still requires the actual emitted hypotheses at the world. -/
theorem interpret_erased_forcing [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.term.Term) (output : belle.kernel.Theorem)
    (typed : TreeTyping source.scope.val source.tree)
    (erased : belle.term.Term.erase source = ok output)
    (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation)
    (unique : vocabulary.names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref vocabulary.names output.hypotheses.val targets)
    (resolved : Resolved primitives.deref vocabulary.names (decoded output.conclusion) conclusion work)
    (returned : belle.interpretation.Subject.interpret (.Theorem output) vocabulary before limits =
      ok (.Ok owner, after)) {W : Type u} [Preorder W] :
    ∃ association : Erased source.scope.val source.tree output,
      ∃ verified : TheoremInterpretation output vocabulary before after limits targets conclusion owner,
        ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin vocabulary.names.val.length)) (world : W),
          (∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
            model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
              le_rfl).formulas ⟨root.val, bound⟩)) →
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) := by
  have association := term_returned source output typed erased
  exact ⟨association, interpret_kernel_history_forcing output vocabulary before after limits
    targets conclusion work owner association.history unique inputs resolved returned⟩

end Minerva.Verification.Belle.NamedFormula.TermErasure

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasure.introduce_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasure.introduce_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasure.eliminate_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasure.eliminate_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasure.term_result' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasure.term_result

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasure.tree_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasure.tree_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasure.term_returned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasure.term_returned

/-- info: 'Minerva.Verification.Belle.NamedFormula.TermErasure.interpret_erased_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.TermErasure.interpret_erased_forcing
