import Minerva.Verification.Belle.KernelTransport
import Minerva.Verification.Belle.TheoremSemantics

/-! Successful selected Belle calls reuse canonical kernel preservation. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std Result
open belle_named_formula
open _root_.Belle.NamedFormula.Source

universe u

/-- Reachability through actual assume, introduce and eliminate returns. Formula
admission is required at inputs to the history, not for raw result transport. -/
inductive KernelHistory : belle.kernel.Theorem → Prop where
  | assume {proposition output} (admitted : Admitted proposition)
      (returned : belle.kernel.Theorem.assume proposition = ok output) : KernelHistory output
  | introduce {self premise output} (prior : KernelHistory self) (admitted : Admitted premise)
      (returned : belle.kernel.Theorem.introduce self premise = ok (.Ok output)) : KernelHistory output
  | eliminate {self argument output} (function : KernelHistory self) (value : KernelHistory argument)
      (returned : belle.kernel.Theorem.eliminate self argument = ok (.Ok output)) : KernelHistory output

theorem KernelHistory.to_inferred {source : belle.kernel.Theorem} (history : KernelHistory source) :
    Issy.Inferred (toCanonicalTheorem source) := by
  induction history with
  | @assume proposition output admitted returned =>
    apply Issy.Inferred.assume admitted
    simpa only [KernelTransport.toCanonicalAssumeResult] using
      (KernelTransport.assume_result_iff proposition (ok output)).mp returned
  | @introduce self premise output _ admitted returned prior =>
    apply Issy.Inferred.introduce prior admitted
    simpa only [KernelTransport.toCanonicalRuleResult, KernelTransport.toCanonicalRuleOutcome] using
      (KernelTransport.introduce_result_iff self premise (ok (.Ok output))).mp returned
  | @eliminate self argument output _ _ returned function value =>
    apply Issy.Inferred.eliminate function value
    simpa only [KernelTransport.toCanonicalRuleResult, KernelTransport.toCanonicalRuleOutcome] using
      (KernelTransport.eliminate_result_iff self argument (ok (.Ok output))).mp returned

/-- This is validity of the exact transported record, including its ordered context. -/
theorem KernelHistory.valid {source : belle.kernel.Theorem} (history : KernelHistory source) :
    Issy.SequentValid (toCanonicalTheorem source) := history.to_inferred.valid

/-- Actual kernel history supplies the canonical premise of the existing theorem
interpretation forcing result. The emitted roots and conclusion remain exact. -/
theorem interpret_kernel_history_forcing [primitives : _root_.Belle.NamedFormula.Primitives]
    (source : belle.kernel.Theorem) (vocabulary : belle.interpretation.Vocabulary)
    (before after : Slice intuit.formula.Node) (limits : intuit.error.Limits)
    (targets : List (Minerva.Issy.Formula (Fin vocabulary.names.val.length)))
    (conclusion : Minerva.Issy.Formula (Fin vocabulary.names.val.length)) (work : Nat)
    (owner : belle.interpretation.Interpretation) (history : KernelHistory source)
    (unique : vocabulary.names.val.Nodup)
    (inputs : ResolvedFormulas primitives.deref vocabulary.names source.hypotheses.val targets)
    (resolved : Resolved primitives.deref vocabulary.names (decoded source.conclusion) conclusion work)
    (returned : belle.interpretation.Subject.interpret (.Theorem source) vocabulary before limits =
      ok (.Ok owner, after)) {W : Type u} [Preorder W] :
    ∃ verified : TheoremInterpretation source vocabulary before after limits targets conclusion owner,
      ∀ (model : MinervaOrder.Intuitionistic.Model W (Fin vocabulary.names.val.length)) (world : W),
        (∀ root ∈ owner.roots.val, ∀ bound : root.val < owner.formula.nodes.val.length,
          model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
            le_rfl).formulas ⟨root.val, bound⟩)) →
        model.Forces world ((Intuit.Formula.program owner.formula.nodes verified.valid owner.formula.nodes.val.length
          le_rfl).formulas ⟨owner.formula.nodes.val.length - 1, by have := verified.nonempty; omega⟩) := by
  exact interpret_theorem_forcing source vocabulary before after limits targets conclusion work owner
    history.valid unique inputs resolved returned

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelHistory.to_inferred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelHistory.to_inferred

/-- info: 'Minerva.Verification.Belle.NamedFormula.KernelHistory.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.KernelHistory.valid

/-- info: 'Minerva.Verification.Belle.NamedFormula.interpret_kernel_history_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.interpret_kernel_history_forcing
