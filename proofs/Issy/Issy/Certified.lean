import Issy.Formula
import Minerva.Issy.Interpretation
import ResultModel.Dependent

namespace Issy

open Aeneas Aeneas.Std Result issy_core Minerva.Issy
open MinervaExtract.ResultModel

variable {Γ : List (Minerva.Issy.Formula String)}

/-- Evidence comes from the supplied derivations and the exact generated return. -/
def applicationEvidence (function argument returned : formula.Formula)
    (accepted : function.apply argument = ok (.Ok returned))
    (functionProof : Derivation Γ (decode function))
    (argumentProof : Derivation Γ (decode argument)) : Derivation Γ (decode returned) :=
  .eliminate (apply_return_shape function argument returned accepted ▸ functionProof) argumentProof

def certifiedApply (function argument : formula.Formula)
    (functionProof : Derivation Γ (decode function))
    (argumentProof : Derivation Γ (decode argument)) :
    Dependent.Computation (Σ returned, Derivation Γ (decode returned)) formula.ApplicationError :=
  Dependent.certifyType (fun returned => Derivation Γ (decode returned))
    (function.apply argument)
    (fun returned accepted => applicationEvidence function argument returned accepted
      functionProof argumentProof)

theorem certifiedApply_erases (function argument : formula.Formula)
    (functionProof : Derivation Γ (decode function))
    (argumentProof : Derivation Γ (decode argument)) :
    Dependent.chain (certifiedApply function argument functionProof argumentProof)
      (fun certified => ok (.Ok certified.fst)) = function.apply argument :=
  Dependent.certifyType_erases _ _ _

theorem certifiedApply_return (premise consequent : formula.Formula) (nodes depth : Usize)
    (functionProof : Derivation Γ (.imp (decode premise) (decode consequent)))
    (argumentProof : Derivation Γ (decode premise)) :
    certifiedApply (.mk (.Implication premise consequent) nodes depth) premise
      functionProof argumentProof = ok (.Ok ⟨consequent, .eliminate functionProof argumentProof⟩) := by
  have returned : (formula.Formula.mk (.Implication premise consequent) nodes depth).apply premise =
      ok (.Ok consequent) := by simp [apply_implication]
  unfold certifiedApply
  rw [Dependent.certifyType_of_return _ _ _ _ returned]
  rfl

universe u

theorem applicationEvidence_interpret (premise consequent : formula.Formula) (nodes depth : Usize)
    (accepted : (formula.Formula.mk (.Implication premise consequent) nodes depth).apply premise =
      ok (.Ok consequent))
    (functionProof : Derivation Γ (.imp (decode premise) (decode consequent)))
    (argumentProof : Derivation Γ (decode premise))
    (atoms : String → Type u) (environment : Environment atoms Γ) :
    (applicationEvidence (.mk (.Implication premise consequent) nodes depth) premise consequent
      accepted functionProof argumentProof).interpret atoms environment =
      functionProof.interpret atoms environment (argumentProof.interpret atoms environment) := rfl

theorem applicationEvidence_beta (premise consequent : formula.Formula) (nodes depth : Usize)
    (accepted : (formula.Formula.mk (.Implication premise consequent) nodes depth).apply premise =
      ok (.Ok consequent))
    (body : Derivation (decode premise :: Γ) (decode consequent))
    (argumentProof : Derivation Γ (decode premise))
    (atoms : String → Type u) (environment : Environment atoms Γ) :
    (applicationEvidence (.mk (.Implication premise consequent) nodes depth) premise consequent
      accepted (.introduce body) argumentProof).interpret atoms environment =
      (body.instantiate argumentProof).interpret atoms environment := by
  rw [applicationEvidence_interpret, Derivation.interpret_instantiate]
  rfl

end Issy

/-- info: 'Issy.applicationEvidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.applicationEvidence

/-- info: 'Issy.certifiedApply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.certifiedApply

/-- info: 'Issy.certifiedApply_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.certifiedApply_erases

/-- info: 'Issy.certifiedApply_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.certifiedApply_return

/-- info: 'Issy.applicationEvidence_interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.applicationEvidence_interpret

/-- info: 'Issy.applicationEvidence_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.applicationEvidence_beta
