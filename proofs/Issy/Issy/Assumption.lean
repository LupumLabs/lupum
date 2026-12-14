import Issy.Formula
import Minerva.Issy.Interpretation

namespace Issy

open Aeneas Aeneas.Std Result issy_core Minerva.Issy

def assumption (proposition : formula.Formula) : kernel.Theorem :=
  ⟨⟨[proposition], by simp; scalar_tac⟩, proposition⟩

theorem assume_exact (proposition : formula.Formula) :
    issy_core.assume proposition = ok (assumption proposition) := by
  rw [issy_core.assume, kernel.Theorem.assume]
  simp only [formula.Formula.Insts.CoreCloneClone.clone, copy_tree_exact, bind_tc_ok]
  rfl

def assumptionEvidence (proposition : formula.Formula) :
    Derivation ((assumption proposition).hypotheses.val.map decode)
      (decode (assumption proposition).conclusion) := .hypothesis .here

universe u

theorem assumptionEvidence_interpret (proposition : formula.Formula)
    (atoms : String → Type u) (witness : (decode proposition).Witness atoms) :
    (assumptionEvidence proposition).interpret atoms
      (Environment.extend (Environment.empty atoms) witness) = witness := rfl

end Issy

/-- info: 'Issy.assumption' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.assumption

/-- info: 'Issy.assume_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.assume_exact

/-- info: 'Issy.assumptionEvidence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.assumptionEvidence

/-- info: 'Issy.assumptionEvidence_interpret' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.assumptionEvidence_interpret
