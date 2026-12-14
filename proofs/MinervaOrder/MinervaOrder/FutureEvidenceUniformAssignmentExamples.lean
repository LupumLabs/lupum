import MinervaOrder.FutureEvidenceUniformAssignment
import MinervaOrder.FutureEvidenceCurrentWitness

/-! Coherence at each behavior does not imply uniformity of the family. -/

namespace MinervaOrder.FutureEvidence.Assignment.UniformExamples

open CategoryTheory FreeTransport

def currentCount {c : Fin 2} (R : Behavior chainValues c) : Assignment R where
  app _ _ _ := (R.app (𝟙 c)).card
  coherent _ _ _ _ := rfl

theorem currentCount_not_uniform :
    ¬ ∃ family : Uniform chainValues PUnit,
      ∀ (c : Fin 2) (R : Behavior chainValues c), family.app R PUnit.unit = currentCount R := by
  rintro ⟨family, agrees⟩
  have current : (late.restrict (toLast 0)).app (𝟙 1) = {true} :=
    CurrentWitness.late_restrict_current
  have member : true ∈ (late.restrict (toLast 0)).app (𝟙 1) := by
    rw [current]
    exact Finset.mem_singleton_self true
  have moved := congrArg
    (fun s : Assignment (late.restrict (toLast 0)) => s.app (𝟙 1) true member)
    (family.world late (toLast 0) PUnit.unit)
  rw [agrees, agrees] at moved
  change (late.app (𝟙 0)).card = ((late.restrict (toLast 0)).app (𝟙 1)).card at moved
  rw [late_current, current] at moved
  change (0 : ℕ) = 1 at moved
  exact Nat.zero_ne_one moved

end MinervaOrder.FutureEvidence.Assignment.UniformExamples

/-- info: 'MinervaOrder.FutureEvidence.Assignment.UniformExamples.currentCount_not_uniform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.UniformExamples.currentCount_not_uniform
