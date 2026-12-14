import MinervaOrder.RankedProgram
import MinervaOrder.RankedLinking
import MinervaOrder.RankedDemandExamples

/-! The literal producer admits the parameterized repair already proved by hand.
Linking keeps one global demand meaning even when implementations have different guards. -/

namespace MinervaOrder.RankedProgram.Examples

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure MinervaOrder.RankedDemand
open MinervaOrder.EnvelopeExpr

/-- Only the first coordinate waits for the driver; its guard can release early. -/
def repair (H : ℕ) : Program (Fin 2) :=
  ![⟨.constant 1, .or (.eq (.coordinate 1) (.constant 0))
      (.eq (.coordinate 1) (.constant H)), {1}⟩,
    ⟨.constant H, .constant true, ∅⟩]

theorem repair_ranked (H : ℕ) : Ranked (repair H) ![1, 0] := by
  intro i j hj
  fin_cases i <;> simp [repair] at hj
  subst j
  decide

/-- Raw driver targets differ, but every enabled and disabled unit selection agrees. -/
theorem repair_actions (H : ℕ) : unit (target (h := ![1, H]) (repair H)) =
    unit (RankedDemand.Examples.repaired H) := by
  funext i s
  have heq : Enabled (target (repair H)) s i ↔ Enabled (RankedDemand.Examples.repaired H) s i := by
    rw [RankedProgram.enabled_iff]
    have hy : s.1 1 ≤ H := s.2 1
    fin_cases i
    · simp [repair, Deficit, demand, Expr.eval, released,
        Guard.eval, Enabled, RankedDemand.Examples.repaired]
      split_ifs <;> omega
    · simp [repair, Deficit, demand, Expr.eval, released,
        Guard.eval, Enabled, RankedDemand.Examples.repaired]
  by_cases he : Enabled (target (repair H)) s i
  · rw [unit_of_enabled he, unit_of_enabled (heq.mp he)]
    rfl
  · rw [unit_of_not_enabled he, unit_of_not_enabled (fun hn => he (heq.mpr hn))]

theorem repair_leastClosure (H : ℕ) (s : Box ![1, H]) :
    LeastClosure (unit (RankedDemand.Examples.repaired H)) s := by
  rw [← repair_actions]
  exact RankedProgram.leastClosure (repair H) (repair_ranked H) s

/-- Owners can choose different guards while retaining the exact same global demand. -/
theorem linked_guards_certificate (H K : ℕ) (owner : Fin 3 → Bool) :
    Certificate (linkTargets owner (RankedDemand.Examples.imported H K))
      (RankedDemand.Examples.importedDemand H K) ![1, 0, 0] :=
  link_certificate owner _ _ _ (fun k => (RankedDemand.Examples.imported_certificate H K k).owned owner k)

theorem linked_guards_leastClosure (H K : ℕ) (owner : Fin 3 → Bool) (s : Box ![K, H, K]) :
    LeastClosure (unit (linkTargets owner (RankedDemand.Examples.imported H K))) s :=
  (linked_guards_certificate H K owner).leastClosure
    (RankedDemand.Examples.importedDemand_monotone H K) s

end MinervaOrder.RankedProgram.Examples

/-- info: 'MinervaOrder.RankedProgram.Examples.repair_ranked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.Examples.repair_ranked

/-- info: 'MinervaOrder.RankedProgram.Examples.repair_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.Examples.repair_actions

/-- info: 'MinervaOrder.RankedProgram.Examples.repair_leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.Examples.repair_leastClosure

/-- info: 'MinervaOrder.RankedProgram.Examples.linked_guards_certificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.Examples.linked_guards_certificate

/-- info: 'MinervaOrder.RankedProgram.Examples.linked_guards_leastClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedProgram.Examples.linked_guards_leastClosure
