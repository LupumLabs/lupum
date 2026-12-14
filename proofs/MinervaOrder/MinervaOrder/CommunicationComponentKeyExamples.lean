import MinervaOrder.CommunicationComponentKeys
import MinervaOrder.CommunicationFiberExamples
import MinervaOrder.CommunicationLifetimeExamples

/-! Keys distinguish serial components, retain atomic equality, and require the full ledger. -/

namespace MinervaOrder.CommunicationHistory.ComponentKeyExamples

open FiberExamples FiberExamples.Boundary

private def left : CompleteRun blocks := ⟨leftWord, by decide, by decide⟩
private def right : CompleteRun blocks := ⟨rightWord, by decide, by decide⟩

theorem serial_orientation_separates :
    left.ledger = right.ledger ∧ blocks.MissingPair left.ledger false true ∧
    left.deathTime (.inl false) ≤ (left.birthTime (.inr true) : WithTop ℕ) ∧
    ¬right.deathTime (.inl false) ≤ (right.birthTime (.inr true) : WithTop ℕ) ∧
    ¬CompleteRun.SameMissingOrientations left right := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro same
  have oriented := (same false true (by decide)).mp (by decide)
  revert oriented
  decide

open LifetimeExamples.Replacement in
theorem atomic_nonoverlap :
    assembly.MissingPair execution.ledger true false ∧
    execution.deathTime (.inr false) = (execution.birthTime (.inl true) : WithTop ℕ) ∧
    ¬execution.deathTime (.inl true) ≤ (execution.birthTime (.inr false) : WithTop ℕ) := by decide

private def headed : CompleteRun FirstArrivalExamples.assembly := ⟨[0, 1, 2], by decide, by decide⟩
private def changedHead : CompleteRun FirstArrivalExamples.assembly := ⟨[1, 0, 2], by decide, by decide⟩

theorem persistent_pairs_present :
    (∀ o, ¬FirstArrivalExamples.assembly.MissingPair headed.ledger o ()) ∧
    headed.deathTime (.inr ()) = ⊤ := by decide

theorem ledger_required :
    CompleteRun.SameMissingOrientations headed changedHead ∧ headed.ledger ≠ changedHead.ledger ∧
    ¬CompleteRun.SameComponent headed changedHead := by
  have keys : CompleteRun.SameMissingOrientations headed changedHead :=
    fun o i missing => False.elim (persistent_pairs_present.1 o missing)
  refine ⟨keys, by decide, ?_⟩
  rw [headed.component_iff_ledger_and_orientations changedHead (by decide)]
  exact fun same => (by decide : headed.ledger ≠ changedHead.ledger) same.1

end MinervaOrder.CommunicationHistory.ComponentKeyExamples

/-- info: 'MinervaOrder.CommunicationHistory.ComponentKeyExamples.serial_orientation_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentKeyExamples.serial_orientation_separates
/-- info: 'MinervaOrder.CommunicationHistory.ComponentKeyExamples.atomic_nonoverlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentKeyExamples.atomic_nonoverlap
/-- info: 'MinervaOrder.CommunicationHistory.ComponentKeyExamples.persistent_pairs_present' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentKeyExamples.persistent_pairs_present
/-- info: 'MinervaOrder.CommunicationHistory.ComponentKeyExamples.ledger_required' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentKeyExamples.ledger_required
