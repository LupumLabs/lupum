/-! Retention and service for a fixed obligation along one represented execution.

The predicates and rank are read at ticks on this execution. A tick can represent
a stutter, retry, transfer, or cancellation request. `checked` is evidence for
the original obligation, such as a typed comparison, a direct proof, or valid
terminal coverage. The caller supplies that interpretation.
-/

namespace Minerva.Experiments.FutureEvidence.DemandPhaseProgress

universe u v

variable {Debt : Type u} {Rank : Type v}

/-- A represented step retains the original debt or supplies its checked coverage. -/
def Preserves (debt : Debt) (pending checked : Debt → Nat → Prop) : Prop :=
  ∀ ⦃i⦄, pending debt i → pending debt (i + 1) ∨ checked debt (i + 1)

/-- A pending debt eventually reaches a checked witness or a smaller inherited rank. -/
def Progress (debt : Debt) (pending checked : Debt → Nat → Prop)
    (rank : Nat → Rank) (smaller : Rank → Rank → Prop) : Prop :=
  ∀ ⦃i⦄, pending debt i → ∃ j, i < j ∧ (checked debt j ∨ smaller (rank j) (rank i))

variable {debt : Debt} {pending checked : Debt → Nat → Prop}

/-- Over a finite prefix the same debt survives, or a checked witness occurs within it. -/
theorem preserved_prefix (preserves : Preserves debt pending checked) {i j : Nat}
    (start : pending debt i) (ij : i ≤ j) :
    pending debt j ∨ ∃ k, i < k ∧ k ≤ j ∧ checked debt k := by
  induction ij with
  | refl => exact Or.inl start
  | @step j ij ih =>
    rcases ih with live | ⟨k, after, before, covered⟩
    · rcases preserves live with kept | covered
      · exact Or.inl kept
      · exact Or.inr ⟨j + 1, Nat.lt_succ_of_le ij, Nat.le_refl _, covered⟩
    · exact Or.inr ⟨k, after, Nat.le_succ_of_le before, covered⟩

/-- Prefix preservation and well-founded progress give coverage on this execution. -/
theorem eventually_checked {rank : Nat → Rank} {smaller : Rank → Rank → Prop}
    (preserves : Preserves debt pending checked) (progress : Progress debt pending checked rank smaller)
    (wf : WellFounded smaller) {i : Nat} (start : pending debt i) :
    ∃ j, i ≤ j ∧ checked debt j := by
  induction i using (InvImage.wf rank wf).induction with
  | h i ih =>
    obtain ⟨j, later, covered | decreased⟩ := progress start
    · exact ⟨j, Nat.le_of_lt later, covered⟩
    · rcases preserved_prefix preserves start (Nat.le_of_lt later) with live | ⟨k, after, _, covered⟩
      · obtain ⟨k, jk, covered⟩ := ih j decreased live
        exact ⟨k, Nat.le_trans (Nat.le_of_lt later) jk, covered⟩
      · exact ⟨k, Nat.le_of_lt after, covered⟩

/-- Each service or decrease occurs within a common delay on the declared tick clock. -/
def BoundedProgress (debt : Debt) (pending checked : Debt → Nat → Prop)
    (rank : Nat → Nat) (delay : Nat) : Prop :=
  ∀ ⦃i⦄, pending debt i → ∃ j, i < j ∧ j ≤ i + delay ∧ (checked debt j ∨ rank j < rank i)

/-- At most `rank i` strict decreases and one final service wait contribute to the bound. -/
theorem eventually_checked_within {rank : Nat → Nat} {delay : Nat}
    (preserves : Preserves debt pending checked)
    (progress : BoundedProgress debt pending checked rank delay)
    {i : Nat} (start : pending debt i) :
    ∃ j, i ≤ j ∧ j ≤ i + (rank i + 1) * delay ∧ checked debt j := by
  induction i using (InvImage.wf rank Nat.lt_wfRel.wf).induction with
  | h i ih =>
    have firstWait : i + delay ≤ i + (rank i + 1) * delay := by
      have delay_le := Nat.mul_le_mul_right delay (Nat.succ_pos (rank i))
      rw [Nat.one_mul] at delay_le
      exact Nat.add_le_add_left delay_le i
    obtain ⟨j, later, wait, covered | decreased⟩ := progress start
    · exact ⟨j, Nat.le_of_lt later, Nat.le_trans wait firstWait, covered⟩
    · rcases preserved_prefix preserves start (Nat.le_of_lt later) with live | ⟨k, after, kj, covered⟩
      · obtain ⟨k, jk, remaining, covered⟩ := ih j decreased live
        refine ⟨k, Nat.le_trans (Nat.le_of_lt later) jk, ?_, covered⟩
        calc
          k ≤ j + (rank j + 1) * delay := remaining
          _ ≤ (i + delay) + rank i * delay :=
            Nat.add_le_add wait (Nat.mul_le_mul_right delay (Nat.succ_le_of_lt decreased))
          _ = i + (rank i + 1) * delay := by
            rw [Nat.add_assoc, Nat.add_one_mul, Nat.add_comm delay]
      · exact ⟨k, Nat.le_of_lt after, Nat.le_trans kj (Nat.le_trans wait firstWait), covered⟩

end Minerva.Experiments.FutureEvidence.DemandPhaseProgress

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Preserves' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Preserves

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Progress' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.Progress

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.preserved_prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.preserved_prefix

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.eventually_checked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.eventually_checked

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.BoundedProgress' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.BoundedProgress

/-- info: 'Minerva.Experiments.FutureEvidence.DemandPhaseProgress.eventually_checked_within' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.DemandPhaseProgress.eventually_checked_within
