import Minerva.Transition.CheckpointReplay
import Minerva.Transition.PathCutFeasibility

/-! # Controls for inherited checkpoints and state-dependent weights -/

namespace Minerva.Transition.CheckpointReplayExamples

open CheckpointReplay PathCutFeasibility

private inductive Letter where
  | toggle | idle | charge | reset
  deriving DecidableEq

private def step (state : Bool) : Letter → Bool × Nat
  | .toggle => (!state, if state then 2 else 1)
  | .idle => (state, 1)
  | .charge => (state, if state then 3 else 0)
  | .reset => (false, 0)

/-- The two roots start at false and retain the same reset at offset 1.
The inherited entries differ even though the suffix and whole-word replays
have identical exit states and costs. -/
theorem reset_hides_inherited_entry :
    ∃ left right : List Letter,
      left.length = 2 ∧ right.length = 2 ∧ left.drop 1 = right.drop 1 ∧
      replay step (boundary step false left 1).1 (left.drop 1) =
        replay step (boundary step false right 1).1 (right.drop 1) ∧
      replay step false left = replay step false right ∧
      (boundary step false left 1).1 ≠ (boundary step false right 1).1 :=
  ⟨[.toggle, .reset], [.idle, .reset], by decide⟩

/-- Even the whole-word exit state and exact total, together with the offset
and retained occurrences, cannot determine the inherited entry. -/
theorem retained_reset_entry_unrecoverable :
    ¬ ∃ recover : Nat → List Letter → (Bool × Nat) → Bool,
      ∀ word : List Letter, word.length = 2 →
        recover 1 (word.drop 1) (replay step false word) = (boundary step false word 1).1 := by
  rintro ⟨recover, recovers⟩
  obtain ⟨left, right, hleft, hright, retained, _, exit, different⟩ := reset_hides_inherited_entry
  have agreement := recovers left hleft
  rw [retained, exit, recovers right hright] at agreement
  exact different agreement.symm

private def weightedWord : List Letter := [.toggle, .charge]

/-- The second occurrence's cost uses the state reached by the first. -/
theorem composition_reads_reached_state :
    replay step false weightedWord = (true, 4) ∧ replay step true weightedWord = (false, 2) :=
  ⟨replay_append step false [.toggle] [.charge], replay_append step true [.toggle] [.charge]⟩

/-- A cap of two fails on the original leg and the inherited slice. The
inherited slice fits at its exact cost of three. A fresh entry at false
changes the result at cap two. -/
theorem inherited_segment_budget :
    let retained := (weightedWord.drop 1).take 1
    let inherited := (boundary step false weightedWord 1).1
    boundary step inherited retained 1 = (true, 3) ∧
      ¬ (Horizon.budget (prefixCost step false weightedWord) 2).Allows 1 2 ∧
      ¬ (Horizon.budget (prefixCost step inherited retained) 2).Allows 0 1 ∧
      (Horizon.budget (prefixCost step inherited retained) 3).Allows 0 1 ∧
      (Horizon.budget (prefixCost step false retained) 2).Allows 0 1 := by
  dsimp only
  exact ⟨boundary_trim step false weightedWord (a := 1) (len := 1) (j := 1) (by decide),
    by decide⟩

end Minerva.Transition.CheckpointReplayExamples

/-- info: 'Minerva.Transition.CheckpointReplayExamples.reset_hides_inherited_entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplayExamples.reset_hides_inherited_entry

/-- info: 'Minerva.Transition.CheckpointReplayExamples.retained_reset_entry_unrecoverable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplayExamples.retained_reset_entry_unrecoverable

/-- info: 'Minerva.Transition.CheckpointReplayExamples.composition_reads_reached_state' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplayExamples.composition_reads_reached_state

/-- info: 'Minerva.Transition.CheckpointReplayExamples.inherited_segment_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplayExamples.inherited_segment_budget
