import Mathlib.Order.Fin.Basic

/-! # Fixed-run checkpoint replay with exact additive costs

A deterministic step returns its reached state and a nonnegative cost for the
input state and occurrence. Replay records the final state and total cost for
one initial state. A retained interval uses the state reached at its original
left boundary. Callers validate the coordinates and the word's provenance.
-/

namespace Minerva.Transition.CheckpointReplay

variable {State : Type*} {Label : Type*}

private def advance (step : State → Label → State × Nat)
    (current : State × Nat) (label : Label) : State × Nat :=
  let next := step current.1 label
  (next.1, current.2 + next.2)

/-- Replay the occurrences in order, accumulating their exact costs. -/
def replay (step : State → Label → State × Nat) (entry : State) (word : List Label) :
    State × Nat :=
  word.foldl (advance step) (entry, 0)

/-- The right word starts at the left word's reached state. Costs add along
that same run. -/
theorem replay_append (step : State → Label → State × Nat) (entry : State)
    (left right : List Label) :
    let first := replay step entry left
    let second := replay step first.1 right
    replay step entry (left ++ right) = (second.1, first.2 + second.2) := by
  let first := replay step entry left
  have shifted := List.foldl_hom
    (fun current : State × Nat => (current.1, first.2 + current.2))
    (g₁ := advance step) (g₂ := advance step) (l := right) (init := (first.1, 0))
    (fun _ _ => by simp only [advance, Nat.add_assoc])
  dsimp only
  unfold replay
  rw [List.foldl_append]
  simpa only [first, replay, Nat.add_zero, Prod.mk.eta] using shifted

/-- The reached state and total cost after the given occurrence prefix.
An offset used as a cut must be validated by the caller. -/
def boundary (step : State → Label → State × Nat) (entry : State)
    (word : List Label) (offset : Nat) : State × Nat :=
  replay step entry (word.take offset)

/-- At local offset `j`, an inherited interval reaches the original checkpoint
at `a + j` with the exact increment since `a`. -/
theorem boundary_trim (step : State → Label → State × Nat) (entry : State)
    (word : List Label) {a len j : Nat} (hj : j ≤ len) :
    boundary step (boundary step entry word a).1 ((word.drop a).take len) j =
      ((boundary step entry word (a + j)).1,
        (boundary step entry word (a + j)).2 - (boundary step entry word a).2) := by
  unfold boundary
  rw [List.take_take, Nat.min_eq_left hj, List.take_add (i := a) (j := j), replay_append]
  simp only [Nat.add_sub_cancel_left]

/-- The nondecreasing exact cost of the prefixes of one run. This has the
input type of `PathCutFeasibility.Horizon.budget`. -/
def prefixCost (step : State → Label → State × Nat) (entry : State) (word : List Label) :
    Fin (word.length + 1) →o Nat where
  toFun i := (boundary step entry word i.val).2
  monotone' := by
    intro i j ordered
    have split := List.take_append_drop i.val (word.take j.val)
    rw [List.take_take, Nat.min_eq_left (Fin.val_le_of_le ordered)] at split
    change (replay step entry (word.take i.val)).2 ≤ (replay step entry (word.take j.val)).2
    rw [← split, replay_append]
    exact Nat.le_add_right _ _

end Minerva.Transition.CheckpointReplay

/-- info: 'Minerva.Transition.CheckpointReplay.replay' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplay.replay

/-- info: 'Minerva.Transition.CheckpointReplay.replay_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplay.replay_append

/-- info: 'Minerva.Transition.CheckpointReplay.boundary' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplay.boundary

/-- info: 'Minerva.Transition.CheckpointReplay.boundary_trim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplay.boundary_trim

/-- info: 'Minerva.Transition.CheckpointReplay.prefixCost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointReplay.prefixCost
