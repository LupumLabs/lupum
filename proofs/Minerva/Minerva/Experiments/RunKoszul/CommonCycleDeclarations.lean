import Minerva.Experiments.RunKoszul.InverseEndings

/-!
# Declarations along a common three-cycle

Two selected labels share a directed three-cycle on the reachable states and
are declared with each other there. An outside label that can exchange with
both, possibly at different states, can exchange with each at every reachable
state. The given declarations supply the outsider steps used in the proof.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

variable {State : Type u} {Event : Type v}
variable {A : Automaton State Event} {source : State}

private theorem outsider_at_neighbor (inverse : InverseCube A source)
    {left right outsider : Event} (pair : ∀ base : Run A source,
      A.declared base.target left right)
    (base : Run A source) {next : State} (step : A.step base.target left = some next)
    (leftHere : A.declared base.target left outsider)
    (rightNext : A.declared next right outsider) :
    A.declared base.target right outsider := by
  obtain ⟨_, _, throughOutsider⟩ := A.square leftHere
  cases outsiderStep : A.step base.target outsider with
  | none =>
    rw [outsiderStep] at throughOutsider
    cases throughOutsider
  | some state =>
    have upper : UpperHalf A base.target left right outsider :=
      ⟨leftHere, ⟨next, step, rightNext⟩,
        ⟨state, outsiderStep, pair (base.snoc outsider state outsiderStep)⟩⟩
    exact (inverse base left right outsider upper).2.1

/-- Exchanges with two selected labels propagate around their common three-cycle.
Each law is scoped to actual reachable targets, and the two initial declarations
may occur at different targets. -/
theorem outsider_declarations_of_common_three_cycle (inverse : InverseCube A source)
    {left right outsider : Event} (advance : State → State)
    (leftStep : ∀ base : Run A source, A.step base.target left = some (advance base.target))
    (rightStep : ∀ base : Run A source, A.step base.target right = some (advance base.target))
    (period : ∀ base : Run A source, advance (advance (advance base.target)) = base.target)
    (neighbors : ∀ first second : Run A source,
      first.target = second.target ∨
        advance first.target = second.target ∨ advance second.target = first.target)
    (pair : ∀ base : Run A source, A.declared base.target left right)
    {leftWitness rightWitness : Run A source}
    (leftSeen : A.declared leftWitness.target left outsider)
    (rightSeen : A.declared rightWitness.target right outsider)
    (base : Run A source) :
    A.declared base.target left outsider ∧ A.declared base.target right outsider := by
  let bothAt (state : State) : Prop :=
    A.declared state left outsider ∧ A.declared state right outsider
  have joint : ∃ witness : Run A source, bothAt witness.target := by
    rcases neighbors leftWitness rightWitness with same | after | before
    · exact ⟨leftWitness, leftSeen, same.symm ▸ rightSeen⟩
    · exact ⟨leftWitness, leftSeen,
        outsider_at_neighbor inverse pair leftWitness (leftStep leftWitness)
          leftSeen (after.symm ▸ rightSeen)⟩
    · exact ⟨rightWitness,
        outsider_at_neighbor inverse (fun run => A.symmetric (pair run)) rightWitness
          (rightStep rightWitness) rightSeen (before.symm ▸ leftSeen),
        rightSeen⟩
  have pullback (run : Run A source) (there : bothAt (advance run.target)) :
      bothAt run.target := by
    have upper : UpperHalf A run.target left outsider right :=
      ⟨pair run, ⟨advance run.target, leftStep run, A.symmetric there.2⟩,
        ⟨advance run.target, rightStep run, there.1⟩⟩
    have lower := inverse run left outsider right upper
    exact ⟨lower.1, A.symmetric lower.2.1⟩
  obtain ⟨witness, both⟩ := joint
  rcases neighbors base witness with same | after | before
  · exact same.symm ▸ both
  · exact pullback base (after.symm ▸ both)
  · let once := witness.snoc left (advance witness.target) (leftStep witness)
    let twice := once.snoc left (advance once.target) (leftStep once)
    have around : bothAt (advance twice.target) := by
      change bothAt (advance (advance (advance witness.target)))
      rw [period witness]
      exact both
    have successor : bothAt (advance witness.target) := pullback once (pullback twice around)
    exact before ▸ successor

/-- On the three numbered states, the cyclic advance supplies both orbit laws.
Only the two selected labels are required to advance at all reachable states. -/
theorem outsider_declarations_of_common_fin_three_cycle {A : Automaton (Fin 3) Event}
    {source : Fin 3} (inverse : InverseCube A source) {left right outsider : Event}
    (leftStep : ∀ base : Run A source, A.step base.target left = some (base.target + 1))
    (rightStep : ∀ base : Run A source, A.step base.target right = some (base.target + 1))
    (pair : ∀ base : Run A source, A.declared base.target left right)
    {leftWitness rightWitness : Run A source}
    (leftSeen : A.declared leftWitness.target left outsider)
    (rightSeen : A.declared rightWitness.target right outsider)
    (base : Run A source) :
    A.declared base.target left outsider ∧ A.declared base.target right outsider := by
  have period : ∀ state : Fin 3, state + 1 + 1 + 1 = state := by decide
  have neighbors : ∀ first second : Fin 3, first = second ∨
      first + 1 = second ∨ second + 1 = first := by decide
  exact outsider_declarations_of_common_three_cycle inverse (· + 1) leftStep rightStep
    (fun run => period run.target) (fun r s => neighbors r.target s.target) pair
    leftSeen rightSeen base

end Minerva.Experiments.RunKoszul.EndingCells

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.outsider_declarations_of_common_three_cycle' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.outsider_declarations_of_common_three_cycle
/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.outsider_declarations_of_common_fin_three_cycle' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.outsider_declarations_of_common_fin_three_cycle
