import Minerva.Experiments.RunKoszul.TerminalSweep

/-!
# Declarations along synchronized sweeps for the common map (1, 2, 1)

Two selected events with the same map meet an outsider at the same state when
their independent sweeps read the same suffix. At states 1 and 2, the inverse
cube law extends the two declarations to all three states. A global neighbor
then extends the omitted event's declaration from any witnessed crossing.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe v

variable {Event : Type v} {A : Automaton (Fin 3) Event}

/-- State 0 enters the two-cycle on states 1 and 2. -/
def commonNoninjectiveAdvance (state : Fin 3) : Fin 3 :=
  if state = 1 then 2 else 1

private theorem advance_ne_zero : ∀ state : Fin 3, commonNoninjectiveAdvance state ≠ 0 := by
  decide

private theorem recurrent_pullback {P : Fin 3 → Prop}
    (pullback : ∀ state, P (commonNoninjectiveAdvance state) → P state)
    {start : Fin 3} (recurrent : start ≠ 0) (atStart : P start) : ∀ state, P state := by
  have cases_three : ∀ state : Fin 3, state = 0 ∨ state = 1 ∨ state = 2 := by decide
  have atOne : P 1 := by
    rcases cases_three start with zero | one | two
    · exact (recurrent zero).elim
    · exact one ▸ atStart
    · have atTwo : P 2 := two ▸ atStart
      exact pullback 1 atTwo
  intro state
  rcases cases_three state with zero | one | two
  · exact zero.symm ▸ pullback 0 atOne
  · exact one.symm ▸ atOne
  · exact two.symm ▸ pullback 2 atOne

private theorem step_of_declaration {state : Fin 3} {left right : Event}
    (declared : A.declared state left right) : ∃ next, A.step state left = some next := by
  obtain ⟨_, first, _⟩ := A.square declared
  cases step : A.step state left with
  | none => simp [step] at first
  | some next => exact ⟨next, rfl⟩

private theorem declarations_of_recurrent_neighbors (inverse : ∀ state, InverseCubeAt A state)
    {left right outsider : Event}
    (leftStep : ∀ state, A.step state left = some (commonNoninjectiveAdvance state))
    (rightStep : ∀ state, A.step state right = some (commonNoninjectiveAdvance state))
    (pair : ∀ state, A.declared state left right) {start : Fin 3} (recurrent : start ≠ 0)
    (leftHere : A.declared start left outsider) (rightHere : A.declared start right outsider) :
    ∀ state, A.declared state left outsider ∧ A.declared state right outsider := by
  let bothAt (state : Fin 3) : Prop :=
    A.declared state left outsider ∧ A.declared state right outsider
  have pullback (state : Fin 3) (there : bothAt (commonNoninjectiveAdvance state)) :
      bothAt state := by
    have upper : UpperHalf A state left outsider right :=
      ⟨pair state, ⟨_, leftStep state, A.symmetric there.2⟩,
        ⟨_, rightStep state, there.1⟩⟩
    have lower := inverse state left outsider right upper
    exact ⟨lower.1, A.symmetric lower.2.1⟩
  exact recurrent_pullback pullback recurrent ⟨leftHere, rightHere⟩

private theorem declarations_of_global_neighbor (inverse : ∀ state, InverseCubeAt A state)
    {selected omitted outsider : Event}
    (selectedStep : ∀ state, A.step state selected = some (commonNoninjectiveAdvance state))
    (pair : ∀ state, A.declared state selected omitted)
    (global : ∀ state, A.declared state selected outsider)
    {seen : Fin 3} (crossing : A.declared seen omitted outsider) :
    ∀ state, A.declared state omitted outsider := by
  obtain ⟨afterOmitted, omittedStep⟩ := step_of_declaration crossing
  obtain ⟨afterOutsider, outsiderStep⟩ := step_of_declaration (A.symmetric crossing)
  -- With the selected event in the middle, even a source-only crossing reaches the cycle.
  have upper : UpperHalf A seen omitted selected outsider :=
    ⟨crossing, ⟨afterOmitted, omittedStep, global afterOmitted⟩,
      ⟨afterOutsider, outsiderStep, A.symmetric (pair afterOutsider)⟩⟩
  obtain ⟨_, _, next, step, there⟩ := inverse seen omitted selected outsider upper
  have target : next = commonNoninjectiveAdvance seen :=
    Option.some.inj (step.symm.trans (selectedStep seen))
  have pullback (state : Fin 3)
      (declaration : A.declared (commonNoninjectiveAdvance state) omitted outsider) :
      A.declared state omitted outsider := by
    obtain ⟨afterOmitted, omittedStep⟩ := step_of_declaration (A.symmetric (pair state))
    have upper : UpperHalf A state selected outsider omitted :=
      ⟨pair state, ⟨_, selectedStep state, A.symmetric declaration⟩,
        ⟨afterOmitted, omittedStep, global afterOmitted⟩⟩
    exact A.symmetric (inverse state selected outsider omitted upper).2.1
  exact recurrent_pullback pullback (advance_ne_zero seen) (target ▸ there)

private theorem recurrent_of_declared_step {selected outsider : Event}
    (selectedStep : ∀ state, A.step state selected = some (commonNoninjectiveAdvance state))
    (global : ∀ state, A.declared state selected outsider)
    {state next : Fin 3} (recurrent : state ≠ 0) (outsiderStep : A.step state outsider = some next) :
    next ≠ 0 := by
  have cycle : ∀ s : Fin 3, s ≠ 0 → commonNoninjectiveAdvance (commonNoninjectiveAdvance s) = s := by
    decide
  let previous := commonNoninjectiveAdvance state
  obtain ⟨top, forward, backward⟩ := A.square (global previous)
  have forwardTarget : next = top := Option.some.inj (by
    simpa [previous, selectedStep, cycle state recurrent, outsiderStep] using forward)
  obtain ⟨after, outStep⟩ := step_of_declaration (A.symmetric (global previous))
  have backwardTarget : commonNoninjectiveAdvance after = top := Option.some.inj (by
    simpa [outStep, selectedStep] using backward)
  exact (forwardTarget.trans backwardTarget.symm).symm ▸ advance_ne_zero after

variable [∀ state a b, Decidable (A.declared state a b)]

private theorem successful_sweep_cons {start target : Fin 3} {selected crossed : Event}
    {tail : List Event} (success : terminalSweep A selected start (crossed :: tail) = some target) :
    A.declared start selected crossed ∧ ∃ next, A.step start crossed = some next ∧
      terminalSweep A selected next tail = some target := by
  rw [terminalSweep] at success
  split at success
  next declared =>
    cases step : A.step start crossed with
    | none => simp [step] at success
    | some next => exact ⟨declared, next, rfl, by simpa [step] using success⟩
  next => simp at success

/-- Two successful independent sweeps entering the same suffix on the recurrent
cycle force global declarations between each of its outsiders and the omitted
event. The omitted event needs a global pair with the left swept event and a
witnessed crossing with each outsider. -/
theorem noninjective_declarations_of_sweeps (inverse : ∀ state, InverseCubeAt A state)
    {left right omitted : Event}
    (leftStep : ∀ state, A.step state left = some (commonNoninjectiveAdvance state))
    (rightStep : ∀ state, A.step state right = some (commonNoninjectiveAdvance state))
    (sweptPair : ∀ state, A.declared state left right)
    (omittedPair : ∀ state, A.declared state left omitted)
    {start : Fin 3} (recurrent : start ≠ 0) {outside tail : List Event}
    {leftTarget rightTarget : Fin 3}
    (leftSweep : terminalSweep A left start (outside ++ tail) = some leftTarget)
    (rightSweep : terminalSweep A right start (outside ++ tail) = some rightTarget)
    (crossesOmitted : ∀ e ∈ outside, ∃ state, A.declared state omitted e) :
    ∀ e ∈ outside, ∀ state, A.declared state omitted e := by
  induction outside generalizing start with
  | nil => simp
  | cons outsider rest ih =>
    obtain ⟨leftHere, next, step, leftTail⟩ := successful_sweep_cons leftSweep
    obtain ⟨rightHere, rightNext, rightTransition, rightTail⟩ := successful_sweep_cons rightSweep
    have same : rightNext = next := Option.some.inj (rightTransition.symm.trans step)
    have global (state : Fin 3) : A.declared state left outsider :=
      (declarations_of_recurrent_neighbors inverse leftStep rightStep sweptPair recurrent
        leftHere rightHere state).1
    intro e member
    rcases List.mem_cons.mp member with rfl | inRest
    · obtain ⟨seen, crossing⟩ := crossesOmitted e (List.mem_cons_self ..)
      exact declarations_of_global_neighbor inverse leftStep omittedPair global crossing
    · exact ih (recurrent_of_declared_step leftStep global recurrent step) leftTail
        (same ▸ rightTail) (fun event mem => crossesOmitted event (List.mem_cons_of_mem _ mem)) e inRest

end Minerva.Experiments.RunKoszul.EndingCells

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.noninjective_declarations_of_sweeps' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.noninjective_declarations_of_sweeps
