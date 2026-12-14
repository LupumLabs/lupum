import Minerva.Transition.Matching

/-! Legal representative calls calibrate a uniform observation boundary. -/

namespace Minerva.Transition.Calibration

open MinervaOrder.Spine

universe u v w x y

variable {C : Type u} {E : Type v} {Q : Type w} {B : Type x} {I : Type y}

/-- Uniformity compares implementation outcomes without consulting the reference. -/
def Uniform (concrete : LTS C E) (invariant : C → Prop) (project : C → Q)
    (input : E → I) (observed : E → B) : Prop :=
  ∀ {first₁ last₁ first₂ last₂ : C} {event₁ event₂ : E},
    invariant first₁ → invariant first₂ → project first₁ = project first₂ →
    concrete.step first₁ event₁ last₁ → concrete.step first₂ event₂ last₂ →
    input event₁ = input event₂ →
    project last₁ = project last₂ ∧ observed event₁ = observed event₂

/-- Only keys with a legal call from an invariant representative require a sample. -/
def AdmittedPair (concrete : LTS C E) (invariant : C → Prop) (project : C → Q)
    (input : E → I) (state : Q) (key : I) : Prop :=
  ∃ first event last, invariant first ∧ project first = state ∧ input event = key ∧
    concrete.step first event last

/-- Samples contain legal implementation representatives and passing reference rows. -/
def Samples (concrete : LTS C E) (reference : LTS Q B) (invariant : C → Prop)
    (project : C → Q) (input : E → I) (observed : E → B) : Prop :=
  ∀ state key, AdmittedPair concrete invariant project input state key →
    ∃ first event last, invariant first ∧ project first = state ∧ input event = key ∧
      concrete.step first event last ∧ reference.step state (observed event) (project last)

theorem admitted_pair_of_step (concrete : LTS C E) (invariant : C → Prop)
    (project : C → Q) (input : E → I) {first last : C} {event : E}
    (initial : invariant first) (legal : concrete.step first event last) :
    AdmittedPair concrete invariant project input (project first) (input event) :=
  ⟨first, event, last, initial, rfl, rfl, legal⟩

/-- Each admitted step agrees with a passing representative of its own key. -/
theorem calibrated_step (concrete : LTS C E) (reference : LTS Q B)
    (invariant : C → Prop) (project : C → Q) (input : E → I) (observed : E → B)
    (uniform : Uniform concrete invariant project input observed)
    (samples : Samples concrete reference invariant project input observed)
    {first last : C} {event : E} (initial : invariant first)
    (legal : concrete.step first event last) :
    reference.step (project first) (observed event) (project last) := by
  obtain ⟨sampleFirst, sampleEvent, sampleLast, sampleInvariant, sampleProject,
    sampleInput, sampleLegal, passing⟩ :=
    samples (project first) (input event)
      (admitted_pair_of_step concrete invariant project input initial legal)
  obtain ⟨sameTarget, sameObserved⟩ :=
    uniform initial sampleInvariant sampleProject.symm legal sampleLegal sampleInput.symm
  rw [sameTarget, sameObserved]
  exact passing

/-- Selection uses only supplied step data and emits one observed occurrence. -/
def selector (project : C → Q) (observed : E → B) : Selector C E Q B Unit where
  reply _ _ _ event last := ⟨[observed event], project last, ()⟩

def Related (invariant : C → Prop) (project : C → Q) (first : C) (state : Q)
    (_memory : Unit) : Prop := invariant first ∧ project first = state

theorem selector_run (project : C → Q) (observed : E → B)
    {concrete : LTS C E} {first last : C} (execution : Execution concrete first last) :
    (selector project observed).run execution (project first) () =
      ⟨execution.word.map observed, project last, ()⟩ := by
  induction execution with
  | nil => rfl
  | @cons first middle last event legal rest ih =>
      change (⟨[observed event], project middle, ()⟩ : Reply Q B Unit).append
        ((selector project observed).run rest (project middle) ()) =
          ⟨observed event :: rest.word.map observed, project last, ()⟩
      rw [ih]
      rfl

/-- Invariant closure is a separate premise from uniformity and calibration. -/
theorem correct (concrete : LTS C E) (reference : LTS Q B)
    (invariant : C → Prop) (project : C → Q) (input : E → I) (observed : E → B)
    (uniform : Uniform concrete invariant project input observed)
    (samples : Samples concrete reference invariant project input observed)
    (closed : ∀ {first last event}, invariant first → concrete.step first event last → invariant last) :
    (selector project observed).Correct concrete reference (Related invariant project)
      (fun event => [observed event]) (fun label => [label]) := by
  constructor
  intro first last state memory initial event legal
  obtain ⟨initialInvariant, rfl⟩ := initial
  exact ⟨.cons (calibrated_step concrete reference invariant project input observed
    uniform samples initialInvariant legal) (.nil _), ⟨closed initialInvariant legal, rfl⟩, rfl⟩

/-- Prop-valued path transport needs no extraction of a recorded execution. -/
theorem path (concrete : LTS C E) (reference : LTS Q B)
    (invariant : C → Prop) (project : C → Q) (input : E → I) (observed : E → B)
    (uniform : Uniform concrete invariant project input observed)
    (samples : Samples concrete reference invariant project input observed)
    (closed : ∀ {first last event}, invariant first → concrete.step first event last → invariant last)
    {first last : C} {word : List E} (walk : concrete.Path word first last)
    (initial : invariant first) :
    reference.Path (word.map observed) (project first) (project last) ∧ invariant last := by
  induction walk with
  | nil => exact ⟨.nil _, initial⟩
  | cons legal tail ih =>
      obtain ⟨tailPath, finalInvariant⟩ := ih (closed initial legal)
      exact ⟨.cons (calibrated_step concrete reference invariant project input observed
        uniform samples initial legal) tailPath, finalInvariant⟩

/-- The existing fold certifies this exact recorded history, without an availability claim. -/
theorem run (concrete : LTS C E) (reference : LTS Q B)
    (invariant : C → Prop) (project : C → Q) (input : E → I) (observed : E → B)
    (uniform : Uniform concrete invariant project input observed)
    (samples : Samples concrete reference invariant project input observed)
    (closed : ∀ {first last event}, invariant first → concrete.step first event last → invariant last)
    {first last : C} (execution : Execution concrete first last) (initial : invariant first) :
    reference.Path (execution.word.map observed) (project first) (project last) ∧ invariant last := by
  have certified := (correct concrete reference invariant project input observed uniform samples closed).run
    execution (state := project first) (memory := ()) ⟨initial, rfl⟩
  rw [selector_run] at certified
  exact ⟨certified.1, certified.2.1.1⟩

/-- Equal input words preserve observations and projected endpoints across representatives. -/
theorem paths_agree (concrete : LTS C E) (invariant : C → Prop) (project : C → Q)
    (input : E → I) (observed : E → B)
    (uniform : Uniform concrete invariant project input observed)
    (closed : ∀ {first last event}, invariant first → concrete.step first event last → invariant last)
    {first₁ last₁ first₂ last₂ : C} {word₁ word₂ : List E}
    (left : concrete.Path word₁ first₁ last₁) (right : concrete.Path word₂ first₂ last₂)
    (initial₁ : invariant first₁) (initial₂ : invariant first₂)
    (sameStart : project first₁ = project first₂) (sameInputs : word₁.map input = word₂.map input) :
    word₁.map observed = word₂.map observed ∧ project last₁ = project last₂ := by
  induction left generalizing first₂ last₂ word₂ with
  | nil first =>
      cases right with
      | nil => exact ⟨rfl, sameStart⟩
      | cons legal tail => simp at sameInputs
  | @cons event first middle last word legal tail ih =>
      cases right with
      | nil => simp at sameInputs
      | @cons other second next final rest otherLegal otherTail =>
          simp only [List.map_cons] at sameInputs
          obtain ⟨sameKey, sameRest⟩ := List.cons.inj sameInputs
          obtain ⟨sameNext, sameLabel⟩ :=
            uniform initial₁ initial₂ sameStart legal otherLegal sameKey
          obtain ⟨sameWords, sameFinal⟩ := ih otherTail
            (closed initial₁ legal) (closed initial₂ otherLegal) sameNext sameRest
          exact ⟨by simp only [List.map_cons, sameLabel, sameWords], sameFinal⟩

theorem executions_agree (concrete : LTS C E) (invariant : C → Prop) (project : C → Q)
    (input : E → I) (observed : E → B)
    (uniform : Uniform concrete invariant project input observed)
    (closed : ∀ {first last event}, invariant first → concrete.step first event last → invariant last)
    {first₁ last₁ first₂ last₂ : C}
    (left : Execution concrete first₁ last₁) (right : Execution concrete first₂ last₂)
    (initial₁ : invariant first₁) (initial₂ : invariant first₂)
    (sameStart : project first₁ = project first₂)
    (sameInputs : left.word.map input = right.word.map input) :
    left.word.map observed = right.word.map observed ∧ project last₁ = project last₂ :=
  paths_agree concrete invariant project input observed uniform closed left.path right.path
    initial₁ initial₂ sameStart sameInputs

end Minerva.Transition.Calibration

/-- info: 'Minerva.Transition.Calibration.admitted_pair_of_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.admitted_pair_of_step

/-- info: 'Minerva.Transition.Calibration.calibrated_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.calibrated_step

/-- info: 'Minerva.Transition.Calibration.selector_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.selector_run

/-- info: 'Minerva.Transition.Calibration.correct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.correct

/-- info: 'Minerva.Transition.Calibration.path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.path

/-- info: 'Minerva.Transition.Calibration.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.run

/-- info: 'Minerva.Transition.Calibration.paths_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.paths_agree

/-- info: 'Minerva.Transition.Calibration.executions_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.executions_agree
