import Minerva.Transition.Synchronization

/-! Indexed proof packages retain the three independent calibration premises.
Consequences use the existing selector, paths and recorded executions. -/

namespace Minerva.Transition.Calibration

open MinervaOrder.Spine
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)

universe u u₂ v w w₂ x y y₂

variable {C : Type u} {E : Type v} {Q : Type w} {B : Type x} {I : Type y}

structure Evidence (concrete : LTS C E) (reference : LTS Q B)
    (invariant : C → Prop) (project : C → Q) (input : E → I) (observed : E → B) : Prop where
  uniform : Uniform concrete invariant project input observed
  samples : Samples concrete reference invariant project input observed
  closed : ∀ {first last event}, invariant first → concrete.step first event last → invariant last

namespace Evidence

variable {concrete : LTS C E} {reference : LTS Q B} {invariant : C → Prop}
  {project : C → Q} {input : E → I} {observed : E → B}

theorem correct (evidence : Evidence concrete reference invariant project input observed) :
    (selector project observed).Correct concrete reference (Related invariant project)
      (fun event => [observed event]) (fun label => [label]) :=
  Minerva.Transition.Calibration.correct concrete reference invariant project input observed
    evidence.uniform evidence.samples evidence.closed

theorem path (evidence : Evidence concrete reference invariant project input observed)
    {first last : C} {word : List E} (walk : concrete.Path word first last)
    (initial : invariant first) :
    reference.Path (word.map observed) (project first) (project last) ∧ invariant last :=
  Minerva.Transition.Calibration.path concrete reference invariant project input observed
    evidence.uniform evidence.samples evidence.closed walk initial

theorem run (evidence : Evidence concrete reference invariant project input observed)
    {first last : C} (execution : Execution concrete first last) (initial : invariant first) :
    reference.Path (execution.word.map observed) (project first) (project last) ∧ invariant last :=
  Minerva.Transition.Calibration.run concrete reference invariant project input observed
    evidence.uniform evidence.samples evidence.closed execution initial

theorem paths_agree (evidence : Evidence concrete reference invariant project input observed)
    {first₁ last₁ first₂ last₂ : C} {word₁ word₂ : List E}
    (left : concrete.Path word₁ first₁ last₁) (right : concrete.Path word₂ first₂ last₂)
    (initial₁ : invariant first₁) (initial₂ : invariant first₂)
    (sameStart : project first₁ = project first₂) (sameInputs : word₁.map input = word₂.map input) :
    word₁.map observed = word₂.map observed ∧ project last₁ = project last₂ :=
  Minerva.Transition.Calibration.paths_agree concrete invariant project input observed
    evidence.uniform evidence.closed left right initial₁ initial₂ sameStart sameInputs

theorem executions_agree (evidence : Evidence concrete reference invariant project input observed)
    {first₁ last₁ first₂ last₂ : C}
    (left : Execution concrete first₁ last₁) (right : Execution concrete first₂ last₂)
    (initial₁ : invariant first₁) (initial₂ : invariant first₂)
    (sameStart : project first₁ = project first₂)
    (sameInputs : left.word.map input = right.word.map input) :
    left.word.map observed = right.word.map observed ∧ project last₁ = project last₂ :=
  Minerva.Transition.Calibration.executions_agree concrete invariant project input observed
    evidence.uniform evidence.closed left right initial₁ initial₂ sameStart sameInputs

variable {C₂ : Type u₂} {Q₂ : Type w₂} {I₂ : Type y₂}
  {concrete₂ : LTS C₂ E} {reference₂ : LTS Q₂ B} {invariant₂ : C₂ → Prop}
  {project₂ : C₂ → Q₂} {input₂ : E → I₂}

/-- Component packages certify product transport without asserting product uniformity. -/
theorem sync_correct (left : Evidence concrete reference invariant project input observed)
    (right : Evidence concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference) :
    (selector (pairedProject project project₂) observed).Correct
      (sync concrete concrete₂ commConcrete) (sync reference reference₂ commReference)
      (Related (pairedInvariant invariant invariant₂) (pairedProject project project₂))
      (fun event => [observed event]) (fun label => [label]) :=
  Minerva.Transition.Synchronization.correct concrete concrete₂ reference reference₂ invariant invariant₂
    project project₂ input input₂ observed commConcrete commReference left.uniform right.uniform
    left.samples right.samples compatible left.closed right.closed

theorem sync_path (left : Evidence concrete reference invariant project input observed)
    (right : Evidence concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    {first last : C × C₂} {word : List E}
    (walk : (sync concrete concrete₂ commConcrete).Path word first last)
    (initial : pairedInvariant invariant invariant₂ first) :
    (sync reference reference₂ commReference).Path (word.map observed)
      (pairedProject project project₂ first) (pairedProject project project₂ last) ∧
      pairedInvariant invariant invariant₂ last :=
  Minerva.Transition.Synchronization.path concrete concrete₂ reference reference₂ invariant invariant₂
    project project₂ input input₂ observed commConcrete commReference left.uniform right.uniform
    left.samples right.samples compatible left.closed right.closed walk initial

theorem sync_run (left : Evidence concrete reference invariant project input observed)
    (right : Evidence concrete₂ reference₂ invariant₂ project₂ input₂ observed)
    (commConcrete : E → E → Option E) (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    {first last : C × C₂}
    (execution : Execution (sync concrete concrete₂ commConcrete) first last)
    (initial : pairedInvariant invariant invariant₂ first) :
    (sync reference reference₂ commReference).Path (execution.word.map observed)
      (pairedProject project project₂ first) (pairedProject project project₂ last) ∧
      pairedInvariant invariant invariant₂ last :=
  Minerva.Transition.Synchronization.run concrete concrete₂ reference reference₂ invariant invariant₂
    project project₂ input input₂ observed commConcrete commReference left.uniform right.uniform
    left.samples right.samples compatible left.closed right.closed execution initial

end Evidence

end Minerva.Transition.Calibration

/-- info: 'Minerva.Transition.Calibration.Evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence

/-- info: 'Minerva.Transition.Calibration.Evidence.correct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.correct

/-- info: 'Minerva.Transition.Calibration.Evidence.path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.path

/-- info: 'Minerva.Transition.Calibration.Evidence.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.run

/-- info: 'Minerva.Transition.Calibration.Evidence.paths_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.paths_agree

/-- info: 'Minerva.Transition.Calibration.Evidence.executions_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.executions_agree

/-- info: 'Minerva.Transition.Calibration.Evidence.sync_correct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.sync_correct

/-- info: 'Minerva.Transition.Calibration.Evidence.sync_path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.sync_path

/-- info: 'Minerva.Transition.Calibration.Evidence.sync_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Calibration.Evidence.sync_run
