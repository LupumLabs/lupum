import Lupum.Order.SuccessExecution
import Minerva.Transition.Execution

/-! A constructive path from supplied recorded configurations and structural
occurrence labels. Mathematical step evidence supplies no native invocation. -/

namespace Minerva.Integration.SuccessExecution

open Quiver Minerva.Transition MinervaOrder.Spine
open Lupum.Order.SuccessExecution

universe u v w
variable {V : Type u} [Quiver.{v} V]
variable {Z : V → Type w} {success : Success Z}

def castOccurrence (event : Occurrence V) (first last : V)
    (sourceEq : event.1 = first) (targetEq : event.2.1 = last) : first ⟶ last :=
  sourceEq ▸ (targetEq ▸ event.2.2)

/-- The event contains arrow data; these proofs only certify its exact contacts. -/
structure Step (first : Vertex Z success) (event : Occurrence V) (last : Vertex Z success) : Prop where
  source_eq : event.1 = first.obj
  target_eq : event.2.1 = last.obj
  successful : success (castOccurrence event first.obj last.obj source_eq target_eq)
    first.value last.value

def system (Z : V → Type w) (success : Success Z) :
    LTS (Vertex Z success) (Occurrence V) := ⟨Step⟩

def stepArrow {first last : Vertex Z success} (event : Occurrence V)
    (legal : Step first event last) : first ⟶ last :=
  ⟨castOccurrence event first.obj last.obj legal.source_eq legal.target_eq, legal.successful⟩

theorem stepArrow_occurrence {first last : Vertex Z success} (event : Occurrence V)
    (legal : Step first event last) :
    (⟨first.obj, last.obj, (stepArrow event legal).val⟩ : Occurrence V) = event := by
  rcases event with ⟨source, target, event⟩
  rcases first with ⟨first, input⟩
  rcases last with ⟨last, output⟩
  rcases legal with ⟨sourceEq, targetEq, returned⟩
  dsimp only at sourceEq targetEq
  cases sourceEq
  cases targetEq
  rfl

/-- Fold the existing data carrier, without choosing intermediate configurations. -/
def lift {first : Vertex Z success} :
    ∀ {last : Vertex Z success}, Execution (system Z success) first last → Path first last
  | _, .nil _ => .nil
  | _, .cons event legal rest => (stepArrow event legal).toPath.comp (lift rest)

@[simp] theorem lift_nil (first : Vertex Z success) :
    lift (.nil first : Execution (system Z success) first first) = .nil := rfl

theorem lift_append {first middle last : Vertex Z success}
    (one : Execution (system Z success) first middle)
    (two : Execution (system Z success) middle last) :
    lift (one.append two) = (lift one).comp (lift two) := by
  induction one with
  | nil state => simp only [Execution.append, lift, Path.nil_comp]
  | cons event legal rest ih =>
      simp only [Execution.append, lift, ih, Path.comp_assoc]

/-- Erasure retains every supplied structural occurrence in its original order. -/
theorem erase_lift_word {first last : Vertex Z success}
    (execution : Execution (system Z success) first last) :
    occurrences (erasePath (lift execution)) = execution.word := by
  induction execution with
  | nil state => rfl
  | cons event legal rest ih =>
      rw [lift, erasePath_comp, occurrences_comp, erasePath_generator,
        occurrences_generator, ih, stepArrow_occurrence]
      rfl

theorem erase_lift_append {first middle last : Vertex Z success}
    (one : Execution (system Z success) first middle)
    (two : Execution (system Z success) middle last) :
    erasePath (lift (one.append two)) =
      (erasePath (lift one)).comp (erasePath (lift two)) := by
  rw [lift_append, erasePath_comp]

end Minerva.Integration.SuccessExecution

/-- info: 'Minerva.Integration.SuccessExecution.castOccurrence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.castOccurrence

/-- info: 'Minerva.Integration.SuccessExecution.Step' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.Step

/-- info: 'Minerva.Integration.SuccessExecution.system' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.system

/-- info: 'Minerva.Integration.SuccessExecution.stepArrow' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.stepArrow

/-- info: 'Minerva.Integration.SuccessExecution.stepArrow_occurrence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.stepArrow_occurrence

/-- info: 'Minerva.Integration.SuccessExecution.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.lift

/-- info: 'Minerva.Integration.SuccessExecution.lift_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.lift_nil

/-- info: 'Minerva.Integration.SuccessExecution.lift_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.lift_append

/-- info: 'Minerva.Integration.SuccessExecution.erase_lift_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.erase_lift_word

/-- info: 'Minerva.Integration.SuccessExecution.erase_lift_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecution.erase_lift_append
