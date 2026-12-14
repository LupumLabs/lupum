import Minerva.Integration.SuccessExecution

/-! Mathematical edge controls. No native return or resource policy is modeled. -/

namespace Minerva.Integration.SuccessExecutionExamples

open Quiver Minerva.Transition
open Lupum.Order.PathCoefficients Lupum.Order.SuccessExecution
open Minerva.Integration.SuccessExecution

private instance fixtureQuiver : Quiver Unit where
  Hom _ _ := Bool

private abbrev family (_ : Unit) : Type := Nat
private abbrev permitted : Success family := fun _ input output => input < 2 ∧ output = input + 1
private abbrev Configuration := Vertex family permitted
private def zero : Configuration := ⟨(), 0⟩
private def one : Configuration := ⟨(), 1⟩
private def two : Configuration := ⟨(), 2⟩
private def three : Configuration := ⟨(), 3⟩

private def first : zero ⟶ one := ⟨false, by decide⟩
private def parallel : zero ⟶ one := ⟨true, by decide⟩
private def next : one ⟶ two := ⟨true, by decide⟩

private def firstEvent : Occurrence Unit := ⟨(), (), false⟩
private def nextEvent : Occurrence Unit := ⟨(), (), true⟩
private def firstStep : Step zero firstEvent one := ⟨rfl, rfl, by decide⟩
private def nextStep : Step one nextEvent two := ⟨rfl, rfl, by decide⟩
private def firstRecord : Execution (system family permitted) zero one :=
  .cons firstEvent firstStep (.nil one)
private def nextRecord : Execution (system family permitted) one two :=
  .cons nextEvent nextStep (.nil two)
private def record : Execution (system family permitted) zero two := firstRecord.append nextRecord

private def observation (configuration : Configuration) : ℤ := configuration.value

/-- An empty word preserves the exact configuration, not only its structural object. -/
theorem empty_word_exact :
    lift (.nil zero : Execution (system family permitted) zero zero) =
      (.nil : Path zero zero) ∧
    erasePath (lift (.nil zero : Execution (system family permitted) zero zero)) =
      (.nil : Path () ()) := ⟨rfl, rfl⟩

/-- A nonempty structural loop remains distinct from the identity word. -/
theorem nonempty_loop_not_identity : erasePath first.toPath ≠ (.nil : Path () ()) := by
  intro same
  have lengths := congrArg Path.length same
  change (1 : Nat) = 0 at lengths
  cases lengths

/-- Equal endpoint actions do not identify parallel structural occurrences. -/
theorem parallel_occurrences_distinct : erasePath first.toPath ≠ erasePath parallel.toPath := by
  intro same
  have words := congrArg occurrences same
  simp only [erasePath_generator, occurrences_generator] at words
  have arrows := congrArg (fun xs : List (Occurrence Unit) => xs.map (fun event => event.2.2)) words
  change [false] = [true] at arrows
  cases arrows

/-- A missing success edge supplies no invented transition. -/
theorem no_success_from_two : ¬ ∃ last : Configuration, Nonempty (two ⟶ last) := by
  rintro ⟨last, ⟨event⟩⟩
  exact (Nat.lt_irrefl 2) event.property.1

theorem recorded_path_exact : lift record = first.toPath.comp next.toPath := rfl

theorem recorded_word_exact :
    occurrences (erasePath (lift record)) = [firstEvent, nextEvent] :=
  (erase_lift_word record).trans rfl

theorem recorded_append_exact :
    erasePath (lift (firstRecord.append nextRecord)) =
      (erasePath (lift firstRecord)).comp (erasePath (lift nextRecord)) :=
  erase_lift_append firstRecord nextRecord

theorem scalar_telescoping_nonzero :
    wordSum (scalarTransport (R := ℤ) (M := ℤ))
      (differential (scalarTransport (R := ℤ) (M := ℤ)) observation) (lift record) = 2 := by
  rw [scalar_wordSum_telescope]
  rfl

/-- Equal structural objects do not permit an empty path between different configurations. -/
theorem no_empty_configuration_path : ¬ ∃ path : Path zero one, path.length = 0 := by
  rintro ⟨path, empty⟩
  have same := Path.eq_of_length_zero path empty
  have values := congrArg (fun configuration : Configuration => configuration.value) same
  change (0 : Nat) = 1 at values
  cases values

private instance inputQuiver : Quiver Bool where
  Hom source target := {_event : Unit // source = false ∧ target = true}
private abbrev inputFamily (_ : Bool) : Type := Unit
private abbrev inputSuccess : Success inputFamily := fun _ _ _ => True
private abbrev InputConfiguration := Vertex inputFamily inputSuccess
private def inputStart : InputConfiguration := ⟨false, ()⟩
private def inputFinish : InputConfiguration := ⟨true, ()⟩
private def inputEvent : inputStart ⟶ inputFinish := ⟨⟨(), rfl, rfl⟩, True.intro⟩

/-- The image is built from recorded data; no source attachment is asserted. -/
private def recordedAssignment : WordAssignment InputConfiguration Configuration where
  obj vertex := if vertex.obj then two else zero
  generator {source target} event := by
    have sourceEq := event.val.property.1
    have targetEq := event.val.property.2
    change Path (if source.obj then two else zero) (if target.obj then two else zero)
    rw [sourceEq, targetEq]
    exact lift record

theorem recorded_assignment_two_occurrences :
    recordedAssignment.generator inputEvent = lift record ∧
      (recordedAssignment.generator inputEvent).length = 2 := ⟨rfl, rfl⟩

theorem recorded_assignment_cochain :
    (differential (scalarTransport (R := ℤ) (M := ℤ))).comp
        (pullZero recordedAssignment (fun _ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))) =
      (pullOne recordedAssignment (scalarTransport (R := ℤ) (M := ℤ))
        (fun _ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))).comp
          (differential (scalarTransport (R := ℤ) (M := ℤ))) :=
  scalar_pull_cochain recordedAssignment

theorem recorded_assignment_nonzero_sum :
    pullOne recordedAssignment (scalarTransport (R := ℤ) (M := ℤ))
      (fun _ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun _ _ _ => (1 : ℤ)) inputStart inputFinish inputEvent = 2 := rfl

/-- Identity paths remain available at configurations with no successful outgoing edge. -/
theorem empty_path_without_outgoing_success :
    (¬ ∃ last : Configuration, Nonempty (two ⟶ last)) ∧
      (erasePath (.nil : Path two two)).length = 0 := ⟨no_success_from_two, rfl⟩

private abbrev allowanceRelation : Success family := fun event before after =>
  if event then after = before else after + 1 = before
private abbrev AllowanceConfiguration := Vertex family allowanceRelation
private def retainedAllowance : AllowanceConfiguration := ⟨(), 1⟩
private def spentAllowance : AllowanceConfiguration := ⟨(), 0⟩
private def retainingEdge : retainedAllowance ⟶ retainedAllowance := ⟨true, rfl⟩
private def spendingEdge : retainedAllowance ⟶ spentAllowance := ⟨false, rfl⟩

/-- Two mathematical successes can retain different complete numeric states. -/
theorem common_success_unequal_allowances :
    Nonempty (retainedAllowance ⟶ retainedAllowance) ∧
    Nonempty (retainedAllowance ⟶ spentAllowance) ∧
    retainedAllowance ≠ spentAllowance := by
  refine ⟨⟨retainingEdge⟩, ⟨spendingEdge⟩, ?_⟩
  intro same
  have values := congrArg (fun configuration : AllowanceConfiguration => configuration.value) same
  change (1 : Nat) = 0 at values
  cases values

end Minerva.Integration.SuccessExecutionExamples

/-- info: 'Minerva.Integration.SuccessExecutionExamples.empty_word_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.empty_word_exact

/-- info: 'Minerva.Integration.SuccessExecutionExamples.nonempty_loop_not_identity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.nonempty_loop_not_identity

/-- info: 'Minerva.Integration.SuccessExecutionExamples.parallel_occurrences_distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.parallel_occurrences_distinct

/-- info: 'Minerva.Integration.SuccessExecutionExamples.no_success_from_two' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.no_success_from_two

/-- info: 'Minerva.Integration.SuccessExecutionExamples.recorded_path_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.recorded_path_exact

/-- info: 'Minerva.Integration.SuccessExecutionExamples.recorded_word_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.recorded_word_exact

/-- info: 'Minerva.Integration.SuccessExecutionExamples.recorded_append_exact' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.recorded_append_exact

/-- info: 'Minerva.Integration.SuccessExecutionExamples.scalar_telescoping_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.scalar_telescoping_nonzero

/-- info: 'Minerva.Integration.SuccessExecutionExamples.no_empty_configuration_path' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.no_empty_configuration_path

/-- info: 'Minerva.Integration.SuccessExecutionExamples.recorded_assignment_two_occurrences' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.recorded_assignment_two_occurrences

/-- info: 'Minerva.Integration.SuccessExecutionExamples.recorded_assignment_cochain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.recorded_assignment_cochain

/-- info: 'Minerva.Integration.SuccessExecutionExamples.recorded_assignment_nonzero_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.recorded_assignment_nonzero_sum

/-- info: 'Minerva.Integration.SuccessExecutionExamples.empty_path_without_outgoing_success' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.empty_path_without_outgoing_success

/-- info: 'Minerva.Integration.SuccessExecutionExamples.common_success_unequal_allowances' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.SuccessExecutionExamples.common_success_unequal_allowances
