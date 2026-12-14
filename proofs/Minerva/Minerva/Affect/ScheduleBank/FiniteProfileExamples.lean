import Minerva.Affect.ScheduleBank.FiniteProfile
import Minerva.Affect.ScheduleBank.Certificate

/-! Executable controls distinguish complete ordered queries, complete support,
exact event lists, and source-bound replay. -/

namespace Minerva.Affect.ScheduleBank.FiniteProfileExamples

private def row (release : Nat) (value : Bool) : Event Bool := ⟨release, value⟩

theorem empty_banks :
    Bank.breaks ([] : Bank Bool) [] = [0] ∧
      Bank.checkOrderedBy id ([] : Bank Bool) [] = true ∧
      Bank.checkSupportBy id ([] : Bank Bool) [] = true := by decide

/-- No sort is needed: the query keeps source order at repeated releases. -/
theorem unsorted_same_time :
    let bank := [row 3 true, row 1 false, row 3 false]
    Bank.sample bank [] 2 = 1 ∧ Bank.query bank 1 = [false] ∧
      Bank.query bank 3 = [true, false, false] ∧ Bank.checkOrderedBy id bank bank = true := by decide

/-- Support deliberately accepts changed order and multiplicity. -/
theorem support_forgets_order_and_duplicates :
    let left := [row 0 true, row 0 true, row 0 false]
    let right := [row 0 false, row 0 true]
    Bank.checkSupportBy id left right = true ∧ Bank.checkOrderedBy id left right = false := by decide

theorem late_difference_is_checked :
    let left := [row 0 true]
    let right := [row 0 true, row 99 false]
    Bank.query left 0 = Bank.query right 0 ∧
      Bank.checkSupportBy id left right = false ∧ Bank.checkOrderedBy id left right = false := by decide

/-- Even every ordered value query does not recover the original event positions. -/
theorem ordered_profile_does_not_identify_events :
    let left := [row 0 true, row 1 true]
    let right := [row 1 true, row 0 true]
    Bank.checkOrderedBy id left right = true ∧ left ≠ right := by
  refine ⟨by decide, ?_⟩
  intro same
  have releases := congrArg (List.map Event.release) same
  cases releases

theorem ordered_profiles_equal_at_every_endpoint (endpoint : Nat) :
    Bank.query ([row 0 true, row 1 true] : Bank Bool) endpoint =
      Bank.query ([row 1 true, row 0 true] : Bank Bool) endpoint :=
  (Bank.checkOrderedBy_iff id (fun _ _ same => same) _ _).mp (by decide) endpoint

/-- A final profile checker accepts these masked gates; exact replay still rejects
the changed local timestamp. It is not a substitute for source replay. -/
theorem masked_gate_is_outside_profile_check :
    let first := Source.gate 2 (.emit 10 true)
    let second := Source.gate 3 (.emit 10 true)
    Bank.checkOrderedBy id first.compile second.compile = true ∧
      Replay.verify second second.compile first.certificate = false := by
  constructor
  · simp only [Source.compile, Bank.raiseTime, List.map_cons, List.map_nil]
    decide
  · simp [Replay.verify, Source.certificate, Replay.replay]

end Minerva.Affect.ScheduleBank.FiniteProfileExamples

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.empty_banks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.empty_banks

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.unsorted_same_time' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.unsorted_same_time

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.support_forgets_order_and_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.support_forgets_order_and_duplicates

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.late_difference_is_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.late_difference_is_checked

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.ordered_profile_does_not_identify_events' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.ordered_profile_does_not_identify_events

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.ordered_profiles_equal_at_every_endpoint' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.ordered_profiles_equal_at_every_endpoint

/-- info: 'Minerva.Affect.ScheduleBank.FiniteProfileExamples.masked_gate_is_outside_profile_check' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.ScheduleBank.FiniteProfileExamples.masked_gate_is_outside_profile_check
