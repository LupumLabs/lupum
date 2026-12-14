import EvidenceQuery.Schedule
import MinervaOrder.OccurrencePresentation
import ResultModel.Poll

namespace EvidenceQuery

open Aeneas Aeneas.Std Result evidence_query

/-- The capability retains the complete source return after closing the output borrow. -/
structure ScheduledAnswer (rows : Slice Predecessor) (output : Slice Evidence)
    (budgets : Slice Std.Usize) where
  last : Option (core.result.Result Report QueryError)
  used : Std.Usize
  buffer : Slice Evidence
  returned : controls.resume_many ⟨rows⟩ output budgets = ok ((last, some used), buffer)

namespace ScheduledAnswer

variable {rows : Slice Predecessor} {output : Slice Evidence} {budgets : Slice Std.Usize}

def presentation (answer : ScheduledAnswer rows output budgets) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩)) :=
  (scheduledCompletedPresentation rows rowBudget accepted output answer.buffer budgets
    answer.last answer.used answer.returned).positioned

theorem presentation_length (answer : ScheduledAnswer rows output budgets) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩)) :
    (answer.presentation rowBudget accepted).occurrences.length = answer.used.val := by
  have valid := resume_many_completed_wellFormed ⟨rows⟩ output answer.buffer budgets
    answer.last answer.used answer.returned
  simp [presentation, scheduledCompletedPresentation, admittedCompletedPresentation,
    completedPresentation, MinervaOrder.FinitePresentation.positioned, List.length_take,
    Nat.min_eq_left valid.1]

theorem presentation_trace (answer : ScheduledAnswer rows output budgets) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩)) :
    (answer.presentation rowBudget accepted).occurrences.map
      (answer.presentation rowBudget accepted).decode = answer.buffer.val.take answer.used.val := by
  rw [presentation, MinervaOrder.FinitePresentation.positioned_trace]
  simp [scheduledCompletedPresentation, admittedCompletedPresentation, completedPresentation]

/-- Child fibres use the actual returned producer values; their execution is a separate obligation. -/
def bind (answer : ScheduledAnswer rows output budgets) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    {β : Evidence → Type} {NextCode : (answer.presentation rowBudget accepted).Occurrence → Type}
    (next : ∀ i, MinervaOrder.FinitePresentation (NextCode i)
      (β ((answer.presentation rowBudget accepted).witness i))) :=
  (answer.presentation rowBudget accepted).sigmaAt next

end ScheduledAnswer

theorem scheduledAnswer_of_sufficient (rows : Slice Predecessor) (output : Slice Evidence)
    (budgets : Slice Std.Usize) (nonempty : budgets.val ≠ [])
    (capacity : rows.val.length ≤ output.val.length)
    (fuel : 2 * rows.val.length ≤ (budgets.val.map UScalar.val).sum) :
    Nonempty (ScheduledAnswer rows output budgets) := by
  obtain ⟨reports, cost, buffer, _, returned, _⟩ :=
    resume_many_completes ⟨rows⟩ output budgets nonempty capacity fuel
  exact ⟨⟨some (.Ok ⟨.Complete, cost⟩), Slice.len rows, buffer, returned⟩⟩

end EvidenceQuery

/-- info: 'EvidenceQuery.ScheduledAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.ScheduledAnswer

/-- info: 'EvidenceQuery.ScheduledAnswer.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.ScheduledAnswer.presentation

/-- info: 'EvidenceQuery.ScheduledAnswer.presentation_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.ScheduledAnswer.presentation_length

/-- info: 'EvidenceQuery.ScheduledAnswer.presentation_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.ScheduledAnswer.presentation_trace

/-- info: 'EvidenceQuery.ScheduledAnswer.bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.ScheduledAnswer.bind

/-- info: 'EvidenceQuery.scheduledAnswer_of_sufficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.scheduledAnswer_of_sufficient
