import EvidenceQuery.FactoryPresentation

namespace EvidenceQuery.Factory

open Aeneas Aeneas.Std Result evidence_query

abbrev ScheduleReturn :=
  (Option (core.result.Result factory.Report factory.Refusal) × Option Std.Usize) ×
    Slice factory.Occurrence

/-- The complete returned tuple remains bound to admission and the actual schedule. -/
structure CheckedSchedule (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (requests : Slice factory.Request) (output : Slice factory.Occurrence)
    (budgets : Slice Std.Usize) where
  result : ScheduleReturn
  accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩)
  returned : factory.controls.resume_many ⟨rows⟩ requests output budgets = ok result

namespace CheckedSchedule

/-- A last report alone cannot authorize a completed presentation. -/
def presentation {rows : Slice Predecessor} {rowBudget : Std.Usize}
    {requests : Slice factory.Request} {output : Slice factory.Occurrence} {budgets : Slice Std.Usize}
    (checked : CheckedSchedule rows rowBudget requests output budgets) (used : Std.Usize)
    (completed : checked.result.1.2 = some used) :
    MinervaOrder.FinitePresentation {entry // entry ∈ checked.result.2.val.take used.val} (Answer requests) :=
  scheduledPresentation rows rowBudget checked.accepted requests output checked.result.2 budgets
    checked.result.1.1 used (by simpa only [← completed] using checked.returned)

theorem presentation_length {rows : Slice Predecessor} {rowBudget : Std.Usize}
    {requests : Slice factory.Request} {output : Slice factory.Occurrence} {budgets : Slice Std.Usize}
    (checked : CheckedSchedule rows rowBudget requests output budgets) (used : Std.Usize)
    (completed : checked.result.1.2 = some used) :
    (checked.presentation used completed).occurrences.length = used.val :=
  scheduledPresentation_length rows rowBudget checked.accepted requests output checked.result.2 budgets
    checked.result.1.1 used _

theorem presentation_trace {rows : Slice Predecessor} {rowBudget : Std.Usize}
    {requests : Slice factory.Request} {output : Slice factory.Occurrence} {budgets : Slice Std.Usize}
    (checked : CheckedSchedule rows rowBudget requests output budgets) (used : Std.Usize)
    (completed : checked.result.1.2 = some used) :
    let result := checked.presentation used completed
    result.occurrences.map (fun code => encode requests (result.decode code)) =
      checked.result.2.val.take used.val :=
  scheduledPresentation_trace rows rowBudget checked.accepted requests output checked.result.2 budgets
    checked.result.1.1 used _

/-- Inner refusals stay in the returned report; outer failures retain their carrier. -/
def resume (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output : Slice factory.Occurrence) (budgets : Slice Std.Usize) :
    Result (CheckedSchedule rows rowBudget requests output budgets) :=
  match returned : factory.controls.resume_many ⟨rows⟩ requests output budgets with
  | .ok result => ok ⟨result, accepted, returned⟩
  | .fail error => fail error
  | .div => div

theorem resume_erases (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output : Slice factory.Occurrence) (budgets : Slice Std.Usize) :
    (do let checked ← resume rows rowBudget accepted requests output budgets
        ok checked.result) = factory.controls.resume_many ⟨rows⟩ requests output budgets := by
  unfold resume
  split <;> simp_all

theorem resume_return (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output : Slice factory.Occurrence) (budgets : Slice Std.Usize)
    (result : ScheduleReturn)
    (returned : factory.controls.resume_many ⟨rows⟩ requests output budgets = ok result) :
    resume rows rowBudget accepted requests output budgets = ok ⟨result, accepted, returned⟩ := by
  unfold resume
  split
  next actual actualReturn =>
    have same : actual = result := Result.ok.inj (actualReturn.symm.trans returned)
    subst actual
    rfl
  next error failed => rw [returned] at failed; cases failed
  next diverged => rw [returned] at diverged; cases diverged

theorem resume_empty (rows : Slice Predecessor) (rowBudget : Std.Usize)
    (accepted : Presentation.admit rows rowBudget = ok (.Ok ⟨rows⟩))
    (requests : Slice factory.Request) (output : Slice factory.Occurrence) (budgets : Slice Std.Usize)
    (empty : budgets.val = []) :
    resume rows rowBudget accepted requests output budgets =
      ok ⟨((none, none), output), accepted, resume_many_empty ⟨rows⟩ requests output budgets empty⟩ :=
  resume_return rows rowBudget accepted requests output budgets _ _

end CheckedSchedule
end EvidenceQuery.Factory

/-- info: 'EvidenceQuery.Factory.ScheduleReturn' depends on axioms: [propext] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.ScheduleReturn

/-- info: 'EvidenceQuery.Factory.CheckedSchedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.presentation

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.presentation_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.presentation_length

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.presentation_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.presentation_trace

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.resume

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.resume_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.resume_erases

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.resume_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.resume_return

/-- info: 'EvidenceQuery.Factory.CheckedSchedule.resume_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvidenceQuery.Factory.CheckedSchedule.resume_empty
