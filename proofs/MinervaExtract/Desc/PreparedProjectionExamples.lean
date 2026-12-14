import Desc.PreparedIncrementProjection

/-! Delayed model execution and rejected projection contracts.
The fixtures exercise proof premises; they do not interpret native execution. -/

open Aeneas Aeneas.Std Result

namespace Desc.Prepared.ProjectionExamples

/-- Every model step is preceded by one distinct administrative transition. -/
def delayed {M : Type} (model : M → M → Prop) (before after : M × Bool) : Prop :=
  (before.2 = true ∧ after = (before.1, false)) ∨
    (before.2 = false ∧ model before.1 after.1 ∧ after.2 = true)

def view (M : Type) : Projection.View (M × Bool) M where
  state := Prod.fst
  valid _ := True
  rank state := if state.2 then 1 else 0
  limit := 1

theorem delayed_laws {M : Type} (model : M → M → Prop) :
    Projection.Laws (delayed model) model (view M) := by
  constructor
  · intro h _
    simp only [view]
    split <;> omega
  · rintro ⟨state, pending⟩ _ ⟨next, enabled⟩
    cases pending with
    | false => exact ⟨(next, true), Or.inr ⟨rfl, enabled, rfl⟩⟩
    | true => exact ⟨(state, false), Or.inl ⟨rfl, rfl⟩⟩
  · rintro h next _ _ (⟨pending, rfl⟩ | ⟨_, advancing, _⟩)
    · exact ⟨True.intro, Or.inl ⟨rfl, by simp [view, pending]⟩⟩
    · exact ⟨True.intro, Or.inr advancing⟩

theorem delayed_increment (frame : Nat) :
    NativeFill.MustReach (delayed (Increment.Step (Reference := Unit) (Frame := Nat)))
      (fun last => (view _).valid last ∧
        last.1 = .guard (Increment.finished 1#usize frame)) 17
      (.running Increment.program (Increment.entry 0#usize frame), true) := by
  have addition : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨offset, actual, value⟩ := WP.spec_imp_exists
      (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : offset = 1#usize := UScalar.eq_of_val_eq (by simpa using value)
    simpa [same] using actual
  have model := Increment.completes (Reference := Unit) 0#usize 1#usize frame addition
  have run := Projection.transfer (delayed_laws Increment.Step)
    (h := (.running Increment.program (Increment.entry 0#usize frame), true)) model True.intro
  exact Projection.reach run

theorem delayed_overflow (frame : Nat) :
    NativeFill.MustReach (delayed (Increment.Step (Reference := Unit) (Frame := Nat)))
      (fun last => (view _).valid last ∧
        last.1 = .failed (.arithmetic .integerOverflow) (Increment.cleaned core.num.Usize.MAX frame)) 11
      (.running Increment.program (Increment.entry core.num.Usize.MAX frame), true) := by
  have run := Projection.transfer (delayed_laws Increment.Step)
    (h := (.running Increment.program (Increment.entry core.num.Usize.MAX frame), true))
    (Increment.maximum_overflows (Reference := Unit) frame) True.intro
  exact Projection.reach run

theorem handoff_has_successor (frame : Nat) :
    delayed (Increment.Step (Reference := Unit) (Frame := Nat))
      (.guard (Increment.finished 1#usize frame), true)
      (.guard (Increment.finished 1#usize frame), false) :=
  Or.inl ⟨rfl, rfl⟩

theorem handoff_is_not_halt (frame : Nat) :
    ¬ (∀ next, ¬ delayed (Increment.Step (Reference := Unit) (Frame := Nat))
      (.guard (Increment.finished 1#usize frame), true) next) := by
  intro halt
  exact halt _ (handoff_has_successor frame)

theorem failure_is_not_halt (frame : Nat) :
    ¬ (∀ next, ¬ delayed (Increment.Step (Reference := Unit) (Frame := Nat))
      (.failed (.arithmetic .integerOverflow) (Increment.cleaned core.num.Usize.MAX frame), true) next) := by
  intro halt
  exact halt _ (Or.inl ⟨rfl, rfl⟩)

theorem stalled_execution_rejected :
    ¬ Projection.Laws (fun _ _ : Nat × Bool => False) (fun before after : Nat => before = after + 1) (view Nat) := by
  apply Projection.stalled_rejected (h := (1, true)) True.intro ⟨0, rfl⟩
  exact fun _ impossible => impossible

theorem nondecreasing_stutter_rejected :
    ¬ Projection.Laws
      (fun before after : Nat × Bool => delayed (fun a b => a = b + 1) before after ∨ before = after)
      (fun before after : Nat => before = after + 1) (view Nat) := by
  apply Projection.stuttering_loop_rejected (h := (1, true)) True.intro ⟨0, rfl⟩ (Or.inr rfl)
  decide

theorem exceptional_successor_rejected :
    ¬ Projection.Laws
      (fun before after : Nat × Bool => delayed (fun a b => a = b + 1) before after ∨
        (before = (1, true) ∧ after = (2, false)))
      (fun before after : Nat => before = after + 1) (view Nat) := by
  apply Projection.uncovered_successor_rejected (h := (1, true)) (next := (2, false))
    True.intro ⟨0, rfl⟩ (Or.inr ⟨rfl, rfl⟩)
  · decide
  · decide

end Desc.Prepared.ProjectionExamples

/-- info: 'Desc.Prepared.ProjectionExamples.delayed' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.delayed

/-- info: 'Desc.Prepared.ProjectionExamples.view' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.view

/-- info: 'Desc.Prepared.ProjectionExamples.delayed_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.delayed_laws

/-- info: 'Desc.Prepared.ProjectionExamples.delayed_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.delayed_increment

/-- info: 'Desc.Prepared.ProjectionExamples.delayed_overflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.delayed_overflow

/-- info: 'Desc.Prepared.ProjectionExamples.handoff_has_successor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.handoff_has_successor

/-- info: 'Desc.Prepared.ProjectionExamples.handoff_is_not_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.handoff_is_not_halt

/-- info: 'Desc.Prepared.ProjectionExamples.stalled_execution_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.stalled_execution_rejected

/-- info: 'Desc.Prepared.ProjectionExamples.nondecreasing_stutter_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.nondecreasing_stutter_rejected

/-- info: 'Desc.Prepared.ProjectionExamples.exceptional_successor_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.exceptional_successor_rejected

/-- info: 'Desc.Prepared.ProjectionExamples.failure_is_not_halt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Desc.Prepared.ProjectionExamples.failure_is_not_halt
