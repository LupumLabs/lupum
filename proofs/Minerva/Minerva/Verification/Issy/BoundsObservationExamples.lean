import Minerva.Verification.Issy.BoundsObservation

/-! Actual constructor/caller equations and historical versus renewed observations. -/

namespace Minerva.Verification.Issy.BoundsObservationExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed BoundsObservation

def initial : Bounds := ⟨⟨0#u32, 1#u32⟩⟩

def owner : Borrowed Bounds Bool := ⟨initial, true⟩

theorem initial_constructed : Bounds.new 0#u32 1#u32 = .ok (.Ok initial) := by
  simpa [initial] using constructor_exact 0#u32 1#u32

theorem initial_valid : Valid initial :=
  constructed_valid 0#u32 1#u32 initial initial_constructed

theorem equal_constructed : Bounds.new 7#u32 7#u32 = .ok (.Ok ⟨⟨7#u32, 7#u32⟩⟩) := by
  simpa using constructor_exact 7#u32 7#u32

theorem unordered_constructor_refuses :
    Bounds.new 9#u32 2#u32 = .ok (.Err ⟨9#u32, 2#u32⟩) := by
  simpa using constructor_exact 9#u32 2#u32

theorem accepted_caller : observe_update_observe owner 2#u32 3#u32 true = .ok
    (⟨⟨0#u32, 1#u32⟩, .Ok 0#u32, ⟨2#u32, 3#u32⟩⟩,
      ⟨⟨⟨2#u32, 3#u32⟩⟩, true⟩, restore owner) := by
  exact accepted_exact owner 2#u32 3#u32 (by decide)

theorem policy_refused_caller : observe_update_observe owner 2#u32 3#u32 false = .ok
    (⟨⟨0#u32, 1#u32⟩, .Err ⟨0#u32⟩, ⟨0#u32, 1#u32⟩⟩,
      owner, restore owner) := policy_refusal_exact owner 2#u32 3#u32

theorem unordered_refused_caller : observe_update_observe owner 9#u32 2#u32 true = .ok
    (⟨⟨0#u32, 1#u32⟩, .Err ⟨0#u32⟩, ⟨0#u32, 1#u32⟩⟩,
      owner, restore owner) := unordered_refusal_exact owner 9#u32 2#u32 (by decide)

theorem accepted_ordered :
    Ordered (complete owner 2#u32 3#u32 true).1.before ∧
      Ordered (complete owner 2#u32 3#u32 true).1.after :=
  renewed_ordered owner initial_valid 2#u32 3#u32 true
    (complete owner 2#u32 3#u32 true) (caller_exact owner 2#u32 3#u32 true)

theorem refused_ordered :
    Ordered (complete owner 9#u32 2#u32 true).1.before ∧
      Ordered (complete owner 9#u32 2#u32 true).1.after :=
  renewed_ordered owner initial_valid 9#u32 2#u32 true
    (complete owner 9#u32 2#u32 true) (caller_exact owner 9#u32 2#u32 true)

theorem historical_order_does_not_establish_current :
    Ordered (complete owner 2#u32 3#u32 true).1.before ∧
      Ordered (complete owner 2#u32 3#u32 true).1.after ∧
      (complete owner 2#u32 3#u32 true).1.before ≠
        (complete owner 2#u32 3#u32 true).1.after := by
  refine ⟨accepted_ordered.1, accepted_ordered.2, ?_⟩
  intro same
  have lower_same := congrArg (fun value : BoundsSnapshot => value.lower.val) same
  have impossible : (0 : Nat) = 2 := lower_same
  contradiction

theorem second_call_uses_returned_owner :
    (do
      let (_, renewed, _) ← observe_update_observe owner 2#u32 3#u32 true
      observe_update_observe renewed 4#u32 5#u32 true) =
      .ok (complete (complete owner 2#u32 3#u32 true).2.1 4#u32 5#u32 true) := by
  rw [caller_exact]
  exact caller_exact (complete owner 2#u32 3#u32 true).2.1 4#u32 5#u32 true

theorem second_phase_reads_first_return :
    (complete (complete owner 2#u32 3#u32 true).2.1 4#u32 5#u32 true).1.before =
      (complete owner 2#u32 3#u32 true).1.after := rfl

theorem refusal_does_not_repair_invalid_model_entry :
    let invalid : Borrowed Bounds Bool := ⟨⟨⟨9#u32, 2#u32⟩⟩, true⟩
    observe_update_observe invalid 0#u32 1#u32 false = .ok
      (⟨⟨9#u32, 2#u32⟩, .Err ⟨9#u32⟩, ⟨9#u32, 2#u32⟩⟩,
        invalid, restore invalid) ∧ ¬ Ordered (snapshot invalid.resource) := by
  exact ⟨policy_refusal_exact _ _ _, by
    unfold Ordered snapshot
    decide⟩

end Minerva.Verification.Issy.BoundsObservationExamples

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.initial

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.owner

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.initial_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.initial_constructed

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.initial_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.initial_valid

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.equal_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.equal_constructed

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.unordered_constructor_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.unordered_constructor_refuses

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.accepted_caller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.accepted_caller

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.policy_refused_caller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.policy_refused_caller

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.unordered_refused_caller' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.unordered_refused_caller

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.accepted_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.accepted_ordered

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.refused_ordered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.refused_ordered

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.historical_order_does_not_establish_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.historical_order_does_not_establish_current

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.second_call_uses_returned_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.second_call_uses_returned_owner

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.second_phase_reads_first_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.second_phase_reads_first_return

/-- info: 'Minerva.Verification.Issy.BoundsObservationExamples.refusal_does_not_repair_invalid_model_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObservationExamples.refusal_does_not_repair_invalid_model_entry
