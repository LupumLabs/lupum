import Minerva.Verification.Issy.BoundsExpansion

/-! Actual expansion returns preserve membership while historical snapshots may differ. -/

namespace Minerva.Verification.Issy.BoundsExpansionExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed BoundsExpansion

def initial : Bounds := ⟨⟨3#u32, 5#u32⟩⟩

def owner : Borrowed Bounds Unit := ⟨initial, ()⟩

theorem initial_constructed : Bounds.new 3#u32 5#u32 = .ok (.Ok initial) := by
  simpa [initial] using BoundsObservation.constructor_exact 3#u32 5#u32

theorem initial_valid : BoundsObservation.Valid initial :=
  BoundsObservation.constructed_valid 3#u32 5#u32 initial initial_constructed

theorem initial_member : Member initial 4#u32 := by
  unfold Member initial
  decide

theorem accepted_expansion : expand_observe owner 2#u32 8#u32 true = .ok
    (⟨⟨3#u32, 5#u32⟩, .Ok 3#u32, ⟨2#u32, 8#u32⟩⟩,
      ⟨⟨⟨2#u32, 8#u32⟩⟩, ()⟩, BoundsObservation.restore owner) :=
  accepted_exact owner initial_valid 2#u32 8#u32 (by decide) (by decide)

theorem equal_interval_constructed :
    Bounds.new 7#u32 7#u32 = .ok (.Ok ⟨⟨7#u32, 7#u32⟩⟩) := by
  simpa using BoundsObservation.constructor_exact 7#u32 7#u32

theorem equal_interval_expansion :
    let singleton : Borrowed Bounds Unit := ⟨⟨⟨7#u32, 7#u32⟩⟩, ()⟩
    expand_observe singleton 7#u32 7#u32 true = .ok
      (⟨⟨7#u32, 7#u32⟩, .Ok 7#u32, ⟨7#u32, 7#u32⟩⟩,
        singleton, BoundsObservation.restore singleton) := by
  exact accepted_exact _
    (BoundsObservation.constructed_valid _ _ _ equal_interval_constructed)
    _ _ (by decide) (by decide)

theorem policy_refusal : expand_observe owner 0#u32 9#u32 false = .ok
    (⟨⟨3#u32, 5#u32⟩, .Err ⟨3#u32⟩, ⟨3#u32, 5#u32⟩⟩,
      owner, BoundsObservation.restore owner) := policy_refusal_exact owner _ _

theorem ordered_shrink_refusal : expand_observe owner 4#u32 5#u32 true = .ok
    (⟨⟨3#u32, 5#u32⟩, .Err ⟨3#u32⟩, ⟨3#u32, 5#u32⟩⟩,
      owner, BoundsObservation.restore owner) :=
  nonexpansion_refusal_exact owner _ _ _ (by decide)

theorem minimum_maximum_expansion :
    expand_observe owner 0#u32 4294967295#u32 true = .ok
      (⟨⟨3#u32, 5#u32⟩, .Ok 3#u32, ⟨0#u32, 4294967295#u32⟩⟩,
        ⟨⟨⟨0#u32, 4294967295#u32⟩⟩, ()⟩, BoundsObservation.restore owner) :=
  accepted_exact owner initial_valid _ _ (by decide) (by decide)

private def first : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 2#u32 8#u32 true

private def second : BoundsObservation.Returned Unit :=
  BoundsObservation.complete first.2.1 1#u32 9#u32 true

theorem first_actual_return : expand_observe owner 2#u32 8#u32 true = .ok first := by
  simpa [first, expansionPolicy, owner, initial] using caller_exact owner 2#u32 8#u32 true

theorem second_actual_return : expand_observe first.2.1 1#u32 9#u32 true = .ok second := by
  simpa [second, first, expansionPolicy, owner, initial, BoundsObservation.complete,
    BoundsObservation.next] using caller_exact first.2.1 1#u32 9#u32 true

theorem historical_snapshot_changed_with_member :
    first.1.before ≠ first.1.after ∧ Member first.2.1.resource 4#u32 := by
  constructor
  · intro same
    have lower_same := congrArg (fun value : BoundsSnapshot => value.lower.val) same
    have impossible : (3 : Nat) = 2 := lower_same
    contradiction
  · exact member_preserved owner 4#u32 2#u32 8#u32 true initial_member first first_actual_return

theorem out_of_range_absent : ¬ Member initial 2#u32 ∧ ¬ Member initial 6#u32 := by
  unfold Member initial
  decide

theorem two_calls_use_actual_returned_owner :
    (do
      let (_, renewed, _) ← expand_observe owner 2#u32 8#u32 true
      expand_observe renewed 1#u32 9#u32 true) = .ok second := by
  rw [first_actual_return]
  exact second_actual_return

theorem two_actual_calls_preserve_member :
    Member first.2.1.resource 4#u32 ∧ Member second.2.1.resource 4#u32 :=
  successive_membership owner 4#u32 initial_member 2#u32 8#u32 1#u32 9#u32 true true
    first second first_actual_return second_actual_return

theorem second_reads_first_return : second.1.before = first.1.after := rfl

private def leftFirst : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 1#u32 7#u32 true

private def rightFirst : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 2#u32 8#u32 true

private def leftFinal : BoundsObservation.Returned Unit :=
  BoundsObservation.complete leftFirst.2.1 2#u32 8#u32 false

private def rightFinal : BoundsObservation.Returned Unit :=
  BoundsObservation.complete rightFirst.2.1 1#u32 7#u32 false

/-- The later request can refuse in each order; neither order invalidates the old member. -/
theorem nonconfluent_expansion_requests :
    (do
      let (_, renewed, _) ← expand_observe owner 1#u32 7#u32 true
      expand_observe renewed 2#u32 8#u32 true) = .ok leftFinal ∧
    (do
      let (_, renewed, _) ← expand_observe owner 2#u32 8#u32 true
      expand_observe renewed 1#u32 7#u32 true) = .ok rightFinal ∧
    Member leftFinal.2.1.resource 4#u32 ∧ Member rightFinal.2.1.resource 4#u32 ∧
      leftFinal.1.after ≠ rightFinal.1.after := by
  have leftCall : expand_observe owner 1#u32 7#u32 true = .ok leftFirst := by
    simpa [leftFirst, expansionPolicy, owner, initial] using caller_exact owner 1#u32 7#u32 true
  have rightCall : expand_observe owner 2#u32 8#u32 true = .ok rightFirst := first_actual_return
  have leftRefusal : expand_observe leftFirst.2.1 2#u32 8#u32 true = .ok leftFinal := by
    simpa [leftFinal, leftFirst, BoundsObservation.complete, BoundsObservation.renewal,
      BoundsObservation.next, BoundsObservation.outcome, BoundsObservation.snapshot,
      owner, initial] using nonexpansion_refusal_exact leftFirst.2.1 2#u32 8#u32 true (by decide)
  have rightRefusal : expand_observe rightFirst.2.1 1#u32 7#u32 true = .ok rightFinal := by
    simpa [rightFinal, rightFirst, BoundsObservation.complete, BoundsObservation.renewal,
      BoundsObservation.next, BoundsObservation.outcome, BoundsObservation.snapshot,
      owner, initial] using nonexpansion_refusal_exact rightFirst.2.1 1#u32 7#u32 true (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [leftCall]
    exact leftRefusal
  · rw [rightCall]
    exact rightRefusal
  · exact (successive_membership owner 4#u32 initial_member 1#u32 7#u32 2#u32 8#u32
      true true leftFirst leftFinal leftCall leftRefusal).2
  · exact (successive_membership owner 4#u32 initial_member 2#u32 8#u32 1#u32 7#u32
      true true rightFirst rightFinal rightCall rightRefusal).2
  · intro same
    have lower_same := congrArg (fun value : BoundsSnapshot => value.lower.val) same
    have impossible : (1 : Nat) = 2 := lower_same
    contradiction

end Minerva.Verification.Issy.BoundsExpansionExamples

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.initial

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.owner

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.initial_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.initial_constructed

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.initial_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.initial_valid

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.initial_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.initial_member

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.accepted_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.accepted_expansion

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.equal_interval_constructed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.equal_interval_constructed

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.equal_interval_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.equal_interval_expansion

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.policy_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.policy_refusal

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.ordered_shrink_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.ordered_shrink_refusal

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.minimum_maximum_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.minimum_maximum_expansion

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.first_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.first_actual_return

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.second_actual_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.second_actual_return

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.historical_snapshot_changed_with_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.historical_snapshot_changed_with_member

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.out_of_range_absent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.out_of_range_absent

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.two_calls_use_actual_returned_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.two_calls_use_actual_returned_owner

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.two_actual_calls_preserve_member' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.two_actual_calls_preserve_member

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.second_reads_first_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.second_reads_first_return

/-- info: 'Minerva.Verification.Issy.BoundsExpansionExamples.nonconfluent_expansion_requests' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionExamples.nonconfluent_expansion_requests
