import Minerva.Verification.Issy.BoundsExpansionIntuit

/-! Actual returns distinguish persistent membership from historical bounds and native authority. -/

namespace Minerva.Verification.Issy.BoundsExpansionIntuitExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed BoundsExpansionIntuit

private def owner : Borrowed Bounds Unit := ⟨⟨⟨3#u32, 5#u32⟩⟩, ()⟩

private theorem member : BoundsExpansion.Member owner.resource 4#u32 := by
  unfold BoundsExpansion.Member
  decide

private def first : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 2#u32 8#u32 true

private def firstEvent : Label := ((2#u32, 8#u32, true), first)

private theorem first_actual : expand_observe owner 2#u32 8#u32 true = .ok first := by
  simpa [first, BoundsExpansion.expansionPolicy, owner] using
    BoundsExpansion.caller_exact owner 2#u32 8#u32 true

private def second : BoundsObservation.Returned Unit :=
  BoundsObservation.complete first.2.1 1#u32 9#u32 true

private def secondEvent : Label := ((1#u32, 9#u32, true), second)

private theorem second_actual : expand_observe first.2.1 1#u32 9#u32 true = .ok second := by
  simpa [second, first, BoundsObservation.complete, BoundsObservation.next,
    BoundsExpansion.expansionPolicy, owner] using
    BoundsExpansion.caller_exact first.2.1 1#u32 9#u32 true

private theorem first_path : calls.Path [firstEvent] owner first.2.1 :=
  .cons (step_of_return owner _ _ _ first first_actual) (.nil _)

private theorem second_path : calls.Path [secondEvent] first.2.1 second.2.1 :=
  .cons (step_of_return first.2.1 _ _ _ second second_actual) (.nil _)

theorem issuance_from_complete_readback :
    Bounds.new 3#u32 5#u32 = .ok (.Ok owner.resource) ∧
      observe owner = .ok (owner.resource, owner, BoundsObservation.restore owner) ∧
      model.Forces ⟨owner⟩ (.atom 4#u32) :=
  ⟨rfl, BoundsObservation.observe_exact owner,
    (readback_atom_iff owner owner.resource owner (BoundsObservation.restore owner)
      (BoundsObservation.observe_exact owner) 4#u32).mpr member⟩

theorem success_complete_return :
    expand_observe owner 2#u32 8#u32 true = .ok first ∧
      first.1 = ⟨⟨3#u32, 5#u32⟩, .Ok 3#u32, ⟨2#u32, 8#u32⟩⟩ ∧
      first.2.1 = ⟨⟨⟨2#u32, 8#u32⟩⟩, ()⟩ ∧
      ∀ later, first.2.2 later = ⟨later.resource, owner.capability⟩ :=
  ⟨first_actual, rfl, rfl,
    step_restoration (step_of_return owner _ _ _ first first_actual)⟩

theorem success_atom_matches_actual_after :
    calls.step owner firstEvent first.2.1 ∧
      model.Forces ⟨first.2.1⟩ (.atom 4#u32) ∧
      first.1.after = BoundsObservation.snapshot first.2.1.resource := by
  have step := step_of_return owner _ _ _ first first_actual
  exact ⟨step, (path_endpoint first_path 4#u32 member).1, (step_readback step).1⟩

private def refused : BoundsObservation.Returned Unit :=
  (⟨⟨3#u32, 5#u32⟩, .Err ⟨3#u32⟩, ⟨3#u32, 5#u32⟩⟩,
    owner, BoundsObservation.restore owner)

theorem refusal_keeps_full_record_and_occurrence :
    expand_observe owner 0#u32 9#u32 false = .ok refused ∧
      expand_observe owner 4#u32 5#u32 true = .ok refused ∧
      calls.Path [((0#u32, 9#u32, false), refused)] owner owner ∧
      calls.Path [((4#u32, 5#u32, true), refused)] owner owner := by
  have policy : expand_observe owner 0#u32 9#u32 false = .ok refused :=
    BoundsExpansion.policy_refusal_exact owner _ _
  have shrink : expand_observe owner 4#u32 5#u32 true = .ok refused :=
    BoundsExpansion.nonexpansion_refusal_exact owner _ _ _ (by decide)
  exact ⟨policy, shrink,
    .cons (step_of_return owner _ _ _ refused policy) (.nil _),
    .cons (step_of_return owner _ _ _ refused shrink) (.nil _)⟩

theorem two_actual_calls_and_path :
    (do
      let (_, renewed, _) ← expand_observe owner 2#u32 8#u32 true
      expand_observe renewed 1#u32 9#u32 true) = .ok second ∧
      calls.Path [firstEvent, secondEvent] owner second.2.1 ∧
      second.1.before = first.1.after := by
  refine ⟨?_, first_path.append second_path, rfl⟩
  rw [first_actual]
  exact second_actual

/-- The same mathematical issuance fact can be reused; no native endpoint is produced. -/
theorem copied_fact_and_deduction_at_actual_endpoint :
    BoundsExpansion.Member second.2.1.resource 4#u32 ∧
      BoundsExpansion.Member second.2.1.resource 4#u32 ∧
      model.Forces ⟨second.2.1⟩ (.atom 4#u32) := by
  have path := first_path.append second_path
  have retained := path_member path 4#u32 member
  let deduction : Issy.Derivation [(.atom (4#u32 : U32))] (.atom 4#u32) :=
    .hypothesis .here
  have premises : ∀ premise ∈ [Issy.Formula.atom (4#u32 : U32)],
      model.Forces ⟨owner⟩ (Integration.IssyIntuit.embed premise) := by
    intro premise present
    have equal : premise = Issy.Formula.atom (4#u32 : U32) := List.mem_singleton.mp present
    subst premise
    exact (atom_iff owner 4#u32).mpr member
  exact ⟨retained, retained, deduction_at_endpoint deduction path premises⟩

theorem expansion_changes_historical_exact_pair :
    first.1.before ≠ first.1.after ∧ model.Forces ⟨first.2.1⟩ (.atom 4#u32) := by
  constructor
  · intro same
    have lower_same := congrArg (fun value : BoundsSnapshot => value.lower.val) same
    have impossible : (3 : Nat) = 2 := lower_same
    contradiction
  · exact (path_endpoint first_path 4#u32 member).1

private def replacement : BoundsObservation.Returned Unit :=
  BoundsObservation.complete owner 6#u32 7#u32 true

/-- General replacement is outside the scope relation; retirement itself is not modeled as a call. -/
theorem destructive_ordered_replacement_is_not_admitted :
    observe_update_observe owner 6#u32 7#u32 true = .ok replacement ∧
      BoundsObservation.Valid replacement.2.1.resource ∧
      ¬ BoundsExpansion.Member replacement.2.1.resource 4#u32 ∧
      ¬ calls.Reach owner replacement.2.1 := by
  have absent : ¬ BoundsExpansion.Member replacement.2.1.resource 4#u32 := by
    unfold BoundsExpansion.Member
    decide
  exact ⟨BoundsObservation.caller_exact owner _ _ _, by unfold BoundsObservation.Valid; decide, absent,
    not_reachable_of_lost_member owner replacement.2.1 4#u32 member absent⟩

theorem wrong_complete_return_rejected :
    let wrong := BoundsObservation.complete owner 2#u32 9#u32 true
    ¬ calls.step owner ((2#u32, 8#u32, true), wrong) wrong.2.1 := by
  intro wrong step
  have same := step_complete step
  have upper_same := congrArg (fun returned : BoundsObservation.Returned Unit =>
    returned.1.after.upper.val) same
  have impossible : (9 : Nat) = 8 := upper_same
  contradiction

private def invalidOwner : Borrowed Bounds Unit := ⟨⟨⟨5#u32, 2#u32⟩⟩, ()⟩

private def invalidRefusal : BoundsObservation.Returned Unit :=
  (⟨⟨5#u32, 2#u32⟩, .Err ⟨5#u32⟩, ⟨5#u32, 2#u32⟩⟩,
    invalidOwner, BoundsObservation.restore invalidOwner)

theorem invalid_raw_entry_is_not_repaired_by_refusal :
    expand_observe invalidOwner 4#u32 3#u32 true = .ok invalidRefusal ∧
      calls.Path [((4#u32, 3#u32, true), invalidRefusal)] invalidOwner invalidOwner ∧
      ¬ BoundsObservation.Valid invalidRefusal.2.1.resource := by
  have actual : expand_observe invalidOwner 4#u32 3#u32 true = .ok invalidRefusal := by
    rw [BoundsExpansion.caller_exact]
    rfl
  exact ⟨actual, .cons (step_of_return invalidOwner _ _ _ invalidRefusal actual) (.nil _),
    by unfold BoundsObservation.Valid; decide⟩

private def zeroOwner : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 0#u32⟩⟩, ()⟩

private def includesOne : BoundsObservation.Returned Unit :=
  BoundsObservation.complete zeroOwner 0#u32 1#u32 true

private theorem includes_one_actual :
    expand_observe zeroOwner 0#u32 1#u32 true = .ok includesOne := by
  simpa [includesOne, BoundsExpansion.expansionPolicy, zeroOwner] using
    BoundsExpansion.caller_exact zeroOwner 0#u32 1#u32 true

theorem pointwise_negation_is_not_kripke_implication :
    ¬ BoundsExpansion.Member zeroOwner.resource 1#u32 ∧
      BoundsExpansion.Member includesOne.2.1.resource 1#u32 ∧
      ¬ model.Forces ⟨zeroOwner⟩ (.imp (.atom 1#u32) .bot) := by
  have included : BoundsExpansion.Member includesOne.2.1.resource 1#u32 := by
    unfold BoundsExpansion.Member
    decide
  refine ⟨by unfold BoundsExpansion.Member; decide, included, ?_⟩
  intro negation
  have extension := MinervaOrder.Spine.LTS.Reach.single
    (step_of_return zeroOwner _ _ _ includesOne includes_one_actual)
  exact negation ⟨includesOne.2.1⟩ extension
    ((atom_iff includesOne.2.1 1#u32).mpr included)

end Minerva.Verification.Issy.BoundsExpansionIntuitExamples

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.issuance_from_complete_readback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.issuance_from_complete_readback

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.success_complete_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.success_complete_return

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.success_atom_matches_actual_after' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.success_atom_matches_actual_after

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.refusal_keeps_full_record_and_occurrence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.refusal_keeps_full_record_and_occurrence

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.two_actual_calls_and_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.two_actual_calls_and_path

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.copied_fact_and_deduction_at_actual_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.copied_fact_and_deduction_at_actual_endpoint

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.expansion_changes_historical_exact_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.expansion_changes_historical_exact_pair

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.destructive_ordered_replacement_is_not_admitted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.destructive_ordered_replacement_is_not_admitted

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.wrong_complete_return_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.wrong_complete_return_rejected

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.invalid_raw_entry_is_not_repaired_by_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.invalid_raw_entry_is_not_repaired_by_refusal

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuitExamples.pointwise_negation_is_not_kripke_implication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuitExamples.pointwise_negation_is_not_kripke_implication
