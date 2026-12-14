import Minerva.Verification.Issy.BoundsObserverConsumer
import Minerva.Verification.Issy.BoundsObserverCallerExamples

/-! Actual answers, rejected complements and an explicitly hypothetical policy. -/

namespace Minerva.Verification.Issy.BoundsObserverConsumerExamples

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed
open BoundsFiniteObserver BoundsObserverCaller BoundsObserverConsumer
open MinervaOrder.Intuitionistic

private def absent : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 0#u32⟩⟩, ()⟩
private def present : Borrowed Bounds Unit := ⟨⟨⟨0#u32, 1#u32⟩⟩, ()⟩
private def atom : Formula (Fin 1) := .atom ⟨0, by decide⟩
private def atomNodes : Slice intuit.formula.Node := ⟨[.Atom 0#usize], by scalar_tac⟩
private def scratch : Slice Bool := ⟨[false, false, true], by scalar_tac⟩
private def construction : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 32#usize⟩
private def evaluation : intuit.error.Limits := ⟨2#usize, 1#usize, 3#usize, 8#usize, 32#usize⟩

theorem truth_three_cases :
    consumeTruth .Forced = (true, false) ∧
    consumeTruth .Neither = (false, false) ∧
    consumeTruth .NegationForced = (false, true) := ⟨rfl, rfl, rfl⟩

theorem actual_absent_pair :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, absent, BoundsObservation.restore absent,
          (accessBuffer, valuesBuffer), updated) ∧
      answer.view = absent.resource ∧ answer.index = 1#u32 ∧ answer.outcome = .Ok judgement ∧
      judgement.query = queryFor atomNodes false 2#usize ∧ judgement.work.val = 5 ∧
      Intuit.Preserves scratch updated 0 2 ∧ consumeTruth judgement.truth = (false, false) := by
  obtain ⟨answer, updated, judgement, actual, viewEqual, indexEqual, accepted,
    queried, worked, preserved, classified⟩ := BoundsObserverCallerExamples.absent_complete_neither
  exact ⟨answer, updated, judgement, actual, viewEqual, indexEqual, accepted,
    queried, worked, preserved, by rw [classified]; rfl⟩

theorem actual_present_pair :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate present 1#u32 accessBuffer valuesBuffer atomNodes scratch
        construction evaluation = .ok (answer, present, BoundsObservation.restore present,
          (accessBuffer, valuesBuffer), updated) ∧
      answer.view = present.resource ∧ answer.index = 1#u32 ∧ answer.outcome = .Ok judgement ∧
      judgement.query = queryFor atomNodes true 2#usize ∧ judgement.work.val = 3 ∧
      Intuit.Preserves scratch updated 0 2 ∧ consumeTruth judgement.truth = (true, false) := by
  obtain ⟨answer, updated, judgement, actual, viewEqual, indexEqual, accepted,
    queried, worked, preserved, classified⟩ := BoundsObserverCallerExamples.present_complete_forced
  exact ⟨answer, updated, judgement, actual, viewEqual, indexEqual, accepted,
    queried, worked, preserved, by rw [classified]; rfl⟩

private def negationNodes : Slice intuit.formula.Node :=
  ⟨[.Atom 0#usize, .Bottom, .Imp 0#usize 1#usize], by scalar_tac⟩

private def negationScratch : Slice Bool :=
  ⟨[false, false, false, false, false, false, true], by scalar_tac⟩

/-- The root is ¬P; its negation flag reports ¬¬P. -/
theorem actual_negated_formula_pair :
    ∃ answer updated judgement,
      bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer negationNodes
        negationScratch construction evaluation = .ok (answer, absent,
          BoundsObservation.restore absent, (accessBuffer, valuesBuffer), updated) ∧
      answer.outcome = .Ok judgement ∧ consumeTruth judgement.truth = (false, true) ∧
      ¬(selectedModel 1#u32).Forces ⟨absent⟩ atom.neg := by
  obtain ⟨answer, updated, judgement, actual, accepted, classified, noNegation⟩ :=
    BoundsObserverCallerExamples.negation_answer_is_intuitionistic
  exact ⟨answer, updated, judgement, actual, accepted, by rw [classified]; rfl, noNegation⟩

theorem actual_frame_refusal_not_answer :
    let short : intuit.error.Limits := ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩
    let answer : bounds_intuit.BoundsAnswer :=
      ⟨absent.resource, 1#u32, .Err (.Frame (.Refused (.Budget .Worlds)))⟩
    bounds_intuit.observe_evaluate absent 1#u32 accessBuffer valuesBuffer
      (⟨[], by scalar_tac⟩ : Slice intuit.formula.Node) scratch short evaluation =
        .ok (answer, absent, BoundsObservation.restore absent, (accessBuffer, valuesBuffer), scratch) ∧
      consumeOutcome answer.outcome = .Err (.Frame (.Refused (.Budget .Worlds))) ∧
      consumeOutcome answer.outcome ≠ .Ok (consumeTruth .Neither) := by
  intro short answer
  refine ⟨BoundsObserverCallerExamples.frame_refusal_precedes_later_stages, rfl, ?_⟩
  intro impossible
  cases impossible

private theorem absent_has_no_negation :
    ¬(selectedModel 1#u32).Forces ⟨absent⟩ atom.neg := by
  obtain ⟨_, _, _, _, _, _, noNegation⟩ :=
    BoundsObserverCallerExamples.negation_answer_is_intuitionistic
  exact noNegation

theorem incorrect_complement_not_related :
    ¬BoundsExpansion.Member absent.resource 1#u32 ∧
    consumeTruth .Neither = (false, false) ∧
    ¬PairRel (BoolRel ((selectedModel 1#u32).Forces ⟨absent⟩ atom))
      (BoolRel ((selectedModel 1#u32).Forces ⟨absent⟩ atom.neg)) (false, true) := by
  refine ⟨by unfold BoundsExpansion.Member; decide, rfl, ?_⟩
  intro related
  exact absent_has_no_negation (related.2.mp rfl)

/-- No source policy is installed: this relation admits no moves. -/
private def noUpdate : MinervaOrder.Spine.LTS (Borrowed Bounds Unit) Unit :=
  ⟨fun _ _ _ => False⟩

private theorem noUpdate_reach_eq {source target : Borrowed Bounds Unit}
    (reachable : noUpdate.Reach source target) : source = target := by
  induction reachable with
  | refl => rfl
  | tail _ move _ =>
    obtain ⟨_, impossible⟩ := move
    exact False.elim impossible

private theorem noUpdate_member_persistent (index : U32) :
    noUpdate.Persistent (fun owner => BoundsExpansion.Member owner.resource index) := by
  intro source target reachable issued
  rw [← noUpdate_reach_eq reachable]
  exact issued

private def noUpdateModel (index : U32) : Model (SpineFrame.World noUpdate) (Fin 1) :=
  SpineFrame.model noUpdate (fun _ owner => BoundsExpansion.Member owner.resource index)
    (fun _ => noUpdate_member_persistent index)

private theorem noUpdate_absent_atom :
    ¬(noUpdateModel 1#u32).Forces ⟨absent⟩ atom := by
  change ¬BoundsExpansion.Member absent.resource 1#u32
  unfold BoundsExpansion.Member
  decide

private theorem noUpdate_absent_negation :
    (noUpdateModel 1#u32).Forces ⟨absent⟩ atom.neg := by
  intro future reachable member
  have same : absent = future.state := noUpdate_reach_eq reachable
  have memberAtEntry : BoundsExpansion.Member absent.resource 1#u32 := by
    change BoundsExpansion.Member future.state.resource 1#u32 at member
    rw [same]
    exact member
  exact noUpdate_absent_atom memberAtEntry

theorem same_membership_different_negation :
    ((selectedModel 1#u32).Forces ⟨absent⟩ atom ↔
      (noUpdateModel 1#u32).Forces ⟨absent⟩ atom) ∧
    ¬(selectedModel 1#u32).Forces ⟨absent⟩ atom.neg ∧
    (noUpdateModel 1#u32).Forces ⟨absent⟩ atom.neg := by
  refine ⟨?_, absent_has_no_negation, noUpdate_absent_negation⟩
  exact Iff.rfl

theorem old_answer_invalid_under_no_update :
    ¬PairRel (BoolRel ((noUpdateModel 1#u32).Forces ⟨absent⟩ atom))
      (BoolRel ((noUpdateModel 1#u32).Forces ⟨absent⟩ atom.neg)) (consumeTruth .Neither) ∧
    PairRel (BoolRel ((noUpdateModel 1#u32).Forces ⟨absent⟩ atom))
      (BoolRel ((noUpdateModel 1#u32).Forces ⟨absent⟩ atom.neg))
      (consumeTruth .NegationForced) := by
  constructor
  · intro related
    have impossible : false = true := related.2.mpr noUpdate_absent_negation
    cases impossible
  · exact consumeTruth_related _ _ _ _ noUpdate_absent_negation

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.truth_three_cases' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.truth_three_cases

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_absent_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_absent_pair

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_present_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_present_pair

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_negated_formula_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_negated_formula_pair

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_frame_refusal_not_answer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.actual_frame_refusal_not_answer

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.incorrect_complement_not_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.incorrect_complement_not_related

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.same_membership_different_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.same_membership_different_negation

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumerExamples.old_answer_invalid_under_no_update' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumerExamples.old_answer_invalid_under_no_update

end Minerva.Verification.Issy.BoundsObserverConsumerExamples
