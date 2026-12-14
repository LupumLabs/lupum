import Minerva.Verification.Issy.BoundsObserverCaller

/-! Pure truth consumption, interpreted at an explicit logical world. -/

namespace Minerva.Verification.Issy.BoundsObserverConsumer

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed
open BoundsFiniteObserver BoundsObserverCaller
open MinervaOrder.Intuitionistic

private instance (resource : Bounds) (index : U32) :
    Decidable (BoundsExpansion.Member resource index) :=
  inferInstanceAs (Decidable (resource.pair.left ≤ index ∧ index ≤ resource.pair.right))

def BoolRel (proposition : Prop) (bit : Bool) : Prop :=
  bit = true ↔ proposition

def PairRel (first second : Bool → Prop) (pair : Bool × Bool) : Prop :=
  first pair.1 ∧ second pair.2

def consumeTruth : intuit.evaluate.Truth → Bool × Bool
  | .Forced => (true, false)
  | .Neither => (false, false)
  | .NegationForced => (false, true)

def consumeOutcome :
    core.result.Result intuit.evaluate.Judgement bounds_intuit.ObserverError →
      core.result.Result (Bool × Bool) bounds_intuit.ObserverError
  | .Ok judgement => .Ok (consumeTruth judgement.truth)
  | .Err error => .Err error

theorem true_related (proposition : Prop) (holds : proposition) :
    BoolRel proposition true :=
  ⟨fun _ => holds, fun _ => rfl⟩

theorem false_related (proposition : Prop) (absent : ¬proposition) :
    BoolRel proposition false := by
  constructor
  · intro impossible; cases impossible
  · intro holds; exact False.elim (absent holds)

theorem pair_related {first second : Bool → Prop} {left right : Bool}
    (leftRelated : first left) (rightRelated : second right) :
    PairRel first second (left, right) :=
  ⟨leftRelated, rightRelated⟩

theorem forcing_excludes_negation {W Atom : Type} [Preorder W]
    (model : Model W Atom) (world : W) (formula : Formula Atom)
    (forced : model.Forces world formula) : ¬model.Forces world formula.neg := by
  intro negation
  exact negation world le_rfl forced

theorem consumeTruth_related {W Atom : Type} [Preorder W]
    (model : Model W Atom) (world : W) (formula : Formula Atom)
    (truth : intuit.evaluate.Truth) (classified : Intuit.ForcesTruth model world formula truth) :
    PairRel (BoolRel (model.Forces world formula))
      (BoolRel (model.Forces world formula.neg)) (consumeTruth truth) := by
  cases truth with
  | Forced =>
    exact pair_related (true_related _ classified)
      (false_related _ (forcing_excludes_negation model world formula classified))
  | Neither =>
    exact pair_related (false_related _ classified.1) (false_related _ classified.2)
  | NegationForced =>
    exact pair_related (false_related _ (classified world le_rfl)) (true_related _ classified)

theorem consumeTruth_not_both (truth : intuit.evaluate.Truth) :
    consumeTruth truth ≠ (true, true) := by
  cases truth <;> decide

theorem consumeOutcome_ok (judgement : intuit.evaluate.Judgement) :
    consumeOutcome (.Ok judgement) = .Ok (consumeTruth judgement.truth) := rfl

theorem consumeOutcome_err (error : bounds_intuit.ObserverError) :
    consumeOutcome (.Err error) = .Err error := rfl

/-- The copied pair describes this call-world; it supplies no invocation authority. -/
theorem observe_evaluate_consumer_related (owner retained : Borrowed Bounds Unit) (index : U32)
    (access : Array Bool 4#usize) (values : Array Bool 2#usize)
    (nodes : Slice intuit.formula.Node) (scratch : Slice Bool)
    (construction evaluation : intuit.error.Limits) (answer : bounds_intuit.BoundsAnswer)
    (restoration : Borrowed Bounds Unit → Borrowed Bounds Unit)
    (buffers : Array Bool 4#usize × Array Bool 2#usize) (updated : Slice Bool)
    (returned : bounds_intuit.observe_evaluate owner index access values nodes scratch
      construction evaluation = .ok (answer, retained, restoration, buffers, updated))
    (judgement : intuit.evaluate.Judgement) (accepted : answer.outcome = .Ok judgement) :
    retained = owner ∧ restoration = BoundsObservation.restore owner ∧
      buffers = (accessBuffer, valuesBuffer) ∧
      AnswerOutcome owner.resource index nodes scratch construction evaluation answer updated ∧
      consumeOutcome answer.outcome = .Ok (consumeTruth judgement.truth) ∧
      ∃ (cells : Usize) (valid : Intuit.Formula.Valid 1 nodes)
        (nonempty : nodes.val.length ≠ 0)
        (constructed : intuit.query.Model.query observerModel ⟨1#usize, nodes⟩
          (if decide (BoundsExpansion.Member owner.resource index) then 1#usize else 0#usize) =
            .ok (.Ok (queryFor nodes (decide (BoundsExpansion.Member owner.resource index)) cells))),
        let checked := query_checked nodes (decide (BoundsExpansion.Member owner.resource index))
          cells valid nonempty constructed
        PairRel (BoolRel ((selectedModel index).Forces ⟨owner⟩
          (Intuit.Evaluation.rootFormula checked.subject)))
          (BoolRel ((selectedModel index).Forces ⟨owner⟩
            (Intuit.Evaluation.rootFormula checked.subject).neg))
          (consumeTruth judgement.truth) := by
  obtain ⟨retainedEqual, restorationEqual, buffersEqual, outcome⟩ :=
    observe_evaluate_returned owner retained index access values nodes scratch construction evaluation
      answer restoration buffers updated returned
  obtain ⟨cells, valid, nonempty, constructed, _, _, _, _, _, _, classified⟩ :=
    outcome.2.2.2 judgement accepted
  have ownerEqual : (⟨owner.resource, ()⟩ : Borrowed Bounds Unit) = owner := by
    cases owner with | mk resource capability => cases capability; rfl
  erw [ownerEqual] at classified
  exact ⟨retainedEqual, restorationEqual, buffersEqual, outcome, by rw [accepted]; rfl,
    cells, valid, nonempty, constructed, consumeTruth_related _ _ _ _ classified⟩

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.BoolRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.BoolRel

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.PairRel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.PairRel

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.consumeTruth' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.consumeTruth

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.consumeOutcome' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.consumeOutcome

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.true_related' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.true_related

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.false_related' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.false_related

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.pair_related' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.pair_related

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.forcing_excludes_negation' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.forcing_excludes_negation

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.consumeTruth_related' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.consumeTruth_related

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.consumeTruth_not_both' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.consumeTruth_not_both

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.consumeOutcome_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.consumeOutcome_ok

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.consumeOutcome_err' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.consumeOutcome_err

/-- info: 'Minerva.Verification.Issy.BoundsObserverConsumer.observe_evaluate_consumer_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsObserverConsumer.observe_evaluate_consumer_related

end Minerva.Verification.Issy.BoundsObserverConsumer
