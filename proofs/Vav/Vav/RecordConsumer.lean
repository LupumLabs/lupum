import Vav.RecordContinuation
import Vav.RecordReturnWitness
import MinervaOrder.FutureEvidenceObservationComposition

/-!
# Signed selection by the existing checked record consumer

The empty branch and closed two-entry body annotate the complete record.
The selected Boolean does not replace its return witness.
-/

open Aeneas Aeneas.Std Result vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

namespace Vav.RecordContinuation

theorem Realizes.unique {owner : record.continuation.Continuation} {left right : Cases}
    (leftRealizes : Realizes owner left) (rightRealizes : Realizes owner right) : left = right := by
  cases left
  cases right
  congr
  · exact leftRealizes.empty.symm.trans rightRealizes.empty
  · exact leftRealizes.encoding.unique rightRealizes.encoding

theorem admit_refused_iff (empty : Bool) (body : encoding.Quotation) :
    admit_record_continuation empty body = ok (.Err ()) ↔
      body.term.arity.val ≠ 2 := by
  simp only [admit_record_continuation, record.continuation.Continuation.new,
    encoding.Quotation.checked_bytes, encoding.CheckedBytes.impl.term,
    term.Term.impl.arity, bind_tc_ok, bne_iff_ne]
  by_cases arity : body.term.arity = 2#usize
  · simp [arity]
  · have different : body.term.arity.val ≠ 2 := by
      intro equal
      exact arity (UScalar.eq_of_val_eq equal)
    simp [arity, different]

end Vav.RecordContinuation

namespace Vav.RecordSigma

variable {C : Type} [Category.{0} C] {A : C ⥤ Type}

def payload {c : C} (value : (totalFunctor (entries A)).obj c) : Σ length : Nat, Fin length → Bool :=
  ⟨Assignment.lookup value.1.1.2 value.1.2, fun index => (value.2.2 index).down⟩

private theorem payload_ext {left right : Σ length : Nat, Fin length → Bool}
    (length : left.1 = right.1)
    (entries : ∀ index, left.2 index = right.2 (Fin.cast length index)) : left = right := by
  rcases left with ⟨left, values⟩
  rcases right with ⟨right, other⟩
  cases length
  exact congrArg (Sigma.mk left) (funext entries)

theorem payload_natural {c d : C} (f : c ⟶ d)
    (value : (totalFunctor (entries A)).obj c) :
    payload ((totalFunctor (entries A)).map f value) = payload value := by
  rcases value with ⟨⟨context, witness⟩, label, values⟩
  let step := CategoryOfElements.homMk
    (⟨c, context⟩ : (totalFunctor (Assignment.assign A)).Elements)
    ⟨d, (totalFunctor (Assignment.assign A)).map f context⟩ f rfl
  have length := Assignment.lookup_natural step witness
  exact payload_ext length (fun _ => rfl)

def payloadObservation : totalFunctor (entries A) ⟶
    (Functor.const C).obj (Σ length : Nat, Fin length → Bool) where
  app _ := ↾payload
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    exact payload_natural f

def consumer (cases : RecordContinuation.Cases) : totalFunctor (entries A) ⟶ (Functor.const C).obj Bool where
  app _ := ↾fun value => cases.eval (payload value)
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro value
    exact congrArg cases.eval (payload_natural f value)

noncomputable def consumerMap (cases : RecordContinuation.Cases) :
    Refinement.PositiveMap (ReturnAdmission.positiveFamily (totalFunctor (entries A)))
      (ReturnObservation.positive (consumer (A := A) cases)) :=
  ReturnObservation.annotation (consumer (A := A) cases)

noncomputable def consumerFromPayload (cases : RecordContinuation.Cases) :
    Refinement.PositiveMap (ReturnObservation.positive (payloadObservation (A := A)))
      (ReturnObservation.positive (consumer (A := A) cases)) :=
  ReturnObservation.change payloadObservation (consumer cases)

theorem payload_consumer (cases : RecordContinuation.Cases) :
    (ReturnObservation.annotation (payloadObservation (A := A))).comp (consumerFromPayload cases) =
      consumerMap (A := A) cases :=
  ReturnObservation.annotation_change _ _

theorem consumerFromPayload_pure (cases : RecordContinuation.Cases)
    (x : (totalFunctor (ReturnAdmission.tail (totalFunctor (entries A)))).Elements)
    (w : (ReturnDisplay.totalFamily (ReturnObservation.projection
      (payloadObservation (A := A)))).obj x) :
    (consumerFromPayload cases).map.f.app x (Behavior.pure w) =
      Behavior.pure (B := ReturnDisplay.totalFamily
        (ReturnObservation.projection (consumer (A := A) cases)))
        ⟨⟨⟨w.val.val.1, cases.eval w.val.val.2⟩, congrArg cases.eval w.val.property⟩, w.property⟩ := by
  refine (ReturnObservation.change_pure payloadObservation (consumer cases) x w).trans ?_
  congr 1
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext rfl (congrArg cases.eval w.val.property)

theorem consumerFromPayload_unique (cases : RecordContinuation.Cases)
    (h : Refinement.PositiveMap (ReturnObservation.positive (payloadObservation (A := A)))
      (ReturnObservation.positive (consumer (A := A) cases)))
    (retains : h.comp (ReturnObservation.forget (consumer cases)) =
      ReturnObservation.forget payloadObservation) : h = consumerFromPayload cases :=
  ReturnObservation.change_unique _ _ h retains

theorem consumer_empty (cases : RecordContinuation.Cases) {c : C}
    (value : (totalFunctor (entries A)).obj c) (empty : (payload value).1 = 0) :
    (consumer cases).app c value = cases.empty := by
  exact dif_pos empty

theorem consumer_singleton (cases : RecordContinuation.Cases) {c : C}
    (value : (totalFunctor (entries A)).obj c) (single : (payload value).1 = 1) :
    (consumer cases).app c value = Indexed.eval cases.nonempty
      ((payload value).2 ⟨0, by omega⟩, ((payload value).2 ⟨0, by omega⟩, ())) := by
  change cases.eval (payload value) = _
  simp only [RecordContinuation.Cases.eval, dif_neg (by omega : (payload value).1 ≠ 0)]
  have same : (⟨(payload value).1 - 1, by omega⟩ : Fin (payload value).1) = ⟨0, by omega⟩ :=
    Fin.ext (by omega)
  rw [same]

end Vav.RecordSigma

namespace Vav.Observation

variable {C : Type} [Category.{0} C] {A : C ⥤ Type} {parameters : Nat}

theorem RecordCode.payload_labeled (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    RecordSigma.payload (code.labeled readout values label R witness) =
      code.eval values (readout.app c witness.val).down := rfl

noncomputable def RecordCode.consumerWitness (code : RecordCode parameters)
    (cases : RecordContinuation.Cases)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :=
  ReturnObservation.value (RecordSigma.consumer cases) c
    (Behavior.pure (code.labeled readout values label R witness))

theorem RecordCode.consumerWitness_value (code : RecordCode parameters)
    (cases : RecordContinuation.Cases)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    code.consumerWitness cases readout values label R witness =
      Behavior.pure (B := ReturnDisplay.family
        (ReturnObservation.projection (RecordSigma.consumer (A := A) cases)))
        (c := ⟨c, Behavior.pure (code.labeled readout values label R witness)⟩)
        ⟨(ReturnObservation.annotate (RecordSigma.consumer cases)).app c
          (code.labeled readout values label R witness), rfl⟩ :=
  ReturnObservation.value_pure _ _ _

theorem RecordCode.consumerWitness_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target) (cases : RecordContinuation.Cases)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env target) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    HEq ((code.reindex σ).consumerWitness cases readout values label R witness)
      (code.consumerWitness cases readout (σ.inputs values) label R witness) := by
  unfold RecordCode.consumerWitness
  rw [RecordCode.labeled_reindex]

end Vav.Observation

/-- info: 'Vav.RecordContinuation.Realizes.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.Realizes.unique

/-- info: 'Vav.RecordContinuation.admit_refused_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordContinuation.admit_refused_iff

/-- info: 'Vav.RecordSigma.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.payload

/-- info: 'Vav.RecordSigma.payload_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.payload_natural

/-- info: 'Vav.RecordSigma.consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumer

/-- info: 'Vav.RecordSigma.consumerMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumerMap

/-- info: 'Vav.RecordSigma.consumer_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumer_empty

/-- info: 'Vav.RecordSigma.consumer_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumer_singleton

/-- info: 'Vav.Observation.RecordCode.payload_labeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.payload_labeled

/-- info: 'Vav.Observation.RecordCode.consumerWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.consumerWitness

/-- info: 'Vav.Observation.RecordCode.consumerWitness_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.consumerWitness_value

/-- info: 'Vav.Observation.RecordCode.consumerWitness_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.consumerWitness_reindex

/-- info: 'Vav.RecordSigma.payloadObservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.payloadObservation

/-- info: 'Vav.RecordSigma.consumerFromPayload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumerFromPayload

/-- info: 'Vav.RecordSigma.payload_consumer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.payload_consumer

/-- info: 'Vav.RecordSigma.consumerFromPayload_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumerFromPayload_pure

/-- info: 'Vav.RecordSigma.consumerFromPayload_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.consumerFromPayload_unique
