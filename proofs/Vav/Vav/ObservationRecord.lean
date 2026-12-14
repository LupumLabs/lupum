import Vav.ObservationContinuation
import Vav.ObservationAssignment

/-! Source vectors retain the native witness and transport every produced entry. -/

namespace Vav.Observation

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}

def RecordCode.context (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c) :
    (totalFunctor (Assignment.assign A)).Elements :=
  ⟨c, ⟨R, (code.descriptor.uniform readout).app R ⟨values⟩⟩⟩

def RecordCode.contextMap (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c d : C} (R : Behavior A c) (f : c ⟶ d) :
    code.context readout values R ⟶ code.context readout values (R.restrict f) :=
  CategoryOfElements.homMk _ _ f (by
    apply Sigma.ext rfl
    exact heq_of_eq ((code.descriptor.uniform readout).world R f ⟨values⟩))

def RecordCode.record (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (Assignment.record ((Functor.const C).obj (ULift.{u} Bool))).obj (code.context readout values R) :=
  ⟨witness, fun index => ULift.up
    (Continuation.eval code.descriptor code.body values (readout.app c witness.val).down index)⟩

theorem RecordCode.record_witness (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.record readout values R witness).1 = witness := rfl

theorem RecordCode.record_source (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (⟨Assignment.lookup ((code.descriptor.uniform readout).app R ⟨values⟩) witness,
      fun index => ((code.record readout values R witness).2 index).down⟩ : Σ length, Fin length → Bool) =
        code.eval values (readout.app c witness.val).down := rfl

private theorem record_heq {S : Type u} {left right : S → Nat} (same : ∀ witness, left witness = right witness)
    (witness : S) (a : Fin (left witness) → ULift.{u} Bool) (b : Fin (right witness) → ULift.{u} Bool)
    (entries : ∀ index, a index = b (Fin.cast (same witness) index)) :
    HEq (⟨witness, a⟩ : Σ w, Fin (left w) → ULift.{u} Bool)
      (⟨witness, b⟩ : Σ w, Fin (right w) → ULift.{u} Bool) := by
  have lengths : left = right := funext same
  subst right
  have equal : a = b := funext entries
  rw [equal]

theorem RecordCode.record_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    HEq ((code.reindex σ).record readout values R witness)
      (code.record readout (σ.inputs values) R witness) := by
  exact record_heq
    (fun (w : (Assignment.support A).obj ⟨c, R⟩) =>
      code.descriptor.eval_reindex σ values (readout.app c w.val).down)
    witness _ _ (fun index => congrArg ULift.up
      (Continuation.eval_reindex code.descriptor code.body σ values
        (readout.app c witness.val).down index))

theorem RecordCode.record_world (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c d : C} (R : Behavior A c) (f : c ⟶ d)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (Assignment.record ((Functor.const C).obj (ULift.{u} Bool))).map (code.contextMap readout values R f)
      (code.record readout values R witness) =
        code.record readout values (R.restrict f)
          ((MembershipTransport.generators (Assignment.assign A)).map
            (code.contextMap readout values R f) witness) := by
  refine Sigma.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    funext index
    exact congrArg ULift.up (Continuation.eval_congr code.descriptor code.body values
      (congrArg ULift.down (readout.naturality_apply f witness.val)).symm _ _ rfl)

theorem RecordCode.record_inclusion (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} {R S : Behavior A c} (incl : S.Included R)
    (witness : (Assignment.support A).obj ⟨c, S⟩) :
    (Assignment.transport ((Functor.const C).obj (ULift.{u} Bool))).app
      ⟨c, ⟨⟨S, R, incl⟩, (code.descriptor.uniform readout).app R ⟨values⟩⟩⟩
      (code.record readout values S witness) =
        code.record readout values R (Assignment.inc incl witness) := rfl

theorem RecordCode.record_world_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) {c d : C} (R : Behavior A c) (f : c ⟶ d)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    HEq ((Assignment.record ((Functor.const C).obj (ULift.{u} Bool))).map
      ((code.reindex σ).contextMap readout values R f)
      ((code.reindex σ).record readout values R witness))
      (code.record readout (σ.inputs values) (R.restrict f)
        ((Assignment.support A).map (CategoryOfElements.homMk _ _ f rfl) witness)) :=
  (heq_of_eq ((code.reindex σ).record_world readout values R f witness)).trans
    (code.record_reindex σ readout values (R.restrict f) _)

theorem RecordCode.record_inclusion_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) {c : C} {R S : Behavior A c} (incl : S.Included R)
    (witness : (Assignment.support A).obj ⟨c, S⟩) :
    HEq ((Assignment.transport ((Functor.const C).obj (ULift.{u} Bool))).app
      ⟨c, ⟨⟨S, R, incl⟩, ((code.reindex σ).descriptor.uniform readout).app R ⟨values⟩⟩⟩
      ((code.reindex σ).record readout values S witness))
      (code.record readout (σ.inputs values) R (Assignment.inc incl witness)) :=
  (heq_of_eq ((code.reindex σ).record_inclusion readout values incl witness)).trans
    (code.record_reindex σ readout values R _)

end Vav.Observation

/-- info: 'Vav.Observation.RecordCode.record_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_witness

/-- info: 'Vav.Observation.RecordCode.record_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_source

/-- info: 'Vav.Observation.RecordCode.record_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_reindex

/-- info: 'Vav.Observation.RecordCode.record_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_world

/-- info: 'Vav.Observation.RecordCode.record_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_inclusion

/-- info: 'Vav.Observation.RecordCode.record_world_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_world_reindex

/-- info: 'Vav.Observation.RecordCode.record_inclusion_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record_inclusion_reindex

/-- info: 'Vav.Observation.RecordCode.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.context

/-- info: 'Vav.Observation.RecordCode.contextMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.contextMap

/-- info: 'Vav.Observation.RecordCode.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.record
