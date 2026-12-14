import Vav.RecordReturnWitness
import MinervaOrder.FutureEvidenceReturnObservation

/-! Indexed reads accompany the complete returned record and its exact witness. -/

open Aeneas Aeneas.Std Result vav_core CategoryTheory
open MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

namespace Vav.RecordSigma

variable {C : Type} [Category.{0} C] {A : C ⥤ Type}

theorem read_natural {c d : C} (f : c ⟶ d)
    (value : (totalFunctor (entries A)).obj c) (index : Usize) :
    (observeValue ((totalFunctor (entries A)).map f value)).get index =
      (observeValue value).get index := by
  rcases value with ⟨⟨context, witness⟩, label, values⟩
  let step := CategoryOfElements.homMk
    (⟨c, context⟩ : (totalFunctor (Assignment.assign A)).Elements)
    ⟨d, (totalFunctor (Assignment.assign A)).map f context⟩ f rfl
  have length := Assignment.lookup_natural step witness
  dsimp only [observeValue, observeRecord]
  split <;> split
  · congr 2
  · rename_i inside outside
    exact False.elim (outside (length ▸ inside))
  · rename_i outside inside
    exact False.elim (outside (length.symm ▸ inside))
  · rfl

def read (index : Usize) : totalFunctor (entries A) ⟶ (Functor.const C).obj (Result (Option Bool)) where
  app _ := ↾fun value => (observeValue value).get index
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro value
    exact read_natural f value index

noncomputable def readMap (index : Usize) :
    Refinement.PositiveMap (ReturnAdmission.positiveFamily (totalFunctor (entries A)))
      (ReturnObservation.positive (read (A := A) index)) :=
  ReturnObservation.annotation (read (A := A) index)

theorem read_returns {c : C} (value : (totalFunctor (entries A)).obj c) (index : Usize) :
    ∃ result : Option Bool, (read index).app c value = ok result := by
  change ∃ result, (observeValue value).get index = ok result
  dsimp only [observeValue, observeRecord]
  split <;> exact ⟨_, rfl⟩

theorem read_outside {c : C} (value : (totalFunctor (entries A)).obj c) (index : Usize)
    (outside : (observeValue value).length ≤ index.val) :
    (read index).app c value = ok none := by
  change (observeValue value).get index = _
  dsimp only [observeValue, observeRecord] at outside ⊢
  exact dif_neg (Nat.not_lt.mpr outside)

theorem read_empty {c : C} (value : (totalFunctor (entries A)).obj c) (index : Usize)
    (empty : (observeValue value).length = 0) :
    (read index).app c value = ok none :=
  read_outside value index (by rw [empty]; exact Nat.zero_le _)

end Vav.RecordSigma

namespace Vav.Observation

variable {C : Type} [Category.{0} C] {A : C ⥤ Type} {parameters : Nat}

noncomputable def RecordCode.readWitness (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) (index : Usize) :=
  ReturnObservation.value (RecordSigma.read index) c
    (Behavior.pure (code.labeled readout values label R witness))

theorem RecordCode.readWitness_value (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) (index : Usize) :
    code.readWitness readout values label R witness index =
      Behavior.pure (B := ReturnDisplay.family (ReturnObservation.projection (RecordSigma.read (A := A) index)))
        (c := ⟨c, Behavior.pure (code.labeled readout values label R witness)⟩)
        ⟨(ReturnObservation.annotate (RecordSigma.read index)).app c
          (code.labeled readout values label R witness), rfl⟩ :=
  ReturnObservation.value_pure _ _ _

theorem RecordCode.readWitness_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift Bool))
    (values : Indexed.Env target) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) (index : Usize) :
    HEq ((code.reindex σ).readWitness readout values label R witness index)
      (code.readWitness readout (σ.inputs values) label R witness index) := by
  unfold RecordCode.readWitness
  rw [RecordCode.labeled_reindex]

end Vav.Observation

/-- info: 'Vav.RecordSigma.read_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.read_natural

/-- info: 'Vav.RecordSigma.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.read

/-- info: 'Vav.RecordSigma.readMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.readMap

/-- info: 'Vav.RecordSigma.read_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.read_returns

/-- info: 'Vav.RecordSigma.read_outside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.read_outside

/-- info: 'Vav.RecordSigma.read_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.read_empty

/-- info: 'Vav.Observation.RecordCode.readWitness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.readWitness

/-- info: 'Vav.Observation.RecordCode.readWitness_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.readWitness_value

/-- info: 'Vav.Observation.RecordCode.readWitness_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.readWitness_reindex
