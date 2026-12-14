import Vav.RecordSigma
import MinervaOrder.FutureEvidenceCoupledFree
import MinervaOrder.FutureEvidenceCouplingReindex
import MinervaOrder.FutureEvidenceCouplingWorldRestriction

/-!
# Algebraic motives over complete record evidence

The free aggregate retains the witness and its length-indexed entries. A full
branch lift supplies an element above that exact generator. The construction
does not decode a tag from an arbitrary aggregate element.
-/

open CategoryTheory MinervaOrder MinervaOrder.FutureEvidence FunctorToTypesSlice

universe u

namespace Vav.RecordSigma

/-- The label is retained even when both branches have the same length and entries. -/
def entries {C : Type u} [Category.{u} C] (A : C ⥤ Type u) :
    (totalFunctor (MembershipTransport.generators (Assignment.assign A))).Elements ⥤ Type u where
  obj x := Bool × (Assignment.recordEntries (A := A) ((Functor.const C).obj (ULift.{u} Bool))).obj x
  map f := ↾fun value => ⟨value.1,
    (Assignment.recordEntries (A := A) ((Functor.const C).obj (ULift.{u} Bool))).map f value.2⟩
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro value
    exact Prod.ext rfl ((Assignment.recordEntries _).map_id_apply x value.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro value
    exact Prod.ext rfl ((Assignment.recordEntries _).map_comp_apply f g value.2)

noncomputable abbrev aggregate {C : Type u} [Category.{u} C] (A : C ⥤ Type u) :=
  Aggregate.free (entries A)

def observeValue {C : Type} [Category.{0} C] {A : C ⥤ Type} {c : C}
    (value : (totalFunctor (entries A)).obj c) : Observation (A.obj c) :=
  let packed := (Assignment.recordDisplayIso ((Functor.const C).obj (ULift Bool))).hom.app c
    ⟨value.1, value.2.2⟩
  observeRecord packed.1 value.2.1 packed.2

end Vav.RecordSigma

namespace Vav.Observation

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u} {parameters : Nat}
  {E : Algebra C} {r : E ⟶ (RecordSigma.aggregate A).algebra}

def RecordCode.labeled (code : RecordCode parameters)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (totalFunctor (RecordSigma.entries A)).obj c :=
  ⟨(code.expanded readout values R witness).1,
    label, (code.expanded readout values R witness).2⟩

theorem RecordCode.labeled_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.reindex σ).labeled readout values label R witness =
      code.labeled readout (σ.inputs values) label R witness :=
  congrArg (fun record : (totalFunctor (Assignment.recordEntries (A := A)
    ((Functor.const C).obj (ULift.{u} Bool)))).obj c =>
      (⟨record.1, label, record.2⟩ : (totalFunctor (RecordSigma.entries A)).obj c))
    (code.expanded_reindex σ readout values R witness)

/-- The dependent result projects to the entire expanded record. -/
noncomputable def RecordCode.lift (code : RecordCode parameters)
    (h : (RecordSigma.aggregate A).BranchLift r)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    { e : E.A.obj c // r.f.app c e = Behavior.pure (code.labeled readout values label R witness) } :=
  ⟨((RecordSigma.aggregate A).liftSection h).val.f.app c
      (Behavior.pure (code.labeled readout values label R witness)),
    ((RecordSigma.aggregate A).liftSection h).projection_apply c _⟩

theorem RecordCode.lift_branch (code : RecordCode parameters)
    (h : (RecordSigma.aggregate A).BranchLift r)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.lift h readout values label R witness).val =
      h.val.j.app c ⟨(code.labeled readout values label R witness).1,
        Behavior.pure (code.labeled readout values label R witness).2⟩ :=
  Aggregate.free_liftSection_pure _ h ⟨c, (code.labeled readout values label R witness).1⟩
    (code.labeled readout values label R witness).2

theorem RecordCode.lift_reindex {target : Nat} (code : RecordCode parameters)
    (σ : Indexed.Substitution parameters target)
    (h : (RecordSigma.aggregate A).BranchLift r)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    ((code.reindex σ).lift h readout values label R witness).val =
      (code.lift h readout (σ.inputs values) label R witness).val := by
  have same : (code.reindex σ).labeled readout values label R witness =
      code.labeled readout (σ.inputs values) label R witness :=
    code.labeled_reindex σ readout values label R witness
  exact congrArg (fun record : (totalFunctor (RecordSigma.entries A)).obj c =>
    ((RecordSigma.aggregate A).liftSection h).val.f.app c (Behavior.pure record)) same

/-- Changing only the public label changes the lifted value, including for empty records. -/
theorem RecordCode.lift_label_ne (code : RecordCode parameters)
    (h : (RecordSigma.aggregate A).BranchLift r)
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.lift h readout values false R witness).val ≠
      (code.lift h readout values true R witness).val := by
  intro same
  have records := (((RecordSigma.aggregate A).liftSection h).pure_eq_iff c
    (code.labeled readout values false R witness)
    (code.labeled readout values true R witness)).mp same
  have labels := congrArg (fun record : (totalFunctor (RecordSigma.entries A)).obj c =>
    record.2.1) records
  cases labels

/-- Generator admission determines the lift of the entire labeled record. -/
theorem RecordCode.lift_generated (code : RecordCode parameters)
    (K : Algebra (diagram (totalFunctor (RecordSigma.entries A))).Elements)
    (j : totalFunctor (RecordSigma.entries A) ⟶ totalFunctor K.A)
    (over : j ≫ totalProjection K.A = unit (totalFunctor (RecordSigma.entries A)))
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (code.lift (Aggregate.freeBranchLift (RecordSigma.entries A) K j over)
      readout values label R witness).val =
        j.app c (code.labeled readout values label R witness) := by
  exact (code.lift_branch (Aggregate.freeBranchLift (RecordSigma.entries A) K j over)
    readout values label R witness).trans
      (Aggregate.freeBranchLift_pure (RecordSigma.entries A) K j over
        ⟨c, (code.labeled readout values label R witness).1⟩
        (code.labeled readout values label R witness).2)

/-- Certified index change preserves the target section while retaining the source record. -/
theorem RecordCode.lift_index_change (code : RecordCode parameters)
    {G : Algebra C} (κ : (RecordSigma.aggregate A).algebra ⟶ G)
    (K : Algebra G.A.Elements) (transparent : Transparent K (fiberFunctor (Over.mk κ.f)))
    (s : Algebra.FullSection (ResolvedIndex.projection G K))
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {c : C} (R : Behavior A c)
    (witness : (Assignment.support A).obj ⟨c, R⟩) :
    (RestrictedEvidence.extensionMap κ.f K.A).app c
      (code.lift ((RecordSigma.aggregate A).sectionEquiv _
        (ResolvedIndex.reindexSection κ K transparent s)) readout values label R witness).val =
      s.val.f.app c (κ.f.app c (Behavior.pure (code.labeled readout values label R witness))) := by
  have lifted := ((RecordSigma.aggregate A).sectionEquiv _).left_inv
    (ResolvedIndex.reindexSection κ K transparent s)
  exact (congrArg (fun liftedSection => (RestrictedEvidence.extensionMap κ.f K.A).app c
    (liftedSection.val.f.app c (Behavior.pure (code.labeled readout values label R witness)))) lifted).trans
      (ResolvedIndex.reindexSection_apply κ K transparent s c _)

/-- World restriction retains the ambient complete-record generator. -/
noncomputable def RecordCode.lift_world {D : Type u} [Category.{u} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    (code : RecordCode parameters)
    (K : Algebra (RecordSigma.aggregate A).algebra.A.Elements)
    (h : (RecordSigma.aggregate A).BranchLift (ResolvedIndex.projection _ K))
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {d : D} (R : Behavior A (J.obj d))
    (witness : (Assignment.support A).obj ⟨J.obj d, R⟩) :
    { e : (ResolvedIndex.coupling (WorldLift.restrictObj J exact (RecordSigma.aggregate A).algebra)
        (WorldLift.restrictObj (WorldLift.elements J (RecordSigma.aggregate A).algebra.A)
          (WorldLift.elements_exact J lifts (RecordSigma.aggregate A).algebra.A) K)).A.obj d //
      e.1 = Behavior.pure (code.labeled readout values label R witness) } :=
  let s := ResolvedIndex.worldRestrictionSection J lifts exact _ K
    ((RecordSigma.aggregate A).liftSection h)
  ⟨s.val.f.app d (Behavior.pure (code.labeled readout values label R witness)),
    s.projection_apply d _⟩

theorem RecordCode.lift_world_value {D : Type u} [Category.{u} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    (code : RecordCode parameters)
    (K : Algebra (RecordSigma.aggregate A).algebra.A.Elements)
    (h : (RecordSigma.aggregate A).BranchLift (ResolvedIndex.projection _ K))
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) (label : Bool) {d : D} (R : Behavior A (J.obj d))
    (witness : (Assignment.support A).obj ⟨J.obj d, R⟩) :
    (code.lift_world J lifts exact K h readout values label R witness).val =
      (code.lift h readout values label R witness).val := rfl

theorem RecordCode.lift_world_reindex {D : Type u} [Category.{u} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    {target : Nat} (code : RecordCode parameters) (σ : Indexed.Substitution parameters target)
    (K : Algebra (RecordSigma.aggregate A).algebra.A.Elements)
    (h : (RecordSigma.aggregate A).BranchLift (ResolvedIndex.projection _ K))
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env target) (label : Bool) {d : D} (R : Behavior A (J.obj d))
    (witness : (Assignment.support A).obj ⟨J.obj d, R⟩) :
    ((code.reindex σ).lift_world J lifts exact K h readout values label R witness).val =
      (code.lift_world J lifts exact K h readout (σ.inputs values) label R witness).val :=
  code.lift_reindex σ h readout values label R witness

theorem RecordCode.lift_world_label_ne {D : Type u} [Category.{u} D]
    (J : D ⥤ C) (lifts : WorldLift.UniqueFutureLift J) (exact : WorldLift.Exact J)
    (code : RecordCode parameters)
    (K : Algebra (RecordSigma.aggregate A).algebra.A.Elements)
    (h : (RecordSigma.aggregate A).BranchLift (ResolvedIndex.projection _ K))
    (readout : A ⟶ (Functor.const C).obj (ULift.{u} Bool))
    (values : Indexed.Env parameters) {d : D} (R : Behavior A (J.obj d))
    (witness : (Assignment.support A).obj ⟨J.obj d, R⟩) :
    (code.lift_world J lifts exact K h readout values false R witness).val ≠
      (code.lift_world J lifts exact K h readout values true R witness).val :=
  code.lift_label_ne h readout values R witness

end Vav.Observation

/-- info: 'Vav.RecordSigma.entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.entries

/-- info: 'Vav.RecordSigma.aggregate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.aggregate

/-- info: 'Vav.RecordSigma.observeValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.RecordSigma.observeValue

/-- info: 'Vav.Observation.RecordCode.labeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.labeled

/-- info: 'Vav.Observation.RecordCode.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift

/-- info: 'Vav.Observation.RecordCode.lift_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_branch

/-- info: 'Vav.Observation.RecordCode.lift_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_reindex

/-- info: 'Vav.Observation.RecordCode.lift_label_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_label_ne

/-- info: 'Vav.Observation.RecordCode.lift_generated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_generated

/-- info: 'Vav.Observation.RecordCode.lift_index_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_index_change

/-- info: 'Vav.Observation.RecordCode.lift_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_world

/-- info: 'Vav.Observation.RecordCode.lift_world_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_world_value

/-- info: 'Vav.Observation.RecordCode.lift_world_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_world_reindex

/-- info: 'Vav.Observation.RecordCode.lift_world_label_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.lift_world_label_ne

/-- info: 'Vav.Observation.RecordCode.labeled_reindex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Observation.RecordCode.labeled_reindex
