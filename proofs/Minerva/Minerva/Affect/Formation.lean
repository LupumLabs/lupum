import Minerva.Affect.SectionExtension
import Minerva.Affect.StableAppend.Positive
import Minerva.Affect.ValuePullback
import MinervaOrder.FutureEvidenceNegativeFamily
import MinervaOrder.FutureEvidenceControlledRecord
import MinervaOrder.FutureEvidencePositiveProductFamily
import MinervaOrder.FutureEvidenceAlgebraicSection

/-!
# Formation of admitted dependent extensions

The codes construct their signed interpretation from value diagrams and readouts.
There is no constructor for an arbitrary transport or extension certificate.
Context pairing concerns reusable logical data, not native affine authority.
Appended tails share the behavior index but do not depend on each other's fields.
The selection tail has a second field bounded by its first assignment field.
Stable children use descriptors constructed by admitted substitutions.
Computation products are coordinatewise; they do not preserve joint correlations.
-/

namespace Minerva.Affect.Formation

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C]

inductive Tail (A : C ⥤ Type u) : Type (u + 1) where
  | constant (B : C ⥤ Type u)
  | assignment
  | selection
  | controlled (view : RecordControl.Readout A)
  | append (left right : Tail A)

variable {A : C ⥤ Type u}

def Tail.context : Tail A → (FutureEvidence.diagram A).Elements ⥤ Type u
  | .constant B => CategoryOfElements.π (FutureEvidence.diagram A) ⋙ B
  | .assignment => Assignment.assign A
  | .selection => negativeComprehension (Assignment.Selection.family A)
  | .controlled view => RecordControl.context view
  | .append left right =>
    negativeComprehension (reindex (totalProjection left.context) right.context)

def Tail.negative (tail : Tail A) : NegativeTail tail.context :=
  match tail with
  | .constant B => NegativeTail.constant B
  | .assignment => Assignment.assignTail A
  | .selection => (Assignment.Selection.negativeFamily A).tail
  | .controlled view => RecordControl.tail view
  | .append left right => (NegativeFamily.ofTail left.negative right.negative).tail

inductive Substitution : Tail A → Tail A → Type (u + 1) where
  | id (tail : Tail A) : Substitution tail tail
  | fst (left right : Tail A) : Substitution (.append left right) left
  | snd (left right : Tail A) : Substitution (.append left right) right
  | pair {source left right : Tail A} :
      Substitution source left → Substitution source right →
        Substitution source (.append left right)
  | comp {source middle target : Tail A} :
      Substitution source middle → Substitution middle target → Substitution source target
  | constant {B D : C ⥤ Type u} (f : B ⟶ D) :
      Substitution (.constant B) (.constant D)
  | lengths (view : RecordControl.Readout A) : Substitution (.controlled view) .assignment
  | bound : Substitution .selection .assignment
  | selected : Substitution .selection .assignment
  | zeroSelection : Substitution .assignment .selection
  | fullSelection : Substitution .assignment .selection

set_option backward.isDefEq.respectTransparency false in
private def pairMap {source left right : Tail A}
    (f : NegativeMap source.negative left.negative)
    (g : NegativeMap source.negative right.negative) :
    NegativeMap source.negative (Tail.append left right).negative where
  map := {
    app x := ↾fun v => ⟨f.map.app x v, g.map.app x v⟩
    naturality x y h := by
      apply ConcreteCategory.hom_ext
      intro v
      refine Sigma.ext ?_ ?_
      · change f.map.app y (source.context.map h v) = left.context.map h (f.map.app x v)
        exact f.map.naturality_apply h v
      · change g.map.app y (source.context.map h v) ≍ right.context.map h (g.map.app x v)
        exact heq_of_eq (g.map.naturality_apply h v) }
  preserves := by
    ext x v
    exact Sigma.ext (congrArg (fun h => h.app x v) f.preserves)
      (heq_of_eq (congrArg (fun h => h.app x v) g.preserves))

def Substitution.interpret {source target : Tail A} :
    Substitution source target → NegativeMap source.negative target.negative
  | .id tail => NegativeMap.id tail.negative
  | .fst left right => (NegativeFamily.ofTail left.negative right.negative).projection
  | .snd left right => NegativeFamily.secondProjection left.negative right.negative
  | .pair f g => pairMap f.interpret g.interpret
  | .comp f g => f.interpret.comp g.interpret
  | .constant f => {
      map := Functor.whiskerLeft (CategoryOfElements.π (FutureEvidence.diagram A)) f
      preserves := by ext x v; rfl }
  | .lengths view => RecordControl.lengthMap view
  | .bound => Assignment.Selection.boundProjection A
  | .selected => Assignment.Selection.valuesProjection A
  | .zeroSelection => {
      map := { app _ := ↾fun bound => ⟨bound, Assignment.Selection.zero bound⟩
               naturality _ _ _ := rfl }
      preserves := rfl }
  | .fullSelection => {
      map := { app _ := ↾fun bound => ⟨bound, Assignment.Selection.diagonal bound⟩
               naturality _ _ _ := rfl }
      preserves := rfl }

theorem Substitution.interpret_id (tail : Tail A) :
    (Substitution.id tail).interpret = NegativeMap.id tail.negative := rfl

theorem Substitution.interpret_comp {source middle target : Tail A}
    (f : Substitution source middle) (g : Substitution middle target) :
    (f.comp g).interpret = f.interpret.comp g.interpret := rfl

theorem Substitution.pair_fst {source left right : Tail A}
    (f : Substitution source left) (g : Substitution source right) :
    ((f.pair g).comp (.fst left right)).interpret.map = f.interpret.map := rfl

theorem Substitution.pair_snd {source left right : Tail A}
    (f : Substitution source left) (g : Substitution source right) :
    ((f.pair g).comp (.snd left right)).interpret.map = g.interpret.map := rfl

theorem Substitution.fullSelection_bound :
    ((Substitution.fullSelection (A := A)).comp .bound).interpret.map =
      (Substitution.id .assignment).interpret.map := rfl

theorem Substitution.fullSelection_selected :
    ((Substitution.fullSelection (A := A)).comp .selected).interpret.map =
      (Substitution.id .assignment).interpret.map := rfl

theorem Substitution.zeroSelection_bound :
    ((Substitution.zeroSelection (A := A)).comp .bound).interpret.map =
      (Substitution.id .assignment).interpret.map := rfl

theorem Substitution.selected_le_bound (x : (FutureEvidence.diagram A).Elements)
    (s : (Tail.selection (A := A)).context.obj x) (w : (Assignment.support A).obj x) :
    Assignment.lookup ((Substitution.selected (A := A)).interpret.map.app x s) w ≤
      Assignment.lookup ((Substitution.bound (A := A)).interpret.map.app x s) w :=
  s.2.bounded (𝟙 x.1) w.val w.property

/-- Value codes retain the selected witness in every dependent record. -/
inductive Value : Tail A → Type (u + 1) where
  | constant (tail : Tail A) (B : C ⥤ Type u) : Value tail
  | member (tail : Tail A) : Value tail
  | record (B : C ⥤ Type u) : Value .assignment
  | controlledRecord (view : RecordControl.Readout A) : Value (.controlled view)
  | stable {tail : Tail A} {D : Type u}
      (descriptor : Substitution tail (.constant ((Functor.const C).obj D)))
      (V : D → Type u) : Value tail
  | subst {source target : Tail A} :
      Substitution source target → Value target → Value source

def Value.interpret {tail : Tail A} : Value tail → (totalFunctor tail.context).Elements ⥤ Type u
  | .constant tail B => CategoryOfElements.π (totalFunctor tail.context) ⋙ B
  | .member tail => MembershipTransport.generators tail.context
  | .record B => Assignment.record B
  | .controlledRecord view => RecordControl.record view
  | .stable descriptor V => StableAppend.family descriptor.interpret V
  | .subst substitution value =>
    reindex (totalNatTrans substitution.interpret.map) value.interpret

def Value.family {tail : Tail A} (value : Value tail) :
    PositiveValueFamily tail.negative value.interpret :=
  match value with
  | .constant tail B => PositiveValueFamily.constant tail.negative B
  | .member tail => MembershipTransport.valueFamily tail.context tail.negative
  | .record B => Assignment.recordFamily B
  | .controlledRecord view => RecordControl.recordFamily view
  | .stable descriptor V => StableAppend.positiveValueFamily descriptor.interpret V
  | .subst substitution value => ValuePullback.pullFamily substitution.interpret value.family

/-- The child fiber is indexed by the descriptor of the actual retained parent. -/
theorem Value.stable_fibre {tail : Tail A} {D : Type u}
    (descriptor : Substitution tail (.constant ((Functor.const C).obj D)))
    (V : D → Type u) (x : (totalFunctor tail.context).Elements) :
    (Value.stable descriptor V).interpret.obj x =
      V (StableAppend.read descriptor.interpret ⟨x.1, x.2.1⟩ x.2.2) := rfl

theorem Value.stable_world {tail : Tail A} {D : Type u}
    (descriptor : Substitution tail (.constant ((Functor.const C).obj D)))
    (V : D → Type u) {x y : (totalFunctor tail.context).Elements} (f : x ⟶ y)
    (v : (Value.stable descriptor V).interpret.obj x) :
    (Value.stable descriptor V).interpret.map f v =
      cast (congrArg V (StableAppend.read_total descriptor.interpret f)) v := rfl

/-- Positive transport uses the inverse descriptor equality at the specified parent. -/
theorem Value.stable_transport {tail : Tail A} {D : Type u}
    (descriptor : Substitution tail (.constant ((Functor.const C).obj D)))
    (V : D → Type u) (x : (tailContext tail.context).Elements)
    (v : (Value.stable descriptor V).interpret.obj
      ((CategoryOfElements.map (smallerTail tail.context tail.negative)).obj x)) :
    (Value.stable descriptor V).family.transport.app x v =
      cast (congrArg V
        (StableAppend.read_restrict descriptor.interpret ⟨x.1, x.2.1⟩ x.2.2).symm) v := rfl

inductive Computation : Tail A → Type (u + 1) where
  | free {tail : Tail A} : Value tail → Computation tail
  | product {tail : Tail A} : Computation tail → Computation tail → Computation tail
  | subst {source target : Tail A} :
      Substitution source target → Computation target → Computation source

noncomputable def Computation.interpret {tail : Tail A} :
    Computation tail → Algebra (totalFunctor tail.context).Elements
  | .free value => monad.free.obj value.interpret
  | .product left right => pairMotive left.interpret right.interpret
  | .subst substitution body =>
    (Algebra.reindex (totalNatTrans substitution.interpret.map)).obj body.interpret

noncomputable def Computation.family {tail : Tail A} (computation : Computation tail) :
    PositiveFamily tail.negative computation.interpret :=
  match computation with
  | .free value => value.family.free
  | .product left right => left.family.prod right.family
  | .subst substitution body => substitution.interpret.positiveFamily body.family

noncomputable def Computation.extension {tail : Tail A} (computation : Computation tail) :
    SectionExtension.ExtensionAt (unitLift tail.context) computation.interpret.A :=
  ⟨extend computation.family, unit_law computation.family⟩

theorem Computation.extension_unit {tail : Tail A} (computation : Computation tail)
    (body : Body computation.interpret) :
    SectionExtension.restrict (unitLift tail.context) computation.interpret.A
      (computation.extension.1 body) = body :=
  computation.extension.2 body

theorem Computation.extension_algebraic {tail : Tail A} (computation : Computation tail)
    (body : Body computation.interpret) :
    AlgebraicSection.Algebraic computation.family (computation.extension.1 body) :=
  AlgebraicSection.extend_algebraic computation.family body

theorem Computation.extension_unique {tail : Tail A} (computation : Computation tail)
    (body : Body computation.interpret) {s : Section computation.interpret.A}
    (algebraic : AlgebraicSection.Algebraic computation.family s)
    (boundary : SectionExtension.restrict (unitLift tail.context) computation.interpret.A s = body) :
    computation.extension.1 body = s := by
  rw [← boundary]
  exact AlgebraicSection.algebraic_extend_restrict computation.family algebraic

theorem Computation.substitution {source target : Tail A}
    (substitution : Substitution source target) (computation : Computation target) :
    SectionExtension.SubstitutionLaw (unitLift target.context) (unitLift source.context)
      (TailSubstitution.onSingleton substitution.interpret)
      (totalNatTrans substitution.interpret.map)
      (TailSubstitution.singleton_lift substitution.interpret).symm
      computation.interpret.A computation.extension
      (Computation.subst substitution computation).extension := by
  intro body
  exact (TailSubstitution.extend_pull substitution.interpret computation.family body).symm

theorem Computation.substitution_identity {tail : Tail A} (computation : Computation tail)
    (body : Body computation.interpret) :
    (Computation.subst (.id tail) computation).extension.1
        (TailSubstitution.body (NegativeMap.id tail.negative) body) ≫
        (Algebra.reindexIdentity.hom.app computation.interpret).f =
      computation.extension.1 body :=
  TailSubstitution.identity computation.family body

theorem Computation.substitution_composition {source middle target : Tail A}
    (f : Substitution source middle) (g : Substitution middle target)
    (computation : Computation target) (body : Body computation.interpret) :
    (Computation.subst f (.subst g computation)).extension.1
        (TailSubstitution.body f.interpret (TailSubstitution.body g.interpret body)) ≫
        ((Algebra.reindexComposition (totalNatTrans f.interpret.map)
          (totalNatTrans g.interpret.map)).inv.app computation.interpret).f =
      (Computation.subst (f.comp g) computation).extension.1
        (TailSubstitution.body (f.comp g).interpret body) :=
  TailSubstitution.composition f.interpret g.interpret computation.family body

theorem Computation.extension_product {tail : Tail A} (left right : Computation tail)
    (b : Body left.interpret) (c : Body right.interpret) :
    (left.product right).extension.1 (pairBody b c) =
      pairSection (left.extension.1 b) (right.extension.1 c) :=
  extend_prod left.family right.family b c

theorem Value.record_transport_witness (B : C ⥤ Type u)
    (x : (tailContext (Tail.assignment (A := A)).context).Elements)
    (r : (Value.record (A := A) B).interpret.obj
      ((CategoryOfElements.map (smallerTail _ (Tail.assignment (A := A)).negative)).obj x)) :
    (((Value.record (A := A) B).family.transport).app x r).1.val = r.1.val := rfl

theorem Value.record_transport_payload (B : C ⥤ Type u)
    (x : (tailContext (Tail.assignment (A := A)).context).Elements)
    (r : (Value.record (A := A) B).interpret.obj
      ((CategoryOfElements.map (smallerTail _ (Tail.assignment (A := A)).negative)).obj x)) :
    (((Value.record (A := A) B).family.transport).app x r).2 = r.2 := rfl

theorem Value.controlledRecord_transport_witness (view : RecordControl.Readout A)
    (x : (tailContext (Tail.controlled view).context).Elements)
    (r : (Value.controlledRecord view).interpret.obj
      ((CategoryOfElements.map (smallerTail _ (Tail.controlled view).negative)).obj x)) :
    ((Value.controlledRecord view).family.transport.app x r).1.val = r.1.val := rfl

theorem Value.controlledRecord_transport_payload (view : RecordControl.Readout A)
    (x : (tailContext (Tail.controlled view).context).Elements)
    (r : (Value.controlledRecord view).interpret.obj
      ((CategoryOfElements.map (smallerTail _ (Tail.controlled view).negative)).obj x)) :
    ((Value.controlledRecord view).family.transport.app x r).2 = r.2 := rfl

end Minerva.Affect.Formation

/-- info: 'Minerva.Affect.Formation.Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Tail

/-- info: 'Minerva.Affect.Formation.Tail.context' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Tail.context

/-- info: 'Minerva.Affect.Formation.Tail.negative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Tail.negative

/-- info: 'Minerva.Affect.Formation.Substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution

/-- info: 'Minerva.Affect.Formation.Substitution.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.interpret

/-- info: 'Minerva.Affect.Formation.Substitution.interpret_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.interpret_id

/-- info: 'Minerva.Affect.Formation.Substitution.interpret_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.interpret_comp

/-- info: 'Minerva.Affect.Formation.Substitution.pair_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.pair_fst

/-- info: 'Minerva.Affect.Formation.Substitution.pair_snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.pair_snd

/-- info: 'Minerva.Affect.Formation.Value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value

/-- info: 'Minerva.Affect.Formation.Value.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.interpret

/-- info: 'Minerva.Affect.Formation.Value.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.family

/-- info: 'Minerva.Affect.Formation.Computation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation

/-- info: 'Minerva.Affect.Formation.Computation.interpret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.interpret

/-- info: 'Minerva.Affect.Formation.Computation.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.family

/-- info: 'Minerva.Affect.Formation.Computation.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.extension

/-- info: 'Minerva.Affect.Formation.Computation.extension_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.extension_unit

/-- info: 'Minerva.Affect.Formation.Computation.extension_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.extension_algebraic

/-- info: 'Minerva.Affect.Formation.Computation.extension_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.extension_unique

/-- info: 'Minerva.Affect.Formation.Computation.substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.substitution

/-- info: 'Minerva.Affect.Formation.Computation.substitution_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.substitution_identity

/-- info: 'Minerva.Affect.Formation.Computation.substitution_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.substitution_composition

/-- info: 'Minerva.Affect.Formation.Computation.extension_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Computation.extension_product

/-- info: 'Minerva.Affect.Formation.Value.record_transport_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.record_transport_witness

/-- info: 'Minerva.Affect.Formation.Value.record_transport_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.record_transport_payload

/-- info: 'Minerva.Affect.Formation.Value.controlledRecord_transport_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.controlledRecord_transport_witness

/-- info: 'Minerva.Affect.Formation.Value.controlledRecord_transport_payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.controlledRecord_transport_payload

/-- info: 'Minerva.Affect.Formation.Substitution.fullSelection_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.fullSelection_bound

/-- info: 'Minerva.Affect.Formation.Substitution.fullSelection_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.fullSelection_selected

/-- info: 'Minerva.Affect.Formation.Substitution.zeroSelection_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.zeroSelection_bound

/-- info: 'Minerva.Affect.Formation.Substitution.selected_le_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Substitution.selected_le_bound

/-- info: 'Minerva.Affect.Formation.Value.stable_fibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.stable_fibre

/-- info: 'Minerva.Affect.Formation.Value.stable_world' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.stable_world

/-- info: 'Minerva.Affect.Formation.Value.stable_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Formation.Value.stable_transport
