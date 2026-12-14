import Minerva.Affect.StableAppend.Vector
import Minerva.Affect.SectionExtension
import MinervaOrder.FutureEvidencePositiveFree
import MinervaOrder.FutureEvidencePositiveProductFamily
import MinervaOrder.FutureEvidenceAlgebraicSection

/-! Positive transport and algebraic extension of stable dependent children. -/

namespace Minerva.Affect.StableAppend

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : Type u}

private theorem family_cast_heq {K : Type u} [Category.{u} K] {X Y : K ⥤ Type u}
    (same : X = Y) (x : K) (v : X.obj x) : (eqToHom same).app x v ≍ v := by
  subst Y
  rfl

/-- The inverse descriptor equality transports the child to the specified upper parent. -/
def positiveValueFamily (d : Descriptor N D) (V : D → Type u) :
    PositiveValueFamily N (family d V) where
  transport := {
    app x := ↾fun v =>
      cast (congrArg V (read_restrict d ⟨x.1, x.2.1⟩ x.2.2).symm) v
    naturality x y f := by
      apply ConcreteCategory.hom_ext
      intro v
      change cast _ (cast _ v) = cast _ (cast _ v)
      exact eq_of_heq (((cast_heq _ _).trans (cast_heq _ _)).trans
        (((cast_heq _ _).trans (cast_heq _ _)).symm)) }
  identity := by
    apply (PositiveValueTransport.identity_apply_iff _).mpr
    intro x v
    exact cast_heq _ _
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x v
    let same := congrArg (fun f => reindex f (family d V)) (chainTail_lower Θ N)
    change cast _ (cast _ v) = cast _
      ((eqToHom same).app x v)
    exact eq_of_heq (((cast_heq _ _).trans (cast_heq _ _)).trans
      (((cast_heq _ ((eqToHom same).app x v)).trans (family_cast_heq same x v)).symm))

theorem positive_transport (d : Descriptor N D) (V : D → Type u)
    (x : (tailContext Θ).Elements)
    (v : (family d V).obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (positiveValueFamily d V).transport.app x v =
      cast (congrArg V (read_restrict d ⟨x.1, x.2.1⟩ x.2.2).symm) v := rfl

/-- Child transport is reversible at this specified parent, even if parents coalesce. -/
theorem positive_after_restriction (d : Descriptor N D) (V : D → Type u)
    (x : (Refinement.diagram A).Elements) (t : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : (family d V).obj ⟨x.1, ⟨x.2.upper, t⟩⟩) :
    (positiveValueFamily d V).transport.app ⟨x.1, ⟨x.2, t⟩⟩
      ((negativeFamily d V).restrictArgument x t v) = v := by
  rw [positive_transport, restriction_child]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem restriction_after_positive (d : Descriptor N D) (V : D → Type u)
    (x : (Refinement.diagram A).Elements) (t : Θ.obj ⟨x.1, x.2.upper⟩)
    (v : (family d V).obj ⟨x.1, ⟨x.2.lower, N.restriction.app x t⟩⟩) :
    (negativeFamily d V).restrictArgument x t
      ((positiveValueFamily d V).transport.app ⟨x.1, ⟨x.2, t⟩⟩ v) = v := by
  rw [restriction_child, positive_transport]
  exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

theorem vector_positive_apply (d : Descriptor N D) (n : D → ℕ)
    (E : (a : D) → Fin (n a) → Type u) (x : (tailContext Θ).Elements)
    (v : Vector n E
      (read d ⟨x.1, x.2.1.lower⟩ (N.restriction.app ⟨x.1, x.2.1⟩ x.2.2)))
    (i : Fin (n (read d ⟨x.1, x.2.1.upper⟩ x.2.2))) :
    ((positiveValueFamily d (Vector n E)).transport.app x v) i =
      elementTransport n E (read_restrict d ⟨x.1, x.2.1⟩ x.2.2).symm i
        (v (coordinate n (read_restrict d ⟨x.1, x.2.1⟩ x.2.2).symm i)) := by
  rw [positive_transport]
  exact cast_apply n E _ v i

/-- The free adjunction lifts the derived value transport to full algebra maps. -/
noncomputable def freeFamily (d : Descriptor N D) (V : D → Type u) :
    PositiveFamily N (monad.free.obj (family d V)) :=
  (positiveValueFamily d V).free

theorem free_action (d : Descriptor N D) (V : D → Type u)
    (x : (tailContext Θ).Elements)
    (R : Behavior ((Algebra.reindex (smallerTail Θ N)).obj
      (monad.free.obj (family d V))).A x) :
    (freeFamily d V).transport.f.app x
        (((Algebra.reindex (smallerTail Θ N)).obj
          (monad.free.obj (family d V))).a.app x R) =
      ((Algebra.reindex (largerTail Θ)).obj (monad.free.obj (family d V))).a.app x
        (R.map (freeFamily d V).transport.f) :=
  (freeFamily d V).action x R

theorem free_pure (d : Descriptor N D) (V : D → Type u)
    (x : (tailContext Θ).Elements)
    (v : (family d V).obj ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    (freeFamily d V).transport.f.app x (Behavior.pure v) =
      Behavior.pure (B := family d V)
        (cast (congrArg V (read_restrict d ⟨x.1, x.2.1⟩ x.2.2).symm) v) :=
  (positiveValueFamily d V).transport.free_pure x v

open scoped Classical in
/-- Every future observation uses the derived cast at that future's actual parent. -/
theorem free_future (d : Descriptor N D) (V : D → Type u)
    {x y : (tailContext Θ).Elements} (f : x ⟶ y)
    (R : Behavior (family d V) ((CategoryOfElements.map (smallerTail Θ N)).obj x)) :
    ((freeFamily d V).transport.f.app x R).app
        ((CategoryOfElements.map (largerTail Θ)).map f) =
      (R.app ((CategoryOfElements.map (smallerTail Θ N)).map f)).image
        (fun v => cast (congrArg V (read_restrict d ⟨y.1, y.2.1⟩ y.2.2).symm) v) :=
  (positiveValueFamily d V).transport.free_future f R

/-- A later motive can depend on the actual appended child in the retained packet. -/
def jointPositiveValueFamily (d : Descriptor N D) (V : D → Type u)
    (W : (Σ a : D, V a) → Type u) :
    PositiveValueFamily (negativeFamily d V).tail (family (jointPacketDescriptor d V) W) :=
  positiveValueFamily (jointPacketDescriptor d V) W

theorem joint_family_obj (d : Descriptor N D) (V : D → Type u)
    (W : (Σ a : D, V a) → Type u) (x : (FutureEvidence.diagram A).Elements)
    (t : Θ.obj x) (v : (family d V).obj ⟨x.1, ⟨x.2, t⟩⟩) :
    (family (jointPacketDescriptor d V) W).obj ⟨x.1, ⟨x.2, ⟨t, v⟩⟩⟩ =
      W ⟨read d x t, v⟩ := rfl

theorem joint_positive_transport (d : Descriptor N D) (V : D → Type u)
    (W : (Σ a : D, V a) → Type u)
    (x : (tailContext (negativeComprehension (family d V))).Elements)
    (w : (family (jointPacketDescriptor d V) W).obj
      ((CategoryOfElements.map (smallerTail _ (negativeFamily d V).tail)).obj x)) :
    (jointPositiveValueFamily d V W).transport.app x w =
      cast (congrArg W
        (read_restrict (jointPacketDescriptor d V) ⟨x.1, x.2.1⟩ x.2.2).symm) w := rfl

/-- The specified free-family extension recovers every supplied pure body. -/
noncomputable def freeExtension (d : Descriptor N D) (V : D → Type u) :
    SectionExtension.ExtensionAt (unitLift Θ) (monad.free.obj (family d V)).A :=
  ⟨extend (freeFamily d V), unit_law (freeFamily d V)⟩

theorem freeExtension_unit (d : Descriptor N D) (V : D → Type u)
    (body : Body (monad.free.obj (family d V))) :
    SectionExtension.restrict (unitLift Θ) (monad.free.obj (family d V)).A
      ((freeExtension d V).1 body) = body :=
  (freeExtension d V).2 body

theorem freeExtension_algebraic (d : Descriptor N D) (V : D → Type u)
    (body : Body (monad.free.obj (family d V))) :
    AlgebraicSection.Algebraic (freeFamily d V) ((freeExtension d V).1 body) :=
  AlgebraicSection.extend_algebraic (freeFamily d V) body

/-- Uniqueness is restricted to algebraic sections with the specified boundary. -/
theorem freeExtension_unique (d : Descriptor N D) (V : D → Type u)
    (body : Body (monad.free.obj (family d V)))
    {s : Section (monad.free.obj (family d V)).A}
    (algebraic : AlgebraicSection.Algebraic (freeFamily d V) s)
    (boundary : SectionExtension.restrict (unitLift Θ) (monad.free.obj (family d V)).A
      s = body) :
    (freeExtension d V).1 body = s := by
  rw [← boundary]
  exact AlgebraicSection.algebraic_extend_restrict (freeFamily d V) algebraic

variable {Ψ : (FutureEvidence.diagram A).Elements ⥤ Type u} {M : NegativeTail Ψ}

/-- Pull the formed algebra and its extension along an independently admitted map. -/
noncomputable def pulledFreeExtension (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) :
    SectionExtension.ExtensionAt (unitLift Ψ)
      ((Algebra.reindex (totalNatTrans h.map)).obj (monad.free.obj (family d V))).A :=
  ⟨extend (h.positiveFamily (freeFamily d V)), unit_law (h.positiveFamily (freeFamily d V))⟩

theorem freeExtension_pull (h : NegativeMap M N) (d : Descriptor N D) (V : D → Type u)
    (body : Body (monad.free.obj (family d V))) :
    (pulledFreeExtension h d V).1 (TailSubstitution.body h body) =
      Section.precompose (CategoryOfElements.map (totalNatTrans h.map))
        ((freeExtension d V).1 body) :=
  TailSubstitution.extend_pull h (freeFamily d V) body

theorem freeExtension_substitution (h : NegativeMap M N) (d : Descriptor N D)
    (V : D → Type u) :
    SectionExtension.SubstitutionLaw (unitLift Θ) (unitLift Ψ)
      (TailSubstitution.onSingleton h) (totalNatTrans h.map)
      (TailSubstitution.singleton_lift h).symm (monad.free.obj (family d V)).A
      (freeExtension d V) (pulledFreeExtension h d V) := by
  intro body
  exact (freeExtension_pull h d V body).symm

/-- Fixed-coordinate products reuse the existing coordinatewise algebra extension. -/
theorem freeExtension_product (d : Descriptor N D) (V W : D → Type u)
    (body : Body (monad.free.obj (family d V)))
    (other : Body (monad.free.obj (family d W))) :
    extend ((freeFamily d V).prod (freeFamily d W)) (pairBody body other) =
      pairSection ((freeExtension d V).1 body) ((freeExtension d W).1 other) :=
  extend_prod (freeFamily d V) (freeFamily d W) body other

end Minerva.Affect.StableAppend

/-- info: 'Minerva.Affect.StableAppend.positiveValueFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.positiveValueFamily

/-- info: 'Minerva.Affect.StableAppend.positive_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.positive_transport

/-- info: 'Minerva.Affect.StableAppend.positive_after_restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.positive_after_restriction

/-- info: 'Minerva.Affect.StableAppend.restriction_after_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.restriction_after_positive

/-- info: 'Minerva.Affect.StableAppend.vector_positive_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.vector_positive_apply

/-- info: 'Minerva.Affect.StableAppend.freeFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeFamily

/-- info: 'Minerva.Affect.StableAppend.free_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.free_action

/-- info: 'Minerva.Affect.StableAppend.free_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.free_pure

/-- info: 'Minerva.Affect.StableAppend.free_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.free_future

/-- info: 'Minerva.Affect.StableAppend.jointPositiveValueFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.jointPositiveValueFamily

/-- info: 'Minerva.Affect.StableAppend.joint_family_obj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.joint_family_obj

/-- info: 'Minerva.Affect.StableAppend.joint_positive_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.joint_positive_transport

/-- info: 'Minerva.Affect.StableAppend.freeExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension

/-- info: 'Minerva.Affect.StableAppend.freeExtension_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_unit

/-- info: 'Minerva.Affect.StableAppend.freeExtension_algebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_algebraic

/-- info: 'Minerva.Affect.StableAppend.freeExtension_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_unique

/-- info: 'Minerva.Affect.StableAppend.pulledFreeExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.pulledFreeExtension

/-- info: 'Minerva.Affect.StableAppend.freeExtension_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_pull

/-- info: 'Minerva.Affect.StableAppend.freeExtension_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_substitution

/-- info: 'Minerva.Affect.StableAppend.freeExtension_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.StableAppend.freeExtension_product
