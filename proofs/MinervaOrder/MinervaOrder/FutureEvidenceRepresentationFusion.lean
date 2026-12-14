import MinervaOrder.FutureEvidenceAlgebraicPreservation
import MinervaOrder.FutureEvidenceOrdinaryAgreement

/-!
# Representation fusion and transported completeness

Two algebraic sections over a common tail agree after a compatible motive map
when their singleton restrictions agree. A source dictionary that maps into the
tail pullback of a Kleisli pullback fuses its extension with the final
extension, through the named comparison maps only. At the ordinary dictionary
the unit body extends to the identity section.
-/

namespace MinervaOrder.FutureEvidence.RepresentationFusion

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension
open AlgebraicSection

universe u

section Completeness

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P Q : Algebra (totalFunctor Θ).Elements}

/-- Transported completeness at a common tail: algebraic sections that agree on singletons
after the motive map agree after the motive map. -/
theorem transported_completeness {F : PositiveFamily N P} {G : PositiveFamily N Q}
    (h : PositiveMap F G) {s : Section P.A} {t : Section Q.A}
    (algebraic_source : Algebraic F s) (algebraic_target : Algebraic G t)
    (boundary : restrict t = mapBody h.map (restrict s)) : t = s ≫ h.map.f := by
  have moved := algebraic_extend_restrict G (algebraic_map h algebraic_source)
  rw [restrict_comp, ← boundary] at moved
  exact (algebraic_extend_restrict G algebraic_target).symm.trans moved

/-- The transported source is recovered when the motive map is invertible. -/
theorem transported_completeness_inverse {F : PositiveFamily N P} {G : PositiveFamily N Q}
    (h : PositiveMap F G) [IsIso h.map] {s : Section P.A} {t : Section Q.A}
    (algebraic_source : Algebraic F s) (algebraic_target : Algebraic G t)
    (boundary : restrict t = mapBody h.map (restrict s)) : s = t ≫ (inv h.map).f := by
  have cancel : h.map.f ≫ (inv h.map).f = 𝟙 P.A := by
    rw [← Monad.Algebra.comp_f, IsIso.hom_inv_id]
    rfl
  rw [transported_completeness h algebraic_source algebraic_target boundary,
    Category.assoc, cancel, Category.comp_id]

end Completeness

section Fusion

variable {C : Type u} [Category.{u} C] {A B : C ⥤ Type u}
  (k : A ⟶ FutureEvidence.diagram B)
  {Ξ : (FutureEvidence.diagram B).Elements ⥤ Type u}
  {M : NegativeTail Ξ} {R : Algebra (totalFunctor Ξ).Elements}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

/-- Representation fusion. The comparison maps are the ordinary kernel `k`, its tail pullback
`KleisliRefinement.negativeTail`, the admitted tail map `τ`, and the preserving motive map `h`.
The singleton boundary premise is an equation of bodies. -/
theorem representation_fusion (final : PositiveFamily M R) (source : PositiveFamily N P)
    (τ : NegativeMap N (KleisliRefinement.negativeTail k M))
    (h : PositiveMap source (τ.positiveFamily (KleisliRefinement.positiveFamily k final)))
    (n : Body P) (m : Body R)
    (boundary : mapBody h.map n =
      TailSubstitution.body τ (NestedExtension.body k (extend final m))) :
    extend source n ≫ h.map.f =
      (NestedExtension.pulledSection k (extend final m)).precompose
        (CategoryOfElements.map (totalNatTrans τ.map)) := by
  rw [extend_map_of_algebraic h n, boundary,
    extend_pullTail τ (KleisliRefinement.positiveFamily k final)
      (NestedExtension.body k (extend final m)), NestedExtension.composition k final m]

end Fusion

section Ordinary

open OrdinaryAgreement

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

/-- The ordinary right unit. At the empty tail with the constant free motive, the unit body
extends to the identity section: every profile returns itself. -/
theorem ordinary_right_unit :
    extend (PositiveFamily.constant (emptyNegativeTail A) (monad.free.obj (values A)))
        (body (monad.free.obj (values A)) (unit (values A))) = input A := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  cases t
  rw [agreement_apply]
  exact (join_map_unit _).trans (input_apply A x).symm

end Ordinary

end MinervaOrder.FutureEvidence.RepresentationFusion

/-- info: 'MinervaOrder.FutureEvidence.RepresentationFusion.transported_completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RepresentationFusion.transported_completeness

/-- info: 'MinervaOrder.FutureEvidence.RepresentationFusion.transported_completeness_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RepresentationFusion.transported_completeness_inverse

/-- info: 'MinervaOrder.FutureEvidence.RepresentationFusion.representation_fusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RepresentationFusion.representation_fusion

/-- info: 'MinervaOrder.FutureEvidence.RepresentationFusion.ordinary_right_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.RepresentationFusion.ordinary_right_unit
