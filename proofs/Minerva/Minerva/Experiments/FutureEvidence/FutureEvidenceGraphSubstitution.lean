import Minerva.Experiments.FutureEvidence.FutureEvidenceComprehensionGraph
import MinervaOrder.FutureEvidenceBeckChevalley

/-!
# Ordinary context substitution for canonical native graphs

The substitution is the existing comprehension Beck–Chevalley map followed
by the existing free-algebra reindexing isomorphism. Its equation is checked
at arbitrary future arrows and in their actual dependent fibres.
-/

namespace MinervaOrder.FutureEvidence.ComprehensionGraph

open CategoryTheory FunctorToTypesSlice Seeds

universe u

variable {C : Type u} [Category.{u} C] {Θ Γ : C ⥤ Type u} (θ : Θ ⟶ Γ)
  (A : Γ.Elements ⥤ Type u) (D : (totalFunctor A).Elements ⥤ Type u)

abbrev pulledEvidence := CategoryOfElements.map (RestrictedEvidence.extensionMap θ A) ⋙ D

/-- Use the actual canonical substitution and free-algebra comparison maps. -/
noncomputable def substitute :
    (Algebra.reindex θ).obj (Algebra.dependentProductObj (totalProjection A) (monad.free.obj D)) ⟶
      Algebra.dependentProductObj (totalProjection (RestrictedEvidence.reindex θ A))
        (monad.free.obj (pulledEvidence θ A D)) :=
  (Algebra.comprehensionBeckChevalley θ A).app (monad.free.obj D) ≫
    (Algebra.dependentProduct (totalProjection (RestrictedEvidence.reindex θ A))).map
      ((Algebra.freeReindex (RestrictedEvidence.extensionMap θ A)).hom.app D)

theorem substitute_row (c : Θ.Elements)
    (b : ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj
      ((CategoryOfElements.map θ).obj c))
    {x : (totalFunctor (RestrictedEvidence.reindex θ A)).Elements}
    (f : c ⟶ (CategoryOfElements.map (totalProjection (RestrictedEvidence.reindex θ A))).obj x) :
    (Algebra.dependentFamilyEquiv (totalProjection (RestrictedEvidence.reindex θ A))
      (diagram (pulledEvidence θ A D)) c ((substitute θ A D).f.app c b)).app f =
      ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D)
        ((CategoryOfElements.map θ).obj c) b).app
        (FunctorToTypesFuturePullback.mapArrow (Algebra.comprehension_isPullback θ A).w f)).precompose
          (CategoryOfElements.map (RestrictedEvidence.extensionMap θ A)) := by
  let baseChanged := ((Algebra.comprehensionBeckChevalley θ A).app (monad.free.obj D)).f.app c b
  have mapped := Algebra.dependentFamilyEquiv_map
    (totalProjection (RestrictedEvidence.reindex θ A))
    (contextIso (RestrictedEvidence.extensionMap θ A) D).hom c baseChanged
  have evaluated := congrArg (fun rows => rows.app f) mapped
  refine evaluated.trans ?_
  exact congrArg (fun R => R.precompose (CategoryOfElements.map (RestrictedEvidence.extensionMap θ A)))
    (Algebra.comprehensionBeckChevalley_family θ A (monad.free.obj D) c b f)

variable [∀ c, Finite (A.obj c)]

local instance pulledFinite (c : Θ.Elements) : Finite ((RestrictedEvidence.reindex θ A).obj c) :=
  inferInstanceAs (Finite (A.obj ((CategoryOfElements.map θ).obj c)))

/-- Graph membership commutes with ordinary substitution at every future endpoint. -/
theorem mem_substitute (c w : Θ.Elements)
    (b : ((Algebra.valueDependentProduct (totalProjection A)).obj (diagram D)).obj
      ((CategoryOfElements.map θ).obj c))
    (f : c ⟶ w) (a : A.obj ((CategoryOfElements.map θ).obj w))
    (d : (flattenElements (RestrictedEvidence.reindex θ A) ⋙ pulledEvidence θ A D).obj
      ((RestrictedEvidence.reindex θ A).elementsMk w a)) :
    dependentCell (flattenElements (RestrictedEvidence.reindex θ A) ⋙ pulledEvidence θ A D) a d ∈
        (carrierEquiv (RestrictedEvidence.reindex θ A) (pulledEvidence θ A D) c
          ((substitute θ A D).f.app c b)).app f ↔
      dependentCell (flattenElements A ⋙ D) a d ∈
        (carrierEquiv A D ((CategoryOfElements.map θ).obj c) b).app
          ((CategoryOfElements.map θ).map f) := by
  refine (mem_carrierEquiv (RestrictedEvidence.reindex θ A) (pulledEvidence θ A D) _ f a d).trans ?_
  have row := substitute_row θ A D c b
    (x := (flattenElements (RestrictedEvidence.reindex θ A)).obj
      ((RestrictedEvidence.reindex θ A).elementsMk w a)) f
  have current := congrArg (fun R => d ∈ R.app (𝟙 _)) row
  refine (Iff.of_eq current).trans ?_
  have original := (mem_carrierEquiv A D b ((CategoryOfElements.map θ).map f) a d).symm
  have identity := congrArg (fun h :
      (flattenElements A).obj (A.elementsMk ((CategoryOfElements.map θ).obj w) a) ⟶
        (flattenElements A).obj (A.elementsMk ((CategoryOfElements.map θ).obj w) a) =>
    d ∈ ((Algebra.dependentFamilyEquiv (totalProjection A) (diagram D)
      ((CategoryOfElements.map θ).obj c) b).app
      (d := (flattenElements A).obj (A.elementsMk ((CategoryOfElements.map θ).obj w) a))
      ((CategoryOfElements.map θ).map f)).app h)
    ((CategoryOfElements.map (RestrictedEvidence.extensionMap θ A)).map_id
      ((flattenElements (RestrictedEvidence.reindex θ A)).obj
        ((RestrictedEvidence.reindex θ A).elementsMk w a)))
  exact (Iff.of_eq identity).trans original

end MinervaOrder.FutureEvidence.ComprehensionGraph

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.substitute

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.substitute_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.substitute_row

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionGraph.mem_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionGraph.mem_substitute
