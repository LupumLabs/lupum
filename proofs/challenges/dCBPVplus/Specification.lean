import Minerva.Affect.SectionExtension
import Mathlib.CategoryTheory.Monad.Basic

/-!
# The dependent extension problem

For a pure-return map `η : A ⟶ K`, a dependent tail `Θ` over `K`, and an
underlying computation family `P` over that tail, restriction follows the
comprehension lift of `η`. An extension must be a right inverse to restriction.

This is the operation and unit part of Vákár's Definition 3, in diagram-family
notation. It is independent of FutureEvidence. It is not the complete dCBPV+
contract: the chosen monad and computation fibres must determine the admissible
`P` and the canonical substitution squares. `OrdinaryLaw` fixes the nondependent
operation to the actual monad multiplication, rather than a supplied lookalike.
The reusable section, substitution and comparison contracts live in
`Minerva.Affect.SectionExtension`. They compare chosen operations on admitted
bodies; they do not infer source formation or select a strict presentation.

No existence assertion below is a proved instance merely because it elaborates.
-/

namespace MinervaChallenge.DcbpvPlus.Specification

open CategoryTheory MinervaOrder.FunctorToTypesSlice MinervaOrder.RestrictedEvidence
open Minerva.Affect.SectionExtension

universe u

variable {C : Type u} [Category.{u} C] {A K : C ⥤ Type u}

/-- Comprehension constructs the dependent context map; it is not supplied separately. -/
abbrev unitLift (η : A ⟶ K) (Θ : K.Elements ⥤ Type u) := extensionMap η Θ

abbrev DependentExtensionAt (η : A ⟶ K) (Θ : K.Elements ⥤ Type u)
    (P : (totalFunctor Θ).Elements ⥤ Type u) :=
  ExtensionAt (unitLift η Θ) P

def sectionOfMap {D E : C ⥤ Type u} (f : D ⟶ E) :
    Section (CategoryOfElements.π D ⋙ E) where
  app x := ↾fun _ => f.app x.1 x.2
  naturality x y h := by
    ext t
    exact (congrArg (f.app y.1) h.property).symm.trans (f.naturality_apply h.1 x.2)

/-- Empty-tail, constant-result agreement with the chosen monad's ordinary bind. -/
def OrdinaryLaw (T : Monad (C ⥤ Type u)) (A B : C ⥤ Type u)
    (e : ExtensionAt (T.η.app A) (CategoryOfElements.π (T.obj A) ⋙ T.obj B)) : Prop :=
  ∀ k : A ⟶ T.obj B, e.1 (sectionOfMap k) = sectionOfMap (T.map k ≫ T.μ.app B)

end MinervaChallenge.DcbpvPlus.Specification
