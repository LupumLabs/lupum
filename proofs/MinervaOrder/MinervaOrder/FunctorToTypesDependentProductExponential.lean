/-
Exponentials as dependent products along maps to terminal diagrams.
-/
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import MinervaOrder.FunctorToTypesDependentProduct

namespace MinervaOrder

namespace FunctorToTypesDependentProductExponential

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalClosed
open FunctorToTypesDependentProduct

universe w v u

variable {C : Type u} [Category.{v} C]
variable [Small.{max w v u} C] [LocallySmall.{max w v u} C]

private noncomputable def starTerminalAdjunction
    {T : C ⥤ Type (max w v u)} (hT : IsTerminal T) :
    Over.star T ⊣ Over.forget T := by
  let e := Over.equivalenceOfIsTerminal hT
  let starIso := Adjunction.rightAdjointUniq e.toAdjunction
    (Over.forgetAdjStar T)
  exact e.symm.toAdjunction.ofNatIsoLeft starIso

/-- The exponential functor obtained from dependent product along a map
with terminal codomain. -/
noncomputable def dependentProductExponential
    {T X : C ⥤ Type (max w v u)} (p : X ⟶ T) :
    (C ⥤ Type (max w v u)) ⥤ C ⥤ Type (max w v u) :=
  Over.star X ⋙ diagramDependentProduct p ⋙ Over.forget T

private noncomputable def dependentProductExponentialLeftIso
    {T X : C ⥤ Type (max w v u)} (p : X ⟶ T) :
    Over.star T ⋙ Over.pullback p ⋙ Over.forget X ≅
      MonoidalCategory.tensorLeft X :=
  Functor.isoWhiskerRight (Over.starPullbackIsoStar p) (Over.forget X) ≪≫
    (CartesianMonoidalCategory.tensorLeftIsoProd X).symm

/-- Dependent product along a map to a terminal diagram recovers an
exponential right adjoint. -/
noncomputable def dependentProductExponentialAdjunction
    {T X : C ⥤ Type (max w v u)} (hT : IsTerminal T) (p : X ⟶ T) :
    MonoidalCategory.tensorLeft X ⊣ dependentProductExponential p := by
  let composite := ((starTerminalAdjunction hT).comp
    (pullbackDependentProductAdjunction p)).comp (Over.forgetAdjStar X)
  exact composite.ofNatIsoLeft (dependentProductExponentialLeftIso p)

/-- The terminal-projection dependent product is canonically isomorphic
to the explicit internal-hom construction. -/
noncomputable def dependentProductExponentialIso
    {T X : C ⥤ Type (max w v u)} (hT : IsTerminal T) (p : X ⟶ T) :
    dependentProductExponential p ≅ FunctorToTypes.rightAdj.{w} X :=
  Adjunction.rightAdjointUniq
    (dependentProductExponentialAdjunction hT p)
    (FunctorToTypes.adj.{w} X)

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.FunctorToTypesDependentProductExponential.dependentProductExponentialIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FunctorToTypesDependentProductExponential.dependentProductExponentialIso

end FunctorToTypesDependentProductExponential

end MinervaOrder
