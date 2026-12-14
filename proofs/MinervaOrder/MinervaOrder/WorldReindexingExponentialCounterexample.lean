/-
The finite exponential counterexample for failed world coverage.

The concrete outcome map includes the lower point of `Bool`. Reindexing
therefore omits the top Hoare world. A covariant representable and a constant
Boolean diagram make the two canonical exponential-preservation endpoints at
the source top world equivalent to `Bool` and `Unit`.
-/
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import MinervaOrder.WorldReindexingCategory

namespace MinervaOrder

namespace WorldReindexingExponentialCounterexample

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalClosed
open WorldReindexingCategory

noncomputable section

/-- The inclusion of the lower point into the two-point outcome chain. -/
def missingTop : Unit →o Bool where
  toFun _ := false
  monotone' _ _ _ := le_rfl

/-- The source's greatest Hoare world. -/
def sourceTop : WorldReindexing.World Unit := ⊤

/-- The greatest target Hoare world. -/
def targetTop : WorldReindexing.World Bool := ⊤

/-- The image of the source's greatest world. -/
def targetLow : WorldReindexing.World Bool :=
  WorldReindexing.worldMap missingTop sourceTop

private def targetTrue : Antisymmetrization Bool (· ≤ ·) :=
  toAntisymmetrization (· ≤ ·) true

private theorem targetTrue_not_mem_targetLow : targetTrue ∉ targetLow := by
  intro h
  obtain ⟨source, _, hle⟩ :=
    (WorldReindexing.mem_lowerMap missingTop.antisymmetrization
      sourceTop targetTrue).mp h
  revert hle
  refine Antisymmetrization.induction_on (· ≤ ·) source fun raw hle ↦ ?_
  cases raw
  exact (by decide : ¬ true ≤ false) hle

private theorem targetLow_ne_targetTop : targetLow ≠ targetTop := by
  intro h
  apply targetTrue_not_mem_targetLow
  rw [h]
  simp [targetTop]

/-- The probe represented by the omitted top world. -/
def targetX : WorldDiagram Bool :=
  coyoneda.obj (Opposite.op targetTop)

/-- The constant Boolean target diagram. -/
def targetY : WorldDiagram Bool :=
  (Functor.const (WorldReindexing.World Bool)).obj Bool

/-- The probe after semantic reindexing. -/
abbrev sourceX : WorldDiagram Unit :=
  (worldReindex missingTop).obj targetX

/-- The Boolean diagram after semantic reindexing. -/
abbrev sourceY : WorldDiagram Unit :=
  (worldReindex missingTop).obj targetY

private theorem target_eq_top_of_hom
    {world : WorldReindexing.World Bool} (f : targetTop ⟶ world) :
    world = targetTop :=
  le_antisymm le_top f.le

private theorem source_eq_top_of_hom
    {world : WorldReindexing.World Unit} (f : sourceTop ⟶ world) :
    world = sourceTop :=
  le_antisymm le_top f.le

private theorem sourceX_top_isEmpty : IsEmpty (sourceX.obj sourceTop) := by
  constructor
  intro x
  change targetTop ⟶ targetLow at x
  exact targetLow_ne_targetTop (le_antisymm le_top x.le)

/-- The target diagram's exponential is the explicit right adjoint to
pointwise product by `targetX`. -/
def targetExponential : WorldDiagram Bool :=
  (FunctorToTypes.rightAdj targetX).obj targetY

/-- The reindexed diagrams' exponential is the explicit right adjoint to
pointwise product by `sourceX`. -/
def sourceExponential : WorldDiagram Unit :=
  (FunctorToTypes.rightAdj sourceX).obj sourceY

/-- The universal property used for the target exponential. -/
def targetExponentialAdjunction :
    MonoidalCategory.tensorLeft targetX ⊣ FunctorToTypes.rightAdj targetX :=
  FunctorToTypes.adj targetX

/-- The universal property used for the source exponential. -/
def sourceExponentialAdjunction :
    MonoidalCategory.tensorLeft sourceX ⊣ FunctorToTypes.rightAdj sourceX :=
  FunctorToTypes.adj sourceX

/-- Reindex the target exponential, then evaluate it at the source top. -/
abbrev comparisonSource : Type :=
  ((worldReindex missingTop).obj targetExponential).obj sourceTop

/-- Form the exponential after reindexing, then evaluate it at the source top. -/
abbrev comparisonTarget : Type :=
  sourceExponential.obj sourceTop

/-- The comparison source remembers one Boolean at the omitted target world. -/
def comparisonSourceEquivBool : comparisonSource ≃ Bool where
  toFun h := h.app targetTop (homOfLE le_top) (𝟙 targetTop)
  invFun b :=
    { app := fun _ _ ↦ ↾fun _ ↦ b
      naturality := by
        intro source target f a
        ext x
        rfl }
  left_inv h := by
    apply functorHom_ext
    intro world arrow
    ext x
    have hworld := target_eq_top_of_hom x
    subst world
    change h.app targetTop (homOfLE le_top) (𝟙 targetTop) =
      h.app targetTop arrow x
    congr 2
  right_inv _ := rfl

/-- The comparison target has a unique element because the reindexed probe
is empty at every world visible from the source top. -/
def comparisonTargetEquivUnit : comparisonTarget ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { app := fun world arrow ↦ by
        have hworld := source_eq_top_of_hom arrow
        subst world
        exact ↾fun x ↦ (sourceX_top_isEmpty.false x).elim
      naturality := by
        intro source target f arrow
        have hsource := source_eq_top_of_hom arrow
        subst source
        have htarget := source_eq_top_of_hom f
        subst target
        ext x
        exact (sourceX_top_isEmpty.false x).elim }
  left_inv h := by
    apply functorHom_ext
    intro world arrow
    have hworld := source_eq_top_of_hom arrow
    subst world
    ext x
    exact (sourceX_top_isEmpty.false x).elim
  right_inv x := by cases x; rfl

/-- The concrete exponential-preservation endpoints are not equivalent. -/
theorem comparisonEndpoints_not_equivalent :
    IsEmpty (comparisonSource ≃ comparisonTarget) := by
  constructor
  intro comparison
  let impossible : Bool ≃ Unit := comparisonSourceEquivBool.symm.trans
    (comparison.trans comparisonTargetEquivUnit)
  have hcard := Fintype.card_congr impossible
  norm_num at hcard

/-- Semantic reindexing does not preserve the chosen exponential object. -/
theorem worldReindex_exponential_endpoints_not_iso :
    IsEmpty
      ((worldReindex missingTop).obj targetExponential ≅ sourceExponential) := by
  constructor
  intro comparison
  exact comparisonEndpoints_not_equivalent.false
    ((comparison.app sourceTop).toEquiv)

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.WorldReindexingExponentialCounterexample.worldReindex_exponential_endpoints_not_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms worldReindex_exponential_endpoints_not_iso

/-- info: 'MinervaOrder.WorldReindexingExponentialCounterexample.comparisonEndpoints_not_equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms comparisonEndpoints_not_equivalent

end

end WorldReindexingExponentialCounterexample

end MinervaOrder
