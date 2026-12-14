/-
Uniform exponential obstruction for inadmissible world reindexing.

A missing target world determines a representable probe and a calibration
diagram that agree after reindexing. Their exponential objects do not: at the
empty source world, the two fibers are equivalent to `Bool` and `Unit`.
-/
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import MinervaOrder.WorldReindexingCategory

namespace MinervaOrder

namespace WorldReindexingExponentialNecessity

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalClosed
open WorldReindexingCategory

noncomputable section

universe u

variable {α β : Type u}
variable [Preorder α] [Preorder β] [Finite α] [Finite β]

section Calibration

private abbrev Two : Type u := ULift.{u} Bool
private abbrev One : Type u := ULift.{u} Unit

/-- The representable probe at the missing target world. -/
def targetX (f : α →o β) (missing : WorldReindexing.MissingWorldWitness f) :
    WorldDiagram β :=
  coyoneda.obj (Opposite.op missing.target)

/-- A Boolean fiber at `selected` and the representable fiber elsewhere. -/
private abbrev CalibrationFiber (selected world : WorldReindexing.World β) :
    Type u :=
  (PLift (world = selected) × Two) ⊕
    (PLift (world ≠ selected) × (selected ⟶ world))

private def calibrationMap (selected : WorldReindexing.World β)
    {source target : WorldReindexing.World β}
    (arrow : source ⟶ target) :
    CalibrationFiber selected source ⟶ CalibrationFiber selected target :=
  ↾fun value ↦ by
    classical
    rcases value with ⟨hsource, value⟩ | ⟨hsource, represented⟩
    · by_cases htarget : target = selected
      · exact Sum.inl ⟨⟨htarget⟩, value⟩
      · exact Sum.inr
          ⟨⟨htarget⟩,
            homOfLE ((le_of_eq hsource.down.symm).trans arrow.le)⟩
    · by_cases htarget : target = selected
      · exact (hsource.down (le_antisymm
          (arrow.le.trans (le_of_eq htarget)) represented.le)).elim
      · exact Sum.inr ⟨⟨htarget⟩, represented ≫ arrow⟩

private theorem calibrationFiber_subsingleton
    {selected world : WorldReindexing.World β} (hworld : world ≠ selected) :
    Subsingleton (CalibrationFiber selected world) := by
  constructor
  intro left right
  rcases left with ⟨hleft, _⟩ | ⟨_, left⟩
  · exact (hworld hleft.down).elim
  rcases right with ⟨hright, _⟩ | ⟨_, right⟩
  · exact (hworld hright.down).elim
  exact congrArg Sum.inr
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim left right))

private def selectedFiberEquivTwo (selected : WorldReindexing.World β) :
    CalibrationFiber selected selected ≃ Two where
  toFun value := by
    rcases value with ⟨_, value⟩ | ⟨h, _⟩
    · exact value
    · exact (h.down rfl).elim
  invFun value := Sum.inl ⟨⟨rfl⟩, value⟩
  left_inv value := by
    rcases value with ⟨h, value⟩ | ⟨h, _⟩
    · exact congrArg Sum.inl
        (Prod.ext (Subsingleton.elim _ _) rfl)
    · exact (h.down rfl).elim
  right_inv _ := rfl

private noncomputable def calibrationValue
    (selected : WorldReindexing.World β) (value : Two)
    {world : WorldReindexing.World β} (represented : selected ⟶ world) :
    CalibrationFiber selected world := by
  classical
  by_cases hworld : world = selected
  · exact Sum.inl ⟨⟨hworld⟩, value⟩
  · exact Sum.inr ⟨⟨hworld⟩, represented⟩

private theorem calibrationValue_selected
    (selected : WorldReindexing.World β) (value : Two) :
    calibrationValue selected value (𝟙 selected) =
      (selectedFiberEquivTwo selected).symm value := by
  simp [calibrationValue, selectedFiberEquivTwo]

private theorem calibrationMap_value
    (selected : WorldReindexing.World β) (value : Two)
    {source target : WorldReindexing.World β} (arrow : source ⟶ target)
    (represented : selected ⟶ source) :
    calibrationMap selected arrow (calibrationValue selected value represented) =
      calibrationValue selected value (represented ≫ arrow) := by
  by_cases htarget : target = selected
  · have hsource : source = selected :=
      le_antisymm
        (arrow.le.trans (le_of_eq htarget)) represented.le
    subst source
    subst target
    simp [calibrationMap, calibrationValue]
  · letI := calibrationFiber_subsingleton htarget
    exact Subsingleton.elim _ _

/-- The calibration target is Boolean exactly at the missing world and
subterminal everywhere else in its upper cone. -/
def targetY (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) : WorldDiagram β := by
  exact
    { obj := CalibrationFiber missing.target
      map := calibrationMap missing.target
      map_id := fun world ↦ by
        by_cases hworld : world = missing.target
        · subst world
          ext value
          rcases value with ⟨_, value⟩ | ⟨h, _⟩
          · simp [calibrationMap]
          · exact (h.down rfl).elim
        · letI := calibrationFiber_subsingleton hworld
          ext value
          exact Subsingleton.elim _ _
      map_comp := fun {source middle target} first second ↦ by
        by_cases htarget : target = missing.target
        · subst target
          ext value
          rcases value with ⟨hsource, value⟩ | ⟨hsource, represented⟩
          · have hmiddle : middle = missing.target :=
              le_antisymm second.le
                ((le_of_eq hsource.down.symm).trans first.le)
            have hsource' := hsource.down
            subst source
            subst middle
            simp [calibrationMap]
          · exact (hsource.down (le_antisymm
              ((first.le.trans second.le)) represented.le)).elim
        · letI := calibrationFiber_subsingleton htarget
          ext value
          exact Subsingleton.elim _ _ }

/-- The calibration map from the representable probe into the target. -/
private noncomputable def calibrationNat (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) (value : Two) :
    targetX f missing ⟶ targetY f missing where
  app world := ↾fun represented ↦
    calibrationValue missing.target value represented
  naturality source target arrow := by
    ext represented
    exact (calibrationMap_value missing.target value arrow represented).symm

/-- The representable probe after semantic reindexing. -/
abbrev sourceX (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    WorldDiagram α :=
  (worldReindex f).obj (targetX f missing)

/-- The calibration target after semantic reindexing. -/
abbrev sourceY (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    WorldDiagram α :=
  (worldReindex f).obj (targetY f missing)

/-- The chosen target exponential and its explicit universal property. -/
def targetExponential (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    WorldDiagram β :=
  (FunctorToTypes.rightAdj.{0} (targetX f missing)).obj (targetY f missing)

/-- The chosen source exponential and its explicit universal property. -/
def sourceExponential (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    WorldDiagram α :=
  (FunctorToTypes.rightAdj.{0} (sourceX f missing)).obj (sourceY f missing)

def targetExponentialAdjunction (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    MonoidalCategory.tensorLeft (targetX f missing) ⊣
      FunctorToTypes.rightAdj.{0} (targetX f missing) :=
  FunctorToTypes.adj.{0} (targetX f missing)

def sourceExponentialAdjunction (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    MonoidalCategory.tensorLeft (sourceX f missing) ⊣
      FunctorToTypes.rightAdj.{0} (sourceX f missing) :=
  FunctorToTypes.adj.{0} (sourceX f missing)

/-- The source fiber obtained by forming the target exponential first. -/
abbrev comparisonSource (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    Type u :=
  ((worldReindex f).obj (targetExponential f missing)).obj ⊥

/-- The source fiber obtained by reindexing before forming the exponential. -/
abbrev comparisonTarget (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    Type u :=
  (sourceExponential f missing).obj ⊥

private def baseToMissing (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    WorldReindexing.worldMap f (⊥ : WorldReindexing.World α) ⟶
      missing.target :=
  homOfLE (by rw [WorldReindexing.worldMap_bot]; exact bot_le)

/-- Forming the target exponential before reindexing retains the Boolean at
the missing world. -/
noncomputable def comparisonSourceEquivTwo (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    comparisonSource f missing ≃ Two where
  toFun transformation :=
    selectedFiberEquivTwo missing.target
      (transformation.app missing.target (baseToMissing f missing)
        (𝟙 missing.target))
  invFun value := HomObj.ofNatTrans (calibrationNat f missing value)
  left_inv transformation := by
    apply functorHom_ext
    intro world arrow
    ext represented
    by_cases hworld : world = missing.target
    · subst world
      have harrow : arrow = baseToMissing f missing :=
        Subsingleton.elim _ _
      change missing.target ⟶ missing.target at represented
      have hrepresented : represented = 𝟙 missing.target :=
        Subsingleton.elim _ _
      subst arrow
      subst represented
      dsimp [HomObj.ofNatTrans, calibrationNat]
      rw [calibrationValue_selected]
      exact (selectedFiberEquivTwo missing.target).left_inv _
    · exact (calibrationFiber_subsingleton hworld).elim _ _
  right_inv value := by
    dsimp [HomObj.ofNatTrans, calibrationNat]
    simp [calibrationValue, selectedFiberEquivTwo]

private theorem sourceY_obj_subsingleton (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f)
    (source : WorldReindexing.World α) :
    Subsingleton ((sourceY f missing).obj source) := by
  change Subsingleton
    (CalibrationFiber missing.target (WorldReindexing.worldMap f source))
  exact calibrationFiber_subsingleton
    (Ne.symm (missing.target_ne_image source))

/-- Reindexing first makes the calibration probe and target pointwise
subterminal, so their exponential has one element at the empty world. -/
noncomputable def comparisonTargetEquivOne (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    comparisonTarget f missing ≃ One where
  toFun _ := ⟨()⟩
  invFun _ := HomObj.ofNatTrans
    ((worldReindex f).map (calibrationNat f missing ⟨false⟩))
  left_inv transformation := by
    apply functorHom_ext
    intro world arrow
    ext represented
    exact (sourceY_obj_subsingleton f missing world).elim _ _
  right_inv _ := rfl

/-- The two exponential-preservation fibers are not equivalent. -/
theorem comparisonEndpoints_not_equivalent (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    IsEmpty (comparisonSource f missing ≃ comparisonTarget f missing) := by
  constructor
  intro comparison
  let impossible : Bool ≃ Unit :=
    Equiv.ulift.{u, 0}.symm |>.trans
      (comparisonSourceEquivTwo f missing).symm |>.trans
      comparison |>.trans
      (comparisonTargetEquivOne f missing) |>.trans
      Equiv.ulift.{u, 0}
  have hcard := Fintype.card_congr impossible
  norm_num at hcard

/-- Every missing target world prevents semantic reindexing from preserving
the corresponding exponential object. -/
theorem worldReindex_exponential_endpoints_not_iso (f : α →o β)
    (missing : WorldReindexing.MissingWorldWitness f) :
    IsEmpty
      ((worldReindex f).obj (targetExponential f missing) ≅
        sourceExponential f missing) := by
  constructor
  intro comparison
  exact (comparisonEndpoints_not_equivalent f missing).false
    ((comparison.app ⊥).toEquiv)

/-- Every inadmissible outcome map has a finite exponential-preservation
counterexample. -/
theorem not_essentiallySurjective_exponential_counterexample
    (f : α →o β) (h : ¬ WorldReindexing.EssentiallySurjective f) :
    ∃ missing : WorldReindexing.MissingWorldWitness f,
      IsEmpty
        ((worldReindex f).obj (targetExponential f missing) ≅
          sourceExponential f missing) := by
  obtain ⟨missing⟩ :=
    (WorldReindexing.nonempty_missingWorldWitness_iff f).mpr h
  exact ⟨missing, worldReindex_exponential_endpoints_not_iso f missing⟩

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.WorldReindexingExponentialNecessity.not_essentiallySurjective_exponential_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms not_essentiallySurjective_exponential_counterexample

/-- info: 'MinervaOrder.WorldReindexingExponentialNecessity.comparisonEndpoints_not_equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms comparisonEndpoints_not_equivalent

/-- info: 'MinervaOrder.WorldReindexingExponentialNecessity.worldReindex_exponential_endpoints_not_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms worldReindex_exponential_endpoints_not_iso

end Calibration

end


end WorldReindexingExponentialNecessity

end MinervaOrder
