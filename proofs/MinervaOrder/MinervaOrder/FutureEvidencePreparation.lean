import MinervaOrder.FutureEvidenceFreeTransport
import MinervaOrder.InertPreparation

/-!
# Current preparation on complete native behaviors

The positive comparison holds at every chosen cut of arbitrary native tails.
Observable empty rejection fails union preservation already on immediate units.
-/

namespace MinervaOrder.FutureEvidence.Preparation

open CategoryTheory InertPreparation

universe u v

variable {C : Type u} [Category.{u} C] {B : C ⥤ Type u} {c : C} {O : Type v}

theorem native_fusion (Z : Behavior (diagram B) c) (reject : O) (body : B.obj c → Set O) :
    materialize (Z.join.app (𝟙 c)) reject body =
      planned (Z.app (𝟙 c)) (fun R => R.app (𝟙 c)) reject (fun x => body x.2) := by
  classical
  exact flat_fusion _ _ _ _

/-- This endpoint observation is not asserted to be a natural transformation. -/
noncomputable def current (R : Behavior B c) : Set (Option (B.obj c)) :=
  commit (R.app (𝟙 c)) (fun a => {a})

theorem current_empty : current (Behavior.empty : Behavior B c) = {none} := by
  simp [current, commit, Behavior.empty, materialize_empty]

theorem current_pure (a : B.obj c) : current (Behavior.pure a) = {some a} := by
  classical
  ext o
  simp [current, commit, mem_materialize, Behavior.pure]

theorem empty_union (R : Behavior B c) : Behavior.empty.union R = R := by
  classical
  apply Behavior.ext
  intro d f
  exact Finset.empty_union _

theorem current_not_union (a : B.obj c) :
    current (Behavior.empty.union (Behavior.pure a)) ≠
      current (Behavior.empty : Behavior B c) ∪ current (Behavior.pure a) := by
  rw [empty_union, current_empty, current_pure]
  intro equal
  have : (none : Option (B.obj c)) ∈ ({some a} : Set _) := by
    rw [equal]
    exact Or.inl rfl
  simp at this

/-- A full nested tail with one empty inner branch and one successful inner branch. -/
noncomputable def mixed (a : B.obj c) : Behavior (diagram B) c :=
  (Behavior.pure Behavior.empty).union (Behavior.pure (Behavior.pure a))

theorem mixed_join (a : B.obj c) : (mixed a).join = Behavior.pure a := by
  classical
  apply Behavior.ext
  intro d f
  change (({(Behavior.empty : Behavior B c).restrict f} ∪ {(Behavior.pure a).restrict f}) :
    Finset (Behavior B d)).biUnion
    (fun R => R.app (𝟙 d)) = {B.map f a}
  simp [Behavior.restrict, Behavior.empty, Behavior.pure]

open scoped Classical in
theorem mixed_current (a : B.obj c) :
    (mixed a).app (𝟙 c) = {(Behavior.empty : Behavior B c), Behavior.pure a} := by
  classical
  have same (R : Behavior B c) : R.restrict (𝟙 c) = R := by
    apply Behavior.ext
    intro d f
    simp [Behavior.restrict]
  change (({(Behavior.empty : Behavior B c).restrict (𝟙 c)} ∪
    {(Behavior.pure a).restrict (𝟙 c)}) : Finset (Behavior B c)) = _
  rw [same, same]
  exact Finset.singleton_union (Behavior.empty : Behavior B c) {Behavior.pure a}

theorem mixed_flat (a : B.obj c) : current (mixed a).join = {some a} := by
  rw [mixed_join, current_pure]

theorem mixed_sequential (a : B.obj c) :
    materialize ((mixed a).app (𝟙 c)) none current = {none, some a} := by
  classical
  rw [mixed_current]
  change materialize ({Behavior.empty, Behavior.pure a} : Finset (Behavior B c))
    none current = {none, some a}
  ext o
  simp [mem_materialize, current_empty, current_pure]

theorem mixed_obstruction (a : B.obj c) :
    current (mixed a).join ⊂ materialize ((mixed a).app (𝟙 c)) none current := by
  rw [mixed_flat, mixed_sequential]
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro o member
    exact Or.inr member
  · intro equal
    have : (none : Option (B.obj c)) ∈ ({some a} : Set _) := by
      rw [equal]
      exact Or.inl rfl
    simp at this

/-- Making semantic zero a successful rejection witness cannot be a free-algebra map. -/
theorem rejection_not_admissible {D : C ⥤ Type u} (H : diagram B ⟶ diagram D)
    (reject : D.obj c) (totalizes : H.app c Behavior.empty = Behavior.pure reject) :
    ¬FreeTransport.Admissible H := by
  intro adm
  exact Safety.empty_ne_pure reject ((adm.empty c).symm.trans totalizes)

theorem rejection_not_freeAlgebraMap {D : C ⥤ Type u} (H : diagram B ⟶ diagram D)
    (reject : D.obj c) (totalizes : H.app c Behavior.empty = Behavior.pure reject) :
    ¬FreeTransport.FreeAlgebraMap H := by
  intro law
  exact rejection_not_admissible H reject totalizes
    ((FreeTransport.admissible_iff_freeAlgebraMap H).mpr law)

end MinervaOrder.FutureEvidence.Preparation

/-- info: 'MinervaOrder.FutureEvidence.Preparation.native_fusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.native_fusion

/-- info: 'MinervaOrder.FutureEvidence.Preparation.current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.current

/-- info: 'MinervaOrder.FutureEvidence.Preparation.current_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.current_empty

/-- info: 'MinervaOrder.FutureEvidence.Preparation.current_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.current_pure

/-- info: 'MinervaOrder.FutureEvidence.Preparation.empty_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.empty_union

/-- info: 'MinervaOrder.FutureEvidence.Preparation.current_not_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.current_not_union

/-- info: 'MinervaOrder.FutureEvidence.Preparation.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.mixed

/-- info: 'MinervaOrder.FutureEvidence.Preparation.mixed_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.mixed_join

/-- info: 'MinervaOrder.FutureEvidence.Preparation.mixed_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.mixed_current

/-- info: 'MinervaOrder.FutureEvidence.Preparation.mixed_flat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.mixed_flat

/-- info: 'MinervaOrder.FutureEvidence.Preparation.mixed_sequential' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.mixed_sequential

/-- info: 'MinervaOrder.FutureEvidence.Preparation.mixed_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.mixed_obstruction

/-- info: 'MinervaOrder.FutureEvidence.Preparation.rejection_not_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.rejection_not_admissible

/-- info: 'MinervaOrder.FutureEvidence.Preparation.rejection_not_freeAlgebraMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Preparation.rejection_not_freeAlgebraMap
