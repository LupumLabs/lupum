import Minerva.Experiments.FutureEvidence.ProfileExtension
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.Perm.Basic

/-! Distinct one-world extensions and the swapping pointed-action obstruction. -/

namespace Minerva.Experiments.FutureEvidence.ProfileExtensionExamples

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension

private noncomputable def pointedValue {C : Type} [Category C] (X : C ⥤ Type)
    (point : ∀ c, X.obj c) {c : C} (R : ProfilePartialElements.ThinProfile X c) : X.obj c :=
  if inhabited : (R.1.app (𝟙 c)).Nonempty then inhabited.choose else point c

private theorem pointedValue_member {C : Type} [Category C] (X : C ⥤ Type)
    (point : ∀ c, X.obj c) {c : C} (R : ProfilePartialElements.ThinProfile X c) {a : X.obj c}
    (member : a ∈ R.1.app (𝟙 c)) : pointedValue X point R = a := by
  unfold pointedValue
  let inhabited : (R.1.app (𝟙 c)).Nonempty := ⟨a, member⟩
  rw [dif_pos inhabited]
  exact Finset.card_le_one.mp (R.2 c (𝟙 c)) _ inhabited.choose_spec a member

private theorem pointedValue_pure {C : Type} [Category C] (X : C ⥤ Type)
    (point : ∀ c, X.obj c) {c : C} (a : X.obj c) :
    pointedValue X point (ProfilePartialElements.pure a) = a :=
  pointedValue_member X point _ (Behavior.mem_pure_current a)

private theorem pointedValue_empty {C : Type} [Category C] (X : C ⥤ Type)
    (point : ∀ c, X.obj c) (c : C) :
    pointedValue X point (⟨Behavior.empty, Behavior.empty_sub⟩ :
      ProfilePartialElements.ThinProfile X c) = point c := by
  simp [pointedValue, Behavior.empty]

private theorem groupoid_thin_cases {C : Type} [Category C] [IsGroupoid C] {X : C ⥤ Type}
    {c : C} (R : ProfilePartialElements.ThinProfile X c) :
    R.1 = Behavior.empty ∨ ∃ a, R = ProfilePartialElements.pure a := by
  by_cases inhabited : (R.1.app (𝟙 c)).Nonempty
  · obtain ⟨a, member⟩ := inhabited
    exact Or.inr ⟨a, Subtype.ext (Behavior.eq_pure_of_sub R.2 member)⟩
  · left
    have generated := CurrentGenerated.currentGenerated_of_isGroupoid R.1
    change R.1 = FreeTransport.generated (R.1.app (𝟙 c)) at generated
    rw [Finset.not_nonempty_iff_eq_empty.mp inhabited, FreeTransport.generated_empty] at generated
    exact generated

private noncomputable def pointedMap {C : Type} [Category C] [IsGroupoid C]
    (X : C ⥤ Type) (point : ∀ c, X.obj c)
    (natural : ∀ {c d} (f : c ⟶ d), X.map f (point c) = point d) :
    ProfilePartialElements.diagram X ⟶ X where
  app c := ↾fun R : ProfilePartialElements.ThinProfile X c => pointedValue X point R
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro R
    simp only [CategoryTheory.comp_apply, TypeCat.ofHom_apply]
    rcases groupoid_thin_cases R with empty | ⟨a, rfl⟩
    · have same : R = ⟨Behavior.empty, Behavior.empty_sub⟩ := Subtype.ext empty
      subst R
      change pointedValue X point ⟨Behavior.empty, _⟩ = X.map f _
      rw [pointedValue_empty, pointedValue_empty, natural]
    · have same : (ProfilePartialElements.diagram X).map f (ProfilePartialElements.pure a) =
          ProfilePartialElements.pure (X.map f a) :=
        Subtype.ext (Behavior.restrict_pure a f)
      change pointedValue X point ((ProfilePartialElements.diagram X).map f
        (ProfilePartialElements.pure a)) = X.map f (pointedValue X point _)
      rw [same, pointedValue_pure, pointedValue_pure]

private noncomputable def pointedAlgebra {C : Type} [Category C] [IsGroupoid C]
    (X : C ⥤ Type) (point : ∀ c, X.obj c)
    (natural : ∀ {c d} (f : c ⟶ d), X.map f (point c) = point d) : ThinAlgebra C where
  A := X
  a := pointedMap X point natural
  unit := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    exact pointedValue_pure X point
  assoc := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro Z
    change pointedValue X point (ProfilePartialElements.join Z) =
      pointedValue X point ((ProfilePartialElements.map (pointedMap X point natural)).app c Z)
    rcases groupoid_thin_cases Z with empty | ⟨R, rfl⟩
    · have same : Z = ⟨Behavior.empty, Behavior.empty_sub⟩ := Subtype.ext empty
      subst Z
      rfl
    · have left := congrArg
        (fun q : ProfilePartialElements.ThinProfile X c => pointedValue X point q)
        (ProfilePartialElements.join_pure (show ProfilePartialElements.ThinProfile X c from R))
      have same : (ProfilePartialElements.map (pointedMap X point natural)).app c
          (ProfilePartialElements.pure R) =
          ProfilePartialElements.pure (pointedValue X point R) :=
        Subtype.ext (Behavior.map_pure (pointedMap X point natural) R)
      exact left.trans ((congrArg
        (fun q : ProfilePartialElements.ThinProfile X c => pointedValue X point q) same).trans
          (pointedValue_pure X point _)).symm

private def reverseRank (x : Fin 3) : Fin 3 := if x = 1 then 2 else if x = 2 then 1 else 0

private theorem reverseRank_involutive (x : Fin 3) : reverseRank (reverseRank x) = x := by
  fin_cases x <;> decide

private abbrev reverseOrder : SemilatticeSup (Fin 3) where
  le x y := reverseRank x ≤ reverseRank y
  lt x y := reverseRank x < reverseRank y
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm x y first last :=
    (Function.LeftInverse.injective reverseRank_involutive) (le_antisymm first last)
  sup x y := reverseRank (max (reverseRank x) (reverseRank y))
  le_sup_left x y := by rw [reverseRank_involutive]; exact le_max_left _ _
  le_sup_right x y := by rw [reverseRank_involutive]; exact le_max_right _ _
  sup_le x y z first last := by
    rw [reverseRank_involutive]
    exact max_le first last

private theorem reverse_bottom (x : Fin 3) : reverseOrder.le 0 x := by
  change reverseRank 0 ≤ reverseRank x
  fin_cases x <;> decide

noncomputable abbrev ordinary : Algebra (Fin 1) := (LateWorld.ofOrderTop (Fin 1)).aggregate (Fin 3)

noncomputable abbrev reversed : Algebra (Fin 1) := by
  letI := reverseOrder
  letI : LE (Fin 3) := reverseOrder.toLE
  letI : Bot (Fin 3) := ⟨0⟩
  letI : OrderBot (Fin 3) := ⟨reverse_bottom⟩
  exact (LateWorld.ofOrderTop (Fin 1)).aggregate (Fin 3)

private theorem single_thin_cases {c : Fin 1}
    (R : ProfilePartialElements.ThinProfile ordinary.A c) :
    R.1 = Behavior.empty ∨ ∃ a, R = ProfilePartialElements.pure a := by
  by_cases inhabited : (R.1.app (𝟙 c)).Nonempty
  · obtain ⟨a, member⟩ := inhabited
    exact Or.inr ⟨a, Subtype.ext (Behavior.eq_pure_of_sub R.2 member)⟩
  · left
    apply Behavior.ext_mem
    intro d f a
    have same : d = c := Subsingleton.elim _ _
    subst d
    have arrow : f = 𝟙 c := Subsingleton.elim _ _
    subst f
    exact ⟨fun member => (inhabited ⟨a, member⟩).elim,
      fun member => (Finset.notMem_empty a member).elim⟩

noncomputable def reversedExtension : Extension (restrict ordinary) where
  action := reversed.a
  unit := reversed.unit
  assoc := reversed.assoc
  thin := by
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro R
    change reversed.a.app c R.1 = ordinary.a.app c R.1
    rcases single_thin_cases R with empty | ⟨a, rfl⟩
    · rw [empty]
      rfl
    · exact (Algebra.action_pure reversed c a).trans (Algebra.action_pure ordinary c a).symm

theorem ordinary_binary :
    ordinary.a.app 0 ((Behavior.pure (1 : Fin 3)).union (Behavior.pure (2 : Fin 3))) = (2 : Fin 3) := by
  exact (LateWorld.ofOrderTop (Fin 1)).aggregate_join (Fin 3) 1 2

theorem reversed_binary :
    reversed.a.app 0 ((Behavior.pure (1 : Fin 3)).union (Behavior.pure (2 : Fin 3))) = (1 : Fin 3) := by
  letI := reverseOrder
  letI : LE (Fin 3) := reverseOrder.toLE
  letI : Bot (Fin 3) := ⟨0⟩
  letI : OrderBot (Fin 3) := ⟨reverse_bottom⟩
  exact (LateWorld.ofOrderTop (Fin 1)).aggregate_join (Fin 3) 1 2

theorem distinct_extensions : Extension.ofAlgebra ordinary ≠ reversedExtension := by
  intro same
  let R : Behavior ordinary.A (0 : Fin 1) :=
    (Behavior.pure (1 : Fin 3)).union (Behavior.pure (2 : Fin 3))
  have equal := congrArg (fun E : Extension (restrict ordinary) => E.action.app 0 R) same
  change ordinary.a.app 0 R = reversed.a.app 0 R at equal
  dsimp only [R] at equal
  have impossible : (2 : Fin 3) = 1 := ordinary_binary.symm.trans (equal.trans reversed_binary)
  exact (by decide : (2 : Fin 3) ≠ 1) impossible

abbrev SwapWorld := SingleObj (Equiv.Perm Bool)

def swappingValues : SwapWorld ⥤ Type where
  obj _ := Option Bool
  map g := ↾Option.map (Equiv.toFun (show Equiv.Perm Bool from g))
  map_id _ := by ext x; cases x <;> rfl
  map_comp _ _ := by ext x; cases x <;> rfl

noncomputable def swappingThin : ThinAlgebra SwapWorld :=
  pointedAlgebra swappingValues (fun _ => none) (fun _ => rfl)

theorem swapping_no_extension : ¬ Nonempty (Extension swappingThin) := by
  rintro ⟨E⟩
  let c : SwapWorld := SingleObj.star _
  let flip : c ⟶ c := Equiv.swap false true
  let z := AlgebraOrder.join (c := c) E.algebra (some false) (some true)
  have fixed : swappingValues.map flip z = z := by
    change E.algebra.A.map flip (AlgebraOrder.join E.algebra (some false) (some true)) = _
    rw [AlgebraOrder.map_join]
    change AlgebraOrder.join E.algebra (some true) (some false) = _
    exact AlgebraOrder.join_comm E.algebra _ _
  have zero : z = none := by
    cases same : z with
    | none => rfl
    | some b =>
      rw [same] at fixed
      cases b <;> cases fixed
  have bottom : Algebra.bottom E.algebra c = none := by
    exact (E.thin_action c ⟨Behavior.empty, Behavior.empty_sub⟩).trans
      (pointedValue_empty swappingValues (fun _ => none) c)
  have below : AlgebraOrder.Le E.algebra (some false) (Algebra.bottom E.algebra c) := by
    rw [bottom, ← zero]
    exact AlgebraOrder.le_join_left E.algebra _ _
  have impossible := AlgebraOrder.Le.antisymm below (AlgebraOrder.bottom_le E.algebra (some false))
  rw [bottom] at impossible
  cases impossible

end Minerva.Experiments.FutureEvidence.ProfileExtensionExamples

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.ordinary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.reversed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.reversed

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.reversedExtension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.reversedExtension

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.ordinary_binary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.ordinary_binary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.reversed_binary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.reversed_binary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.distinct_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.distinct_extensions

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.SwapWorld' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.SwapWorld

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.swappingValues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.swappingValues

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.swappingThin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.swappingThin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.swapping_no_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionExamples.swapping_no_extension
