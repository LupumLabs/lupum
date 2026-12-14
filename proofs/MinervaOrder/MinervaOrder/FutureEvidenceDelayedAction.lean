import MinervaOrder.FutureEvidenceFreeTransport

/-!
# Delayed evidence separates binary joins from the full action

A world-natural map between native behavior functors can preserve the empty
behavior, every binary union, and every singleton generator, and still fail the
multiplication law of the free algebra. This module carries the witness over the
two-world chain.

The value diagram is the constant singleton. At the first world a profile is one
of three: empty at both endpoints, empty now and a unit at the last world, or a
unit at both endpoints. At the last world a profile is empty or a unit. The
delayed map reports the last-world component at every endpoint, so it sends the
delayed profile to the present one and is the identity at the last world.

The outer profile `outer` has an empty current component and one delayed member,
the unit generator at the last world. Its join is the delayed profile. Moving the
delayed map through the outer profile first and joining afterwards keeps that
result, while joining first and then applying the delayed map produces the
present profile. The two differ at the current endpoint, so no algebra morphism
of the free algebra carries the delayed map.

This is the general-world companion of `FutureEvidenceFullActionPin`, where the
candidate map fails the bottom law at one world. Here bottom, binary unions,
world naturality, and the unit all hold, and the failure is the rest of the
action. Two worlds are needed: `admissible_of_bottom_union` proves that at one
world bottom and binary unions already give the whole action, because there a
profile is its current component.
-/

namespace MinervaOrder.FutureEvidence.DelayedAction

open CategoryTheory FreeTransport

/-- The constant singleton interface over the two-world chain. -/
abbrev unitValues : Fin 2 ⥤ Type := (Functor.const (Fin 2)).obj PUnit

/-- The profile that reports the same finite set at every endpoint. -/
def uniform {c : Fin 2} (X : Finset PUnit) : Behavior unitValues c where
  app _ := X
  transport := by
    intro d e f g b member
    exact member

/-- Evidence already held at the first world. -/
def present : Behavior unitValues 0 := uniform {PUnit.unit}

/-- Evidence promised at the last world only. -/
def delayedProfile : Behavior unitValues 0 where
  app {d} _ := if d = 1 then {PUnit.unit} else ∅
  transport := by
    intro d e f g b member
    by_cases hd : d = 1
    · subst hd
      have he : e = 1 := le_antisymm (Fin.le_last e) (leOfHom g)
      subst he
      rw [if_pos rfl] at member ⊢
      exact member
    · rw [if_neg hd] at member
      exact absurd member (Finset.notMem_empty b)

theorem present_current : present.app (𝟙 (0 : Fin 2)) = {PUnit.unit} := rfl

theorem delayedProfile_current : delayedProfile.app (𝟙 (0 : Fin 2)) = ∅ := by
  change (if (0 : Fin 2) = 1 then ({PUnit.unit} : Finset PUnit) else ∅) = ∅
  rw [if_neg (by decide)]

theorem delayedProfile_last : delayedProfile.app (toLast 0) = {PUnit.unit} := by
  change (if (1 : Fin 2) = 1 then ({PUnit.unit} : Finset PUnit) else ∅) = {PUnit.unit}
  rw [if_pos rfl]

/-- The two profiles differ at the current endpoint. -/
theorem present_ne_delayedProfile : present ≠ delayedProfile := by
  intro same
  have current : present.app (𝟙 (0 : Fin 2)) = delayedProfile.app (𝟙 (0 : Fin 2)) :=
    congrArg (fun R : Behavior unitValues 0 => R.app (𝟙 (0 : Fin 2))) same
  rw [present_current, delayedProfile_current] at current
  exact Finset.singleton_ne_empty _ current

/-- Report the last-world component at every endpoint. -/
def delayed : diagram unitValues ⟶ diagram unitValues where
  app c := ↾fun R => uniform (R.app (toLast c))
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro R
    apply Behavior.ext
    intro e g
    change R.app (f ≫ toLast d) = R.app (toLast c)
    exact congrArg (fun k : c ⟶ 1 => R.app k) (Subsingleton.elim _ _)

theorem delayed_component (c d : Fin 2) (R : Behavior unitValues c) (f : c ⟶ d) :
    (delayed.app c R).app f = R.app (toLast c) := rfl

/-- World naturality of the delayed map. -/
theorem delayed_restrict {c d : Fin 2} (f : c ⟶ d) (R : Behavior unitValues c) :
    delayed.app d (R.restrict f) = (delayed.app c R).restrict f :=
  delayed.naturality_apply f R

/-- The delayed map preserves the empty behavior at both worlds. -/
theorem delayed_empty : PreservesEmpty delayed := by
  intro c
  apply Behavior.ext
  intro d f
  rfl

/-- The delayed map preserves binary unions at both worlds. -/
theorem delayed_union : PreservesUnion delayed := by
  intro c R S
  apply Behavior.ext
  intro d f
  rfl

/-- The delayed map fixes every singleton generator. -/
theorem delayed_pure (c : Fin 2) (b : unitValues.obj c) :
    delayed.app c (Behavior.pure b) = Behavior.pure b := by
  apply Behavior.ext
  intro d f
  rfl

/-- Its restriction to the generators is the unit, so it has the identity body. -/
theorem delayed_unit : unit unitValues ≫ delayed = unit unitValues := by
  ext c b
  exact delayed_pure c b

theorem delayed_present : delayed.app 0 present = present := by
  apply Behavior.ext
  intro d f
  rfl

/-- The delayed profile is carried to the present one. -/
theorem delayed_delayedProfile : delayed.app 0 delayedProfile = present := by
  apply Behavior.ext
  intro d f
  change delayedProfile.app (toLast 0) = ({PUnit.unit} : Finset PUnit)
  exact delayedProfile_last

/-- At the last world the delayed map is the identity. -/
theorem delayed_last (R : Behavior unitValues 1) : delayed.app 1 R = R := by
  apply Behavior.ext
  intro d f
  have same : d = 1 := le_antisymm (Fin.le_last d) (leOfHom f)
  subst same
  change R.app (toLast 1) = R.app f
  exact congrArg (fun k : (1 : Fin 2) ⟶ 1 => R.app k) (Subsingleton.elim _ _)

/-- The current components of the two first-world arguments agree, the results differ. -/
theorem delayed_not_local : ¬ Local delayed := by
  intro endpoint
  have same := endpoint 0 delayedProfile Behavior.empty (by rw [delayedProfile_current]; rfl)
  rw [delayed_delayedProfile, delayed_empty 0, present_current] at same
  exact Finset.singleton_ne_empty _ same

/-- An outer profile with an empty current component and one delayed unit member. -/
def outer : Behavior (diagram unitValues) 0 where
  app {d} _ := if d = 1 then {(Behavior.pure PUnit.unit : (diagram unitValues).obj d)} else ∅
  transport := by
    intro d e f g b member
    by_cases hd : d = 1
    · subst hd
      have he : e = 1 := le_antisymm (Fin.le_last e) (leOfHom g)
      subst he
      rw [if_pos rfl] at member ⊢
      have value : b = (Behavior.pure PUnit.unit : (diagram unitValues).obj 1) :=
        Finset.mem_singleton.mp member
      subst value
      refine Finset.mem_singleton.mpr ?_
      apply Behavior.ext
      intro k h
      rfl
    · rw [if_neg hd] at member
      exact absurd member (Finset.notMem_empty b)

theorem outer_current : outer.app (𝟙 (0 : Fin 2)) = ∅ := by
  change (if (0 : Fin 2) = 1 then
    {(Behavior.pure PUnit.unit : (diagram unitValues).obj 0)} else ∅) = ∅
  rw [if_neg (by decide)]

theorem outer_last :
    outer.app (toLast 0) = {(Behavior.pure PUnit.unit : (diagram unitValues).obj 1)} := by
  change (if (1 : Fin 2) = 1 then
      {(Behavior.pure PUnit.unit : (diagram unitValues).obj 1)} else ∅) =
    {(Behavior.pure PUnit.unit : (diagram unitValues).obj 1)}
  rw [if_pos rfl]

private theorem mem_join {c d : Fin 2} (R : Behavior (diagram unitValues) c) (f : c ⟶ d)
    (b : unitValues.obj d) : b ∈ R.join.app f ↔ ∃ r ∈ R.app f, b ∈ r.app (𝟙 d) := by
  simp [Behavior.join]

private theorem mem_map {c d : Fin 2} (R : Behavior (diagram unitValues) c)
    (θ : diagram unitValues ⟶ diagram unitValues) (f : c ⟶ d)
    (r : (diagram unitValues).obj d) :
    r ∈ (R.map θ).app f ↔ ∃ s ∈ R.app f, θ.app d s = r := by
  simp [Behavior.map]

theorem outer_join_current : outer.join.app (𝟙 (0 : Fin 2)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro b member
  obtain ⟨r, hr, -⟩ := (mem_join outer (𝟙 (0 : Fin 2)) b).mp member
  rw [outer_current] at hr
  exact absurd hr (Finset.notMem_empty r)

theorem outer_join_last :
    outer.join.app (toLast 0) = ({PUnit.unit} : Finset (unitValues.obj 1)) := by
  apply Finset.ext
  intro b
  rw [mem_join outer (toLast 0) b, outer_last]
  constructor
  · intro _
    exact Finset.mem_singleton_self b
  · intro _
    exact ⟨(Behavior.pure PUnit.unit : (diagram unitValues).obj 1),
      Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

/-- Joining first and then applying the delayed map gives the present profile. -/
theorem delayed_join_outer :
    (delayed.app 0 outer.join).app (𝟙 (0 : Fin 2)) = ({PUnit.unit} : Finset (unitValues.obj 1)) := by
  rw [delayed_component]
  exact outer_join_last

/-- Applying the delayed map first and joining afterwards keeps the delayed profile. -/
theorem map_delayed_join_outer :
    ((outer.map delayed).join).app (𝟙 (0 : Fin 2)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro b member
  obtain ⟨r, hr, -⟩ := (mem_join (outer.map delayed) (𝟙 (0 : Fin 2)) b).mp member
  obtain ⟨s, hs, -⟩ := (mem_map outer delayed (𝟙 (0 : Fin 2)) r).mp hr
  rw [outer_current] at hs
  exact absurd hs (Finset.notMem_empty s)

/-- The multiplication law of the free algebra fails at the outer profile. -/
theorem delayed_multiplication_fails :
    delayed.app 0 outer.join ≠ (outer.map delayed).join := by
  intro same
  have current : (delayed.app 0 outer.join).app (𝟙 (0 : Fin 2)) =
      ((outer.map delayed).join).app (𝟙 (0 : Fin 2)) :=
    congrArg (fun R : Behavior unitValues 0 => R.app (𝟙 (0 : Fin 2))) same
  rw [delayed_join_outer, map_delayed_join_outer] at current
  exact Finset.singleton_ne_empty _ current

theorem delayed_not_freeAlgebraMap : ¬ FreeAlgebraMap delayed := by
  intro law
  have step : ((outer.map delayed).join : Behavior unitValues 0) =
      delayed.app 0 outer.join :=
    congrArg (fun α : diagram (diagram unitValues) ⟶ diagram unitValues => α.app 0 outer) law
  exact delayed_multiplication_fails step.symm

theorem delayed_not_admissible : ¬ Admissible delayed :=
  fun adm => delayed_not_freeAlgebraMap ((admissible_iff_freeAlgebraMap delayed).mp adm)

/-- The delayed map is not the algebraic extension of its own generators. -/
theorem delayed_ne_kleisli (g : unitValues ⟶ diagram unitValues) :
    delayed ≠ Safety.kleisli g :=
  fun same => delayed_not_admissible (by rw [same]; exact kleisli_admissible g)

/-- It differs from the identity, which has the same generators. -/
theorem delayed_ne_identity : delayed ≠ 𝟙 (diagram unitValues) := by
  intro same
  have current : (delayed.app 0 delayedProfile).app (𝟙 (0 : Fin 2)) =
      delayedProfile.app (𝟙 (0 : Fin 2)) := by
    rw [same]
    rfl
  rw [delayed_delayedProfile, present_current, delayedProfile_current] at current
  exact Finset.singleton_ne_empty _ current

/-- No algebra morphism of the free native algebra carries the delayed map. Bottom, binary
unions, world naturality, and the unit are all in force. -/
theorem delayed_not_hom :
    ¬ ∃ φ : monad.free.obj unitValues ⟶ monad.free.obj unitValues, φ.f = delayed := by
  rintro ⟨φ, same⟩
  refine delayed_not_freeAlgebraMap ?_
  have law : FreeAlgebraMap φ.f := φ.h
  rwa [same] at law

section OneWorld

/-- One world with only its identity arrow. -/
abbrev Point := Discrete PUnit

variable {A D : Point ⥤ Type}

/-- At one world a profile is its current component. -/
theorem behavior_eq_of_current {c : Point} {R S : Behavior A c}
    (same : R.app (𝟙 c) = S.app (𝟙 c)) : R = S := by
  apply Behavior.ext
  intro d f
  obtain rfl : c = d := IsDiscrete.eq_of_hom f
  rw [Subsingleton.elim f (𝟙 c)]
  exact same

/-- At one world the bottom law and binary unions are already the whole action, which is why
the delayed witness needs two worlds. -/
theorem admissible_of_bottom_union (H : diagram A ⟶ diagram D)
    (bottom : PreservesEmpty H) (joins : PreservesUnion H) : Admissible H :=
  ⟨bottom, joins, fun c _ _ same =>
    congrArg (fun T => (H.app c T).app (𝟙 c)) (behavior_eq_of_current same)⟩

theorem freeAlgebraMap_of_bottom_union (H : diagram A ⟶ diagram D)
    (bottom : PreservesEmpty H) (joins : PreservesUnion H) : FreeAlgebraMap H :=
  (admissible_iff_freeAlgebraMap H).mp (admissible_of_bottom_union H bottom joins)

/-- At one world such a map is carried by an algebra morphism of the free algebra. -/
theorem exists_hom_of_bottom_union (H : diagram A ⟶ diagram D)
    (bottom : PreservesEmpty H) (joins : PreservesUnion H) :
    ∃ φ : monad.free.obj A ⟶ monad.free.obj D, φ.f = H :=
  ⟨(Algebra.homEquiv A (monad.free.obj D)).symm (unit A ≫ H),
    (eq_kleisli_of_admissible H (admissible_of_bottom_union H bottom joins)).symm⟩

end OneWorld

end MinervaOrder.FutureEvidence.DelayedAction


/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.unitValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.unitValues

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.uniform

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.present

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayedProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayedProfile

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.present_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.present_current

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayedProfile_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayedProfile_current

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayedProfile_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayedProfile_last

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.present_ne_delayedProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.present_ne_delayedProfile

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_component

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_restrict

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_empty

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_union

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_pure

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_unit

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_present' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_present

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_delayedProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_delayedProfile

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_last

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_not_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_not_local

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.outer

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.outer_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.outer_current

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.outer_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.outer_last

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.outer_join_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.outer_join_current

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.outer_join_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.outer_join_last

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_join_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_join_outer

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.map_delayed_join_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.map_delayed_join_outer

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_multiplication_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_multiplication_fails

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_not_freeAlgebraMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_not_freeAlgebraMap

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_not_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_not_admissible

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_ne_kleisli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_ne_kleisli

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_ne_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_ne_identity

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.delayed_not_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.delayed_not_hom

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.Point' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.Point

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.behavior_eq_of_current' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.behavior_eq_of_current

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.admissible_of_bottom_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.admissible_of_bottom_union

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.freeAlgebraMap_of_bottom_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.freeAlgebraMap_of_bottom_union

/-- info: 'MinervaOrder.FutureEvidence.DelayedAction.exists_hom_of_bottom_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedAction.exists_hom_of_bottom_union
