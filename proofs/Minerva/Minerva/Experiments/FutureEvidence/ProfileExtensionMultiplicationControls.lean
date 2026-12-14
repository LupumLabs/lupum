import Minerva.Experiments.FutureEvidence.ProfileExtensionControls

/-! A natural thin-preserving finite evaluator that fails endpoint-current multiplication. -/

namespace Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls

open CategoryTheory
open MinervaOrder.FutureEvidence
open ProfileExtension FiniteProfileExtension ProfileExtensionControls

def betaLift (a : Fin 4) : Fin 4 := if a = 0 then 0 else if a = 1 then 3 else 2

noncomputable def beta {c : Loop} (R : Behavior values c) : Fin 4 :=
  foldPair chain c betaLift (R.app (𝟙 c)) (R.app (0 : c ⟶ c))

private instance : Fintype (Finset (Fin 4)) where
  elems := Finset.univ.powerset
  complete _ := Finset.mem_powerset.mpr (Finset.subset_univ _)

private theorem beta_natural_table : ∀ F G : Finset (Fin 4),
    F.image collapse ⊆ G → G.image collapse ⊆ G →
      collapse (foldPair chain root betaLift F G) = foldPair chain root betaLift G G := by
  decide

private theorem beta_thin_table : ∀ F G : Finset (Fin 4),
    F.card ≤ 1 → G.card ≤ 1 → F.image collapse ⊆ G → G.image collapse ⊆ G →
      foldPair chain root betaLift F G =
        foldPair chain root (leastLift (0 : root ⟶ root)) F G := by
  decide

theorem beta_empty (c : Loop) : beta (Behavior.empty : Behavior values c) = (0 : Fin 4) := by
  simp only [beta, Behavior.empty, foldPair, Joins.finiteSup_empty]
  rfl

theorem beta_pure {c : Loop} (a : Fin 4) : beta (Behavior.pure (B := values) (c := c) a) = a := by
  change max (({a} : Finset (Fin 4)).sup id) (({collapse a} : Finset (Fin 4)).sup betaLift) = a
  rw [Finset.sup_singleton, Finset.sup_singleton]
  fin_cases a <;> decide

theorem beta_natural {c d : Loop} (f : c ⟶ d) (R : Behavior values c) :
    values.map f (beta R) = beta (R.restrict f) := by
  have same : d = c := Subsingleton.elim _ _
  subst d
  cases f with
  | none => exact beta_natural_table _ _ (profile_images R).1 (profile_images R).2
  | some u =>
    cases u
    change beta R = beta (R.restrict (𝟙 c))
    rw [R.restrict_id]

noncomputable def betaMap : diagram values ⟶ values where
  app c := ↾fun R : Behavior values c => beta R
  naturality c d f := by
    apply ConcreteCategory.hom_ext
    intro R
    simp only [CategoryTheory.comp_apply, TypeCat.ofHom_apply]
    exact (beta_natural f R).symm

theorem beta_union {c : Loop} (R Q : Behavior values c) :
    beta (R.union Q) = max (beta R) (beta Q) := by
  have component (f : c ⟶ c) : (R.union Q).app f = R.app f ∪ Q.app f := by
    ext a
    rw [Finset.mem_union]
    exact CurrentGenerated.mem_union_iff R Q f a
  unfold beta
  rw [component, component]
  change max (((R.app (𝟙 c)) ∪ Q.app (𝟙 c)).sup id)
      (((R.app (0 : c ⟶ c)) ∪ Q.app (0 : c ⟶ c)).sup betaLift) =
    max (max ((R.app (𝟙 c)).sup id) ((R.app (0 : c ⟶ c)).sup betaLift))
      (max ((Q.app (𝟙 c)).sup id) ((Q.app (0 : c ⟶ c)).sup betaLift))
  rw [Finset.sup_union, Finset.sup_union]
  exact sup_sup_sup_comm _ _ _ _

theorem beta_agrees_thin {c : Loop} (R : ProfilePartialElements.ThinProfile values c) :
    beta R.1 = thin.a.app c R := by
  have same : beta R.1 = stage R.1 := by
    rw [stage, principalSum_pair]
    exact beta_thin_table _ _ (R.2 c (𝟙 c)) (R.2 c (0 : c ⟶ c))
      (profile_images R.1).1 (profile_images R.1).2
  exact same.trans (stage_agrees_thin R)

theorem beta_thin : ProfilePartialElements.inclusion values ≫ betaMap = thin.a := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  exact beta_agrees_thin

private theorem zero_principal_mem {B : Loop ⥤ Type} {c : Loop} (x y : B.obj c) :
    y ∈ (Behavior.principal (0 : c ⟶ c) x).app (0 : c ⟶ c) ↔
      y = x ∨ y = B.map (0 : c ⟶ c) x := by
  rw [Behavior.mem_principal]
  constructor
  · rintro ⟨g, _, same⟩
    cases g with
    | none => exact Or.inr same.symm
    | some u =>
      cases u
      exact Or.inl (same.symm.trans (B.map_id_apply c x))
  · intro either
    rcases either with same | same
    · subst y
      exact ⟨𝟙 c, Category.comp_id _, B.map_id_apply c x⟩
    · subst y
      exact ⟨0, rfl, rfl⟩

private theorem zero_principal_current {B : Loop ⥤ Type} {c : Loop} (x : B.obj c) :
    (Behavior.principal (0 : c ⟶ c) x).app (𝟙 c) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y member
  obtain ⟨g, impossible, _⟩ := (Behavior.mem_principal _ _ _ _).mp member
  cases g <;> cases impossible

noncomputable def binaryProfile : Behavior values root :=
  (Behavior.pure (1 : Fin 4)).union (Behavior.pure (2 : Fin 4))

theorem binary_current : binaryProfile.app (𝟙 root) = ({1, 2} : Finset (Fin 4)) := by
  unfold binaryProfile
  ext a
  rw [CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, Behavior.pure_app_mem]
  change (a = (1 : Fin 4) ∨ a = 2) ↔ a ∈ ({1, 2} : Finset (Fin 4))
  simp

theorem binary_future : binaryProfile.app (0 : root ⟶ root) = ({0, 3} : Finset (Fin 4)) := by
  unfold binaryProfile
  ext a
  rw [CurrentGenerated.mem_union_iff, Behavior.pure_app_mem, Behavior.pure_app_mem]
  change (a = (0 : Fin 4) ∨ a = 3) ↔ a ∈ ({0, 3} : Finset (Fin 4))
  simp

theorem beta_binary : beta binaryProfile = (2 : Fin 4) := by
  rw [beta, binary_current, binary_future]
  decide

noncomputable def delayedOuter : Behavior (diagram values) root :=
  Behavior.principal (0 : root ⟶ root) binaryProfile

theorem flatten_components :
    delayedOuter.join.app (𝟙 root) = ∅ ∧
      delayedOuter.join.app (0 : root ⟶ root) = Finset.univ := by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a member
    obtain ⟨R, source, _⟩ := (CurrentGenerated.mem_join_iff delayedOuter (𝟙 root) a).mp member
    have empty : delayedOuter.app (𝟙 root) = ∅ :=
      zero_principal_current (B := diagram values) (c := root) binaryProfile
    rw [empty] at source
    exact Finset.notMem_empty R source
  · apply Finset.eq_univ_of_forall
    intro a
    fin_cases a
    · apply (CurrentGenerated.mem_join_iff delayedOuter (0 : root ⟶ root) _).mpr
      refine ⟨binaryProfile.restrict (0 : root ⟶ root),
        (zero_principal_mem (B := diagram values) binaryProfile _).mpr (Or.inr rfl), ?_⟩
      change (0 : Fin 4) ∈ binaryProfile.app (0 : root ⟶ root)
      rw [binary_future]
      decide
    · apply (CurrentGenerated.mem_join_iff delayedOuter (0 : root ⟶ root) _).mpr
      refine ⟨binaryProfile,
        (zero_principal_mem (B := diagram values) binaryProfile _).mpr (Or.inl rfl), ?_⟩
      rw [binary_current]
      decide
    · apply (CurrentGenerated.mem_join_iff delayedOuter (0 : root ⟶ root) _).mpr
      refine ⟨binaryProfile,
        (zero_principal_mem (B := diagram values) binaryProfile _).mpr (Or.inl rfl), ?_⟩
      rw [binary_current]
      decide
    · apply (CurrentGenerated.mem_join_iff delayedOuter (0 : root ⟶ root) _).mpr
      refine ⟨binaryProfile.restrict (0 : root ⟶ root),
        (zero_principal_mem (B := diagram values) binaryProfile _).mpr (Or.inr rfl), ?_⟩
      change (3 : Fin 4) ∈ binaryProfile.app (0 : root ⟶ root)
      rw [binary_future]
      decide

theorem beta_flatten : beta delayedOuter.join = (3 : Fin 4) := by
  rw [beta, flatten_components.1, flatten_components.2]
  decide

theorem beta_image : beta (delayedOuter.map betaMap) = (2 : Fin 4) := by
  have mapped : delayedOuter.map betaMap = Behavior.principal (0 : root ⟶ root) (beta binaryProfile) :=
    Behavior.principal_map betaMap (0 : root ⟶ root) binaryProfile
  rw [mapped, beta_binary]
  have future : (Behavior.principal (B := values) (0 : root ⟶ root) (2 : Fin 4)).app
      (0 : root ⟶ root) = ({2, 3} : Finset (Fin 4)) := by
    ext a
    rw [zero_principal_mem]
    change (a = (2 : Fin 4) ∨ a = 3) ↔ a ∈ ({2, 3} : Finset (Fin 4))
    simp
  rw [beta, zero_principal_current, future]
  decide

theorem beta_unit : MinervaOrder.FutureEvidence.unit values ≫ betaMap = 𝟙 values := by
  apply NatTrans.ext
  funext c
  apply ConcreteCategory.hom_ext
  exact beta_pure

/-- The two evaluations are t and b under the unchanged endpoint-current multiplication. -/
theorem beta_not_associative :
    multiplication values ≫ betaMap ≠ MinervaOrder.FutureEvidence.map betaMap ≫ betaMap := by
  intro law
  have equal := congrArg (fun θ => θ.app root delayedOuter) law
  change beta delayedOuter.join = beta (delayedOuter.map betaMap) at equal
  have impossible : (3 : Fin 4) = 2 := beta_flatten.symm.trans (equal.trans beta_image)
  exact (by decide : (3 : Fin 4) ≠ 2) impossible

end Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.betaLift' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.betaLift

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_empty

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_pure

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.betaMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.betaMap

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_union

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_agrees_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_agrees_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_thin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_thin

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.binaryProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.binaryProfile

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.binary_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.binary_current

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.binary_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.binary_future

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_binary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_binary

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.delayedOuter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.delayedOuter

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.flatten_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.flatten_components

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_flatten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_flatten

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_image

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_unit

/-- info: 'Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_not_associative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ProfileExtensionMultiplicationControls.beta_not_associative
