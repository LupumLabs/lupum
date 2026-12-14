import MinervaOrder.FutureEvidenceTrajectory
import MinervaOrder.FutureEvidenceTransparentCore

/-!
# Selection across an index map

Selecting after an index map admits every payload whose index has the same
image. Selecting before it admits only the original trajectory. The two
actions agree exactly when the family is transparent for the map's fibres.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C] {D E : C ⥤ Type u}
  (θ : D ⟶ E) {B : E.Elements ⥤ Type u}

set_option backward.isDefEq.respectTransparency false in
theorem mem_extend_select (x : D.Elements)
    (R : Behavior (totalFunctor (reindex θ B)) x.1)
    {y : E.Elements} (f : (CategoryOfElements.map θ).obj x ⟶ y) (p : B.obj y) :
    p ∈ ((selectProfile x R).extendContext θ).app f ↔
      ∃ w ∈ R.app f.1, w.1 = D.map f.1 x.2 ∧
        (extensionMap θ B).app y.1 w = ⟨y.2, p⟩ := by
  classical
  change p ∈ ((selectProfile x R).app (ContextLift.arrow θ f)).image
    (B.map (ContextLift.endpointIso θ f).hom) ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, member, rfl⟩
    refine ⟨⟨D.map f.1 x.2, q⟩, (mem_selectProfile x R _ q).mp member, rfl, ?_⟩
    have moved := total_map_mk (B := B) (ContextLift.endpointIso θ f).hom q
    change (totalFunctor B).map (𝟙 y.1) _ = _ at moved
    rw [(totalFunctor B).map_id_apply] at moved
    exact moved
  · rintro ⟨⟨a, q⟩, member, sameIndex, same⟩
    change a = D.map f.1 x.2 at sameIndex
    subst a
    refine ⟨q, (mem_selectProfile x R _ q).mpr member, ?_⟩
    have moved := total_map_mk (B := B) (ContextLift.endpointIso θ f).hom q
    change (totalFunctor B).map (𝟙 y.1) _ = _ at moved
    rw [(totalFunctor B).map_id_apply] at moved
    exact (Sigma.mk.inj (moved.symm.trans same)).2.eq

set_option backward.isDefEq.respectTransparency false in
theorem extend_select_included (x : D.Elements)
    (R : Behavior (totalFunctor (reindex θ B)) x.1) :
    Behavior.Included ((selectProfile x R).extendContext θ)
      (selectProfile ((CategoryOfElements.map θ).obj x) (R.map (extensionMap θ B))) := by
  intro y f p member
  obtain ⟨w, member, _, same⟩ := (mem_extend_select θ x R f p).mp member
  exact (mem_selectProfile _ _ f p).mpr ((Behavior.mem_map _ R f.1 _).mpr ⟨w, member, same⟩)

set_option backward.isDefEq.respectTransparency false in
theorem extend_select_union (x : D.Elements)
    (R S : Behavior (totalFunctor (reindex θ B)) x.1) :
    (selectProfile x (R.union S)).extendContext θ =
      ((selectProfile x R).extendContext θ).union ((selectProfile x S).extendContext θ) := by
  apply Behavior.ext_mem
  intro y f p
  rw [mem_extend_select, CurrentGenerated.mem_union_iff]
  simp only [mem_extend_select, CurrentGenerated.mem_union_iff]
  constructor
  · rintro ⟨w, left | right, rest⟩
    · exact Or.inl ⟨w, left, rest⟩
    · exact Or.inr ⟨w, right, rest⟩
  · rintro (⟨w, member, rest⟩ | ⟨w, member, rest⟩)
    · exact ⟨w, Or.inl member, rest⟩
    · exact ⟨w, Or.inr member, rest⟩

set_option backward.isDefEq.respectTransparency false in
theorem select_mapped_union (x : D.Elements)
    (R S : Behavior (totalFunctor (reindex θ B)) x.1) :
    selectProfile ((CategoryOfElements.map θ).obj x) ((R.union S).map (extensionMap θ B)) =
      (selectProfile ((CategoryOfElements.map θ).obj x) (R.map (extensionMap θ B))).union
        (selectProfile ((CategoryOfElements.map θ).obj x) (S.map (extensionMap θ B))) := by
  rw [Behavior.map_union]
  apply Behavior.ext_mem
  intro y f p
  rw [mem_selectProfile, CurrentGenerated.mem_union_iff, CurrentGenerated.mem_union_iff,
    mem_selectProfile, mem_selectProfile]

set_option backward.isDefEq.respectTransparency false in
theorem selection_action_of_transparent (K : Algebra E.Elements)
    (transparent : Transparent K (fiberFunctor (Over.mk θ))) (x : D.Elements)
    (R : Behavior (totalFunctor (reindex θ K.A)) x.1) :
    K.a.app _ (selectProfile ((CategoryOfElements.map θ).obj x) (R.map (extensionMap θ K.A))) =
      K.a.app _ ((selectProfile x R).extendContext θ) := by
  apply AlgebraOrder.Le.antisymm
  · apply AlgebraOrder.action_least
    intro y f p member
    obtain ⟨w, hw, same⟩ := (Behavior.mem_map _ R f.1 _).mp
      ((mem_selectProfile _ _ f p).mp member)
    let h : (fiberFunctor (Over.mk θ)).obj y := ⟨w.1, congrArg Sigma.fst same⟩
    let h' : (fiberFunctor (Over.mk θ)).obj y :=
      ⟨D.map f.1 x.2, (θ.naturality_apply f.1 x.2).trans f.property⟩
    rw [← transparent y h h' p]
    apply (Cut.le_iff K (merge _ h h') p _).mpr
    intro z g merged
    have indices : D.map g.1 w.1 = D.map g.1 (D.map f.1 x.2) :=
      congrArg Subtype.val merged
    have moved := R.transport f.1 g.1 hw
    have mapped : (extensionMap θ K.A).app z.1
        ((totalFunctor (reindex θ K.A)).map g.1 w) = ⟨z.2, K.A.map g p⟩ := by
      rw [(extensionMap θ K.A).naturality_apply, same]
      exact total_map_mk g p
    have selected : K.A.map g p ∈ ((selectProfile x R).extendContext θ).app (f ≫ g) :=
      (mem_extend_select θ x R (f ≫ g) _).mpr
        ⟨_, moved, indices.trans (D.map_comp_apply f.1 g.1 x.2).symm, mapped⟩
    have bound := AlgebraOrder.action_upper_bound K ((selectProfile x R).extendContext θ)
      (f ≫ g) _ selected
    simpa only [K.A.map_comp_apply] using bound
  · exact AlgebraOrder.action_mono K (extend_select_included θ x R)

set_option backward.isDefEq.respectTransparency false in
/-- Selection along another history masks a singleton by the merging cosieve. -/
theorem extend_select_pure (x : D.Elements)
    (w : (totalFunctor (reindex θ B)).obj x.1)
    (p : B.obj ((CategoryOfElements.map θ).obj x))
    (same : (extensionMap θ B).app x.1 w = ⟨θ.app x.1 x.2, p⟩) :
    (selectProfile x (Behavior.pure w)).extendContext θ =
      (Behavior.pure p).mask
        (merge (fiberFunctor (Over.mk θ)) ⟨w.1, congrArg Sigma.fst same⟩ ⟨x.2, rfl⟩) := by
  apply Behavior.ext_mem
  intro y f q
  rw [mem_extend_select, Behavior.mem_mask, Behavior.pure_app_mem]
  constructor
  · rintro ⟨v, member, index, mapped⟩
    rw [Behavior.pure_app_mem] at member
    subst v
    refine ⟨Subtype.ext index, ?_⟩
    have moved := (extensionMap θ B).naturality_apply f.1 w
    have moved' := moved.trans ((congrArg ((totalFunctor B).map f.1) same).trans (total_map_mk f p))
    exact (Sigma.mk.inj (mapped.symm.trans moved')).2.eq
  · rintro ⟨merged, rfl⟩
    refine ⟨(totalFunctor (reindex θ B)).map f.1 w,
      (Behavior.pure_app_mem w f.1 _).mpr rfl, congrArg Subtype.val merged, ?_⟩
    exact ((extensionMap θ B).naturality_apply f.1 w).trans
      ((congrArg ((totalFunctor B).map f.1) same).trans (total_map_mk f p))

set_option backward.isDefEq.respectTransparency false in
theorem select_mapped_pure (x : D.Elements)
    (w : (totalFunctor (reindex θ B)).obj x.1)
    (p : B.obj ((CategoryOfElements.map θ).obj x))
    (same : (extensionMap θ B).app x.1 w = ⟨θ.app x.1 x.2, p⟩) :
    selectProfile ((CategoryOfElements.map θ).obj x)
      ((Behavior.pure w).map (extensionMap θ B)) = Behavior.pure p := by
  rw [Behavior.map_pure, same]
  exact (congrArg (selectProfile _) (tag_pure p).symm).trans (selectProfile_tag (Behavior.pure p))

set_option backward.isDefEq.respectTransparency false in
theorem selection_action_iff_transparent (K : Algebra E.Elements) :
    (∀ (x : D.Elements) (R : Behavior (totalFunctor (reindex θ K.A)) x.1),
      K.a.app _ (selectProfile ((CategoryOfElements.map θ).obj x) (R.map (extensionMap θ K.A))) =
        K.a.app _ ((selectProfile x R).extendContext θ)) ↔
      Transparent K (fiberFunctor (Over.mk θ)) := by
  refine ⟨?_, fun transparent => selection_action_of_transparent θ K transparent⟩
  rintro law ⟨c, e⟩ ⟨a, ha⟩ ⟨b, hb⟩ p
  change D.obj c at a b
  change θ.app c a = e at ha
  change θ.app c b = e at hb
  change K.A.obj ⟨c, e⟩ at p
  cases hb
  let q : K.A.obj ⟨c, θ.app c a⟩ := ha.symm ▸ p
  let w : (totalFunctor (reindex θ K.A)).obj c := ⟨a, q⟩
  have same : (extensionMap θ K.A).app c w = ⟨θ.app c b, p⟩ := by
    apply Sigma.ext ha
    change q ≍ p
    exact eqRec_heq (φ := fun e => K.A.obj ⟨c, e⟩) ha.symm p
  have selected := law ⟨c, b⟩ (Behavior.pure w)
  rw [select_mapped_pure θ ⟨c, b⟩ w p same,
    extend_select_pure θ ⟨c, b⟩ w p same, Algebra.action_pure] at selected
  exact selected.symm

theorem transparent_fibres_of_injective (K : Algebra E.Elements)
    (injective : ∀ c, Function.Injective (θ.app c)) :
    Transparent K (fiberFunctor (Over.mk θ)) := by
  intro y h h' p
  have same : h = h' := Subtype.ext (injective y.1 (h.property.trans h'.property.symm))
  subst h'
  exact MergeCut.self K _ h p

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.mem_extend_select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.mem_extend_select

/-- info: 'MinervaOrder.FutureEvidence.extend_select_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.extend_select_included

/-- info: 'MinervaOrder.FutureEvidence.extend_select_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.extend_select_union

/-- info: 'MinervaOrder.FutureEvidence.select_mapped_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.select_mapped_union

/-- info: 'MinervaOrder.FutureEvidence.selection_action_of_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selection_action_of_transparent

/-- info: 'MinervaOrder.FutureEvidence.extend_select_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.extend_select_pure

/-- info: 'MinervaOrder.FutureEvidence.select_mapped_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.select_mapped_pure

/-- info: 'MinervaOrder.FutureEvidence.selection_action_iff_transparent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.selection_action_iff_transparent

/-- info: 'MinervaOrder.FutureEvidence.transparent_fibres_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.transparent_fibres_of_injective
