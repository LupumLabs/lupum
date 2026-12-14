import MinervaOrder.FutureEvidenceSpanMaps

/-! Returning an apex observation exposes witness distinctions erased by the original span. -/

namespace MinervaOrder.FutureEvidence.EnumerableSpan

open CategoryTheory Program

universe u

variable {C : Type u} [Category.{u} C] {A B O : C ⥤ Type u}

/-- A pure span retains its actual input as the witness. -/
def ofMap (f : A ⟶ B) : EnumerableSpan A B :=
  ⟨A, 𝟙 A, f, Enumeration.id A⟩

theorem den_ofMap (f : A ⟶ B) : (ofMap f).den = Program.pure f := by
  change (Enumeration.id A).search ⋆ Program.pure f = Program.pure f
  rw [Enumeration.id_search, Program.pure_star]
  rfl

/-- The input search is unchanged; the output reads the retained witness. -/
def withOutput (S : EnumerableSpan A B) (observation : S.apex ⟶ O) : EnumerableSpan A O :=
  ⟨S.apex, S.left, observation, S.enumeration⟩

/-- Endpoints alone do not supply the observation equation. -/
def Hom.withOutput {S T : EnumerableSpan A B} (f : S ⟶ T)
    (source : S.apex ⟶ O) (target : T.apex ⟶ O) (preserves : f.map ≫ target = source) :
    S.withOutput source ⟶ T.withOutput target :=
  ⟨f.map, f.left, preserves⟩

noncomputable def isoWithOutput {S T : EnumerableSpan A B} (e : S ≅ T)
    (source : S.apex ⟶ O) (target : T.apex ⟶ O) (preserves : e.hom.map ≫ target = source) :
    S.withOutput source ≅ T.withOutput target where
  hom := e.hom.withOutput source target preserves
  inv := e.inv.withOutput target source (by
    rw [← preserves, ← Category.assoc]
    have inverse := congrArg Hom.map e.inv_hom_id
    rw [comp_map, id_map] at inverse
    rw [inverse, Category.id_comp])
  hom_inv_id := by
    apply Hom.ext
    change e.hom.map ≫ e.inv.map = 𝟙 S.apex
    exact congrArg Hom.map e.hom_inv_id
  inv_hom_id := by
    apply Hom.ext
    change e.inv.map ≫ e.hom.map = 𝟙 T.apex
    exact congrArg Hom.map e.inv_hom_id

/-- Equality holds for every future component, including observations of internal witnesses. -/
theorem den_withOutput_iso {S T : EnumerableSpan A B} (e : S ≅ T)
    (source : S.apex ⟶ O) (target : T.apex ⟶ O) (preserves : e.hom.map ≫ target = source) :
    (S.withOutput source).den = (T.withOutput target).den :=
  iso_den (isoWithOutput e source target preserves)

variable {D E : C ⥤ Type u}

noncomputable def middleLeft (S : EnumerableSpan A B) (T : EnumerableSpan B D) (U : EnumerableSpan D E) :
    ((S.comp T).comp U).apex ⟶ T.apex :=
  purePullback.fst (S.comp T).right U.left ≫ purePullback.snd S.right T.left

noncomputable def middleRight (S : EnumerableSpan A B) (T : EnumerableSpan B D) (U : EnumerableSpan D E) :
    (S.comp (T.comp U)).apex ⟶ T.apex :=
  purePullback.snd S.right (T.comp U).left ≫ purePullback.fst T.right U.left

theorem associator_middle (S : EnumerableSpan A B) (T : EnumerableSpan B D)
    (U : EnumerableSpan D E) :
    (associator S T U).hom.map ≫ middleRight S T U = middleLeft S T U := rfl

/-- This also covers world-specific observations that are not natural maps. -/
theorem associator_middle_apply (S : EnumerableSpan A B) (T : EnumerableSpan B D)
    (U : EnumerableSpan D E) {c : C} {Value : Type*} (observe : T.apex.obj c → Value)
    (w : ((S.comp T).comp U).apex.obj c) :
    observe ((middleRight S T U).app c ((associator S T U).hom.map.app c w)) =
      observe ((middleLeft S T U).app c w) := rfl

end MinervaOrder.FutureEvidence.EnumerableSpan

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.ofMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.ofMap

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_ofMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_ofMap

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.withOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.withOutput

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Hom.withOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Hom.withOutput

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.isoWithOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.isoWithOutput

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_withOutput_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_withOutput_iso

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.middleLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.middleLeft

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.middleRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.middleRight

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.associator_middle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.associator_middle

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.associator_middle_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.associator_middle_apply
