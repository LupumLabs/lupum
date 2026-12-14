import Minerva.Affect.Geometry.Gluing

/-! Boundary cases and genuine overlap for the full-algebra gluing interface. -/

namespace Minerva.Affect.Geometry

open CategoryTheory MinervaOrder.FutureEvidence AlgebraOrder

universe u
variable {C : Type u} [Category.{u} C]

namespace Compatible
variable (T U : Tope C) (X : Algebra C)

theorem disjoint_roundtrip (disjoint : T.inter U = Tope.bot C) {c : C}
    (x : (T.determined X).carrier.obj c) (y : (U.determined X).carrier.obj c) :
    (gluingIso T U X).hom.f.app c ((gluingIso T U X).inv.f.app c
      (ofDisjoint T U X disjoint x y)) = ofDisjoint T U X disjoint x y :=
  restrict_glue T U X _

theorem glue_top {c : C} (p : Compatible (Tope.top C) U X c) : p.glue.1 = p.left := by
  have h := p.agree
  change cut X (U.cosieve c) p.left = cut X (Cosieve.top c) p.right at h
  rw [Cut.top] at h
  change join X p.left p.right = p.left
  rw [← h, join_comm]
  exact Cut.le_self X _ _

theorem glue_bottom {c : C} (p : Compatible (Tope.bot C) U X c) : p.glue.1 = p.right := by
  have h := p.left_fixed
  change cut X (Cosieve.bot c) p.left = p.left at h
  rw [Cut.bot] at h
  change join X p.left p.right = p.right
  rw [← h, bottom_join]

theorem both_bottom {c : C} (p : Compatible (Tope.bot C) (Tope.bot C) X c) :
    p.glue.1 = Algebra.bottom X c := by
  rw [glue_bottom]
  exact p.right_fixed.symm.trans (Cut.bot X p.right)

end Compatible

namespace GluingExamples

abbrev World := Bool × Bool
local instance : Category World := Preorder.smallCategory World
abbrev Values : World ⥤ Type := (Functor.const World).obj PUnit
noncomputable def source : Algebra World := monad.free.obj Values

def leftPhase : Tope World := Tope.after (true, false)
def rightPhase : Tope World := Tope.after (false, true)

noncomputable def whole : Behavior Values (false, false) := Behavior.pure PUnit.unit

noncomputable def overlapPair : Compatible leftPhase rightPhase source (false, false) where
  left := cut source (leftPhase.cosieve _) whole
  right := cut source (rightPhase.cosieve _) whole
  left_fixed := Cut.idem _ _ _
  right_fixed := Cut.idem _ _ _
  agree := congrArg (fun k : source ⟶ source => k.f.app (false, false) whole)
    (leftPhase.cutHom_comm rightPhase source)

private theorem member_cut (T : Tope World) {d : World} (f : @Quiver.Hom World instCategoryWorld.toCategoryStruct.toQuiver (false, false) d) :
    (PUnit.unit : Values.obj d) ∈ (cut source (T.cosieve _) whole).app f ↔ T.holds d := by
  change PUnit.unit ∈ (cut (monad.free.obj Values) (T.cosieve _)
    (Behavior.pure (PUnit.unit : Values.obj (false, false)))).app f ↔ T.holds d
  rw [Cut.free]
  exact (Behavior.mem_mask whole (T.cosieve (false, false)) f (PUnit.unit : Values.obj d)).trans
    ⟨And.left, fun h => ⟨h, (Behavior.pure_app_mem (B := Values) (PUnit.unit : Values.obj (false, false)) f
      (PUnit.unit : Values.obj d)).mpr rfl⟩⟩

theorem overlap_nonempty :
    PUnit.unit ∈ overlapPair.left.app (homOfLE (show (false, false) ≤ (true, true) by decide)) ∧
    PUnit.unit ∈ overlapPair.right.app (homOfLE (show (false, false) ≤ (true, true) by decide)) := by
  constructor
  · exact (member_cut leftPhase _).mpr ⟨homOfLE (by decide)⟩
  · exact (member_cut rightPhase _).mpr ⟨homOfLE (by decide)⟩

theorem exclusive_regions :
    PUnit.unit ∈ overlapPair.left.app (homOfLE (show (false, false) ≤ (true, false) by decide)) ∧
    PUnit.unit ∉ overlapPair.right.app (homOfLE (show (false, false) ≤ (true, false) by decide)) ∧
    PUnit.unit ∈ overlapPair.right.app (homOfLE (show (false, false) ≤ (false, true) by decide)) ∧
    PUnit.unit ∉ overlapPair.left.app (homOfLE (show (false, false) ≤ (false, true) by decide)) := by
  refine ⟨(member_cut leftPhase _).mpr ⟨homOfLE (show (true, false) ≤ (true, false) by decide)⟩, ?_,
    (member_cut rightPhase _).mpr ⟨homOfLE (show (false, true) ≤ (false, true) by decide)⟩, ?_⟩
  · intro h
    obtain ⟨f⟩ := (member_cut rightPhase _).mp h
    exact (by decide : ¬ (false, true) ≤ (true, false)) (leOfHom f)
  · intro h
    obtain ⟨f⟩ := (member_cut leftPhase _).mp h
    exact (by decide : ¬ (true, false) ≤ (false, true)) (leOfHom f)

theorem overlapping_roundtrip :
    (Compatible.gluingIso leftPhase rightPhase source).hom.f.app _
      ((Compatible.gluingIso leftPhase rightPhase source).inv.f.app _ overlapPair) = overlapPair :=
  Compatible.restrict_glue _ _ _ _

end GluingExamples
end Minerva.Affect.Geometry

/-- info: 'Minerva.Affect.Geometry.Compatible.disjoint_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.disjoint_roundtrip

/-- info: 'Minerva.Affect.Geometry.Compatible.glue_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.glue_top

/-- info: 'Minerva.Affect.Geometry.Compatible.glue_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.glue_bottom

/-- info: 'Minerva.Affect.Geometry.Compatible.both_bottom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.Compatible.both_bottom

/-- info: 'Minerva.Affect.Geometry.GluingExamples.World' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.World

/-- info: 'Minerva.Affect.Geometry.GluingExamples.Values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.Values

/-- info: 'Minerva.Affect.Geometry.GluingExamples.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.source

/-- info: 'Minerva.Affect.Geometry.GluingExamples.leftPhase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.leftPhase

/-- info: 'Minerva.Affect.Geometry.GluingExamples.rightPhase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.rightPhase

/-- info: 'Minerva.Affect.Geometry.GluingExamples.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.whole

/-- info: 'Minerva.Affect.Geometry.GluingExamples.overlapPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.overlapPair

/-- info: 'Minerva.Affect.Geometry.GluingExamples.overlap_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.overlap_nonempty

/-- info: 'Minerva.Affect.Geometry.GluingExamples.exclusive_regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.exclusive_regions

/-- info: 'Minerva.Affect.Geometry.GluingExamples.overlapping_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.GluingExamples.overlapping_roundtrip
