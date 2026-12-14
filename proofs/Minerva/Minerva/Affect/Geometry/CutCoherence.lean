import MinervaOrder.FutureEvidenceTope

/-!
A strict three-cell pilot: the two adjacent-swap pastings reversing three
phase cuts have the same boundary in the category of full algebras. Equality
proofs are proof-irrelevant here; retained history witnesses are not modeled.
-/

namespace Minerva.Affect.Geometry.CutCoherence

open CategoryTheory MinervaOrder.FutureEvidence

universe u
variable {C : Type u} [Category.{u} C] (X : Algebra C)

noncomputable def word (a b c : Tope C) : X ⟶ X :=
  a.cutHom X ≫ b.cutHom X ≫ c.cutHom X

theorem swapLeft (a b c : Tope C) : word X a b c = word X b a c := by
  unfold word
  rw [← Category.assoc, a.cutHom_comm b X, Category.assoc]

theorem swapRight (a b c : Tope C) : word X a b c = word X a c b := by
  unfold word
  rw [b.cutHom_comm c X]

/-- abc → bac → bca → cba. -/
def leftPasting (a b c : Tope C) : word X a b c = word X c b a :=
  (swapLeft X a b c).trans ((swapRight X b a c).trans (swapLeft X b c a))

/-- abc → acb → cab → cba. -/
def rightPasting (a b c : Tope C) : word X a b c = word X c b a :=
  (swapRight X a b c).trans ((swapLeft X a c b).trans (swapRight X c a b))

/-- The strict equality interpretation supplies a three-cell between the two pastings. -/
theorem threeCell (a b c : Tope C) : leftPasting X a b c = rightPasting X a b c := rfl

/-- Both paths compare full maps with the same intersection cut as normal form. -/
theorem word_intersection (a b c : Tope C) :
    word X a b c = (c.inter (b.inter a)).cutHom X := by
  unfold word
  rw [← Category.assoc, ← Tope.cutHom_inter, ← Tope.cutHom_inter]

theorem word_naturality {Y : Algebra C} (h : X ⟶ Y) (a b c : Tope C) :
    word X a b c ≫ h = h ≫ word Y a b c := by
  rw [word_intersection, word_intersection]
  ext w x
  exact Cut.hom h _ x

end Minerva.Affect.Geometry.CutCoherence

/-- info: 'Minerva.Affect.Geometry.CutCoherence.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.word

/-- info: 'Minerva.Affect.Geometry.CutCoherence.swapLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.swapLeft

/-- info: 'Minerva.Affect.Geometry.CutCoherence.swapRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.swapRight

/-- info: 'Minerva.Affect.Geometry.CutCoherence.leftPasting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.leftPasting

/-- info: 'Minerva.Affect.Geometry.CutCoherence.rightPasting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.rightPasting

/-- info: 'Minerva.Affect.Geometry.CutCoherence.threeCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.threeCell

/-- info: 'Minerva.Affect.Geometry.CutCoherence.word_intersection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.word_intersection

/-- info: 'Minerva.Affect.Geometry.CutCoherence.word_naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.Geometry.CutCoherence.word_naturality
