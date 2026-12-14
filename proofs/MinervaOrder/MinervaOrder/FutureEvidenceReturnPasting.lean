import MinervaOrder.FutureEvidenceSpanPasting
import MinervaOrder.FutureEvidenceReturnAdmission

/-!
The exact-return construction factors through its retained seed, free embedding,
and profile projection. Reassociation preserves that seed before projection.
-/

namespace MinervaOrder.FutureEvidence.ReturnAdmission.Pasting

open CategoryTheory FunctorToTypesSlice EnumerableSpan

universe u

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

def seedSpan := ofMap (seeds A)

noncomputable def freeSpan := ofMap (totalNatTrans (unit (family A)))

noncomputable def projectionSpan := ofMap (totalProjection (motive A).A)

noncomputable def chain : Chain A (diagram A) :=
  .cons (seedSpan A) (.cons (freeSpan A) (.cons (projectionSpan A) (.nil _)))

noncomputable def left : EnumerableSpan.Pasting (chain A) :=
  .comp (.comp (.atom (seedSpan A)) (.atom (freeSpan A))) (.atom (projectionSpan A))

noncomputable def right : EnumerableSpan.Pasting (chain A) :=
  .comp (front := .cons (seedSpan A) (.nil _))
    (back := .cons (freeSpan A) (.cons (projectionSpan A) (.nil _)))
    (.atom (seedSpan A)) (.comp (.atom (freeSpan A)) (.atom (projectionSpan A)))

/-- The source value constructs the whole pasted witness; no branch choice is supplied. -/
noncomputable def witness {c : C} (a : A.obj c) : (left A).span.apex.obj c :=
  ⟨(⟨(a, (seeds A).app c a), rfl⟩, (generators A).app c a), rfl⟩

noncomputable def retained : (right A).span.apex ⟶ totalFunctor (family A) :=
  middleRight (seedSpan A) (freeSpan A) (projectionSpan A)

/-- The shared middle witness contains the exact source value and its singleton equation. -/
theorem reassociate_retained {c : C} (a : A.obj c) :
    (retained A).app c (((left A).reassociate (right A)).hom.map.app c (witness A a)) =
      (seeds A).app c a := rfl

theorem reassociate_observe {c : C} {Value : Type*} (observe : A.obj c → Value) (a : A.obj c) :
    observe ((retained A).app c
      (((left A).reassociate (right A)).hom.map.app c (witness A a))).2.val = observe a := rfl

/-- The next stage is the existing admitted return section on this exact value. -/
theorem reassociate_section {c : C} (a : A.obj c) :
    (freeSpan A).right.app c ((retained A).app c
      (((left A).reassociate (right A)).hom.map.app c (witness A a))) =
      (fullSection A).val.f.app c (Behavior.pure a) := by
  rw [section_pure]
  rfl

end MinervaOrder.FutureEvidence.ReturnAdmission.Pasting

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.seedSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.seedSpan

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.freeSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.freeSpan

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.projectionSpan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.projectionSpan

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.chain

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.left

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.right

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.witness

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.retained

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.reassociate_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.reassociate_retained

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.reassociate_observe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.reassociate_observe

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.reassociate_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.Pasting.reassociate_section
