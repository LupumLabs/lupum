import MinervaOrder.FutureEvidenceDelayedBirth
import MinervaOrder.FutureEvidenceOrdinaryAgreement

/-!
# The delayed unit law over dependent extension

Let a point `x` of the extension context carry a delayed singleton: its profile is
`delayed fe v` for an epimorphism `fe` out of its world. The world arrow lifts to an arrow of
points (`elementsLift`), and the lift is again an epimorphism, because arrows out of a point are
arrows out of its world (`elementsLift_epi`). At the birth point, the target of the lift, the
profile is the unit profile of `v` (`birthPoint_profile`), so the unit law gives the body value
there (`extend_birth`). At `x` the evidence profile is the delayed singleton, along the lift, of
the extension at the birth point (`classify_evidence_delayed`). So the extension at `x` is the
action on that delayed singleton (`extend_delayed`): the body value enters only at the birth
event. This is the delayed unit law, read over the points after `x`.

The three inputs are shipped facts: `classify (evidence F b)` depends only on the endpoint,
the evidence at a unit point is the unit profile of the body value (`evidence_unit_behavior`),
and the evidence at a point is an image of its current component (`evidence_card`).

The pin `DelayedUnitPin.delayed_unit_pin` shows that the premises hold at a point whose birth
arrow is not an isomorphism. It uses the injection diagram of `FutureEvidenceDiscardChart` over
the two-world chain, the constant family of the free value algebra over the empty tail, and the
unit body `a ↦ Behavior.pure a` (`FutureEvidenceOrdinaryAgreement`). The point at world `0`
carries `true` born along the arrow. This profile is P3 of `FutureEvidenceDiscardChart`
(`DelayedUnitPin.p3_eq_delayed`). The profile premise holds by `rfl`, and the arrow has no
inverse by `decide`. At that point the evidence is empty and the delayed unit law holds.

The extension is unchanged when the evidence profile is cut to a cosieve that holds the birth
arrow (`extend_delayed_mask`). This is the provable form of assumption A5 intake:
cut invariance, not determination of the extension by data on the cosieve.

Boundary: before an isomorphism the evidence at `x` is empty (`evidence_delayed_empty`). No
current value of the body exists at `x`, and no theorem here realizes the extension by an
execution.

Placement. This module extends the existing FutureEvidence family and adds no new family to
the flat `MinervaOrder` tree. It is a leaf after `FutureEvidenceDelayedBirth` and
`FutureEvidenceOrdinaryAgreement`. The lift extends the shared namespace
`MinervaOrder.FutureEvidence`, the law extends `DependentExtension`, and the pin is in
`DelayedUnitPin`.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory FunctorToTypesSlice RestrictedEvidence

universe u

variable {C : Type u} [Category.{u} C]

/-- The lift of a world arrow to an arrow out of a point. -/
def elementsLift {F : C ⥤ Type u} (x : F.Elements) {d : C} (f : x.1 ⟶ d) :
    x ⟶ (⟨d, F.map f x.2⟩ : F.Elements) :=
  CategoryOfElements.homMk _ _ f rfl

/-- An epimorphism of worlds lifts to an epimorphism of points. -/
instance elementsLift_epi {F : C ⥤ Type u} (x : F.Elements) {d : C} (f : x.1 ⟶ d) [Epi f] :
    Epi (elementsLift x f) :=
  ⟨fun g h same => CategoryOfElements.ext F g h
    ((cancel_epi f).mp (congrArg (fun k => k.1) same))⟩

/-- A lift that is an isomorphism comes from an isomorphism of worlds. -/
theorem isIso_of_elementsLift {F : C ⥤ Type u} (x : F.Elements) {d : C} (f : x.1 ⟶ d)
    (iso : IsIso (elementsLift x f)) : IsIso f :=
  inferInstanceAs (IsIso ((CategoryOfElements.π F).map (elementsLift x f)))

namespace DependentExtension

variable {A : C ⥤ Type u} {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : Refinement.NegativeTail Θ} {P : Algebra (totalFunctor Θ).Elements}

/-- The birth point: the transport of a point along a world arrow. -/
abbrev birthPoint (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) :
    (totalFunctor Θ).Elements :=
  ⟨d, (totalFunctor Θ).map fe x.2⟩

/-- At the birth point the profile is the unit profile of the born value. -/
theorem birthPoint_profile (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) [Epi fe]
    (v : A.obj d) (same : x.2.1 = delayed fe v) : (birthPoint x fe).2.1 = Behavior.pure v := by
  change x.2.1.restrict fe = Behavior.pure v
  rw [same, delayed_restrict]

/-- At the birth point the extension is the body value at the transported point. -/
theorem extend_birth (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) [Epi fe] (v : A.obj d)
    (same : x.2.1 = delayed fe v) :
    (extend F b).app (birthPoint x fe) PUnit.unit =
      P.A.map (eqToHom (unitPoint_lift (birthPoint x fe) v (birthPoint_profile x fe v same)))
        (b.app (unitPoint (birthPoint x fe) v (birthPoint_profile x fe v same)) PUnit.unit) :=
  extend_of_pure F b (birthPoint x fe) v (birthPoint_profile x fe v same)

/-- The delayed evidence law: at a point with a delayed profile, the evidence profile is the
delayed singleton, along the lifted birth arrow, of the extension at the birth point. -/
theorem classify_evidence_delayed (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) [Epi fe] (v : A.obj d)
    (same : x.2.1 = delayed fe v) :
    (classify (evidence F b)).app x PUnit.unit =
      delayed (elementsLift x fe) ((extend F b).app (birthPoint x fe) PUnit.unit) := by
  apply Behavior.ext
  intro z g
  by_cases factor : ∃ k : birthPoint x fe ⟶ z, elementsLift x fe ≫ k = g
  · obtain ⟨k, rfl⟩ := factor
    rw [delayed_app_comp]
    change ((classify (evidence F b)).app (birthPoint x fe) PUnit.unit).app k = _
    rw [classify_evidence_of_pure F b (birthPoint x fe) v (birthPoint_profile x fe v same)]
    rfl
  · rw [delayed_app_of_not_factor _ _ g factor]
    change (evidence F b).app z = ∅
    apply Finset.card_eq_zero.mp
    apply Nat.eq_zero_of_le_zero
    refine (evidence_card F b z).trans (le_of_eq ?_)
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro a member
    rw [profile_endpoint g] at member
    change a ∈ x.2.1.app (g.1 ≫ 𝟙 z.1) at member
    rw [Category.comp_id, same, mem_delayed] at member
    obtain ⟨k, fac, -⟩ := member
    apply factor
    refine ⟨CategoryOfElements.homMk _ _ k ?_, ?_⟩
    · change (totalFunctor Θ).map k ((totalFunctor Θ).map fe x.2) = z.2
      rw [← Functor.map_comp_apply, fac]
      exact g.2
    · apply CategoryOfElements.ext
      exact fac

/-- The delayed unit law: the extension at a point with a delayed profile is the action on the
delayed singleton of the extension at the birth point. -/
theorem extend_delayed (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) [Epi fe] (v : A.obj d)
    (same : x.2.1 = delayed fe v) :
    (extend F b).app x PUnit.unit =
      P.a.app x (delayed (elementsLift x fe) ((extend F b).app (birthPoint x fe) PUnit.unit)) := by
  rw [extend_apply, classify_evidence_delayed F b x fe v same]

/-- Before an isomorphism the evidence at the point is empty: the body value is not current. -/
theorem evidence_delayed_empty (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) [Epi fe] (v : A.obj d)
    (same : x.2.1 = delayed fe v) (late : ¬ IsIso fe) : (evidence F b).app x = ∅ := by
  apply Finset.card_eq_zero.mp
  apply Nat.eq_zero_of_le_zero
  refine (evidence_card F b x).trans (le_of_eq ?_)
  rw [same, delayed_current_empty fe v late, Finset.card_empty]

/-- The provable A5: cutting the evidence profile to a cosieve that holds the birth arrow leaves
the extension unchanged. This is cut invariance, not determination by the data on the cosieve. -/
theorem extend_delayed_mask (F : Refinement.PositiveFamily N P) (b : Body P)
    (x : (totalFunctor Θ).Elements) {d : C} (fe : x.1 ⟶ d) [Epi fe] (v : A.obj d)
    (same : x.2.1 = delayed fe v) (S : Cosieve x.1) (birth : S.arrows fe) :
    P.a.app x (((classify (evidence F b)).app x PUnit.unit).mask (S.over x)) =
      (extend F b).app x PUnit.unit := by
  rw [classify_evidence_delayed F b x fe v same,
    (delayed_mask_eq_iff (elementsLift x fe) (S.over x) _).mpr birth, extend_delayed F b x fe v same]

end DependentExtension

namespace DelayedUnitPin

open RestrictedEvidence.Examples (World step)
open DiscardChart (injection late p3)
open OrdinaryAgreement Refinement DependentExtension

/-- The arrow of the two-world chain is an epimorphism: the chain is thin. -/
instance step_epi : Epi step :=
  ⟨fun g h _ => Subsingleton.elim g h⟩

/-- The arrow of the two-world chain is not an isomorphism. -/
theorem step_not_isIso : ¬ IsIso step :=
  fun _ => absurd (leOfHom (inv step)) (by decide)

/-- P3 of `FutureEvidenceDiscardChart`, `true` after the arrow and nothing now, is the delayed
singleton of `true` along the arrow. -/
theorem p3_eq_delayed : p3 = delayed (B := injection) step true := by
  apply Behavior.ext
  intro e f
  ext b
  rw [mem_delayed]
  simp only [p3, late]
  split_ifs with later
  · rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨homOfLE later, Subsingleton.elim _ _, rfl⟩
    · rintro ⟨k, -, rfl⟩
      have same : k = homOfLE later := Subsingleton.elim _ _
      rw [same]
  · constructor
    · intro member
      exact absurd member (Finset.notMem_empty b)
    · rintro ⟨k, -, -⟩
      exact absurd (leOfHom k) later

/-- The free algebra on the values of the injection diagram. -/
noncomputable abbrev Free : Algebra (base (C := World)).Elements :=
  monad.free.obj (values injection)

/-- The constant positive family over the empty tail. -/
noncomputable abbrev family :
    PositiveFamily (emptyNegativeTail injection) (constantMotive (emptyTail injection) Free) :=
  PositiveFamily.constant (emptyNegativeTail injection) Free

/-- The unit body `a ↦ Behavior.pure a`. -/
noncomputable abbrev unitBody : Body (constantMotive (emptyTail injection) Free) :=
  body Free (unit (values injection))

/-- The point at world `0` whose profile is `true` born along the arrow. -/
noncomputable abbrev point : (totalFunctor (emptyTail injection)).Elements :=
  ⟨_, ⟨delayed (B := injection) step true, PUnit.unit⟩⟩

/-- The pin: the birth arrow is not an isomorphism, the evidence at the point is empty, and the
delayed unit law holds there. -/
theorem delayed_unit_pin :
    ¬ IsIso step ∧ (evidence family unitBody).app point = ∅ ∧
      (extend family unitBody).app point PUnit.unit =
        (constantMotive (emptyTail injection) Free).a.app point
          (delayed (elementsLift point step)
            ((extend family unitBody).app (birthPoint point step) PUnit.unit)) :=
  ⟨step_not_isIso, evidence_delayed_empty family unitBody point step true rfl step_not_isIso,
    extend_delayed family unitBody point step true rfl⟩

end DelayedUnitPin

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.elementsLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.elementsLift

/-- info: 'MinervaOrder.FutureEvidence.elementsLift_epi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.elementsLift_epi

/-- info: 'MinervaOrder.FutureEvidence.isIso_of_elementsLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.isIso_of_elementsLift

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.birthPoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.birthPoint

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.birthPoint_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.birthPoint_profile

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend_birth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend_birth

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.classify_evidence_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.classify_evidence_delayed

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend_delayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend_delayed

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.evidence_delayed_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.evidence_delayed_empty

/-- info: 'MinervaOrder.FutureEvidence.DependentExtension.extend_delayed_mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DependentExtension.extend_delayed_mask

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.step_epi' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.step_epi

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.step_not_isIso' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.step_not_isIso

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.p3_eq_delayed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.p3_eq_delayed

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.Free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.Free

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.family

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.unitBody' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.unitBody

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.point

/-- info: 'MinervaOrder.FutureEvidence.DelayedUnitPin.delayed_unit_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.DelayedUnitPin.delayed_unit_pin
