import MinervaOrder.FutureEvidenceUniqueFutureLift
import MinervaOrder.FutureEvidenceTransparentCore

/-!
# Restricting cuts and the hereditary transparent core

Invertible profile restriction preserves cuts. Coverage of future arrows
supplies the additional quantifier needed to compare hereditary cores.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

def precomposeCosieve {d : D} (S : Cosieve (J.obj d)) : Cosieve d where
  arrows h := S.arrows (J.map h)
  closed g member := by
    rw [J.map_comp]
    exact S.closed (J.map g) member

theorem precompose_mask {B : C ⥤ Type u} {d : D}
    (R : Behavior B (J.obj d)) (S : Cosieve (J.obj d)) :
    (R.mask S).precompose J = (R.precompose J).mask (precomposeCosieve J S) := by
  apply Behavior.ext_mem
  intro e f x
  exact (Behavior.mem_mask R S (J.map f) x).trans
    (Behavior.mem_mask (R.precompose J) (precomposeCosieve J S) f x).symm

theorem restrict_cut (bijective : ProfileBijective J) (exact : Exact J)
    (X : Algebra C) {d : D} (S : Cosieve (J.obj d)) (x : X.A.obj (J.obj d)) :
    cut (restrictObj J exact X) (precomposeCosieve J S) x = cut X S x := by
  change X.a.app _ (hullProfile J exact.finite
    ((Behavior.pure (B := J ⋙ X.A) x).mask (precomposeCosieve J S))) = X.a.app _ _
  have pure : (Behavior.pure (B := X.A) x).precompose J =
      Behavior.pure (B := J ⋙ X.A) x := rfl
  rw [← pure, ← precompose_mask, hullProfile_precompose J bijective]

theorem restrict_mergeCut (bijective : ProfileBijective J) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) {d : D}
    (h h' : H.obj (J.obj d)) (x : X.A.obj (J.obj d)) :
    mergeCut (restrictObj J exact X) (J ⋙ H) h h' x = mergeCut X H h h' x :=
  restrict_cut J bijective exact X (merge H h h') x

theorem core_mem_restrict_iff_of_profileBijective (bijective : ProfileBijective J)
    (coverage : ∀ d, Function.Surjective (futureMap J d)) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) {d : D} (x : X.A.obj (J.obj d)) :
    (core (restrictObj J exact X) (J ⋙ H)).mem d x ↔ (core X H).mem (J.obj d) x := by
  constructor
  · intro member c f h h'
    obtain ⟨⟨e, g⟩, same⟩ := coverage d ⟨c, f⟩
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp same
    exact (restrict_mergeCut J bijective exact X H h h' _).symm.trans
      (member e g h h')
  · intro member e g h h'
    exact (restrict_mergeCut J bijective exact X H h h' _).trans
      (member (J.obj e) (J.map g) h h')

theorem core_mem_restrict_iff (lifts : UniqueFutureLift J) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) {d : D} (x : X.A.obj (J.obj d)) :
    (core (restrictObj J exact X) (J ⋙ H)).mem d x ↔ (core X H).mem (J.obj d) x :=
  core_mem_restrict_iff_of_profileBijective J (profileBijective_of_uniqueFutureLift J lifts)
    (fun d => (lifts d).surjective) exact X H x

noncomputable def coreRestrictionCarrier (lifts : UniqueFutureLift J) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) :
    (restrictObj J exact (core X H).algebra).A ≅
      (core (restrictObj J exact X) (J ⋙ H)).algebra.A :=
  NatIso.ofComponents (fun d => Equiv.toIso {
    toFun x := ⟨x.1, (core_mem_restrict_iff J lifts exact X H x.1).mpr x.2⟩
    invFun x := ⟨x.1, (core_mem_restrict_iff J lifts exact X H x.1).mp x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
noncomputable def coreRestrictionIso (lifts : UniqueFutureLift J) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) :
    restrictObj J exact (core X H).algebra ≅
      (core (restrictObj J exact X) (J ⋙ H)).algebra :=
  Monad.Algebra.isoMk (coreRestrictionCarrier J lifts exact X H) (by
    ext d R
    apply Subtype.ext
    change X.a.app _ (hullProfile J exact.finite
      ((R.map (coreRestrictionCarrier J lifts exact X H).hom).map
        (core (restrictObj J exact X) (J ⋙ H)).inclusion)) =
      X.a.app _ ((hullProfile J exact.finite R).map (core X H).inclusion)
    rw [Behavior.map_map, ← hullProfile_map]
    rfl)

theorem coreRestrictionIso_incl (lifts : UniqueFutureLift J) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u) :
    (coreRestrictionIso J lifts exact X H).hom ≫
      (core (restrictObj J exact X) (J ⋙ H)).incl =
      (restriction J exact).map (core X H).incl := by
  apply Monad.Algebra.Hom.ext
  rfl

theorem coreRestriction_unique (lifts : UniqueFutureLift J) (exact : Exact J)
    (X : Algebra C) (H : C ⥤ Type u)
    (m : restrictObj J exact (core X H).algebra ⟶
      (core (restrictObj J exact X) (J ⋙ H)).algebra)
    (over : m ≫ (core (restrictObj J exact X) (J ⋙ H)).incl =
      (restriction J exact).map (core X H).incl) :
    m = (coreRestrictionIso J lifts exact X H).hom :=
  (core (restrictObj J exact X) (J ⋙ H)).hom_ext
    (over.trans (coreRestrictionIso_incl J lifts exact X H).symm)

theorem coreRestriction_natural (lifts : UniqueFutureLift J) (exact : Exact J)
    {X Y : Algebra C} (H : C ⥤ Type u) (f : X ⟶ Y) :
    (restriction J exact).map (Core.map X H f) ≫ (coreRestrictionIso J lifts exact Y H).hom =
      (coreRestrictionIso J lifts exact X H).hom ≫
        Core.map (restrictObj J exact X) (J ⋙ H) ((restriction J exact).map f) := by
  apply Monad.Algebra.Hom.ext
  rfl

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.precomposeCosieve' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.precomposeCosieve

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.precompose_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.precompose_mask

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrict_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrict_cut

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrict_mergeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrict_mergeCut

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.core_mem_restrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.core_mem_restrict_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.coreRestrictionCarrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.coreRestrictionCarrier

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.coreRestrictionIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.coreRestrictionIso

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.coreRestrictionIso_incl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.coreRestrictionIso_incl

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.coreRestriction_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.coreRestriction_unique

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.coreRestriction_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.coreRestriction_natural

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.core_mem_restrict_iff_of_profileBijective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.core_mem_restrict_iff_of_profileBijective
