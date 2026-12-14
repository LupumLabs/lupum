import MinervaOrder.FutureEvidenceHull

/-!
# Exact restriction of the inherited algebra order

Finite, transport-stable hulls construct restriction on full algebras. The
converse tests only restricted free algebras: their least upper bounds force
both hull finiteness and stability. No alternative order on the carrier is
allowed by this criterion.
-/

namespace MinervaOrder.FutureEvidence.WorldLift

open CategoryTheory

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (J : D ⥤ C)

def restrictedOrder (X : Algebra C) : OrderedDiagram D where
  P := J ⋙ X.A
  le := AlgebraOrder.Le X
  refl := AlgebraOrder.Le.refl X
  trans := AlgebraOrder.Le.trans
  antisymm := AlgebraOrder.Le.antisymm
  map_mono f := AlgebraOrder.map_monotone X (J.map f)

noncomputable def restrictedSuprema (exact : Exact J) (X : Algebra C) :
    (restrictedOrder J X).StableSuprema where
  sup R := X.a.app _ (hullProfile J exact.finite R)
  upper := by
    intro d R e h x member
    exact AlgebraOrder.action_upper_bound X _ (J.map h) x
      ((mem_hullProfile J exact.finite R _ x).mpr (hull_intro J R h member))
  least := by
    intro d R y bound
    apply AlgebraOrder.action_least
    intro c f x member
    obtain ⟨e, h, g, rfl, z, hz, rfl⟩ := (mem_hullProfile J exact.finite R f x).mp member
    have below := AlgebraOrder.map_monotone X g (bound e h z hz)
    change AlgebraOrder.Le X (X.A.map g z) (X.A.map g (X.A.map (J.map h) y)) at below
    rw [X.A.map_comp_apply]
    exact below
  stable := by
    intro d e a R
    change X.A.map (J.map a) (X.a.app _ _) = X.a.app _ _
    exact (X.a.naturality_apply (J.map a) (hullProfile J exact.finite R)).symm.trans
      (congrArg (X.a.app (J.obj e)) (hullProfile_restrict J exact R a).symm)

noncomputable def restrictObj (exact : Exact J) (X : Algebra C) : Algebra D :=
  (restrictedSuprema J exact X).algebra

theorem restrictObj_action (exact : Exact J) (X : Algebra C) {d : D}
    (R : Behavior (J ⋙ X.A) d) :
    (restrictObj J exact X).a.app d R = X.a.app (J.obj d) (hullProfile J exact.finite R) := rfl

theorem restrictObj_le_iff (exact : Exact J) (X : Algebra C) {d : D}
    (x y : X.A.obj (J.obj d)) :
    AlgebraOrder.Le (restrictObj J exact X) x y ↔ AlgebraOrder.Le X x y :=
  (restrictedSuprema J exact X).le_iff x y

noncomputable def restriction (exact : Exact J) : Algebra C ⥤ Algebra D where
  obj := restrictObj J exact
  map {X Y} h := {
    f := Functor.whiskerLeft J h.f
    h := by
      ext d R
      change Y.a.app (J.obj d) (hullProfile J exact.finite (R.map (Functor.whiskerLeft J h.f))) =
        h.f.app (J.obj d) (X.a.app (J.obj d) (hullProfile J exact.finite R))
      rw [hullProfile_map, Algebra.hom_action]
  }
  map_id _ := by
    apply Monad.Algebra.Hom.ext
    rfl
  map_comp _ _ := by
    apply Monad.Algebra.Hom.ext
    rfl

/-- Existence on the unchanged ordered diagrams; naturality in algebra maps is derived. -/
def OrderCompatible : Prop :=
  ∀ X : Algebra C, Nonempty (restrictedOrder J X).StableSuprema

theorem Exact.orderCompatible (exact : Exact J) : OrderCompatible J :=
  fun X => ⟨restrictedSuprema J exact X⟩

noncomputable def freeSeed {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d) :
    Behavior (J ⋙ (monad.free.obj B).A) d := R.map (Functor.whiskerLeft J (unit B))

set_option backward.isDefEq.respectTransparency false in
theorem freeSeed_upper_iff {B : C ⥤ Type u} {d : D} (R : Behavior (J ⋙ B) d)
    (Q : Behavior B (J.obj d)) :
    (restrictedOrder J (monad.free.obj B)).UpperBound (freeSeed J R) Q ↔
      R.Included (Q.precompose J) := by
  constructor
  · intro bound e h x member
    have below := bound e h (Behavior.pure x)
      ((CurrentGenerated.mem_map_iff _ R h _).mpr ⟨x, member, rfl⟩)
    have included := (AlgebraOrder.free_le_iff B _ _).mp below
    have atId := included _ (𝟙 _) (by rw [Behavior.pure_current]; exact Finset.mem_singleton_self x)
    change x ∈ Q.app (J.map h ≫ 𝟙 _) at atId
    change x ∈ Q.app (J.map h)
    simpa only [Category.comp_id] using atId
  · intro bound e h W member
    obtain ⟨x, hx, rfl⟩ := (CurrentGenerated.mem_map_iff _ R h W).mp member
    apply (AlgebraOrder.free_le_iff B _ _).mpr
    intro c g y member
    change y ∈ (Behavior.pure (B := B) x).app g at member
    rw [Behavior.pure_app_mem] at member
    subst y
    exact Q.transport (J.map h) g (bound e h hx)

set_option backward.isDefEq.respectTransparency false in
theorem freeSup_le_iff {B : C ⥤ Type u}
    (S : (restrictedOrder J (monad.free.obj B)).StableSuprema) {d : D}
    (R : Behavior (J ⋙ B) d) (Q : Behavior B (J.obj d)) :
    (S.sup (freeSeed J R)).Included Q ↔ R.Included (Q.precompose J) := by
  rw [← AlgebraOrder.free_le_iff]
  exact (S.sup_le_iff _ Q).trans (freeSeed_upper_iff J R Q)

theorem hullFinite_of_orderCompatible (lifts : OrderCompatible J) : HullFinite J := by
  intro B d R c f
  obtain ⟨S⟩ := lifts (monad.free.obj B)
  have included := (freeSup_le_iff J S R _).mp (Behavior.Included.refl _)
  exact ((S.sup (freeSeed J R)).app f).finite_toSet.subset ((hull_le_iff J R _).mpr included c f)

theorem freeSup_eq_hullProfile (finite : HullFinite J) {B : C ⥤ Type u}
    (S : (restrictedOrder J (monad.free.obj B)).StableSuprema) {d : D}
    (R : Behavior (J ⋙ B) d) : S.sup (freeSeed J R) = hullProfile J finite R := by
  apply Behavior.Included.antisymm
  · apply (freeSup_le_iff J S R _).mpr
    exact (hullProfile_le_iff J finite R _).mp (Behavior.Included.refl _)
  · apply (hullProfile_le_iff J finite R _).mpr
    exact (freeSup_le_iff J S R _).mp (Behavior.Included.refl _)

set_option backward.isDefEq.respectTransparency false in
theorem hullStable_of_orderCompatible (lifts : OrderCompatible J) : HullStable J := by
  intro B d e R a c f
  let finite := hullFinite_of_orderCompatible J lifts
  obtain ⟨S⟩ := lifts (monad.free.obj B)
  have stable := S.stable a (freeSeed J R)
  change (S.sup (freeSeed J R)).restrict (J.map a) = S.sup (freeSeed J (R.restrict a)) at stable
  rw [freeSup_eq_hullProfile J finite, freeSup_eq_hullProfile J finite] at stable
  ext x
  rw [← mem_hullProfile J finite, ← mem_hullProfile J finite]
  exact Iff.symm (Finset.ext_iff.mp (congrArg (fun Q : Behavior B (J.obj e) => Q.app f) stable) x)

/-- The semantic hull criterion is necessary and sufficient. -/
theorem exact_iff_orderCompatible : Exact J ↔ OrderCompatible J :=
  ⟨Exact.orderCompatible J, fun lifts =>
    ⟨hullFinite_of_orderCompatible J lifts, hullStable_of_orderCompatible J lifts⟩⟩

theorem restrictedSuprema_unique (exact : Exact J) (X : Algebra C)
    (S : (restrictedOrder J X).StableSuprema) : S = restrictedSuprema J exact X :=
  S.unique _

end MinervaOrder.FutureEvidence.WorldLift

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictedOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictedOrder

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictedSuprema' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictedSuprema

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictObj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictObj

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictObj_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictObj_action

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictObj_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictObj_le_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restriction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restriction

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.OrderCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.OrderCompatible

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.Exact.orderCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.Exact.orderCompatible

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeSeed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeSeed

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeSeed_upper_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeSeed_upper_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeSup_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeSup_le_iff

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_orderCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullFinite_of_orderCompatible

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.freeSup_eq_hullProfile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.freeSup_eq_hullProfile

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.hullStable_of_orderCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.hullStable_of_orderCompatible

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.exact_iff_orderCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.exact_iff_orderCompatible

/-- info: 'MinervaOrder.FutureEvidence.WorldLift.restrictedSuprema_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.WorldLift.restrictedSuprema_unique
