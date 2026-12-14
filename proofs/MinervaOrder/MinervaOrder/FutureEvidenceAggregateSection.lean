import MinervaOrder.FutureEvidenceAggregate

/-!
# Full sections of algebraic motives

A motive is a full map into a supplied aggregate. Its full sections correspond
to dependent handlers lying over the aggregate unit. No aggregate existence,
choice of coupling, or recovery of a returned tag is assumed.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

/-- A section preserves the whole action and lies over the identity. -/
def Algebra.FullSection {E G : Algebra C} (r : E ⟶ G) :=
  { s : G ⟶ E // s ≫ r = 𝟙 G }

namespace Algebra.FullSection

variable {E G : Algebra C} {r : E ⟶ G} (s : Algebra.FullSection r)

theorem projection_apply (c : C) (x : G.A.obj c) :
    r.f.app c (s.val.f.app c x) = x :=
  congrArg (fun m : G ⟶ G => m.f.app c x) s.property

theorem injective (c : C) : Function.Injective (s.val.f.app c) :=
  Function.LeftInverse.injective (s.projection_apply c)

theorem le_iff (c : C) (x y : G.A.obj c) :
    AlgebraOrder.Le E (s.val.f.app c x) (s.val.f.app c y) ↔ AlgebraOrder.Le G x y := by
  constructor
  · intro below
    have reflected := AlgebraOrder.hom_monotone r below
    simpa only [s.projection_apply] using reflected
  · exact AlgebraOrder.hom_monotone s.val

theorem pure_eq_iff {B : C ⥤ Type u} {r : E ⟶ monad.free.obj B}
    (s : Algebra.FullSection r) (c : C) (x y : B.obj c) :
    s.val.f.app c (Behavior.pure x) = s.val.f.app c (Behavior.pure y) ↔ x = y := by
  constructor
  · intro same
    have current := congrArg (fun R : Behavior B c => R.app (𝟙 c)) (s.injective c same)
    simpa only [Behavior.pure_current, Finset.singleton_inj] using current
  · rintro rfl
    rfl

end Algebra.FullSection

namespace Aggregate

variable {P : Algebra A.Elements} (G : Aggregate P) {E E' : Algebra C}

/-- The branch equation fixes the map into the aggregate, not merely its carrier. -/
def BranchLift (r : E ⟶ G.algebra) :=
  { h : DependentHandler P E // h.comp r = G.unit }

noncomputable def liftSection {r : E ⟶ G.algebra} (h : G.BranchLift r) :
    Algebra.FullSection r :=
  ⟨G.desc h.val, by
    apply G.uniq
    rw [← comp_comp, G.fac, h.property, comp_id]⟩

theorem liftSection_unit {r : E ⟶ G.algebra} (h : G.BranchLift r) :
    G.unit.comp (G.liftSection h).val = h.val :=
  G.fac h.val

theorem liftSection_unique {r : E ⟶ G.algebra} (h : G.BranchLift r)
    (s : Algebra.FullSection r) (branch : G.unit.comp s.val = h.val) :
    s = G.liftSection h := by
  apply Subtype.ext
  exact G.uniq _ _ (branch.trans (G.liftSection_unit h).symm)

noncomputable def sectionEquiv (r : E ⟶ G.algebra) :
    Algebra.FullSection r ≃ G.BranchLift r where
  toFun s := ⟨G.unit.comp s.val, by rw [comp_comp, s.property, comp_id]⟩
  invFun := G.liftSection
  left_inv s := by
    apply Subtype.ext
    exact G.desc_comp s.val
  right_inv h := Subtype.ext (G.liftSection_unit h)

theorem liftSection_apply {r : E ⟶ G.algebra} (h : G.BranchLift r)
    (x : A.Elements) (p : P.A.obj x) :
    (G.liftSection h).val.f.app x.1 (G.unit.j.app x.1 ⟨x.2, p⟩) =
      h.val.j.app x.1 ⟨x.2, p⟩ :=
  congrArg (fun k : DependentHandler P E => k.j.app x.1 ⟨x.2, p⟩)
    (G.liftSection_unit h)

noncomputable def BranchLift.map {r : E ⟶ G.algebra} {r' : E' ⟶ G.algebra}
    (h : G.BranchLift r) (m : E ⟶ E') (over : m ≫ r' = r) : G.BranchLift r' :=
  ⟨h.val.comp m, by rw [comp_comp, over, h.property]⟩

theorem liftSection_map {r : E ⟶ G.algebra} {r' : E' ⟶ G.algebra}
    (h : G.BranchLift r) (m : E ⟶ E') (over : m ≫ r' = r) :
    (G.liftSection (h.map G m over)).val = (G.liftSection h).val ≫ m :=
  G.desc_naturality h.val m

/-- Sequencing retains the chosen branch certificate through the full section. -/
theorem seq_liftSection {D : C ⥤ Type u} {r : E ⟶ G.algebra}
    (h : G.BranchLift r) (k : Program D A) (n : Section P.A) :
    G.seq k n ≫ (G.liftSection h).val.f = h.val.seq k n :=
  G.seq_desc h.val k n

theorem free_unit_pure (B : A.Elements ⥤ Type u) (x : A.Elements) (b : B.obj x) :
    (Aggregate.free B).unit.j.app x.1 ⟨x.2, Behavior.pure b⟩ =
      Behavior.pure (B := FunctorToTypesSlice.totalFunctor B) ⟨x.2, b⟩ := by
  change (monad.free.obj (FunctorToTypesSlice.totalFunctor B)).a.app x.1
    ((tag (Behavior.pure b)).map
      (FutureEvidence.unit (FunctorToTypesSlice.totalFunctor B))) = _
  rw [tag_pure, Behavior.map_pure]
  exact join_pure _

theorem free_liftSection_pure (B : A.Elements ⥤ Type u)
    {r : E ⟶ (Aggregate.free B).algebra} (h : (Aggregate.free B).BranchLift r)
    (x : A.Elements) (b : B.obj x) :
    ((Aggregate.free B).liftSection h).val.f.app x.1
      (Behavior.pure (B := FunctorToTypesSlice.totalFunctor B) ⟨x.2, b⟩) =
        h.val.j.app x.1 ⟨x.2, Behavior.pure b⟩ := by
  rw [← free_unit_pure B x b]
  exact (Aggregate.free B).liftSection_apply h x (Behavior.pure b)

end Aggregate

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.Algebra.FullSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.FullSection

/-- info: 'MinervaOrder.FutureEvidence.Algebra.FullSection.projection_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.FullSection.projection_apply

/-- info: 'MinervaOrder.FutureEvidence.Algebra.FullSection.injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.FullSection.injective

/-- info: 'MinervaOrder.FutureEvidence.Algebra.FullSection.le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.FullSection.le_iff

/-- info: 'MinervaOrder.FutureEvidence.Algebra.FullSection.pure_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Algebra.FullSection.pure_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.BranchLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.BranchLift

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.liftSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.liftSection

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.liftSection_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.liftSection_unit

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.liftSection_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.liftSection_unique

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.sectionEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.sectionEquiv

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.liftSection_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.liftSection_apply

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.BranchLift.map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.BranchLift.map

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.liftSection_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.liftSection_map

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.seq_liftSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.seq_liftSection

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.free_unit_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.free_unit_pure

/-- info: 'MinervaOrder.FutureEvidence.Aggregate.free_liftSection_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Aggregate.free_liftSection_pure
