import Minerva.Affect.HistoryInsertion.Canonical
import Minerva.Affect.OrderedAggregate

/-!
# The insertion–filter order adjunction

The full filter family constructed in `Canonical` is right adjoint to insertion
on every supplied aggregate. A full future-family transpose lets the aggregate
universal property reflect the counit inequality from the unit, without assuming
that current insertions generate the carrier.
-/

namespace Minerva.Affect.HistoryInsertion

open CategoryTheory MinervaOrder.FutureEvidence MinervaOrder.FunctorToTypesSlice
open MinervaOrder.FutureEvidence.WorldLift

universe u

variable {C : Type u} [Category.{u} C] (H : C ⥤ Type u)

private def transposeNat {Y : Algebra C} {P : Algebra H.Elements}
    (m : pulled H Y ⟶ P) : Y.A ⟶ FamilyAlgebra.diagram (CategoryOfElements.π H) P.A where
  app c := ↾fun v => {
    app {d} f := m.f.app d (Y.A.map f v)
    naturality {d e} f g := by
      have law := m.f.naturality_apply g (Y.A.map f v)
      change m.f.app e (Y.A.map ((CategoryOfElements.π H).map g) (Y.A.map f v)) =
        P.A.map g (m.f.app d (Y.A.map f v)) at law
      rw [Y.A.map_comp_apply]
      exact law.symm }
  naturality c d f := by
    ext v
    apply FutureFamily.ext
    intro e g
    change m.f.app e (Y.A.map g (Y.A.map f v)) =
      m.f.app e (Y.A.map (f ≫ g) v)
    rw [Y.A.map_comp_apply]

private theorem transpose_profile {Y : Algebra C} {P : Algebra H.Elements}
    (m : pulled H Y ⟶ P) {c : C} (R : Behavior Y.A c)
    {d : H.Elements} (f : c ⟶ d.1) :
    FamilyAlgebra.profile (R.map (transposeNat H m)) f =
      ((R.restrict f).precompose (CategoryOfElements.π H)).map m.f := by
  apply Behavior.ext_mem
  intro e g y
  simp only [FamilyAlgebra.mem_profile, Behavior.mem_map]
  constructor
  · rintro ⟨q, ⟨v, hv, rfl⟩, same⟩
    refine ⟨v, hv, ?_⟩
    change m.f.app e (Y.A.map (𝟙 e.1) v) = y at same
    simpa only [Y.A.map_id_apply] using same
  · rintro ⟨v, hv, same⟩
    refine ⟨(transposeNat H m).app e.1 v, ⟨v, hv, rfl⟩, ?_⟩
    change m.f.app e (Y.A.map (𝟙 e.1) v) = y
    simpa only [Y.A.map_id_apply] using same

private noncomputable def transposeFull {Y : Algebra C} {P : Algebra H.Elements}
    (m : pulled H Y ⟶ P) : Y ⟶ FamilyAlgebra.algebra (CategoryOfElements.π H) P where
  f := transposeNat H m
  h := by
    ext c R
    apply FutureFamily.ext
    rintro ⟨d, h⟩ f
    change P.a.app ⟨d, h⟩ (FamilyAlgebra.profile (R.map (transposeNat H m)) f) =
      m.f.app ⟨d, h⟩ (Y.A.map f (Y.a.app c R))
    rw [transpose_profile, ← Y.a.naturality_apply f R]
    have law := Algebra.hom_action m ⟨d, h⟩
      ((R.restrict f).precompose (CategoryOfElements.π H))
    have resolved : (pulled H Y).a.app ⟨d, h⟩
        ((R.restrict f).precompose (CategoryOfElements.π H)) = Y.a.app d (R.restrict f) :=
      (pulled_action H Y _).trans
        (congrArg (Y.a.app d) (baseProfile_precompose H Y h (R.restrict f)))
    exact law.symm.trans (congrArg (m.f.app ⟨d, h⟩) resolved)

variable (X : Algebra C) (G : Aggregate (pulled H X))

private noncomputable def insertFull : pulled H X ⟶ pulled H G.algebra :=
  Aggregate.handlerHomEquiv (pulled H X) G.algebra G.unit

private theorem transposed_le :
    FullMap.Le (transposeFull H (filterFull H X G ≫ insertFull H X G))
      (transposeFull H (𝟙 (pulled H G.algebra))) := by
  apply (OrderedAggregate.restrict_le_iff G _ _).mp
  rintro c ⟨k, x⟩
  apply (FamilyAlgebra.algebra_le_iff _ _ _ _).mpr
  rintro ⟨d, h⟩ f
  apply (restrictObj_le_iff _ (projection_uniqueFutureLift H).exact G.algebra _ _).mpr
  change AlgebraOrder.Le G.algebra
    (insert H X G h
      (filter H X G h (G.algebra.A.map f (insert H X G k x))))
    (G.algebra.A.map f (insert H X G k x))
  rw [insert_map]
  have overlap : filter H X G h (insert H X G (H.map f k) (X.A.map f x)) =
      mergeCut X H h (H.map f k) (X.A.map f x) :=
    filter_unit H X G h (H.map f k) (X.A.map f x)
  have identifies : insert H X G h
      (filter H X G h (insert H X G (H.map f k) (X.A.map f x))) =
      insert H X G (H.map f k) (mergeCut X H h (H.map f k) (X.A.map f x)) :=
    (congrArg (insert H X G h) overlap).trans
      (common H X G h (H.map f k) (X.A.map f x))
  exact Eq.mpr (congrArg (fun z => AlgebraOrder.Le G.algebra z
      (insert H X G (H.map f k) (X.A.map f x))) identifies)
    (insert_mono H X G (H.map f k)
      (Cut.le_self X (merge H h (H.map f k)) (X.A.map f x)))

/-- The canonical full filters give the counit on all aggregate values. -/
theorem insert_filter_le {c : C} (h : H.obj c) (v : G.algebra.A.obj c) :
    AlgebraOrder.Le G.algebra (insert H X G h (filter H X G h v)) v := by
  have bound := (FamilyAlgebra.algebra_le_iff _ _ _ _).mp
    (transposed_le H X G c v) ⟨c, h⟩ (𝟙 c)
  have localBound := (restrictObj_le_iff _ (projection_uniqueFutureLift H).exact
    G.algebra _ _).mp bound
  change AlgebraOrder.Le G.algebra
    (insert H X G h (filter H X G h (G.algebra.A.map (𝟙 c) v)))
    (G.algebra.A.map (𝟙 c) v) at localBound
  simpa only [G.algebra.A.map_id_apply] using localBound

/-- Insertion is left adjoint to its designated filter for every supplied aggregate. -/
theorem insert_le_iff {c : C} (h : H.obj c) (x : X.A.obj c) (v : G.algebra.A.obj c) :
    AlgebraOrder.Le G.algebra (insert H X G h x) v ↔
      AlgebraOrder.Le X x (filter H X G h v) := by
  constructor
  · intro below
    have selected := filter_mono H X G h below
    change AlgebraOrder.Le X (filter H X G h (G.unit.j.app c ⟨h, x⟩))
      (filter H X G h v) at selected
    rw [filter_unit, MergeCut.self] at selected
    exact selected
  · intro below
    exact AlgebraOrder.Le.trans (insert_mono H X G h below) (insert_filter_le H X G h v)

/-- Selecting a history's inserted part twice gives the same part. -/
theorem insert_filter_idem {c : C} (h : H.obj c) (v : G.algebra.A.obj c) :
    insert H X G h (filter H X G h (insert H X G h (filter H X G h v))) =
      insert H X G h (filter H X G h v) := by
  exact congrArg (insert H X G h)
    ((filter_unit H X G h h (filter H X G h v)).trans
      (MergeCut.self X H h (filter H X G h v)))

/-- The projection fixes exactly the values in the current history's insertion image. -/
theorem insert_filter_eq_iff {c : C} (h : H.obj c) (v : G.algebra.A.obj c) :
    insert H X G h (filter H X G h v) = v ↔
      ∃ x : X.A.obj c, insert H X G h x = v := by
  constructor
  · intro fixed
    exact ⟨filter H X G h v, fixed⟩
  · rintro ⟨x, rfl⟩
    exact congrArg (insert H X G h)
      ((filter_unit H X G h h x).trans (MergeCut.self X H h x))

end Minerva.Affect.HistoryInsertion

/-- info: 'Minerva.Affect.HistoryInsertion.insert_filter_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_filter_le

/-- info: 'Minerva.Affect.HistoryInsertion.insert_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_le_iff

/-- info: 'Minerva.Affect.HistoryInsertion.insert_filter_idem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_filter_idem

/-- info: 'Minerva.Affect.HistoryInsertion.insert_filter_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.HistoryInsertion.insert_filter_eq_iff
