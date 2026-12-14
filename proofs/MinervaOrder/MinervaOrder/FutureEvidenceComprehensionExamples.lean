import MinervaOrder.FutureEvidenceUnit
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.FutureEvidence.ComprehensionExamples

open CategoryTheory FunctorToTypesSlice FunctorToTypesComprehension RestrictedEvidence
open RestrictedEvidence.Examples

private abbrev payload : (product merging merging).Elements ⥤ Type :=
  CategoryOfElements.π (product merging merging) ⋙ merging

private def diagonalValue :
    Section (reindex (diagonal merging) payload) where
  app x := ↾fun _ => x.2
  naturality x y f := by
    ext
    exact f.property.symm

theorem nonlifting_representation_preserves_value (b : Bool) :
    ¬Lifts (diagonal merging) ∧
    ((representation payload (diagonal merging) diagonalValue).val.app 0 b) = ⟨(b, b), b⟩ ∧
    (representation payload (diagonal merging)).symm
      (representation payload (diagonal merging) diagonalValue) = diagonalValue :=
  ⟨merging_rejects_contraction, rfl,
    (representation payload (diagonal merging)).symm_apply_apply diagonalValue⟩

private abbrev emptyFamily : stable.Elements ⥤ Type := (Functor.const _).obj PEmpty

theorem empty_fiber_blocks_representation :
    ¬Nonempty (Section emptyFamily) ∧
    ¬Nonempty { h : stable ⟶ totalFunctor emptyFamily // h ≫ totalProjection emptyFamily = 𝟙 stable } := by
  have empty (s : Section emptyFamily) : False := (s.app ⟨0, ()⟩ PUnit.unit).elim
  refine ⟨fun ⟨s⟩ => empty s, ?_⟩
  rintro ⟨h⟩
  exact empty ((representation emptyFamily (𝟙 stable)).symm h)

theorem democracy_preserves_merging_values (b : Bool) :
    (FunctorToTypesUnit.democracyIso merging).hom.app 0 ⟨PUnit.unit, b⟩ = b ∧
    (FunctorToTypesUnit.democracyIso merging).hom.app 1
      ((totalFunctor (FunctorToTypesUnit.contextFamily merging)).map step ⟨PUnit.unit, b⟩) = () :=
  ⟨rfl, rfl⟩

theorem democracy_preserves_infinite_context (n : Nat) :
    (FunctorToTypesUnit.democracyIso infiniteMerging).hom.app 0 ⟨PUnit.unit, n⟩ = n := rfl

/-- Unit elimination retains every component of a computation over a changing context. -/
theorem unit_computation_roundtrip
    (P : Algebra (totalFunctor (FunctorToTypesUnit.unit : merging.Elements ⥤ Type)).Elements)
    (f : monad.free.obj ((Functor.const _).obj PUnit) ⟶ P) :
    (Algebra.unitTermEquiv merging P).symm (Algebra.unitTermEquiv merging P f) = f :=
  (Algebra.unitTermEquiv merging P).symm_apply_apply f

end MinervaOrder.FutureEvidence.ComprehensionExamples

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionExamples.nonlifting_representation_preserves_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionExamples.nonlifting_representation_preserves_value

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionExamples.empty_fiber_blocks_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionExamples.empty_fiber_blocks_representation

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionExamples.democracy_preserves_merging_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionExamples.democracy_preserves_merging_values

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionExamples.democracy_preserves_infinite_context' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionExamples.democracy_preserves_infinite_context

/-- info: 'MinervaOrder.FutureEvidence.ComprehensionExamples.unit_computation_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ComprehensionExamples.unit_computation_roundtrip
