import MinervaOrder.FutureEvidenceIdentity
import MinervaOrder.RestrictedEvidenceExamples

namespace MinervaOrder.FutureEvidence.IdentityExamples

open CategoryTheory FunctorToTypesSlice FunctorToTypesIdentity RestrictedEvidence
open RestrictedEvidence.Examples

private abbrev values : stable.Elements ⥤ Type := CategoryOfElements.π stable ⋙ merging

private abbrev source : (totalFunctor (reindex (totalProjection values) values)).Elements :=
  ⟨0, ⟨⟨(), false⟩, true⟩⟩

private abbrev target : (totalFunctor (reindex (totalProjection values) values)).Elements :=
  ⟨1, ⟨⟨(), ()⟩, ()⟩⟩

private def collapse : source ⟶ target := CategoryOfElements.homMk _ _ step rfl

theorem empty_identity_becomes_inhabited :
    IsEmpty ((identity values).obj source) ∧ Nonempty ((identity values).obj target) := by
  refine ⟨⟨fun p => Bool.false_ne_true p.down.down⟩, ⟨⟨⟨rfl⟩⟩⟩⟩

/-- The ordinary transport has no inverse that manufactures a source proof. -/
theorem identity_transport_cannot_reverse :
    Nonempty (((identity values).obj source) → ((identity values).obj target)) ∧
    ¬Nonempty (((identity values).obj target) → ((identity values).obj source)) := by
  refine ⟨⟨(identity values).map collapse⟩, ?_⟩
  rintro ⟨reverse⟩
  obtain ⟨p⟩ := empty_identity_becomes_inhabited.2
  exact empty_identity_becomes_inhabited.1.false (reverse p)

private def selected (b : Bool) : stable ⟶ merging :=
  ComposableArrows.homMk₁ (↾fun _ => b) (↾fun _ => ()) rfl

private def choose (b : Bool) : Section values where
  app x := ↾fun _ => (selected b).app x.1 x.2
  naturality x y f := by
    have h := (ReadOnlyValue.ofMap (selected b)).natural f
    ext
    exact h.symm

theorem eventual_equality_does_not_reflect :
    (choose false).app ⟨1, ()⟩ PUnit.unit = (choose true).app ⟨1, ()⟩ PUnit.unit ∧
    choose false ≠ choose true := by
  refine ⟨rfl, ?_⟩
  intro same
  have impossible : false = true := congrArg (fun s => s.app ⟨0, ()⟩ PUnit.unit) same
  cases impossible

theorem computation_does_not_supply_value_equality :
    Nonempty (Section (diagram (reindex (termPair values (choose false) (choose true))
      (identity values)))) ∧
    ¬Nonempty (Section (reindex (termPair values (choose false) (choose true))
      (identity values))) := by
  refine ⟨⟨classify Computation.empty⟩, ?_⟩
  rintro ⟨p⟩
  exact eventual_equality_does_not_reflect.2
    (equality_reflection values (choose false) (choose true) p)

theorem nonlifting_identity_substitution
    (A : (product merging merging).Elements ⥤ Type) :
    ¬Lifts (RestrictedEvidence.diagonal merging) ∧
    reindex (extensionMap (extensionMap (RestrictedEvidence.diagonal merging) A)
      (reindex (totalProjection A) A)) (identity A) =
      identity (reindex (RestrictedEvidence.diagonal merging) A) :=
  ⟨merging_rejects_contraction, identity_reindex A (RestrictedEvidence.diagonal merging)⟩

theorem computation_roundtrip
    (P : Algebra (totalFunctor (identity values)).Elements)
    (f : monad.free.obj ((Functor.const _).obj PUnit) ⟶ P) :
    (Algebra.identityTermEquiv values P).symm (Algebra.identityTermEquiv values P f) = f :=
  (Algebra.identityTermEquiv values P).symm_apply_apply f

end MinervaOrder.FutureEvidence.IdentityExamples

/-- info: 'MinervaOrder.FutureEvidence.IdentityExamples.empty_identity_becomes_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IdentityExamples.empty_identity_becomes_inhabited

/-- info: 'MinervaOrder.FutureEvidence.IdentityExamples.identity_transport_cannot_reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IdentityExamples.identity_transport_cannot_reverse

/-- info: 'MinervaOrder.FutureEvidence.IdentityExamples.eventual_equality_does_not_reflect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IdentityExamples.eventual_equality_does_not_reflect

/-- info: 'MinervaOrder.FutureEvidence.IdentityExamples.computation_does_not_supply_value_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IdentityExamples.computation_does_not_supply_value_equality

/-- info: 'MinervaOrder.FutureEvidence.IdentityExamples.nonlifting_identity_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IdentityExamples.nonlifting_identity_substitution

/-- info: 'MinervaOrder.FutureEvidence.IdentityExamples.computation_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.IdentityExamples.computation_roundtrip
