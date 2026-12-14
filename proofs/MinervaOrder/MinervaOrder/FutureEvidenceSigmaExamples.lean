import MinervaOrder.FutureEvidenceSigma
import MinervaOrder.FutureEvidenceExamples

namespace MinervaOrder.FutureEvidence.SigmaExamples

open CategoryTheory FunctorToTypesSlice FunctorToTypesSigma RestrictedEvidence

private abbrev base := Discrete PUnit
private abbrev point : base := ⟨PUnit.unit⟩
private abbrev context : base ⥤ Type := (Functor.const _).obj Bool
private abbrev lengths : context.Elements ⥤ Type := (Functor.const _).obj Nat

private def entries : (totalFunctor lengths).Elements ⥤ Type where
  obj x := Fin x.2.2 → Bool
  map {x y} f := ↾fun v i => v ⟨i.val, by
    have same : x.2.2 = y.2.2 := congrArg (fun p => p.2) f.property
    exact Nat.lt_of_lt_of_eq i.isLt same.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def expanded (w : Bool) (n : Nat) (v : Fin n → Bool) :
    (totalFunctor entries).obj point := ⟨⟨w, n⟩, v⟩

theorem zero_length_retains_witness :
    (displayIso lengths entries).hom.app point (expanded false 0 Fin.elim0) ≠
      (displayIso lengths entries).hom.app point (expanded true 0 Fin.elim0) := by
  intro same
  have impossible : false = true := congrArg Sigma.fst same
  cases impossible

theorem ordered_entries_retained (w : Bool) (n : Nat) (v : Fin n → Bool) (i : Fin n) :
    ((displayIso lengths entries).hom.app point (expanded w n v)).2.2 i = v i := rfl

theorem vector_order_observable :
    (displayIso lengths entries).hom.app point (expanded false 2 (fun i => i.val == 0)) ≠
      (displayIso lengths entries).hom.app point (expanded false 2 (fun i => i.val == 1)) := by
  intro same
  have pairs := eq_of_heq (Sigma.mk.inj same).2
  have vectors := eq_of_heq (Sigma.mk.inj pairs).2
  have impossible := congrFun vectors ⟨0, by decide⟩
  change true = false at impossible
  cases impossible

open Worlds SupportedExamples in
theorem merging_sum_substitution (A : neutralRoot.Elements ⥤ Type)
    (B : (totalFunctor A).Elements ⥤ Type) :
    ¬Cartesian mergingSubstitution.map ∧
    reindex mergingSubstitution.map (sigma A B) =
      sigma (reindex mergingSubstitution.map A)
        (reindex (extensionMap mergingSubstitution.map A) B) :=
  ⟨merging_not_cartesian, sigma_reindex A B mergingSubstitution.map⟩

/-- Elimination recovers the whole native computation, including delayed components. -/
theorem computation_roundtrip
    (P : Algebra (totalFunctor (sigma lengths entries)).Elements)
    (f : monad.free.obj ((Functor.const _).obj PUnit) ⟶ P) :
    (Algebra.sigmaTermEquiv lengths entries P).symm
      (Algebra.sigmaTermEquiv lengths entries P f) = f :=
  (Algebra.sigmaTermEquiv lengths entries P).symm_apply_apply f

end MinervaOrder.FutureEvidence.SigmaExamples

/-- info: 'MinervaOrder.FutureEvidence.SigmaExamples.zero_length_retains_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SigmaExamples.zero_length_retains_witness

/-- info: 'MinervaOrder.FutureEvidence.SigmaExamples.ordered_entries_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SigmaExamples.ordered_entries_retained

/-- info: 'MinervaOrder.FutureEvidence.SigmaExamples.vector_order_observable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SigmaExamples.vector_order_observable

/-- info: 'MinervaOrder.FutureEvidence.SigmaExamples.merging_sum_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SigmaExamples.merging_sum_substitution

/-- info: 'MinervaOrder.FutureEvidence.SigmaExamples.computation_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SigmaExamples.computation_roundtrip
