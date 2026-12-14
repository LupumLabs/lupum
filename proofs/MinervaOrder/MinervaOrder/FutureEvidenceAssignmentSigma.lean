import MinervaOrder.FutureEvidenceAssignment
import MinervaOrder.FutureEvidenceSigma

namespace MinervaOrder.FutureEvidence.Assignment

open CategoryTheory FunctorToTypesSlice RestrictedEvidence FunctorToTypesSigma

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

private theorem entries_length
    {x y : (totalFunctor (MembershipTransport.generators (assign A))).Elements}
    (h : x ⟶ y) : lookup y.2.1.2 y.2.2 = lookup x.2.1.2 x.2.2 := by
  rcases x with ⟨c, γ, w⟩
  rcases y with ⟨d, δ, z⟩
  rcases h with ⟨h, comm⟩
  change c ⟶ d at h
  have hg := congrArg Sigma.fst comm
  change (totalFunctor (assign A)).map h γ = δ at hg
  subst δ
  have hw := eq_of_heq (Sigma.mk.inj comm).2
  change (MembershipTransport.generators (assign A)).map
    (CategoryOfElements.homMk ⟨c, γ⟩ ⟨d, (totalFunctor (assign A)).map h γ⟩ h rfl) w = z at hw
  subst z
  exact lookup_natural
    (CategoryOfElements.homMk ⟨c, γ⟩ ⟨d, (totalFunctor (assign A)).map h γ⟩ h rfl) w

/-- Entries remain indexed by the selected witness, including at length zero. -/
def recordEntries (V : C ⥤ Type u) :
    (totalFunctor (MembershipTransport.generators (assign A))).Elements ⥤ Type u where
  obj x := Fin (lookup x.2.1.2 x.2.2) → V.obj x.1
  map h := ↾fun values index => V.map h.val (values (Fin.cast (entries_length h) index))
  map_id x := by
    ext values index
    exact V.map_id_apply x.1 (values index)
  map_comp h k := by
    ext values index
    exact V.map_comp_apply h.val k.val _

/-- The existing record is the generic strong sum, with identical world transport. -/
theorem record_sigma (V : C ⥤ Type u) :
    record (A := A) V = sigma (MembershipTransport.generators (assign A)) (recordEntries V) := rfl

def recordDisplayIso (V : C ⥤ Type u) :
    totalFunctor (recordEntries (A := A) V) ≅ totalFunctor (record (A := A) V) :=
  displayIso (MembershipTransport.generators (assign A)) (recordEntries V)

theorem recordDisplayIso_projection (V : C ⥤ Type u) :
    (recordDisplayIso (A := A) V).hom ≫ totalProjection (record V) =
      totalProjection (recordEntries V) ≫
        totalProjection (MembershipTransport.generators (assign A)) := rfl

theorem recordDisplayIso_substitution (V : C ⥤ Type u)
    {Δ : C ⥤ Type u} (θ : Δ ⟶ totalFunctor (assign A)) :
    extensionMap (extensionMap θ (MembershipTransport.generators (assign A))) (recordEntries V) ≫
        (recordDisplayIso V).hom =
      (displayIso (reindex θ (MembershipTransport.generators (assign A)))
        (reindex (extensionMap θ (MembershipTransport.generators (assign A))) (recordEntries V))).hom ≫
          extensionMap θ (record V) := rfl

/-- The motive may depend on the witness and every ordered entry. -/
noncomputable def recordElimination (V : C ⥤ Type u)
    (P Q : (totalFunctor (record (A := A) V)).Elements ⥤ Type u) :
    (P ⟶ Q) ≃
      (reindex (recordDisplayIso V).hom P ⟶ reindex (recordDisplayIso V).hom Q) :=
  FunctorToTypesIso.homEquiv (recordDisplayIso V) P Q

theorem recordElimination_beta (V : C ⥤ Type u)
    {P Q : (totalFunctor (record (A := A) V)).Elements ⥤ Type u}
    (branch : reindex (recordDisplayIso V).hom P ⟶ reindex (recordDisplayIso V).hom Q) :
    Functor.whiskerLeft (CategoryOfElements.map (recordDisplayIso V).hom)
      ((recordElimination V P Q).symm branch) = branch :=
  (recordElimination V P Q).apply_symm_apply branch

noncomputable def recordComputationElimination (V : C ⥤ Type u)
    (P Q : Algebra (totalFunctor (record (A := A) V)).Elements) :
    (P ⟶ Q) ≃
      ((Algebra.reindex (recordDisplayIso V).hom).obj P ⟶
        (Algebra.reindex (recordDisplayIso V).hom).obj Q) :=
  Algebra.isoHomEquiv (recordDisplayIso V) P Q

theorem recordComputationElimination_beta (V : C ⥤ Type u)
    {P Q : Algebra (totalFunctor (record (A := A) V)).Elements}
    (branch : (Algebra.reindex (recordDisplayIso V).hom).obj P ⟶
      (Algebra.reindex (recordDisplayIso V).hom).obj Q) :
    (Algebra.reindex (recordDisplayIso V).hom).map
      ((recordComputationElimination V P Q).symm branch) = branch :=
  (recordComputationElimination V P Q).apply_symm_apply branch

end MinervaOrder.FutureEvidence.Assignment

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordEntries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordEntries

/-- info: 'MinervaOrder.FutureEvidence.Assignment.record_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.record_sigma

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordDisplayIso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordDisplayIso

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordDisplayIso_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordDisplayIso_projection

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordDisplayIso_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordDisplayIso_substitution

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordElimination' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordElimination

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordElimination_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordElimination_beta

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordComputationElimination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordComputationElimination

/-- info: 'MinervaOrder.FutureEvidence.Assignment.recordComputationElimination_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.recordComputationElimination_beta
