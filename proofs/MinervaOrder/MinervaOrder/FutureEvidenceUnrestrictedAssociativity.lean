import MinervaOrder.FutureEvidenceTransportObstruction
import MinervaOrder.FutureEvidenceAlgebraOrder
import MinervaOrder.FutureEvidenceReturnAdmission

/-!
# Unrestricted witness-erasing associativity is impossible

In any nonempty world category, consider `M to x in return (x, refl)`, whose
result lies in `Ret (thunk M)`. Sequencing it with `return ()` has constant unit
result. Associating to the right first discards each returned witness, then
sequences the original Boolean computation. `WitnessErasureAssociative` states
this necessary instance with ordinary-bind agreement for constant results.

The two-valued profile contains both values at every future endpoint. Its
return-witness fibers stay empty under every world arrow, so the existing
free-algebra empty-fiber theorem forces every candidate extension to bottom.
The right parenthesization returns unit. Their current observations differ at
any chosen world, so their complete behaviors cannot agree. No unit law for the
candidate is needed: return and discard use the existing free algebra.

`no_associative_extension` covers every nonempty category at any universe. The
empty-category case is vacuous (`associative_of_empty`). No source syntax is
introduced, and this law is not identified with the printed ordinary-kernel
composition law. The theorem retains the supplied complete-profile monad; it
makes no claim about other monads. The signed extension need not admit discard
as a positive map, and ordinary dCBPV-minus need not admit the dependent bind.
`FutureEvidenceSafeChart` classifies that admission: on a negative tail, discard
of a return witness is a positive map exactly when every profile with a tail
value is safe (`SafeChart.erase_positive_iff`). For exact return, safe is thin
(`DiscardChart.safe_id_iff_thin`), and the Boolean pair is not thin.
-/

namespace MinervaOrder.FutureEvidence.UnrestrictedAssociativity

open CategoryTheory
universe u

variable {C : Type u} [Category.{u} C]

abbrev Values : C ⥤ Type u := (Functor.const C).obj (ULift.{u} Bool)
abbrev Profile := (FutureEvidence.diagram (Values (C := C))).Elements

abbrev Ret : Profile (C := C) ⥤ Type u := ReturnAdmission.family Values

/-- Both values are present at every future, including after restriction. -/
def pair (c : C) : Behavior Values c where
  app _ := ({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool))
  transport := by
    intro d e f g b member
    exact member

def pairPoint (c : C) : Profile (C := C) := ⟨c, pair c⟩

theorem pair_current (c : C) :
    (pair c).app (𝟙 c) = ({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool)) := rfl

theorem pair_ne_pure (c : C) (a : ULift.{u} Bool) : pair c ≠ Behavior.pure a := by
  intro same
  have current := congrArg (fun R => R.app (𝟙 c)) same
  rw [pair_current, Behavior.pure_current] at current
  have hf : (⟨false⟩ : ULift.{u} Bool) ∈ ({⟨false⟩, ⟨true⟩} : Finset _) := by simp
  have ht : (⟨true⟩ : ULift.{u} Bool) ∈ ({⟨false⟩, ⟨true⟩} : Finset _) := by simp
  change ({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool)) = {a} at current
  have hf' := Finset.mem_singleton.mp (current ▸ hf)
  have ht' := Finset.mem_singleton.mp (current ▸ ht)
  exact Bool.noConfusion (congrArg ULift.down (hf'.trans ht'.symm))

theorem ret_empty_from_pair (c : C) (z : Profile (C := C)) (f : pairPoint c ⟶ z) :
    IsEmpty (Ret.obj z) := by
  refine ⟨fun w => pair_ne_pure z.1 w.val ?_⟩
  exact f.property.trans w.property

theorem free_ret_pair_subsingleton (c : C) :
    Subsingleton ((monad.free.obj Ret).A.obj (pairPoint c)) :=
  Algebra.free_empty_subsingleton Ret (pairPoint c) (ret_empty_from_pair c)

/-- The admitted leaf still returns bottom where every future return fiber is empty. -/
theorem return_section_pair (c : C) :
    (ReturnAdmission.fullSection (Values (C := C))).val.f.app c (pair c) =
      (⟨pair c, Algebra.bottom (monad.free.obj Ret) (pairPoint c)⟩ :
        (FunctorToTypesSlice.totalFunctor (monad.free.obj Ret).A).obj c) :=
  ReturnAdmission.section_bottom_of_no_future_return Values c (pair c)
    (fun d _ a => pair_ne_pure d a)

/-- The singleton index makes the identity witness well typed. -/
abbrev Body := ∀ (c : C) (a : ULift.{u} Bool), Behavior Ret ⟨c, Behavior.pure a⟩

/-- No laws, naturality, or signed transport are imposed on the candidate. -/
abbrev Extension := Body (C := C) → ∀ z : Profile (C := C), Behavior Ret z

noncomputable def witnessBody : Body (C := C) :=
  fun _ a => Behavior.pure ⟨a, rfl⟩

abbrev UnitValues : C ⥤ Type u := (Functor.const C).obj PUnit.{u + 1}
abbrev UnitResult : Profile (C := C) ⥤ Type u :=
  CategoryOfElements.π (FutureEvidence.diagram Values) ⋙ UnitValues

def discard : Ret (C := C) ⟶ UnitResult where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

noncomputable def discardAlgebra : monad.free.obj (Ret (C := C)) ⟶ monad.free.obj UnitResult :=
  monad.free.map discard

def discardValues : Values (C := C) ⟶ UnitValues where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

noncomputable def eraseCurrent (z : Profile (C := C)) (R : Behavior Ret z) : Finset PUnit.{u + 1} :=
  (discardAlgebra.f.app z R).app (𝟙 z)

noncomputable def leftAssociated (extend : Extension (C := C)) (body : Body (C := C))
    (z : Profile (C := C)) :
    Finset PUnit.{u + 1} := eraseCurrent z (extend body z)

open scoped Classical in
noncomputable def rightAssociated (body : Body (C := C)) (z : Profile (C := C)) :
    Finset PUnit.{u + 1} :=
  (z.2.app (𝟙 z.1)).biUnion (fun a => eraseCurrent ⟨z.1, Behavior.pure a⟩ (body z.1 a))

/-- Associativity specialized to dependent witness production and pure discard,
with agreement with ordinary bind on the two constant-result sequencings. -/
def WitnessErasureAssociative (extend : Extension (C := C)) : Prop :=
  ∀ body z, leftAssociated extend body z = rightAssociated body z

theorem erase_witness (c : C) (a : ULift.{u} Bool) :
    eraseCurrent ⟨c, Behavior.pure a⟩ (witnessBody c a) = {PUnit.unit} := by
  change ((witnessBody c a).map discard).app _ = _
  rw [witnessBody, Behavior.map_pure, Behavior.pure_current]
  rfl

theorem eraseCurrent_eq_bind (z : Profile (C := C)) (R : Behavior Ret z) :
    eraseCurrent z R =
      ((Safety.kleisli (discard ≫ unit UnitResult)).app z R).app (𝟙 z) := by
  classical
  rw [Safety.kleisli_component]
  change (R.app (𝟙 z)).image (discard.app z) =
    (R.app (𝟙 z)).biUnion (fun w =>
      (Behavior.pure (B := UnitResult) (discard.app z w)).app (𝟙 z))
  simp only [Behavior.pure_current]
  ext a
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton]
  constructor
  · rintro ⟨w, hw, same⟩
    exact ⟨w, hw, same.symm⟩
  · rintro ⟨w, hw, same⟩
    exact ⟨w, hw, same.symm⟩

theorem left_at_pair (c : C) (extend : Extension (C := C)) (body : Body (C := C)) :
    leftAssociated extend body (pairPoint c) = ∅ := by
  unfold leftAssociated eraseCurrent
  have same : extend body (pairPoint c) = Behavior.empty :=
    (free_ret_pair_subsingleton c).elim _ _
  rw [same]
  have bottom := Algebra.hom_bottom discardAlgebra (pairPoint c)
  change discardAlgebra.f.app (pairPoint c) Behavior.empty = Behavior.empty at bottom
  rw [bottom]
  rfl

theorem right_witness (z : Profile (C := C)) :
    rightAssociated witnessBody z = (z.2.app (𝟙 z.1)).image (fun _ => PUnit.unit) := by
  classical
  ext a
  simp only [rightAssociated, erase_witness, Finset.mem_biUnion, Finset.mem_singleton,
    Finset.mem_image]

theorem right_witness_eq_bind (z : Profile (C := C)) :
    rightAssociated witnessBody z =
      ((Safety.kleisli (discardValues ≫ unit UnitValues)).app z.1 z.2).app (𝟙 z.1) := by
  classical
  rw [right_witness, Safety.kleisli_component]
  change (z.2.app (𝟙 z.1)).image (fun _ => PUnit.unit) =
    (z.2.app (𝟙 z.1)).biUnion (fun _ =>
      (Behavior.pure (B := UnitValues) PUnit.unit).app (𝟙 z.1))
  simp only [Behavior.pure_current]
  convert (Finset.biUnion_singleton (β := UnitValues.obj z.1) (s := z.2.app (𝟙 z.1))
    (f := fun _ : ULift.{u} Bool => PUnit.unit)).symm using 1
  · rfl
  · apply heq_of_eq
    congr 1
    exact Subsingleton.elim _ _
  · rfl

theorem right_at_pair (c : C) : rightAssociated witnessBody (pairPoint c) = {PUnit.unit} := by
  rw [right_witness]
  change ((pair c).app (𝟙 c)).image (fun _ => PUnit.unit) = _
  rw [pair_current]
  change (({⟨false⟩, ⟨true⟩} : Finset (ULift.{u} Bool)).image
    (fun _ => (PUnit.unit : PUnit.{u + 1}))) = _
  simp

theorem parenthesizations_differ (c : C) (extend : Extension (C := C)) :
    leftAssociated extend witnessBody (pairPoint c) ≠ rightAssociated witnessBody (pairPoint c) := by
  rw [left_at_pair, right_at_pair]
  exact Finset.empty_ne_singleton _

/-- Even the assignment for this one body cannot commute with the full algebra map. -/
theorem discard_square_fails (c : C) (K : ∀ z : Profile (C := C), Behavior Ret z) :
    (discardAlgebra.f.app (pairPoint c) (K (pairPoint c))).app (𝟙 (pairPoint c)) ≠
      ((Safety.kleisli (discardValues ≫ unit UnitValues)).app c (pair c)).app (𝟙 c) := by
  have different := parenthesizations_differ c (fun _ => K)
  rw [right_witness_eq_bind] at different
  exact different

theorem no_witness_erasure_associative_extension (c : C) (extend : Extension (C := C)) :
    ¬ WitnessErasureAssociative extend :=
  fun associative => parenthesizations_differ c extend (associative witnessBody (pairPoint c))

theorem no_associative_extension [Nonempty C] :
    ¬ ∃ extend : Extension (C := C), WitnessErasureAssociative extend := by
  obtain ⟨c⟩ := ‹Nonempty C›
  rintro ⟨extend, associative⟩
  exact no_witness_erasure_associative_extension c extend associative

theorem associative_of_empty [IsEmpty C] (extend : Extension (C := C)) :
    WitnessErasureAssociative extend :=
  fun _ z => isEmptyElim z.1

end MinervaOrder.FutureEvidence.UnrestrictedAssociativity

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.pair_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.pair_current

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.pair_ne_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.pair_ne_pure

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.ret_empty_from_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.ret_empty_from_pair

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.free_ret_pair_subsingleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.free_ret_pair_subsingleton

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.erase_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.erase_witness

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.eraseCurrent_eq_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.eraseCurrent_eq_bind

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.left_at_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.left_at_pair

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.right_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.right_witness

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.right_witness_eq_bind' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.right_witness_eq_bind

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.right_at_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.right_at_pair

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.parenthesizations_differ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.parenthesizations_differ

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.no_witness_erasure_associative_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.no_witness_erasure_associative_extension

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.no_associative_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.no_associative_extension

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.associative_of_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.associative_of_empty

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.discard_square_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.discard_square_fails

/-- info: 'MinervaOrder.FutureEvidence.UnrestrictedAssociativity.return_section_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.UnrestrictedAssociativity.return_section_pair
