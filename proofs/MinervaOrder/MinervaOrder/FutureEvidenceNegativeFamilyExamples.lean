import MinervaOrder.FutureEvidenceNegativeFamily

/-!
# Negative comprehension accepts dependent indices and rejects positive membership
-/

namespace MinervaOrder.FutureEvidence.Refinement.NegativeFamily

open CategoryTheory FunctorToTypesSlice

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}

theorem membership_not_negative (N : NegativeTail Θ) (c : C) (R : Behavior A c)
    (δ : Θ.obj ⟨c, R⟩) (a : A.obj c) (member : a ∈ R.app (𝟙 c)) :
    IsEmpty (NegativeFamily N (MembershipTransport.generators Θ)) := by
  refine ⟨fun F => ?_⟩
  let p : Refinement A c := ⟨Behavior.empty, R, fun _ _ => Finset.empty_subset _⟩
  have impossible := (F.restrictArgument ⟨c, p⟩ δ ⟨a, member⟩).property
  exact Finset.notMem_empty _ impossible

theorem constant_projection_not_injective (N : NegativeTail Θ) (c : C)
    (R : Behavior A c) (δ : Θ.obj ⟨c, R⟩) :
    ¬ Function.Injective
      ((constant N ((Functor.const C).obj (ULift.{u} Bool))).projection.map.app ⟨c, R⟩) := by
  intro injective
  have same := injective (a₁ := ⟨δ, ⟨true⟩⟩) (a₂ := ⟨δ, ⟨false⟩⟩) rfl
  have payload : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    eq_of_heq (Sigma.mk.inj same).2
  cases congrArg ULift.down payload

private def arities (A : C ⥤ Type u) : (FutureEvidence.diagram A).Elements ⥤ Type u :=
  CategoryOfElements.π (FutureEvidence.diagram A) ⋙ (Functor.const C).obj (ULift.{u} Nat)

private def slots (A : C ⥤ Type u) : (totalFunctor (arities A)).Elements ⥤ Type u where
  obj x := ULift.{u} (Fin x.2.2.down)
  map f := ↾fun v => ⟨v.down.cast (congrArg (fun x => x.2.down) f.property)⟩
  map_id _ := by ext v; rfl
  map_comp _ _ := by ext v; rfl

private def slotFamily (A : C ⥤ Type u) :
    NegativeFamily (NegativeTail.constant ((Functor.const C).obj (ULift.{u} Nat)))
      (slots A) where
  tail := {
    restriction := { app _ := ↾fun v => v, naturality _ _ _ := rfl }
    identity _ _ _ := rfl
    composition _ _ _ := rfl }
  preserves := by ext x v; rfl

theorem dependent_slot_restrict (x : (diagram A).Elements) (n : Nat) (v : Fin n) :
    (slotFamily A).restrictArgument x ⟨n⟩ ⟨v⟩ = ⟨v⟩ :=
  eq_of_heq ((slotFamily A).restrictArgument_heq x ⟨n⟩ ⟨v⟩)

theorem dependent_slot_empty (c : C) (R : Behavior A c) :
    IsEmpty ((slots A).obj ⟨c, ⟨R, ⟨0⟩⟩⟩) := by
  change IsEmpty (ULift (Fin 0))
  infer_instance

theorem dependent_slot_inhabited (c : C) (R : Behavior A c) :
    Nonempty ((slots A).obj ⟨c, ⟨R, ⟨3⟩⟩⟩) := ⟨⟨⟨2, show 2 < 3 by decide⟩⟩⟩

end MinervaOrder.FutureEvidence.Refinement.NegativeFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.membership_not_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.membership_not_negative

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.constant_projection_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.constant_projection_not_injective

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.dependent_slot_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.dependent_slot_restrict

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.dependent_slot_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.dependent_slot_empty

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.dependent_slot_inhabited' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.dependent_slot_inhabited
