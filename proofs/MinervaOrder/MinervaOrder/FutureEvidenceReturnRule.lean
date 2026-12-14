import MinervaOrder.FutureEvidenceReturnPositive
import MinervaOrder.FutureEvidenceDerivation

/-!
# A constructed signed return rule

The unit negative tail, positive dictionary, and singleton body are constructed.
Postcomposition still requires a `PositiveMap`, including its preservation law.
-/

namespace MinervaOrder.FutureEvidence.ReturnAdmission

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement DependentExtension

universe u

variable {C : Type u} [Category.{u} C] (A : C ⥤ Type u)

noncomputable def body : Body (positiveMotive A) where
  app x := ↾fun _ => Behavior.pure ⟨x.2.1, rfl⟩
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro t
    change Behavior.pure (B := totalFamily A)
        (c := (CategoryOfElements.map (unitLift (tail A))).obj y) ⟨y.2.1, rfl⟩ =
      (Behavior.pure (B := totalFamily A)
        (c := (CategoryOfElements.map (unitLift (tail A))).obj x) ⟨x.2.1, rfl⟩).restrict
        ((CategoryOfElements.map (unitLift (tail A))).map f)
    rw [Behavior.restrict_pure]
    apply congrArg Behavior.pure
    apply Subtype.ext
    exact (congrArg Sigma.fst f.property).symm

noncomputable def derivation : Derivation A (tail A) (negative A) (positiveMotive A) (positiveFamily A) :=
  .body (body A)

theorem interpret_pure (c : C) (a : A.obj c) :
    (derivation A).interpret.val.app ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ PUnit.unit =
      (Behavior.pure ⟨a, rfl⟩ : Behavior (totalFamily A) ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩) :=
  congrArg (fun s => s.app ⟨c, ⟨a, PUnit.unit⟩⟩ PUnit.unit)
    (unit_law (positiveFamily A) (body A))

theorem interpret_algebraic :
    AlgebraicSection.Algebraic (positiveFamily A) (derivation A).interpret.val :=
  (derivation A).interpret.property

theorem map_pure {Q : Algebra (totalFunctor (tail A)).Elements}
    {F : PositiveFamily (negative A) Q} (h : PositiveMap (positiveFamily A) F)
    (c : C) (a : A.obj c) :
    (Derivation.map h (derivation A)).interpret.val.app ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ PUnit.unit =
      h.map.f.app ⟨c, ⟨Behavior.pure a, PUnit.unit⟩⟩ (Behavior.pure ⟨a, rfl⟩) := by
  change h.map.f.app _ ((derivation A).interpret.val.app _ PUnit.unit) = _
  rw [interpret_pure]

/-- Remove the unit-tail context through the specified free-algebra comparison. -/
noncomputable def value (c : C) (R : Behavior A c) : Behavior (family A) ⟨c, R⟩ :=
  ((Algebra.freeReindex (totalProjection (tail A))).app (family A)).inv.f.app
    ⟨c, ⟨R, PUnit.unit⟩⟩ ((derivation A).interpret.val.app ⟨c, ⟨R, PUnit.unit⟩⟩ PUnit.unit)

theorem value_pure (c : C) (a : A.obj c) :
    value A c (Behavior.pure a) =
      Behavior.pure (B := family A) (c := ⟨c, Behavior.pure a⟩) ⟨a, rfl⟩ := by
  unfold value
  rw [interpret_pure]
  exact Behavior.extendContext_pure _ _ _

theorem fullSection_pure_rule (c : C) (a : A.obj c) :
    (fullSection A).val.f.app c (Behavior.pure a) =
      (⟨Behavior.pure a, value A c (Behavior.pure a)⟩ : (totalFunctor (motive A).A).obj c) := by
  rw [value_pure]
  exact section_pure A c a

end MinervaOrder.FutureEvidence.ReturnAdmission

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.body

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.derivation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.derivation

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.interpret_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.interpret_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.interpret_algebraic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.interpret_algebraic

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.map_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.map_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.value

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.value_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.value_pure

/-- info: 'MinervaOrder.FutureEvidence.ReturnAdmission.fullSection_pure_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.ReturnAdmission.fullSection_pure_rule
