import MinervaOrder.FutureEvidenceCallableTransform
import MinervaOrder.FutureEvidenceDependentFamily
import MinervaOrder.FunctorToTypesTelescope

/-!
# Dependent affine closures on arbitrary native payloads

The closure is an ordinary section of the existing computation product.
Evaluation includes arguments born after the closure's initial world.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure

open CategoryTheory FunctorToTypesSlice

universe u

variable (Atom : Type u)

abbrev context : Finset Atom ⥤ Type u := totalFunctor (Payload.family Atom)

abbrev projection : context Atom ⟶ NativeCallable.diagram Atom :=
  totalProjection (Payload.family Atom)

def resultFamily : (context Atom).Elements ⥤ Type u :=
  unflattenElements (Payload.family Atom) ⋙ Output.family Atom

noncomputable def resultAlgebra : Algebra (context Atom).Elements :=
  monad.free.obj (resultFamily Atom)

noncomputable def singletonBody : Section (resultAlgebra Atom).A :=
  (Output.resultSection Atom).precompose (unflattenElements (Payload.family Atom)) ≫
    unit (resultFamily Atom)

theorem singletonBody_apply (x : (context Atom).Elements) :
    (singletonBody Atom).app x PUnit.unit = Behavior.pure (Output.transform x.2.2) := rfl

noncomputable def computation : Algebra (NativeCallable.diagram Atom).Elements :=
  Algebra.dependentProductObj (projection Atom) (resultAlgebra Atom)

noncomputable def value : Section (computation Atom).A :=
  (Algebra.valueDependentProductAdjunction (projection Atom)).homEquiv _ _ (singletonBody Atom)

theorem evaluation (x : (context Atom).Elements) :
    (Algebra.dependentProductEvaluation (projection Atom) (resultAlgebra Atom).A).app x
      ((value Atom).app ((CategoryOfElements.map (projection Atom)).obj x) PUnit.unit) =
        Behavior.pure (Output.transform x.2.2) := by
  have beta := ((Algebra.valueDependentProductAdjunction (projection Atom)).homEquiv
    ((Functor.const (NativeCallable.diagram Atom).Elements).obj PUnit)
    (resultAlgebra Atom).A).symm_apply_apply (singletonBody Atom)
  rw [Adjunction.homEquiv_counit] at beta
  exact congrArg (fun body => body.app x PUnit.unit) beta

theorem at_future (c : (NativeCallable.diagram Atom).Elements)
    (x : (context Atom).Elements)
    (f : c ⟶ (CategoryOfElements.map (projection Atom)).obj x) :
    (Algebra.dependentFamilyEquiv (projection Atom) (resultAlgebra Atom).A c
      ((value Atom).app c PUnit.unit)).app f = Behavior.pure (Output.transform x.2.2) := by
  rw [Algebra.dependentFamilyEquiv_apply]
  have natural := (value Atom).naturality_apply f PUnit.unit
  exact (congrArg
    (fun q => (Algebra.dependentProductEvaluation (projection Atom) (resultAlgebra Atom).A).app x q)
    natural.symm).trans (evaluation Atom x)

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.resultFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.resultFamily

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.resultAlgebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.resultAlgebra

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.singletonBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.singletonBody

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.singletonBody_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.singletonBody_apply

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.computation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.computation

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.evaluation

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.at_future' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.Closure.at_future
