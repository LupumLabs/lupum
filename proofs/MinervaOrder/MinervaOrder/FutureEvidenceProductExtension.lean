import MinervaOrder.FutureEvidencePositiveCurrying
import MinervaOrder.FutureEvidenceSingletonCurrying

/-!
# Dependent product evaluation commutes with extension

The singleton body restricts the complete negative context, including the
actual dependent argument, before evaluation.
-/

namespace MinervaOrder.FutureEvidence.Refinement.NegativeFamily

open CategoryTheory FunctorToTypesSlice DependentExtension

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}
  {Θ : (FutureEvidence.diagram A).Elements ⥤ Type u}
  {N : NegativeTail Θ} {D : (totalFunctor Θ).Elements ⥤ Type u}
  (F : NegativeFamily N D)
  {P : Algebra (totalFunctor (negativeComprehension D)).Elements}

noncomputable def curryBody (b : Body P) :
    Body ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P) :=
  TailSubstitution.curryBody F.projection b

noncomputable def evaluationBody
    (b : Body ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P)) : Body P :=
  TailSubstitution.evaluationBody F.projection b

theorem evaluationBody_apply
    (b : Body ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P))
    (x : (singletonContext (negativeComprehension D)).Elements) :
    (F.evaluationBody b).app x PUnit.unit =
      (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app
        ((CategoryOfElements.map (unitLift (negativeComprehension D))).obj x)
        (b.app ((CategoryOfElements.map (TailSubstitution.onSingleton F.projection)).obj x) PUnit.unit) := rfl

theorem extend_evaluation (G : PositiveFamily F.tail P)
    (b : Body ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P)) :
    (extend (F.positiveProduct G) b).precompose (CategoryOfElements.map (totalNatTrans F.projection.map)) ≫
        (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A) =
      extend G (F.evaluationBody b) := by
  rw [← TailSubstitution.extend_pull]
  exact extend_map (F.positiveEvaluation G) (TailSubstitution.body F.projection b)

theorem extend_evaluation_apply (G : PositiveFamily F.tail P)
    (b : Body ((Algebra.dependentProduct (totalNatTrans F.projection.map)).obj P))
    (x : (totalFunctor (negativeComprehension D)).Elements) :
    (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app x
        ((extend (F.positiveProduct G) b).app
          ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x) PUnit.unit) =
      (extend G (F.evaluationBody b)).app x PUnit.unit :=
  congrArg (fun k => k.app x PUnit.unit) (F.extend_evaluation G b)

theorem extend_curryBody_evaluation (G : PositiveFamily F.tail P) (b : Body P) :
    (extend (F.positiveProduct G) (F.curryBody b)).precompose
        (CategoryOfElements.map (totalNatTrans F.projection.map)) ≫
          Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A =
      extend G b := by
  rw [F.extend_evaluation]
  exact congrArg (extend G) (TailSubstitution.evaluationBody_curryBody F.projection b)

theorem extend_curryBody_evaluation_apply (G : PositiveFamily F.tail P) (b : Body P)
    (x : (totalFunctor (negativeComprehension D)).Elements) :
    (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app x
        ((extend (F.positiveProduct G) (F.curryBody b)).app
          ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x) PUnit.unit) =
      (extend G b).app x PUnit.unit :=
  congrArg (fun k => k.app x PUnit.unit) (F.extend_curryBody_evaluation G b)

theorem extend_curry_evaluation {Y : Algebra (totalFunctor Θ).Elements}
    {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (b : PositiveMap (F.projection.positiveFamily H) G) (q : Body Y) :
    Functor.whiskerLeft (CategoryOfElements.map (totalNatTrans F.projection.map))
        (extend H q ≫ (F.positiveCurry b).map.f) ≫
        Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A =
      extend G (mapBody b.map (TailSubstitution.body F.projection q)) := by
  calc
    _ = (extend H q).precompose (CategoryOfElements.map (totalNatTrans F.projection.map)) ≫ b.map.f := by
      ext x t
      exact F.positiveCurry_evaluation b x _
    _ = _ := by
      rw [← TailSubstitution.extend_pull F.projection H q]
      exact extend_map b (TailSubstitution.body F.projection q)

theorem extend_curry_evaluation_apply {Y : Algebra (totalFunctor Θ).Elements}
    {H : PositiveFamily N Y} {G : PositiveFamily F.tail P}
    (b : PositiveMap (F.projection.positiveFamily H) G) (q : Body Y)
    (x : (totalFunctor (negativeComprehension D)).Elements) :
    (Algebra.dependentProductEvaluation (totalNatTrans F.projection.map) P.A).app x
      ((F.positiveCurry b).map.f.app ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x)
        ((extend H q).app ((CategoryOfElements.map (totalNatTrans F.projection.map)).obj x) PUnit.unit)) =
      (extend G (mapBody b.map (TailSubstitution.body F.projection q))).app x PUnit.unit :=
  congrArg (fun k => k.app x PUnit.unit) (F.extend_curry_evaluation b q)

end MinervaOrder.FutureEvidence.Refinement.NegativeFamily

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.evaluationBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.evaluationBody

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.evaluationBody_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.evaluationBody_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_evaluation_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_evaluation_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curry_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curry_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curry_evaluation_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curry_evaluation_apply

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.curryBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.curryBody

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curryBody_evaluation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curryBody_evaluation

/-- info: 'MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curryBody_evaluation_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Refinement.NegativeFamily.extend_curryBody_evaluation_apply
