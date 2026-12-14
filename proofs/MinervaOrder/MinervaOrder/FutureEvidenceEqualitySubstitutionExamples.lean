import MinervaOrder.FutureEvidenceEqualitySubstitution
import MinervaOrder.FutureEvidenceSafety

/-!
# Aliasing and assignment coverage have different variance

The diagonal identifies two source variables and loses exactness. A projection
forgets an independent native input, is noninjective, and retains coverage.
All equality claims concern complete native behaviors at every future root.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples

open CategoryTheory Seeds
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable {root : Finset Atom}

def diagonal : Fin 2 → Expr 1 (List (Seed B root)) := fun _ => .var 0

def projection : Fin 1 → Expr 2 (List (Seed B root)) := fun _ => .var 0

omit [DecidableEq Atom] in
theorem variables_not_equal (w : Containment.Rooted root) (b : B.obj w.val) :
    ¬ EqualAt (.var 0 : Expr 2 (List (Seed B root))) (.var 1) w := by
  intro same
  have result := same w.val (Finset.Subset.refl _)
    (fun i => if i = 0 then Behavior.empty else Behavior.pure b)
  exact Safety.empty_ne_pure b (by simpa only [Expr.eval, ↓reduceIte, Fin.isValue,
    Fin.reduceEq] using result)

omit [DecidableEq Atom] in
theorem diagonal_equal (w : Containment.Rooted root) :
    EqualAt ((.var 0 : Expr 2 (List (Seed B root))).substitute diagonal)
      ((Expr.var 1 : Expr 2 (List (Seed B root))).substitute diagonal) w := by
  intro target later input
  rfl

def variablesCertificate (witness : ∀ w : Containment.Rooted root, B.obj w.val) :
    ExactEquality (.var 0 : Expr 2 (List (Seed B root))) (.var 1) where
  basis := []
  sound _ covered := by simp [Containment.Covers] at covered
  complete w same := False.elim (variables_not_equal w (witness w) same)

omit [DecidableEq Atom] in
theorem diagonal_loses_exactness (witness : ∀ w : Containment.Rooted root, B.obj w.val)
    (w : Containment.Rooted root) :
    EqualAt ((.var 0 : Expr 2 (List (Seed B root))).substitute diagonal)
        ((Expr.var 1 : Expr 2 (List (Seed B root))).substitute diagonal) w ∧
      ¬ Containment.Covers ((variablesCertificate witness).substituteSound diagonal).basis w.val := by
  exact ⟨diagonal_equal w, by simp [ExactEquality.substituteSound, SoundEquality.substitute,
    variablesCertificate, Containment.Covers]⟩

omit [DecidableEq Atom] in
theorem diagonal_not_surjective (w : Containment.Rooted root) (b : B.obj w.val) :
    ¬ AssignmentSurjective (diagonal (B := B)) w := by
  intro covers
  exact variables_not_equal w b
    ((equalAt_substitute_iff diagonal w covers).mp (diagonal_equal w))

omit [DecidableEq Atom] in
/-- A particular pair can retain exactness without covering every assignment. -/
theorem reflexive_keeps_exact_basis (w : Containment.Rooted root) (b : B.obj w.val) :
    ∃ certificate : ExactEquality
        ((.var 0 : Expr 2 (List (Seed B root))).substitute diagonal)
        ((.var 0 : Expr 2 (List (Seed B root))).substitute diagonal),
      certificate.basis = (ExactEquality.refl (.var 0 : Expr 2 (List (Seed B root)))).basis ∧
        ¬ AssignmentSurjective (diagonal (B := B)) w :=
  ⟨ExactEquality.refl _, rfl, diagonal_not_surjective w b⟩

omit [DecidableEq Atom] in
theorem projection_surjective (w : Containment.Rooted root) :
    AssignmentSurjective (projection (B := B)) w := by
  intro target later input
  refine ⟨fun _ => input 0, ?_⟩
  funext i
  exact congrArg input (Subsingleton.elim 0 i)

omit [DecidableEq Atom] in
theorem projection_reflects_equality (p q : Expr 1 (List (Seed B root)))
    (w : Containment.Rooted root) :
    EqualAt (p.substitute projection) (q.substitute projection) w ↔ EqualAt p q w :=
  equalAt_substitute_iff projection w (projection_surjective w)

omit [DecidableEq Atom] in
theorem projection_not_injective (b : B.obj root) :
    ¬ Function.Injective (fun input : Fin 2 → Behavior B root =>
      fun i : Fin 1 => (projection i).eval denote input) := by
  intro injective
  have same : (fun i : Fin 1 => (projection i).eval denote (fun _ => Behavior.empty)) =
      (fun i : Fin 1 => (projection i).eval denote
        (fun j => if j = 0 then Behavior.empty else Behavior.pure b)) := by
    funext i
    simp [projection, Expr.eval]
  have result := congrFun (injective same) 1
  exact Safety.empty_ne_pure b (by simpa using result)

end MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.variables_not_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.variables_not_equal

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal_equal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal_equal

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.variablesCertificate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.variablesCertificate

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal_loses_exactness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal_loses_exactness

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection_surjective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection_reflects_equality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection_reflects_equality

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.projection_not_injective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.diagonal_not_surjective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.reflexive_keeps_exact_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.SubstitutionExamples.reflexive_keeps_exact_basis
