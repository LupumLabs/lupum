import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientEncoding
import Minerva.Experiments.FutureEvidence.FutureEvidenceCallablePairOperations

/-!
# Existing unary programs have normalized coefficient pairs

The supplied layout covers every constant seed birth. Structural normalization
retains that layout and denotes the original program on all native inputs.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat} {root : Finset Atom}

namespace CallablePair

def constant (p : Formula static fresh) : CallablePair static fresh :=
  ⟨p, p, fun _ _ => le_refl _⟩

def identity : CallablePair static fresh :=
  ⟨.empty, .const none, by intro _ _; exact Bool.false_le _⟩

theorem observe_constant (p : Formula static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
    (constant p).observe fixed input bit = p.eval fixed input := by
  change (p.eval fixed input || (p.eval fixed input && bit)) = _
  exact (by decide : ∀ a b : Bool, (a || (a && b)) = a) _ _

theorem observe_identity (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
    (identity : CallablePair static fresh).observe fixed input bit = bit := by
  simp [identity, observe, Formula.eval, Expr.truth, constantBits]

end CallablePair

namespace ProgramEncoding

def Covered (layout : Layout Atom static fresh root)
    (p : Program (unitDisplay Atom) 1 root) : Prop :=
  p.AllConstants fun w => ∀ s ∈ w, WordEncoding.Covered layout s

def normalize (layout : Layout Atom static fresh root) :
    Program (unitDisplay Atom) 1 root → CallablePair static fresh
  | .var _ => .identity
  | .empty => .constant .empty
  | .const w => .constant (WordEncoding.word layout w)
  | .union p q => (normalize layout p).join (normalize layout q)
  | .inter p q => (normalize layout p).meet (normalize layout q)

theorem normalize_observed (layout : Layout Atom static fresh root)
    (p : Program (unitDisplay Atom) 1 root) (covered : Covered layout p)
    {target : Finset Atom} (f : root ⟶ target) (bit : Bool) :
    (normalize layout p).observe (fun i => decide (layout.names (.inl i) ∈ target))
      (fun i => decide (layout.names (.inr i) ∈ target)) bit =
    p.truth (fun w : List (Seed (unitDisplay Atom) root) =>
      decide (PUnit.unit ∈ (denote w).app f)) (fun _ => bit) := by
  classical
  induction p with
  | var i => exact CallablePair.observe_identity _ _ bit
  | empty => simp [normalize, CallablePair.observe_constant, Formula.eval, Expr.truth]
  | const w =>
    rw [normalize, CallablePair.observe_constant]
    rw [← Formula.word_observed _ layout f, WordEncoding.word_realizes layout w covered]
    rfl
  | union p q hp hq =>
    exact (CallablePair.observe_join _ _ _ _ bit).trans (congrArg₂ (· || ·) (hp covered.1) (hq covered.2))
  | inter p q hp hq =>
    exact (CallablePair.observe_meet _ _ _ _ bit).trans (congrArg₂ (· && ·) (hp covered.1) (hq covered.2))

theorem normalize_value (layout : Layout Atom static fresh root)
    (p : Program (unitDisplay Atom) 1 root) (covered : Covered layout p) :
    (normalize layout p).value layout = p.decode := by
  classical
  apply Subtype.ext
  funext target f input
  apply Behavior.ext
  intro endpoint g
  apply Finset.ext
  intro b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  rw [CallablePair.mem_value, normalize_observed layout p covered (f ≫ g)]
  change _ ↔ PUnit.unit ∈ (p.meaning target f input).app g
  rw [Unit.Program.mem_meaning]
  have same : (fun _ : Fin 1 => decide (PUnit.unit ∈ (input 0).app g)) =
      (fun i => decide (PUnit.unit ∈ (input i).app g)) := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [same]

theorem normalize_program (layout : Layout Atom static fresh root)
    (p : Program (unitDisplay Atom) 1 root) (covered : Covered layout p) :
    Program.decode ((normalize layout p).program layout) = p.decode :=
  normalize_value layout p covered

theorem normalized_equal_iff (layout : Layout Atom static fresh root)
    (p q : Program (unitDisplay Atom) 1 root) (hp : Covered layout p) (hq : Covered layout q) :
    p.decode = q.decode ↔
      (normalize layout p).lower.Equivalent (normalize layout q).lower ∧
      (normalize layout p).upper.Equivalent (normalize layout q).upper := by
  rw [← normalize_value layout p hp, ← normalize_value layout q hq, CallablePair.value_eq_iff]

end ProgramEncoding
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.constant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.constant

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.identity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.identity

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_constant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_constant

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_identity' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_identity

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize_observed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize_value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalize_program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalized_equal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.ProgramEncoding.normalized_equal_iff
