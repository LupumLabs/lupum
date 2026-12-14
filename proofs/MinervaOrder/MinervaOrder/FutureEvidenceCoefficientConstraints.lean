import MinervaOrder.FutureEvidencePolynomial

/-!
# Shared constraints on represented unit coefficients

Static generators and fresh generators have separate index types. Equality
quantifies over their complete Boolean valuations, not one current table.
The same coefficient tuple interprets every occurrence in a system.
-/

namespace MinervaOrder.FutureEvidence.Polynomial

universe u

theorem Expr.truth_substitute {arity next : Nat} {Constant : Type u}
    (p : Expr arity Constant) (terms : Fin arity → Expr next Constant)
    (constant : Constant → Bool) (input : Fin next → Bool) :
    (p.substitute terms).truth constant input =
      p.truth constant (fun i => (terms i).truth constant input) := by
  induction p <;> simp_all [substitute, truth]

namespace Coefficients

/-- `none` is top; `some i` is a fixed static generator. -/
abbrev Formula (static fresh : Nat) := Expr fresh (Option (Fin static))

variable {static fresh arity clauses : Nat}

def constantBits (bits : Fin static → Bool) : Option (Fin static) → Bool
  | none => true
  | some i => bits i

def Formula.eval (p : Formula static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) : Bool :=
  p.truth (constantBits fixed) input

def Formula.Equivalent (p q : Formula static fresh) : Prop :=
  ∀ fixed input, p.eval fixed input = q.eval fixed input

structure Equation (static arity : Nat) where
  left : Formula static arity
  right : Formula static arity

def Equation.Holds (e : Equation static arity)
    (coefficients : Fin arity → Formula static fresh) : Prop :=
  ∀ fixed input,
    e.left.eval fixed (fun i => (coefficients i).eval fixed input) =
      e.right.eval fixed (fun i => (coefficients i).eval fixed input)

theorem Equation.holds_iff_substitute (e : Equation static arity)
    (coefficients : Fin arity → Formula static fresh) :
    e.Holds coefficients ↔
      Formula.Equivalent (e.left.substitute coefficients) (e.right.substitute coefficients) := by
  simp only [Holds, Formula.Equivalent, Formula.eval, Expr.truth_substitute]

theorem Equation.not_holds_iff (e : Equation static arity)
    (coefficients : Fin arity → Formula static fresh) :
    ¬ e.Holds coefficients ↔ ∃ fixed input,
      e.left.eval fixed (fun i => (coefficients i).eval fixed input) ≠
        e.right.eval fixed (fun i => (coefficients i).eval fixed input) := by
  classical
  simp only [Holds, not_forall]

structure System (static arity clauses : Nat) where
  equations : List (Equation static arity)
  negative : Fin clauses → List (Equation static arity)
  current : List (Fin arity × Bool)

/-- Every negative clause must contain a disequality of whole coefficients. -/
structure System.Realizes (system : System static arity clauses)
    (coefficients : Fin arity → Formula static fresh) : Prop where
  equations : ∀ e ∈ system.equations, e.Holds coefficients
  negative : ∀ j, ∃ e ∈ system.negative j, ¬ e.Holds coefficients
  current : ∀ observation ∈ system.current,
    (coefficients observation.1).eval (fun _ => false) (fun _ => false) = observation.2

theorem Formula.eval_substitute {next : Nat} (p : Formula static fresh)
    (terms : Fin fresh → Formula static next) (fixed : Fin static → Bool)
    (input : Fin next → Bool) :
    Formula.eval (p.substitute terms) fixed input =
      p.eval fixed (fun i => (terms i).eval fixed input) :=
  p.truth_substitute terms (constantBits fixed) input

theorem Equation.holds_substitute {next : Nat} (e : Equation static arity)
    (coefficients : Fin arity → Formula static fresh)
    (terms : Fin fresh → Formula static next) (holds : e.Holds coefficients) :
    e.Holds (fun i => (coefficients i).substitute terms) := by
  intro fixed input
  simpa only [Formula.eval_substitute] using
    holds fixed (fun i => (terms i).eval fixed input)

end Coefficients
end MinervaOrder.FutureEvidence.Polynomial

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Expr.truth_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Expr.truth_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.holds_iff_substitute' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.holds_iff_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.not_holds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.not_holds_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_substitute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.eval_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.holds_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Equation.holds_substitute
