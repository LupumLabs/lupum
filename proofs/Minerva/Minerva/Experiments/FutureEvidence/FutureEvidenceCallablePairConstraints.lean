import MinervaOrder.FutureEvidenceCallablePairs
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientBounds

/-!
# Shared coefficient constraints admit callable pairs

Pair references preserve the solver's existing indices. Admission requires the
actual normalization equation in the system. Pair inequality is one clause
with two possible coefficient failures.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open Unrestricted.Callable

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom}
variable {static fresh arity clauses : Nat}

namespace CallablePair

structure Ref (arity : Nat) where
  lower : Fin arity
  upper : Fin arity

def Ref.normalization (ref : Ref arity) : Equation static arity :=
  ⟨.inter (.var ref.lower) (.var ref.upper), .var ref.lower⟩

def Ref.equalities (left right : Ref arity) : List (Equation static arity) :=
  [⟨.var left.lower, .var right.lower⟩, ⟨.var left.upper, .var right.upper⟩]

def Ref.observations (ref : Ref arity) : Table → List (Fin arity × Bool)
  | .empty => [(ref.upper, false)]
  | .identity => [(ref.lower, false), (ref.upper, true)]
  | .top => [(ref.lower, true)]

def Ref.realize (ref : Ref arity) (coefficients : Fin arity → Formula static fresh)
    (normal : ref.normalization.Holds coefficients) : CallablePair static fresh where
  lower := coefficients ref.lower
  upper := coefficients ref.upper
  normalized := by
    intro fixed input
    have equal := normal fixed input
    change ((coefficients ref.lower).eval fixed input && (coefficients ref.upper).eval fixed input) =
      (coefficients ref.lower).eval fixed input at equal
    cases lower : (coefficients ref.lower).eval fixed input <;>
      cases upper : (coefficients ref.upper).eval fixed input <;>
      simp_all [Bool.le_iff_imp]

theorem Ref.value_eq_iff (left right : Ref arity) (coefficients : Fin arity → Formula static fresh)
    (left_normal : left.normalization.Holds coefficients)
    (right_normal : right.normalization.Holds coefficients)
    (layout : Layout Atom static fresh root) :
    (left.realize coefficients left_normal).value layout =
        (right.realize coefficients right_normal).value layout ↔
      ∀ equation ∈ left.equalities right, equation.Holds coefficients := by
  rw [CallablePair.value_eq_iff]
  simp [Ref.realize, Ref.equalities, Equation.Holds, Formula.Equivalent, Formula.eval, Expr.truth]

theorem Ref.value_ne_iff (left right : Ref arity) (coefficients : Fin arity → Formula static fresh)
    (left_normal : left.normalization.Holds coefficients)
    (right_normal : right.normalization.Holds coefficients)
    (layout : Layout Atom static fresh root) :
    (left.realize coefficients left_normal).value layout ≠
        (right.realize coefficients right_normal).value layout ↔
      ∃ equation ∈ left.equalities right, ¬ equation.Holds coefficients := by
  classical
  rw [ne_eq, Ref.value_eq_iff]
  simp only [not_forall, exists_prop]

theorem Ref.table_realize (ref : Ref arity) (coefficients : Fin arity → Formula static fresh)
    (normal : ref.normalization.Holds coefficients) (expected : Table)
    (observed : ∀ observation ∈ ref.observations expected,
      (coefficients observation.1).eval (fun _ => false) (fun _ => false) = observation.2) :
    (ref.realize coefficients normal).table = expected := by
  have normalized := (ref.realize coefficients normal).normalized (fun _ => false) (fun _ => false)
  cases expected with
  | empty =>
    have upper := observed (ref.upper, false) (by simp [Ref.observations])
    have lower : (coefficients ref.lower).eval (fun _ => false) (fun _ => false) = false := by
      change (coefficients ref.lower).eval _ _ ≤ (coefficients ref.upper).eval _ _ at normalized
      rw [upper] at normalized
      cases lower : (coefficients ref.lower).eval (fun _ => false) (fun _ => false) <;>
        simp_all [Bool.le_iff_imp]
    simp [table, Ref.realize, lower, upper]
  | identity =>
    have lower := observed (ref.lower, false) (by simp [Ref.observations])
    have upper := observed (ref.upper, true) (by simp [Ref.observations])
    simp [table, Ref.realize, lower, upper]
  | top =>
    have lower := observed (ref.lower, true) (by simp [Ref.observations])
    simp [table, Ref.realize, lower]

structure Admitted (system : System static arity clauses) where
  ref : Ref arity
  normalization : ref.normalization ∈ system.equations

variable {system : System static arity clauses}

def Admitted.pair (admitted : Admitted system) (bounds : CommonBounds system) :
    CallablePair static clauses :=
  admitted.ref.realize bounds.code (bounds.realizes.equations _ admitted.normalization)

def Admitted.program (admitted : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) : Program (unitDisplay Atom) 1 root :=
  (admitted.pair bounds).program layout

noncomputable def Admitted.value (admitted : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) : Unit.Unary Atom root :=
  (admitted.program bounds layout).decode

theorem Admitted.decode_program (admitted : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) :
    (admitted.program bounds layout).decode = admitted.value bounds layout := rfl

theorem Admitted.value_eq (left right : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root)
    (included : ∀ equation ∈ left.ref.equalities right.ref, equation ∈ system.equations) :
    left.value bounds layout = right.value bounds layout := by
  apply (left.ref.value_eq_iff right.ref bounds.code _ _ layout).mpr
  intro equation member
  exact bounds.realizes.equations equation (included equation member)

theorem Admitted.value_ne (left right : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (clause : Fin clauses)
    (equals : system.negative clause = left.ref.equalities right.ref) :
    left.value bounds layout ≠ right.value bounds layout := by
  apply (left.ref.value_ne_iff right.ref bounds.code _ _ layout).mpr
  rw [← equals]
  exact bounds.realizes.negative clause

theorem Admitted.current_table (admitted : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root) (expected : Table)
    (included : ∀ observation ∈ admitted.ref.observations expected, observation ∈ system.current) :
    Unit.current (admitted.value bounds layout) = expected.apply := by
  change Unit.current ((admitted.pair bounds).value layout) = _
  rw [CallablePair.current_table]
  apply congrArg Table.apply
  apply admitted.ref.table_realize bounds.code _ expected
  intro observation member
  exact bounds.realizes.current observation (included observation member)

theorem Admitted.value_top (admitted : Admitted system) (bounds : CommonBounds system)
    (layout : Layout Atom static clauses root)
    (included : ∀ observation ∈ admitted.ref.observations .top, observation ∈ system.current) :
    admitted.value bounds layout = Unit.top root := by
  apply Unit.top_unique
  exact congrFun (admitted.current_table bounds layout .top included) false

end CallablePair
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.realize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.realize

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.value_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.value_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.value_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.value_ne_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.table_realize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Ref.table_realize

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.pair

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.decode_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.decode_program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_eq

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_ne

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.current_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.current_table

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.Admitted.value_top
