import MinervaOrder.FutureEvidenceCallablePairs

/-!
# Native operations on normalized callable coefficients

Composition, union, and intersection construct normalized formula pairs and
agree with the existing program and callable operations on every native input.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair

open CategoryTheory Seeds Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {root : Finset Atom} {static fresh : Nat}

def join (left right : CallablePair static fresh) : CallablePair static fresh where
  lower := .union left.lower right.lower
  upper := .union left.upper right.upper
  normalized := by
    intro fixed input
    change (left.lower.eval fixed input || right.lower.eval fixed input) ≤
      (left.upper.eval fixed input || right.upper.eval fixed input)
    exact (by decide : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a || c) ≤ (b || d))
      _ _ _ _ (left.normalized fixed input) (right.normalized fixed input)

def meet (left right : CallablePair static fresh) : CallablePair static fresh where
  lower := .inter left.lower right.lower
  upper := .inter left.upper right.upper
  normalized := by
    intro fixed input
    change (left.lower.eval fixed input && right.lower.eval fixed input) ≤
      (left.upper.eval fixed input && right.upper.eval fixed input)
    exact (by decide : ∀ a b c d : Bool, a ≤ b → c ≤ d → (a && c) ≤ (b && d))
      _ _ _ _ (left.normalized fixed input) (right.normalized fixed input)

def compose (outer inner : CallablePair static fresh) : CallablePair static fresh where
  lower := .union outer.lower (.inter outer.upper inner.lower)
  upper := .union outer.lower (.inter outer.upper inner.upper)
  normalized := by
    intro fixed input
    change (outer.lower.eval fixed input || (outer.upper.eval fixed input && inner.lower.eval fixed input)) ≤
      (outer.lower.eval fixed input || (outer.upper.eval fixed input && inner.upper.eval fixed input))
    exact (by decide : ∀ a b c d : Bool, c ≤ d → (a || (b && c)) ≤ (a || (b && d)))
      _ _ _ _ (inner.normalized fixed input)

theorem observe_join (left right : CallablePair static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
    (left.join right).observe fixed input bit =
      (left.observe fixed input bit || right.observe fixed input bit) := by
  change ((left.lower.eval fixed input || right.lower.eval fixed input) ||
    ((left.upper.eval fixed input || right.upper.eval fixed input) && bit)) = _
  exact (by decide : ∀ a b c d x : Bool,
    ((a || c) || ((b || d) && x)) = ((a || (b && x)) || (c || (d && x)))) _ _ _ _ _

theorem observe_meet (left right : CallablePair static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
    (left.meet right).observe fixed input bit =
      (left.observe fixed input bit && right.observe fixed input bit) := by
  change ((left.lower.eval fixed input && right.lower.eval fixed input) ||
    ((left.upper.eval fixed input && right.upper.eval fixed input) && bit)) = _
  exact (by decide : ∀ a b c d x : Bool, a ≤ b → c ≤ d →
    ((a && c) || ((b && d) && x)) = ((a || (b && x)) && (c || (d && x))))
      _ _ _ _ _ (left.normalized fixed input) (right.normalized fixed input)

theorem observe_compose (outer inner : CallablePair static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
    (outer.compose inner).observe fixed input bit =
      outer.observe fixed input (inner.observe fixed input bit) := by
  change ((outer.lower.eval fixed input || (outer.upper.eval fixed input && inner.lower.eval fixed input)) ||
    ((outer.lower.eval fixed input || (outer.upper.eval fixed input && inner.upper.eval fixed input)) && bit)) = _
  exact (by decide : ∀ a b c d x : Bool,
    ((a || (b && c)) || ((a || (b && d)) && x)) = (a || (b && (c || (d && x))))) _ _ _ _ _

theorem value_join (left right : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    (left.join right).value layout =
      Program.decode (.union (left.program layout) (right.program layout)) := by
  classical
  apply Subtype.ext
  funext target f input
  apply Behavior.ext
  intro endpoint g
  apply Finset.ext
  intro b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  change PUnit.unit ∈ (((left.join right).value layout).val target f input).app g ↔
    PUnit.unit ∈ ((((left.value layout).val target f input).union
      ((right.value layout).val target f input)).app g)
  simp only [Behavior.union, Finset.mem_union]
  rw [mem_value, mem_value, mem_value, observe_join, Bool.or_eq_true]

theorem value_meet (left right : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    (left.meet right).value layout =
      Program.decode (.inter (left.program layout) (right.program layout)) := by
  classical
  apply Subtype.ext
  funext target f input
  apply Behavior.ext
  intro endpoint g
  apply Finset.ext
  intro b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  change PUnit.unit ∈ (((left.meet right).value layout).val target f input).app g ↔
    PUnit.unit ∈ (nativeMeet ((left.value layout).val target f input)
      ((right.value layout).val target f input)).app g
  simp only [nativeMeet, Finset.mem_inter]
  rw [mem_value, mem_value, mem_value, observe_meet, Bool.and_eq_true]

theorem value_compose (outer inner : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    (outer.compose inner).value layout =
      (outer.value layout).substitute (fun _ => inner.value layout) := by
  classical
  apply Subtype.ext
  funext target f input
  apply Behavior.ext
  intro endpoint g
  apply Finset.ext
  intro b
  have unit : b = PUnit.unit := Subsingleton.elim _ _
  subst b
  change PUnit.unit ∈ (((outer.compose inner).value layout).val target f input).app g ↔
    PUnit.unit ∈ ((outer.value layout).val target f
      (fun _ => (inner.value layout).val target f input)).app g
  rw [mem_value, mem_value, observe_compose]
  have observed : decide (PUnit.unit ∈ ((inner.value layout).val target f input).app g) =
      inner.observe (fun i => decide (layout.names (.inl i) ∈ endpoint))
        (fun i => decide (layout.names (.inr i) ∈ endpoint))
        (decide (PUnit.unit ∈ (input 0).app g)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, mem_value]
  rw [observed]

theorem decode_composed_program (outer inner : CallablePair static fresh)
    (layout : Layout Atom static fresh root) :
    ((outer.compose inner).program layout).decode =
      Program.decode ((outer.program layout).substitute (fun _ => inner.program layout)) := by
  rw [Program.decode_substitute]
  exact value_compose outer inner layout

end MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.join' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.join

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.meet' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.meet

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.compose' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.compose

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_join' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_join

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_meet' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_meet

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_compose' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_compose

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_join' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_join

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_meet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_meet

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_compose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_compose

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.decode_composed_program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.decode_composed_program
