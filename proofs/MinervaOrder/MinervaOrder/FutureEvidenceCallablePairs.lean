import MinervaOrder.FutureEvidenceUnitCallableCapacity

/-!
# Normalized coefficients construct actual unary callables

The lower and upper formulas denote the outputs on empty and full input.
Normalization makes whole callable identity equivalent to both coefficient
identities. Current tables observe the actual decoded program.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients

open CategoryTheory Seeds Unrestricted.Callable
open scoped Classical

universe u

variable {Atom : Type u} [DecidableEq Atom] {static fresh : Nat}
variable {root target endpoint : Finset Atom}

theorem Formula.word_observed (p : Formula static fresh) (layout : Layout Atom static fresh root)
    (f : root ⟶ target) :
    decide (PUnit.unit ∈ (denote (p.word layout)).app f) =
      p.eval (fun i => decide (layout.names (.inl i) ∈ target))
        (fun i => decide (layout.names (.inr i) ∈ target)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, Formula.word_realizes]
  rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
  exact p.mem_native layout (leOfHom f)

structure CallablePair (static fresh : Nat) where
  lower : Formula static fresh
  upper : Formula static fresh
  normalized : ∀ fixed input, lower.eval fixed input ≤ upper.eval fixed input

namespace CallablePair

def observe (pair : CallablePair static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) : Bool :=
  pair.lower.eval fixed input || (pair.upper.eval fixed input && bit)

theorem observe_false (pair : CallablePair static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) :
    pair.observe fixed input false = pair.lower.eval fixed input := by
  simp [observe]

theorem observe_true (pair : CallablePair static fresh)
    (fixed : Fin static → Bool) (input : Fin fresh → Bool) :
    pair.observe fixed input true = pair.upper.eval fixed input := by
  have normalized := pair.normalized fixed input
  cases lower : pair.lower.eval fixed input <;>
    cases upper : pair.upper.eval fixed input <;>
    simp_all [observe, Bool.le_iff_imp]

def program (pair : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    Program (unitDisplay Atom) 1 root :=
  .union (.const (pair.lower.word layout)) (.inter (.const (pair.upper.word layout)) (.var 0))

noncomputable def value (pair : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    Unit.Unary Atom root := (pair.program layout).decode

theorem mem_value (pair : CallablePair static fresh) (layout : Layout Atom static fresh root)
    (f : root ⟶ target) (input : Input (unitDisplay Atom) 1 target) (g : target ⟶ endpoint) :
    PUnit.unit ∈ ((pair.value layout).val target f input).app g ↔
      pair.observe (fun i => decide (layout.names (.inl i) ∈ endpoint))
        (fun i => decide (layout.names (.inr i) ∈ endpoint))
        (decide (PUnit.unit ∈ (input 0).app g)) = true := by
  classical
  change PUnit.unit ∈ ((pair.program layout).meaning target f input).app g ↔ _
  rw [Unit.Program.mem_meaning]
  simp only [program, Expr.truth, observe]
  rw [Formula.word_observed, Formula.word_observed]

theorem current_restrict (pair : CallablePair static fresh) (layout : Layout Atom static fresh root)
    (f : root ⟶ target) (bit : Bool) :
    Unit.current ((pair.value layout).restrict f) bit =
      pair.observe (fun i => decide (layout.names (.inl i) ∈ target))
        (fun i => decide (layout.names (.inr i) ∈ target)) bit := by
  classical
  apply Bool.eq_iff_iff.mpr
  change decide (PUnit.unit ∈ ((pair.value layout).val target (f ≫ 𝟙 target)
    (Unit.bitInput target bit)).app (𝟙 target)) = true ↔ _
  rw [decide_eq_true_eq, mem_value]
  have observed : decide (PUnit.unit ∈ (Unit.bitInput target bit 0).app (𝟙 target)) = bit := by
    exact (decide_eq_decide.mpr Iff.rfl).trans
      (probe_current (B := unitDisplay Atom) (root := target) PUnit.unit (fun _ : Fin 1 => bit) 0)
  rw [observed]

theorem current_value (pair : CallablePair static fresh) (layout : Layout Atom static fresh root)
    (bit : Bool) : Unit.current (pair.value layout) bit =
      pair.observe (fun _ => false) (fun _ => false) bit := by
  simpa only [Value.restrict_id, layout.outside, decide_false] using
    pair.current_restrict layout (𝟙 root) bit

theorem value_eq_iff (left right : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    left.value layout = right.value layout ↔
      left.lower.Equivalent right.lower ∧ left.upper.Equivalent right.upper := by
  classical
  constructor
  · intro same
    have observations (fixed : Fin static → Bool) (input : Fin fresh → Bool) (bit : Bool) :
        left.observe fixed input bit = right.observe fixed input bit := by
      have equal := congrArg (fun value : Unit.Unary Atom root =>
        Unit.current (value.restrict (homOfLE (layout.root_subset_world fixed input))) bit) same
      simpa only [current_restrict, Layout.observed_world, Sum.elim_inl, Sum.elim_inr] using equal
    constructor
    · intro fixed input
      simpa only [observe_false] using observations fixed input false
    · intro fixed input
      simpa only [observe_true] using observations fixed input true
  · rintro ⟨lower, upper⟩
    apply Subtype.ext
    funext target f input
    apply Behavior.ext
    intro endpoint g
    apply Finset.ext
    intro b
    have unit : b = PUnit.unit := Subsingleton.elim _ _
    subst b
    rw [mem_value, mem_value]
    unfold observe
    rw [lower _ _, upper _ _]

theorem value_eq_iff_words (left right : CallablePair static fresh)
    (layout : Layout Atom static fresh root) :
    left.value layout = right.value layout ↔
      denote (left.lower.word layout) = denote (right.lower.word layout) ∧
        denote (left.upper.word layout) = denote (right.upper.word layout) := by
  rw [value_eq_iff, Formula.word_eq_iff, Formula.word_eq_iff]

theorem value_ne_iff (left right : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    left.value layout ≠ right.value layout ↔
      ¬ left.lower.Equivalent right.lower ∨ ¬ left.upper.Equivalent right.upper := by
  rw [ne_eq, value_eq_iff, not_and_or]

inductive Table where
  | empty
  | identity
  | top
  deriving DecidableEq

def Table.apply : Table → Bool → Bool
  | .empty, _ => false
  | .identity, bit => bit
  | .top, _ => true

def table (pair : CallablePair static fresh) : Table :=
  if pair.lower.eval (fun _ => false) (fun _ => false) then .top
  else if pair.upper.eval (fun _ => false) (fun _ => false) then .identity else .empty

theorem table_observe (pair : CallablePair static fresh) (bit : Bool) :
    pair.table.apply bit = pair.observe (fun _ => false) (fun _ => false) bit := by
  cases lower : pair.lower.eval (fun _ => false) (fun _ => false) <;>
    cases upper : pair.upper.eval (fun _ => false) (fun _ => false) <;>
    simp [table, Table.apply, observe, lower, upper]

theorem current_table (pair : CallablePair static fresh) (layout : Layout Atom static fresh root) :
    Unit.current (pair.value layout) = pair.table.apply := by
  funext bit
  rw [current_value, table_observe]

end CallablePair
end MinervaOrder.FutureEvidence.Polynomial.Coefficients

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_observed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.Formula.word_observed

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_false' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_false

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_true' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.observe_true

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.program

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.mem_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.mem_value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.current_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.current_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.current_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.current_value

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_eq_iff_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_eq_iff_words

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.value_ne_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.table_observe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.table_observe

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.current_table' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.CallablePair.current_table
