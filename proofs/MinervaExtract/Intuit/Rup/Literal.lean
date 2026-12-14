import Intuit.Rup.Buffer

/-! Generated literal operations retain the signed finite variable. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def indexOf : cnf.Literal → Std.Usize
  | .Positive index | .Negative index => index

def polarity : cnf.Literal → Bool
  | .Positive _ => true
  | .Negative _ => false

def opposite : cnf.Literal → cnf.Literal
  | .Positive index => .Negative index
  | .Negative index => .Positive index

theorem variable_run (literal : cnf.Literal) :
    cnf.Literal.variable literal = ok (indexOf literal) := by
  cases literal <;> rfl

theorem polarity_run (literal : cnf.Literal) :
    rup.replay.polarity literal = ok (polarity literal) := by
  cases literal <;> rfl

theorem opposite_run (literal : cnf.Literal) :
    rup.replay.opposite literal = ok (opposite literal) := by
  cases literal <;> rfl

theorem opposite_decode (literal : cnf.Literal) :
    Cnf.decode (opposite literal) = CNF.Rup.opposite (Cnf.decode literal) := by
  cases literal <;> rfl

theorem opposite_variable (literal : cnf.Literal) : indexOf (opposite literal) = indexOf literal := by
  cases literal <;> rfl

theorem decode_injective : Function.Injective Cnf.decode := by
  intro left right same
  cases left <;> cases right <;> simp only [Cnf.decode, CNF.Literal.pos.injEq, CNF.Literal.neg.injEq] at same
  · congr 1
    exact UScalar.eq_of_val_eq same
  · contradiction
  · contradiction
  · congr 1
    exact UScalar.eq_of_val_eq same

theorem literal_eq (left right : cnf.Literal) :
    cnf.Literal.Insts.CoreCmpPartialEqLiteral.eq left right =
      ok (decide (Cnf.decode left = Cnf.decode right)) := by
  cases left <;> cases right <;>
    simp [cnf.Literal.Insts.CoreCmpPartialEqLiteral.eq, cnf.Literal.read_discriminant, Cnf.decode,
      core.cmp.impls.PartialEqUsize.eq, lift]
  all_goals exact ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩

theorem literal_ne (left right : cnf.Literal) :
    core.cmp.PartialEq.ne.trait_default cnf.Literal.Insts.CoreCmpPartialEqLiteral left right =
      ok (decide (Cnf.decode left ≠ Cnf.decode right)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, literal_eq,
    bind_tc_ok]
  simp

theorem literal_partial (count : ℕ) (storage : Assignments) (literal : cnf.Literal)
    (active : (indexOf literal).val < count) :
    CNF.Rup.partialValue (assignment count storage) (Cnf.decode literal) =
      (storage.val.getD (indexOf literal).val none).map (fun value => value == polarity literal) := by
  cases literal <;> simp_all [CNF.Rup.partialValue, Cnf.decode, assignment, indexOf, polarity]

theorem literal_force (count : ℕ) (storage : Assignments) (literal : cnf.Literal)
    (active : (indexOf literal).val < count) (capacity : count ≤ storage.val.length) :
    assignment count (storage.setAtNat (indexOf literal).val (some (polarity literal))) =
      CNF.Rup.force (assignment count storage) (Cnf.decode literal) := by
  rw [assignment_point count storage (indexOf literal).val (some (polarity literal)) active capacity]
  cases literal <;> rfl

end Intuit.Rup

/-- info: 'Intuit.Rup.variable_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.variable_run

/-- info: 'Intuit.Rup.polarity_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.polarity_run

/-- info: 'Intuit.Rup.opposite_run' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.opposite_run

/-- info: 'Intuit.Rup.opposite_decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.opposite_decode

/-- info: 'Intuit.Rup.opposite_variable' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Rup.opposite_variable

/-- info: 'Intuit.Rup.decode_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.decode_injective

/-- info: 'Intuit.Rup.literal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.literal_eq

/-- info: 'Intuit.Rup.literal_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.literal_ne

/-- info: 'Intuit.Rup.literal_partial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.literal_partial

/-- info: 'Intuit.Rup.literal_force' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.literal_force
