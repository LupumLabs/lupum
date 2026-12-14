import Intuit.Cnf.Construction

/-! Decoding the generated flat tables recovers the typed asserted program exactly. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def partition (start : ℕ) : List ℕ → List (CNF.Literal ℕ) → Clauses
  | [], _ => []
  | stop :: rest, literals => literals.take (stop - start) :: partition stop rest (literals.drop (stop - start))

theorem partition_positions (start : ℕ) (clauses : Clauses) :
    partition start (positions start clauses) clauses.flatten = clauses := by
  induction clauses generalizing start with
  | nil => rfl
  | cons clause rest ih =>
    simp only [positions, List.flatten_cons, partition, Nat.add_sub_cancel_left,
      List.take_left, List.drop_left, ih]

def clauses (table : cnf.Cnf) : Clauses :=
  partition 0 (table.ends.val.map (fun cell => cell.val)) (table.literals.val.map decode)

theorem Encoded.clauses {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Encoded F ends literals table afterEnds afterLiterals) (ready : Ready F ends literals limits) :
    Cnf.clauses table = asserted F := by
  have contents := encoded.tables ready
  rw [Cnf.clauses, contents.1, contents.2, partition_positions]

theorem Encoded.projection {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Encoded F ends literals table afterEnds afterLiterals) (ready : Ready F ends literals limits)
    (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length)
    (assignment : ℕ → Bool) (satisfied : CNF.Satisfies (Cnf.clauses table) assignment) :
    ((Formula.program F.nodes valid F.nodes.val.length (by omega)).formulas
      ⟨F.nodes.val.length - 1, by omega⟩).classicalValue (fun atom => assignment atom.val) = true := by
  rw [encoded.clauses ready, ←numbered_asserted F valid nonempty, CNF.satisfies_rename] at satisfied
  exact Program.projection _ _ (assignment ∘ number) satisfied

def assignment {atoms count : ℕ} (atomValues : Fin atoms → Bool) (outputs : Fin count → Bool) (index : ℕ) : Bool :=
  if h : index < atoms then atomValues ⟨index, h⟩
  else if h : index - atoms < count then outputs ⟨index - atoms, h⟩ else false

theorem assignment_number {atoms count : ℕ} (atomValues : Fin atoms → Bool) (outputs : Fin count → Bool) :
    assignment atomValues outputs ∘ number = Sum.elim atomValues outputs := by
  apply funext
  intro x
  cases x with
  | inl atom => simp [Function.comp_apply, number, assignment, atom.isLt]
  | inr output => simp [Function.comp_apply, number, assignment, output.isLt]

theorem Encoded.extension_iff {F : formula.Formula} {ends afterEnds : Slice Std.Usize}
    {literals afterLiterals : Slice cnf.Literal} {table : cnf.Cnf} {limits : error.Limits}
    (encoded : Encoded F ends literals table afterEnds afterLiterals) (ready : Ready F ends literals limits)
    (valid : Formula.Valid F.atoms.val F.nodes) (nonempty : 0 < F.nodes.val.length)
    (atomValues : Fin F.atoms.val → Bool) :
    (∃ outputs : Fin F.nodes.val.length → Bool,
      CNF.Satisfies (Cnf.clauses table) (assignment atomValues outputs)) ↔
      ((Formula.program F.nodes valid F.nodes.val.length (by omega)).formulas
        ⟨F.nodes.val.length - 1, by omega⟩).classicalValue atomValues = true := by
  simp only [encoded.clauses ready, ←numbered_asserted F valid nonempty,
    CNF.satisfies_rename, assignment_number]
  exact Program.extension_iff _ _ _

end Intuit.Cnf

/-- info: 'Intuit.Cnf.partition_positions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.partition_positions

/-- info: 'Intuit.Cnf.Encoded.clauses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Encoded.clauses

/-- info: 'Intuit.Cnf.Encoded.projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Encoded.projection

/-- info: 'Intuit.Cnf.assignment_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.assignment_number

/-- info: 'Intuit.Cnf.Encoded.extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.Encoded.extension_iff
