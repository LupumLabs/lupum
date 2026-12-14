import Intuit.Cnf.Counts
import Intuit.Cnf.Spec

/-! The raw variable numbering preserves the typed shared program compilation. -/

namespace Intuit.Cnf

open Aeneas Aeneas.Std intuit MinervaOrder.Intuitionistic.Finite

private abbrev p := CNF.Literal.pos (Var := ℕ)
private abbrev n := CNF.Literal.neg (Var := ℕ)

def gate (atoms position : ℕ) (node : formula.Node) : Clauses :=
  let output := atoms + position
  match node with
  | .Atom atom => [[n output, p atom.val], [p output, n atom.val]]
  | .Bottom => [[n output]]
  | .Top => [[p output]]
  | .And left right => [[n output, p (atoms + left.val)], [n output, p (atoms + right.val)],
      [p output, n (atoms + left.val), n (atoms + right.val)]]
  | .Or left right => [[p output, n (atoms + left.val)], [p output, n (atoms + right.val)],
      [n output, p (atoms + left.val), p (atoms + right.val)]]
  | .Imp left right => [[p output, p (atoms + left.val)], [p output, n (atoms + right.val)],
      [n output, n (atoms + left.val), p (atoms + right.val)]]

theorem gate_size (atoms position : ℕ) (node : formula.Node) :
    (gate atoms position node).length = (nodeSize node).1 ∧
      (gate atoms position node).flatten.length = (nodeSize node).2 := by
  cases node <;> exact ⟨rfl, rfl⟩

def gates (atoms : ℕ) (nodes : Slice formula.Node) (count : ℕ) : Clauses :=
  (List.range count).flatMap (fun i => gate atoms i (nodes.val.getD i .Bottom))

theorem gates_succ (atoms : ℕ) (nodes : Slice formula.Node) (count : ℕ) :
    gates atoms nodes (count + 1) = gates atoms nodes count ++
      gate atoms count (nodes.val.getD count .Bottom) := by
  simp [gates, List.range_succ]

theorem gates_accounted (atoms : ℕ) (nodes : Slice formula.Node) (count : ℕ)
    (bounded : count ≤ nodes.val.length) :
    (gates atoms nodes count).length + total (nodes.val.drop count) Prod.fst = total nodes.val Prod.fst ∧
    (gates atoms nodes count).flatten.length + total (nodes.val.drop count) Prod.snd = total nodes.val Prod.snd := by
  induction count with
  | zero => simp [gates]
  | succ count ih =>
    have prior := ih (by omega)
    have cs := total_step nodes Prod.fst count (by omega)
    have ls := total_step nodes Prod.snd count (by omega)
    have sizes := gate_size atoms count (nodes.val.getD count .Bottom)
    rw [gates_succ]
    simp only [List.length_append, List.flatten_append]
    constructor <;> omega

theorem gates_size (atoms : ℕ) (nodes : Slice formula.Node) :
    (gates atoms nodes nodes.val.length).length = total nodes.val Prod.fst ∧
    (gates atoms nodes nodes.val.length).flatten.length = total nodes.val Prod.snd := by
  simpa only [List.drop_length, total, List.map_nil, List.sum_nil, Nat.add_zero] using
    gates_accounted atoms nodes nodes.val.length (by omega)

def asserted (F : formula.Formula) : Clauses :=
  gates F.atoms.val F.nodes F.nodes.val.length ++ [[p (F.atoms.val + (F.nodes.val.length - 1))]]

theorem asserted_size (F : formula.Formula) :
    (asserted F).length = 1 + total F.nodes.val Prod.fst ∧
      (asserted F).flatten.length = 1 + total F.nodes.val Prod.snd := by
  have sizes := gates_size F.atoms.val F.nodes
  simp only [asserted, List.length_append, List.length_cons, List.length_nil,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  constructor <;> omega

def number {atoms count : ℕ} : Program.Variable (Fin atoms) count → ℕ
  | .inl atom => atom.val
  | .inr output => atoms + output.val

theorem rename_append {α β : Type} (f : α → β) (left right : CNF.Clauses α) :
    CNF.rename f (left ++ right) = CNF.rename f left ++ CNF.rename f right := by
  simp only [CNF.rename, List.map_append]

theorem rename_comp {α β γ : Type} (f : α → β) (g : β → γ) (clauses : CNF.Clauses α) :
    CNF.rename g (CNF.rename f clauses) = CNF.rename (g ∘ f) clauses := by
  simp only [CNF.rename, List.map_map]
  apply List.map_congr_left
  intro clause _
  simp only [Function.comp_apply, List.map_map]
  apply List.map_congr_left
  intro literal _
  cases literal <;> rfl

theorem numbered_instruction {atoms position : ℕ} (node : formula.Node)
    (valid : Formula.NodeValid atoms position node) :
    CNF.rename number ((Formula.instruction node valid).clauses Sum.inl
      (fun i => Sum.inr i.castSucc) (Sum.inr (Fin.last position))) = gate atoms position node := by
  cases node <;> rfl

theorem numbered_program {atoms : ℕ} (nodes : Slice formula.Node) (valid : Formula.Valid atoms nodes)
    (count : ℕ) (bounded : count ≤ nodes.val.length) :
    CNF.rename number (Formula.program nodes valid count bounded).clauses = gates atoms nodes count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [Formula.program, Program.clauses, rename_append, rename_comp]
    have same : (number (atoms := atoms) (count := count + 1)) ∘ Sum.map id Fin.castSucc =
        number (atoms := atoms) (count := count) := by
      apply funext
      intro x
      cases x <;> rfl
    rw [same, ih, numbered_instruction, gates_succ]
    congr 1
    simp only [List.getD, show count < nodes.val.length from by omega, List.getElem?_eq_getElem, Option.getD_some]
    rfl

theorem numbered_asserted (F : formula.Formula) (valid : Formula.Valid F.atoms.val F.nodes)
    (nonempty : 0 < F.nodes.val.length) :
    CNF.rename number ((Formula.program F.nodes valid F.nodes.val.length (by omega)).asserted
      ⟨F.nodes.val.length - 1, by omega⟩) = asserted F := by
  rw [Program.asserted, rename_append, numbered_program]
  rfl

end Intuit.Cnf

/-- info: 'Intuit.Cnf.gate_size' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Cnf.gate_size

/-- info: 'Intuit.Cnf.gates_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.gates_succ

/-- info: 'Intuit.Cnf.gates_accounted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.gates_accounted

/-- info: 'Intuit.Cnf.gates_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.gates_size

/-- info: 'Intuit.Cnf.asserted_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.asserted_size

/-- info: 'Intuit.Cnf.rename_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Cnf.rename_append

/-- info: 'Intuit.Cnf.rename_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.rename_comp

/-- info: 'Intuit.Cnf.numbered_instruction' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Cnf.numbered_instruction

/-- info: 'Intuit.Cnf.numbered_program' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.numbered_program

/-- info: 'Intuit.Cnf.numbered_asserted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Cnf.numbered_asserted
