import Minerva.Verification.Intuit.ClassificationTransport.Model

/-! Exact ordered constructor and capacity failures precede semantic scans. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std Result intuit

def preflightFailure (origin : query.Query) (target : model.Model) (mapping : Slice Std.Usize)
    (limits : error.Limits) : Option transport.TransportError :=
  if Slice.len mapping != origin.model.frame.worlds then
    some (.Rejected (.Length origin.model.frame.worlds (Slice.len mapping)))
  else if origin.model.frame.worlds > limits.worlds then some (.Refused (.Budget .Worlds))
  else if target.frame.worlds > limits.worlds then some (.Refused (.Budget .Worlds))
  else if origin.model.atoms > limits.atoms then some (.Refused (.Budget .Atoms))
  else if Slice.len origin.formula.nodes > limits.nodes then some (.Refused (.Budget .Nodes))
  else if Slice.len origin.model.frame.access > limits.cells then some (.Refused (.Budget .Cells))
  else if Slice.len target.frame.access > limits.cells then some (.Refused (.Budget .Cells))
  else if Slice.len origin.model.values > limits.cells then some (.Refused (.Budget .Cells))
  else if Slice.len target.values > limits.cells then some (.Refused (.Budget .Cells))
  else if Slice.len mapping > limits.cells then some (.Refused (.Budget .Cells))
  else none

theorem capacity_iff (origin : query.Query) (target : model.Model) (mapping : Slice Std.Usize)
    (limits : error.Limits) : Capacity origin target mapping limits ↔
      mapping.val.length = origin.model.frame.worlds.val ∧
      origin.model.frame.worlds.val ≤ limits.worlds.val ∧ target.frame.worlds.val ≤ limits.worlds.val ∧
      origin.model.atoms.val ≤ limits.atoms.val ∧ origin.formula.nodes.val.length ≤ limits.nodes.val ∧
      origin.model.frame.access.val.length ≤ limits.cells.val ∧ target.frame.access.val.length ≤ limits.cells.val ∧
      origin.model.values.val.length ≤ limits.cells.val ∧ target.values.val.length ≤ limits.cells.val ∧
      mapping.val.length ≤ limits.cells.val := by
  constructor
  · intro capacity
    exact ⟨capacity.length, capacity.sourceWorlds, capacity.targetWorlds, capacity.atoms,
      capacity.nodes, capacity.sourceAccess, capacity.targetAccess, capacity.sourceValues,
      capacity.targetValues, capacity.mapping⟩
  · rintro ⟨length, sourceWorlds, targetWorlds, atoms, nodes, sourceAccess, targetAccess,
      sourceValues, targetValues, mapping⟩
    exact ⟨length, sourceWorlds, targetWorlds, atoms, nodes, sourceAccess, targetAccess,
      sourceValues, targetValues, mapping⟩

theorem preflightFailure_none_iff (origin : query.Query) (target : model.Model)
    (mapping : Slice Std.Usize) (limits : error.Limits) :
    preflightFailure origin target mapping limits = none ↔ Capacity origin target mapping limits := by
  rw [capacity_iff]
  simp only [preflightFailure, bne_iff_ne]
  split_ifs <;> simp_all

set_option maxHeartbeats 1200000 in
theorem preflight (origin : query.Query) (target : model.Model) (mapping : Slice Std.Usize)
    (limits : error.Limits) :
    transport.preflight origin target mapping limits = ok
      (match preflightFailure origin target mapping limits with
        | none => .Ok ()
        | some failure => .Err failure) := by
  simp only [transport.preflight, query.Query.impl.model, query.Query.impl.formula,
    preflightFailure, error.bound, bind_tc_ok]
  by_cases different : Slice.len mapping ≠ origin.model.frame.worlds
  · have unequal : (Slice.len mapping != origin.model.frame.worlds) = true := by
      rw [bne_iff_ne]
      exact different
    simp only [unequal, ite_true]
  have same : Slice.len mapping = origin.model.frame.worlds := not_ne_iff.mp different
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
  by_cases cutoff0 : origin.model.frame.worlds > limits.worlds
  · simp only [cutoff0, ite_true]
    rfl
  simp only [cutoff0, ite_false]
  by_cases cutoff1 : target.frame.worlds > limits.worlds
  · simp only [cutoff1, ite_true]
    rfl
  simp only [cutoff1, ite_false]
  by_cases cutoff2 : origin.model.atoms > limits.atoms
  · simp only [cutoff2, ite_true]
    rfl
  simp only [cutoff2, ite_false]
  by_cases cutoff3 : Slice.len origin.formula.nodes > limits.nodes
  · simp only [cutoff3, ite_true]
    rfl
  simp only [cutoff3, ite_false]
  by_cases cutoff4 : Slice.len origin.model.frame.access > limits.cells
  · simp only [cutoff4, ite_true]
    rfl
  simp only [cutoff4, ite_false]
  by_cases cutoff5 : Slice.len target.frame.access > limits.cells
  · simp only [cutoff5, ite_true]
    rfl
  simp only [cutoff5, ite_false]
  by_cases cutoff6 : Slice.len origin.model.values > limits.cells
  · simp only [cutoff6, ite_true]
    rfl
  simp only [cutoff6, ite_false]
  by_cases cutoff7 : Slice.len target.values > limits.cells
  · simp only [cutoff7, ite_true]
    rfl
  simp only [cutoff7, ite_false]
  by_cases cutoff8 : origin.model.frame.worlds > limits.cells
  · simp only [cutoff8, ite_true]
    rfl
  simp only [cutoff8, ite_false]
  rfl

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.preflightFailure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.preflightFailure
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.capacity_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.capacity_iff
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.preflightFailure_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.preflightFailure_none_iff
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.preflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.preflight
