import Intuit.Dense.ReconstructBasis

/-! Work is mathematical natural-number arithmetic; only the owned allowance is machine-sized. -/

namespace Intuit.Dense.Reconstruct

open Aeneas Aeneas.Std intuit

def cellWork (selected : dense.access.DenseAssignment) (node : formula.Node) (world : ℕ) : ℕ :=
  1 + if isImplication node && ((headers selected).val.getD world ⟨0#usize, true⟩).exhausted
    then (frame selected).worlds.val else 0

def rowWork (selected : dense.access.DenseAssignment) (node : formula.Node) (count : ℕ) : ℕ :=
  count + ((headers selected).val.take count).countP (·.exhausted) *
    if isImplication node then (frame selected).worlds.val else 0

theorem rowWork_succ (selected : dense.access.DenseAssignment) (node : formula.Node) (world : ℕ)
    (inside : world < (headers selected).val.length) :
    rowWork selected node (world + 1) = rowWork selected node world + cellWork selected node world := by
  simp only [rowWork, cellWork, List.take_succ_eq_append_getElem inside, List.countP_append,
    List.countP_singleton, List.getD_eq_getElem (hn := inside)]
  cases isImplication node <;> cases (headers selected).val[world].exhausted <;>
    simp <;> ring

theorem rowWork_mono (selected : dense.access.DenseAssignment) (node : formula.Node)
    {i j : ℕ} (before : i ≤ j) : rowWork selected node i ≤ rowWork selected node j := by
  have counted := (List.take_sublist_take_left (l := (headers selected).val) before).countP_le
    (p := fun header => header.exhausted)
  exact Nat.add_le_add before (Nat.mul_le_mul_right _ counted)

def tableWork (selected : dense.access.DenseAssignment) (count : ℕ) : ℕ :=
  count * (1 + (frame selected).worlds.val) +
    (selected.layout.subject.query.formula.nodes.val.take count).countP isImplication *
      (headers selected).val.countP (·.exhausted) * (frame selected).worlds.val

theorem tableWork_succ (selected : dense.access.DenseAssignment)
    (checked : Frontier.Query.Valid selected.layout.subject) (position : ℕ)
    (inside : position < selected.layout.subject.query.formula.nodes.val.length) :
    tableWork selected (position + 1) = tableWork selected position + 1 +
      rowWork selected selected.layout.subject.query.formula.nodes.val[position] (frame selected).worlds.val := by
  simp only [tableWork, rowWork, List.take_succ_eq_append_getElem inside, List.countP_append,
    List.countP_singleton, ←headers_length selected checked, List.take_length]
  cases isImplication selected.layout.subject.query.formula.nodes.val[position] <;> simp <;> ring

theorem tableWork_mono (selected : dense.access.DenseAssignment) {i j : ℕ} (before : i ≤ j) :
    tableWork selected i ≤ tableWork selected j := by
  have counted := (List.take_sublist_take_left (l := selected.layout.subject.query.formula.nodes.val)
    before).countP_le (p := isImplication)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ before)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ counted))

theorem exact_work (selected : dense.access.DenseAssignment) (valid : Access.ValidAssignment selected) :
    tableWork selected selected.layout.subject.query.formula.nodes.val.length =
      selected.layout.subject.query.formula.nodes.val.length +
      selected.layout.subject.query.formula.nodes.val.length * (frame selected).worlds.val +
      selected.layout.implications.val * (headers selected).val.countP (·.exhausted) * (frame selected).worlds.val := by
  simp only [tableWork, List.take_length, valid.1.implications, implications]
  ring

end Intuit.Dense.Reconstruct

/-- info: 'Intuit.Dense.Reconstruct.cellWork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.cellWork

/-- info: 'Intuit.Dense.Reconstruct.rowWork' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.rowWork

/-- info: 'Intuit.Dense.Reconstruct.rowWork_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.rowWork_succ

/-- info: 'Intuit.Dense.Reconstruct.rowWork_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.rowWork_mono

/-- info: 'Intuit.Dense.Reconstruct.tableWork' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.tableWork

/-- info: 'Intuit.Dense.Reconstruct.tableWork_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.tableWork_succ

/-- info: 'Intuit.Dense.Reconstruct.tableWork_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.tableWork_mono

/-- info: 'Intuit.Dense.Reconstruct.exact_work' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Reconstruct.exact_work
