import Intuit.Dense.Layout
import Intuit.Dense.Ordinals

/-! Admitted words retain exact dimensions; selected offsets fit machine shifts. -/

namespace Intuit.Dense.Access

open Aeneas Aeneas.Std Result WP intuit

def ValidSignature (selected : dense.access.DenseSignature) : Prop :=
  Matches selected.layout.subject selected.layout ∧ selected.index.val < selected.layout.signatures.val

def ValidAssignment (selected : dense.access.DenseAssignment) : Prop :=
  Matches selected.layout.subject selected.layout ∧ selected.index.val < selected.layout.cases.val

theorem signature_layout (selected : dense.access.DenseSignature) :
    dense.access.DenseSignature.impl.layout selected = ok selected.layout ∧
      intuit_dense_signature_layout_extraction_root selected = ok selected.layout := ⟨rfl, rfl⟩

theorem signature_index (selected : dense.access.DenseSignature) :
    dense.access.DenseSignature.impl.index selected = ok selected.index ∧
      intuit_dense_signature_index_extraction_root selected = ok selected.index := ⟨rfl, rfl⟩

theorem assignment_layout (selected : dense.access.DenseAssignment) :
    dense.access.DenseAssignment.impl.layout selected = ok selected.layout ∧
      intuit_dense_assignment_layout_extraction_root selected = ok selected.layout := ⟨rfl, rfl⟩

theorem assignment_index (selected : dense.access.DenseAssignment) :
    dense.access.DenseAssignment.impl.index selected = ok selected.index ∧
      intuit_dense_assignment_index_extraction_root selected = ok selected.index := ⟨rfl, rfl⟩

theorem signature_selection (layout : dense.DenseLayout) (index : Std.Usize) :
    dense.access.DenseLayout.signature layout index =
      ok (if index.val < layout.signatures.val then some ⟨layout, index⟩ else none) := by
  unfold dense.access.DenseLayout.signature
  split <;> simp_all

theorem assignment_selection (layout : dense.DenseLayout) (index : Std.Usize) :
    dense.access.DenseLayout.assignment layout index =
      ok (if index.val < layout.cases.val then some ⟨layout, index⟩ else none) := by
  unfold dense.access.DenseLayout.assignment
  split <;> simp_all

theorem selected_signature (layout : dense.DenseLayout) (matched : Matches layout.subject layout)
    (index : Std.Usize) (selected : dense.access.DenseSignature)
    (returned : dense.access.DenseLayout.signature layout index = ok (some selected)) :
    selected.layout = layout ∧ selected.index = index ∧ ValidSignature selected := by
  rw [signature_selection] at returned
  split at returned
  · cases returned
    exact ⟨rfl, rfl, matched, by assumption⟩
  · cases returned

theorem selected_assignment (layout : dense.DenseLayout) (matched : Matches layout.subject layout)
    (index : Std.Usize) (selected : dense.access.DenseAssignment)
    (returned : dense.access.DenseLayout.assignment layout index = ok (some selected)) :
    selected.layout = layout ∧ selected.index = index ∧ ValidAssignment selected := by
  rw [assignment_selection] at returned
  split at returned
  · cases returned
    exact ⟨rfl, rfl, matched, by assumption⟩
  · cases returned

theorem power_width {width : ℕ} (count : Std.Usize) (exactCount : count.val = 2 ^ width) :
    width < Usize.numBits := by
  have maximum : count.val < 2 ^ Usize.numBits := by
    simpa only [Usize.numBits] using count.hBounds
  by_contra outside
  have monotone := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Usize.numBits ≤ width)
  omega

theorem signature_width_bound {layout : dense.DenseLayout} (matched : Matches layout.subject layout) :
    signatureBits layout.subject < Usize.numBits := power_width layout.signatures matched.signatures

theorem assignment_width_bound {layout : dense.DenseLayout} (matched : Matches layout.subject layout) :
    assignmentBits layout.subject < Usize.numBits := power_width layout.cases matched.cases

theorem bit (word coordinate : Std.Usize) (inside : coordinate.val < Usize.numBits) :
    dense.access.bit word coordinate = ok (word.val.testBit coordinate.val) := by
  obtain ⟨shifted, shiftRun, shiftValue⟩ := spec_imp_exists (Std.Usize.ShiftRight_spec word coordinate (by simpa [Usize.numBits] using inside))
  simp only [dense.access.bit, shiftRun, bind_tc_ok, lift]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, Nat.testBit]
  simp [UScalar.val_and, shiftValue.1, Nat.and_comm]

theorem coordinate_fits {coordinate : ℕ} (inside : coordinate < Usize.numBits) :
    coordinate ≤ Usize.max := by
  have bound : coordinate < 2 ^ Usize.numBits := lt_trans inside (Nat.lt_two_pow_self)
  simp only [Usize.max]
  omega

theorem preflight_ready (subject : Subject) (limits : Limits) (ready : InputsReady subject limits) :
    dense.preflight subject limits = ok (.Ok ()) := by
  obtain ⟨result, run, outcome⟩ := preflight subject limits
  cases result with
  | Err refusal => exact False.elim (outcome ready)
  | Ok value => cases value; exact run

theorem assignment_offset_bound {layout : dense.DenseLayout} (matched : Matches layout.subject layout)
    (pending ordinal : ℕ) (rowBound : pending < pendingWorlds layout.subject)
    (nodeBound : ordinal < implications layout.subject) :
    pending * layout.implications.val + ordinal < Usize.numBits := by
  have width := assignment_width_bound matched
  rw [matched.implications]
  apply lt_trans ?_ width
  unfold assignmentBits
  calc
    pending * implications layout.subject + ordinal <
        pending * implications layout.subject + implications layout.subject := Nat.add_lt_add_left nodeBound _
    _ = (pending + 1) * implications layout.subject := by simp [Nat.add_mul]
    _ ≤ pendingWorlds layout.subject * implications layout.subject :=
      Nat.mul_le_mul_right _ (by omega)

theorem slice_prefix {α : Type} (input : Slice α) (stop : Std.Usize) (inside : stop.val ≤ input.val.length) :
    ∃ selected, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α)
      input ⟨stop⟩ = ok selected ∧ selected.val = input.val.take stop.val := by
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, inside, ite_true]
  exact ⟨_, rfl, by simp [List.slice]⟩

def implicationNode (nodes : Slice formula.Node) (node : Std.Usize) : Bool :=
  decide (node.val < nodes.val.length) && isImplication (nodes.val.getD node.val .Bottom)

theorem implication_node (nodes : Slice formula.Node) (node : Std.Usize) :
    dense.access.implication_node nodes node = ok (implicationNode nodes node) := by
  unfold dense.access.implication_node implicationNode
  by_cases inside : node.val < nodes.val.length
  · have raw : node < Slice.len nodes := by simpa using inside
    simp only [raw, inside, ite_true, decide_true, Bool.true_and,
      Intuit.slice_index nodes node .Bottom inside, bind_tc_ok]
    cases nodes.val.getD node.val .Bottom <;> rfl
  · have raw : ¬node < Slice.len nodes := by simpa using inside
    simp [raw, inside]

theorem implication_selected (nodes : Slice formula.Node) (node : Std.Usize)
    (selected : implicationNode nodes node = true) :
    ∃ inside : node.val < nodes.val.length, isImplication (nodes.val[node.val]'inside) = true := by
  simp only [implicationNode, Bool.and_eq_true, decide_eq_true_eq] at selected
  exact ⟨selected.1, by simpa [List.getD, selected.1] using selected.2⟩

theorem implication_prefix_bound (nodes : Slice formula.Node) (node : Std.Usize)
    (selected : implicationNode nodes node = true) :
    (nodes.val.take node.val).countP isImplication < nodes.val.countP isImplication := by
  obtain ⟨inside, chosen⟩ := implication_selected nodes node selected
  exact Ordinal.prefix_count_lt nodes.val isImplication ⟨⟨node.val, inside⟩, chosen⟩

theorem atom (selected : dense.access.DenseSignature) (valid : ValidSignature selected) (atom : Std.Usize) :
    dense.access.DenseSignature.atom selected atom = ok
      (if atom.val < selected.layout.subject.query.formula.atoms.val
        then some (selected.index.val.testBit atom.val) else none) := by
  simp only [dense.access.DenseSignature.atom, frontier.FrontierQuery.impl.query,
    query.Query.impl.formula, formula.Formula.impl.atoms, bind_tc_ok]
  by_cases inside : atom.val < selected.layout.subject.query.formula.atoms.val
  · have width := signature_width_bound valid.1
    have coordinate : atom.val < Usize.numBits := by unfold signatureBits at width; omega
    have raw : atom < selected.layout.subject.query.formula.atoms := inside
    simp only [raw, inside, ite_true, bit selected.index atom coordinate, bind_tc_ok]
  · have raw : ¬atom < selected.layout.subject.query.formula.atoms := inside
    simp [raw, inside]

end Intuit.Dense.Access

/-- info: 'Intuit.Dense.Access.signature_layout' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature_layout
/-- info: 'Intuit.Dense.Access.signature_index' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature_index
/-- info: 'Intuit.Dense.Access.assignment_layout' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_layout
/-- info: 'Intuit.Dense.Access.assignment_index' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_index

/-- info: 'Intuit.Dense.Access.signature_selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature_selection
/-- info: 'Intuit.Dense.Access.assignment_selection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_selection
/-- info: 'Intuit.Dense.Access.selected_signature' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.selected_signature
/-- info: 'Intuit.Dense.Access.selected_assignment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.selected_assignment
/-- info: 'Intuit.Dense.Access.power_width' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.power_width
/-- info: 'Intuit.Dense.Access.signature_width_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.signature_width_bound
/-- info: 'Intuit.Dense.Access.assignment_width_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_width_bound
/-- info: 'Intuit.Dense.Access.bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.bit
/-- info: 'Intuit.Dense.Access.coordinate_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.coordinate_fits
/-- info: 'Intuit.Dense.Access.preflight_ready' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.preflight_ready
/-- info: 'Intuit.Dense.Access.assignment_offset_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.assignment_offset_bound
/-- info: 'Intuit.Dense.Access.slice_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.slice_prefix
/-- info: 'Intuit.Dense.Access.implication_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.implication_node
/-- info: 'Intuit.Dense.Access.implication_selected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.implication_selected
/-- info: 'Intuit.Dense.Access.implication_prefix_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.implication_prefix_bound
/-- info: 'Intuit.Dense.Access.atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Access.atom
