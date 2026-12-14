import Minerva.Verification.Intuitif.Applicability

/-!
Exact contracts for the five generated native applicability comparison helpers.
The query helpers guard each slice index by its complete fixed length. Snapshot
row storage has one prefix and no entries by its generated array types alone.
No constructor invariant is needed for totality or successful-query equality.
-/

noncomputable section

namespace Minerva.Verification.Intuitif.NativeApplicabilityChecks

open Aeneas Aeneas.Std Result WP intuitif_capture
open Continuation

local instance (p : Prop) : Decidable p := Classical.propDecidable p

def Metadata (origin current : intuit.query.Query) : Prop :=
  origin.world = current.world ∧ origin.cells = current.cells ∧
    origin.model.frame.worlds = 1#usize ∧ current.model.frame.worlds = 1#usize ∧
    origin.model.atoms = 2#usize ∧ current.model.atoms = 2#usize ∧
    origin.formula.atoms = 2#usize ∧ current.formula.atoms = 2#usize

def Access (origin current : intuit.query.Query) : Prop :=
  Slice.len origin.model.frame.access = 1#usize ∧
    Slice.len current.model.frame.access = 1#usize ∧
    origin.model.frame.access = current.model.frame.access

def Values (origin current : intuit.query.Query) : Prop :=
  Slice.len origin.model.values = 2#usize ∧ Slice.len current.model.values = 2#usize ∧
    origin.model.values = current.model.values

def Program (origin current : intuit.query.Query) : Prop :=
  Slice.len origin.formula.nodes = 3#usize ∧ Slice.len current.formula.nodes = 3#usize ∧
    origin.formula.nodes = Array.to_slice continuation.NODES ∧
    current.formula.nodes = Array.to_slice continuation.NODES

def Rows (origin current : continuation.Snapshot) : Prop :=
  origin.prefixes = current.prefixes ∧ origin.entries = current.entries

private theorem test_and (p : Prop) [Decidable p] (value : Bool) :
    (if p then ok value else ok false) = ok (decide p && value) := by
  by_cases h : p <;> simp [h]

private theorem length_one {α : Type} (xs : List α) (length : xs.length = 1) :
    ∃ x, xs = [x] := by
  cases xs with
  | nil => simp at length
  | cons x xs =>
      have empty : xs = [] := List.length_eq_zero_iff.mp (by simpa using length)
      exact ⟨x, by simp [empty]⟩

private theorem length_two {α : Type} (xs : List α) (length : xs.length = 2) :
    ∃ x y, xs = [x, y] := by
  cases xs with
  | nil => simp at length
  | cons x xs =>
      obtain ⟨y, tail⟩ := length_one xs (by simpa using length)
      exact ⟨x, y, by simp [tail]⟩

private theorem length_three {α : Type} (xs : List α) (length : xs.length = 3) :
    ∃ x y z, xs = [x, y, z] := by
  cases xs with
  | nil => simp at length
  | cons x xs =>
      obtain ⟨y, z, tail⟩ := length_two xs (by simpa using length)
      exact ⟨x, y, z, by simp [tail]⟩

private theorem canonical_zero (node : intuit.formula.Node) :
    continuation.canonical_node node 0#usize = ok (decide (node = .Atom 0#usize)) := by
  cases node <;> simp [continuation.canonical_node]

private theorem canonical_one (node : intuit.formula.Node) :
    continuation.canonical_node node 1#usize = ok (decide (node = .Atom 1#usize)) := by
  cases node <;> simp [continuation.canonical_node]

private theorem canonical_two (node : intuit.formula.Node) :
    continuation.canonical_node node 2#usize = ok (decide (node = .Or 0#usize 1#usize)) := by
  cases node <;> simp [continuation.canonical_node, test_and]

/-- Every metadata comparison returns an ordinary Boolean with this exact test. -/
theorem metadata_exact (origin current : intuit.query.Query) :
    continuation.query_metadata_matches origin current = ok (decide (Metadata origin current)) := by
  simp [continuation.query_metadata_matches, intuit.query.Query.impl.world,
    intuit.query.Query.required_cells, intuit.query.Query.impl.model, intuit.model.Model.impl.frame,
    intuit.frame.Frame.impl.worlds, intuit.model.Model.impl.atoms, intuit.query.Query.impl.formula,
    intuit.formula.Formula.impl.atoms, bind_tc_ok, test_and, Metadata]

/-- Length refusal short-circuits before indexing; the one-cell branch checks all storage. -/
theorem access_exact (origin current : intuit.query.Query) :
    continuation.query_access_matches origin current = ok (decide (Access origin current)) := by
  simp only [continuation.query_access_matches, intuit.query.Query.impl.model,
    intuit.model.Model.impl.frame, intuit.frame.Frame.accessibility, bind_tc_ok]
  by_cases oldShape : Slice.len origin.model.frame.access = 1#usize
  · by_cases newShape : Slice.len current.model.frame.access = 1#usize
    · obtain ⟨old, oldContents⟩ := length_one origin.model.frame.access.val (by scalar_tac)
      obtain ⟨new, newContents⟩ := length_one current.model.frame.access.val (by scalar_tac)
      simp [oldShape, newShape, Slice.index_usize, oldContents, newContents,
        bind_tc_ok, Access, Slice.eq_iff]
    · simp [oldShape, newShape, Access]
  · simp [oldShape, Access]

/-- Both guarded cells are checked, including the second cell after the first agrees. -/
theorem values_exact (origin current : intuit.query.Query) :
    continuation.query_values_match origin current = ok (decide (Values origin current)) := by
  simp only [continuation.query_values_match, intuit.query.Query.impl.model,
    intuit.model.Model.valuation, bind_tc_ok]
  by_cases oldShape : Slice.len origin.model.values = 2#usize
  · by_cases newShape : Slice.len current.model.values = 2#usize
    · obtain ⟨old0, old1, oldContents⟩ := length_two origin.model.values.val (by scalar_tac)
      obtain ⟨new0, new1, newContents⟩ := length_two current.model.values.val (by scalar_tac)
      simp [oldShape, newShape, Slice.index_usize, oldContents, newContents,
        bind_tc_ok, Values, Slice.eq_iff, test_and]
    · simp [oldShape, newShape, Values]
  · simp [oldShape, Values]

/-- The six guarded node tests require both complete canonical three-node programs. -/
theorem program_exact (origin current : intuit.query.Query) :
    continuation.query_program_matches origin current = ok (decide (Program origin current)) := by
  simp only [continuation.query_program_matches, intuit.query.Query.impl.formula,
    intuit.formula.Formula.impl.nodes, bind_tc_ok]
  by_cases oldShape : Slice.len origin.formula.nodes = 3#usize
  · by_cases newShape : Slice.len current.formula.nodes = 3#usize
    · obtain ⟨old0, old1, old2, oldContents⟩ := length_three origin.formula.nodes.val (by scalar_tac)
      obtain ⟨new0, new1, new2, newContents⟩ := length_three current.formula.nodes.val (by scalar_tac)
      simp [oldShape, newShape, Slice.index_usize, oldContents, newContents, bind_tc_ok,
        canonical_zero, canonical_one, canonical_two, test_and, Program, Slice.eq_iff,
        Array.to_slice, continuation.NODES, Array.make, and_assoc, and_left_comm, and_comm]
    · simp [oldShape, newShape, Program]
  · simp [oldShape, Program]

/-- The generated array shapes make the single index safe and all entries empty. -/
theorem rows_exact (origin current : continuation.Snapshot) :
    continuation.snapshot_rows_match origin current = ok (decide (Rows origin current)) := by
  obtain ⟨old, oldContents⟩ := length_one origin.prefixes.val (by have := origin.prefixes.property; simp_all)
  obtain ⟨new, newContents⟩ := length_one current.prefixes.val (by have := current.prefixes.property; simp_all)
  have oldEntries : origin.entries.val = [] := List.length_eq_zero_iff.mp (by have := origin.entries.property; simp_all)
  have newEntries : current.entries.val = [] := List.length_eq_zero_iff.mp (by have := current.entries.property; simp_all)
  cases old
  cases new
  simp only [continuation.snapshot_rows_match, Array.index_usize, Array.getElem?_Usize_eq]
  simp [oldContents, newContents,
    oldEntries, newEntries, bind_tc_ok, Rows, Std.Array, Subtype.ext_iff, test_and,
    intuit.rows.RowPrefix.mk.injEq]

theorem metadata_true_iff (origin current : intuit.query.Query) :
    continuation.query_metadata_matches origin current = ok true ↔ Metadata origin current := by
  rw [metadata_exact]
  simp

theorem access_true_iff (origin current : intuit.query.Query) :
    continuation.query_access_matches origin current = ok true ↔ Access origin current := by
  rw [access_exact]
  simp

theorem values_true_iff (origin current : intuit.query.Query) :
    continuation.query_values_match origin current = ok true ↔ Values origin current := by
  rw [values_exact]
  simp

theorem program_true_iff (origin current : intuit.query.Query) :
    continuation.query_program_matches origin current = ok true ↔ Program origin current := by
  rw [program_exact]
  simp

theorem rows_true_iff (origin current : continuation.Snapshot) :
    continuation.snapshot_rows_match origin current = ok true ↔ Rows origin current := by
  rw [rows_exact]
  simp

/-- Four successful native calls imply equality of every generated query field. -/
theorem query_equal_of_checks (origin current : intuit.query.Query)
    (metadata : continuation.query_metadata_matches origin current = ok true)
    (access : continuation.query_access_matches origin current = ok true)
    (values : continuation.query_values_match origin current = ok true)
    (program : continuation.query_program_matches origin current = ok true) : origin = current := by
  obtain ⟨world, cells, oldWorlds, newWorlds, oldAtoms, newAtoms, oldFormulaAtoms, newFormulaAtoms⟩ :=
    (metadata_true_iff origin current).mp metadata
  have accessSame := ((access_true_iff origin current).mp access).2.2
  have valuesSame := ((values_true_iff origin current).mp values).2.2
  have programs := ((program_true_iff origin current).mp program).2.2
  have nodesSame := programs.1.trans programs.2.symm
  cases origin with
  | mk oldModel oldFormula oldWorld oldCells =>
    cases current with
    | mk newModel newFormula newWorld newCells =>
      cases oldModel with
      | mk oldFrame oldAtoms oldValues =>
        cases newModel with
        | mk newFrame newAtoms newValues =>
          cases oldFrame
          cases newFrame
          cases oldFormula
          cases newFormula
          simp_all

/-- Successful row comparison establishes equality of the complete row storage. -/
theorem rows_equal_of_check (origin current : continuation.Snapshot)
    (checked : continuation.snapshot_rows_match origin current = ok true) :
    origin.prefixes = current.prefixes ∧ origin.entries = current.entries :=
  (rows_true_iff origin current).mp checked

/-- Canonical contacts rewrite all five generated calls without another evaluation. -/
theorem canonical_checks (oldSnapshot currentSnapshot : continuation.Snapshot)
    (oldValid : SnapshotValid oldSnapshot) (currentValid : SnapshotValid currentSnapshot)
    (origin current : intuit.frontier.FrontierQuery)
    (oldBound : QueryBinding oldSnapshot origin) (currentBound : QueryBinding currentSnapshot current)
    (equalValues : oldSnapshot.values = currentSnapshot.values) :
    continuation.query_metadata_matches origin.query current.query = ok true ∧
    continuation.query_access_matches origin.query current.query = ok true ∧
    continuation.query_values_match origin.query current.query = ok true ∧
    continuation.query_program_matches origin.query current.query = ok true ∧
    continuation.snapshot_rows_match oldSnapshot currentSnapshot = ok true := by
  have equal : origin.query = current.query := Applicability.query_equal oldSnapshot currentSnapshot
    oldValid currentValid origin current oldBound currentBound equalValues
  refine ⟨(metadata_true_iff _ _).mpr ?_, (access_true_iff _ _).mpr ?_,
    (values_true_iff _ _).mpr ?_, (program_true_iff _ _).mpr ?_, (rows_true_iff _ _).mpr ?_⟩
  · exact ⟨congrArg intuit.query.Query.world equal, congrArg intuit.query.Query.cells equal,
      oldBound.worlds, currentBound.worlds, oldBound.atoms, currentBound.atoms,
      oldBound.formulaAtoms, currentBound.formulaAtoms⟩
  · refine ⟨?_, ?_, congrArg (fun query => query.model.frame.access) equal⟩
    · simp only [Slice.len, oldBound.access]
      scalar_tac
    · simp only [Slice.len, currentBound.access]
      scalar_tac
  · refine ⟨?_, ?_, congrArg (fun query => query.model.values) equal⟩
    all_goals simp only [oldBound.values, currentBound.values, Array.to_slice, Slice.len]
    all_goals have := Array.length_eq oldSnapshot.values
    all_goals have := Array.length_eq currentSnapshot.values
    all_goals scalar_tac
  · have oldNodes : origin.query.formula.nodes = Array.to_slice continuation.NODES :=
      oldBound.nodes.trans (congrArg Array.to_slice oldValid.nodes)
    have newNodes : current.query.formula.nodes = Array.to_slice continuation.NODES :=
      currentBound.nodes.trans (congrArg Array.to_slice currentValid.nodes)
    refine ⟨?_, ?_, oldNodes, newNodes⟩
    all_goals simp [oldNodes, newNodes, Array.to_slice, continuation.NODES, Array.make, Slice.len]
    all_goals scalar_tac
  · exact ⟨oldValid.prefixes.trans currentValid.prefixes.symm,
      oldValid.entries.trans currentValid.entries.symm⟩

end Minerva.Verification.Intuitif.NativeApplicabilityChecks

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.Metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.Metadata

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.Access' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.Access

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.Values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.Values

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.Program' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.Program

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.Rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.Rows

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.metadata_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.metadata_exact

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.access_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.access_exact

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.values_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.values_exact

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.program_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.program_exact

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.rows_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.rows_exact

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.metadata_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.metadata_true_iff

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.access_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.access_true_iff

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.values_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.values_true_iff

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.program_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.program_true_iff

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.rows_true_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.rows_true_iff

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.query_equal_of_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.query_equal_of_checks

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.rows_equal_of_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.rows_equal_of_check

/-- info: 'Minerva.Verification.Intuitif.NativeApplicabilityChecks.canonical_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuitif.NativeApplicabilityChecks.canonical_checks
