import Minerva.Verification.Intuit.SymbolicForcing.Neutral

/-! Work and finite-word boundaries for the actual neutral checker. -/

namespace Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples

open Aeneas Aeneas.Std Result intuit
open Neutral

theorem zero_precedes_root {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget) (badZero : value candidate.minima 0 ≠ 0#usize) :
    symbolic.neutral.check layout candidate budget =
      ok (.Err (.Rejected (.ZeroMinimum (value candidate.minima 0)))) := by
  dsimp [value] at badZero ⊢
  have zeroIndex : (0#usize).val = 0 := by scalar_tac
  rw [symbolic.neutral.check,
    Intuit.slice_index candidate.minima (0#usize) (0#usize)
      (by rw [tables.minimaLength]; exact prepared.deltaPositive)]
  simp only [bind_tc_ok, zeroIndex, bne_iff_ne, if_pos badZero]

theorem root_precedes_work {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate)
    (budget : error.Budget) (zero : value candidate.minima 0 = 0#usize)
    (selected : symbolic.SymbolicParent) (root : candidate.parents.val.getD 0 none = some selected) :
    symbolic.neutral.check layout candidate budget = ok (.Err (.Rejected .RootParent)) := by
  dsimp [value] at zero
  have zeroIndex : (0#usize).val = 0 := by scalar_tac
  rw [symbolic.neutral.check,
    Intuit.slice_index candidate.minima (0#usize) (0#usize)
      (by rw [tables.minimaLength]; exact prepared.deltaPositive)]
  simp only [bind_tc_ok, zeroIndex, bne_iff_ne, zero, ne_eq, not_true_eq_false, ite_false]
  rw [Intuit.slice_index candidate.parents (0#usize) none
    (by rw [tables.parentsLength]; exact prepared.deltaPositive)]
  simp only [bind_tc_ok, zeroIndex, root, core.option.Option.is_some, Option.isSome, ite_true]

theorem minima_zero_work {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (values : Slice Std.Usize) (length : values.val.length = layout.delta.val) :
    symbolic.neutral.minima layout values ⟨0#usize⟩ = ok (.Err (.Refused Intuit.workRefusal)) := by
  obtain ⟨result, run, outcome⟩ := minima layout values ⟨0#usize⟩ prepared.deltaPositive length
  have zeroBudget : (0#usize).val = 0 := by scalar_tac
  cases result with
  | Ok remaining =>
    simp only [MinimaOutcome] at outcome
    have positive := prepared.deltaPositive
    omega
  | Err failure =>
    obtain ⟨residue, _, _, failureAt⟩ := outcome
    rcases failureAt with workFailure | ⟨_, _, charge⟩
    · rw [workFailure.1] at run
      exact run
    · dsimp at charge
      omega

theorem parents_zero_work {layout : symbolic.check.Layout} {candidate : symbolic.SymbolicCandidate}
    (prepared : Representation.Prepared layout) (tables : Representation.Tables layout candidate) :
    symbolic.neutral.parents layout candidate ⟨0#usize⟩ = ok (.Err (.Refused Intuit.workRefusal)) := by
  obtain ⟨result, run, outcome⟩ := parents prepared tables ⟨0#usize⟩
  have zeroBudget : (0#usize).val = 0 := by scalar_tac
  cases result with
  | Ok remaining =>
    simp only [ParentsOutcome] at outcome
    have positive := prepared.deltaPositive
    omega
  | Err failure =>
    obtain ⟨residue, _, _, failureAt⟩ := outcome
    rcases failureAt with workFailure | ⟨_, _, charge⟩
    · rw [workFailure.1] at run
      exact run
    · dsimp at charge
      omega

private theorem demands_positive_length {layout : symbolic.check.Layout}
    (prepared : Representation.Prepared layout) : 0 < layout.demands.val.length := by
  cases demands : layout.demands.val with
  | nil => exact False.elim (prepared.demandsNonempty demands)
  | cons first tail => simp only [List.length_cons, Nat.zero_lt_succ]

theorem edge_zero_work {layout : symbolic.check.Layout} (prepared : Representation.Prepared layout)
    (values : Slice Std.Usize) (length : values.val.length = layout.delta.val)
    (residue : Std.Usize) (inside : residue.val < layout.delta.val) :
    symbolic.neutral.edge_row layout values residue ⟨0#usize⟩ =
      ok (.Err (.Refused Intuit.workRefusal)) := by
  obtain ⟨result, run, outcome⟩ := edge_row prepared values length residue inside ⟨0#usize⟩
  have zeroBudget : (0#usize).val = 0 := by scalar_tac
  cases result with
  | Ok remaining =>
    simp only [EdgeRowOutcome] at outcome
    have positive := demands_positive_length prepared
    omega
  | Err failure =>
    obtain ⟨demand, _, _, failureAt⟩ := outcome
    rcases failureAt with workFailure | ⟨_, charge⟩
    · rw [workFailure.1] at run
      exact run
    · dsimp at charge
      omega

theorem edge_maximum_refuses_nonwinning_addition {layout : symbolic.check.Layout}
    (prepared : Representation.Prepared layout) (values : Slice Std.Usize)
    (length : values.val.length = layout.delta.val) (residue : Std.Usize)
    (inside : residue.val < layout.delta.val)
    (maximum : value values residue.val = core.num.Usize.MAX) :
    symbolic.neutral.edge_row layout values residue ⟨1#usize⟩ = ok (.Err (.Refused .Overflow)) ∧
      (value values (edgeTarget layout residue.val 0)).val ≤ available layout values residue.val 0 := by
  have countPositive := demands_positive_length prepared
  have normalizedPositive : 0 < normalized layout 0 := by
    have positive := Minerva.Intuit.SymbolicForcing.Menu.normalized_positive
      (Representation.menu prepared) (Representation.demandAt prepared ⟨0, countPositive⟩)
    rw [Representation.demandAt_normalized] at positive
    exact positive
  have maximumValue : (value values residue.val).val = Usize.max := by
    rw [maximum]
    simp [core.num.Usize.MAX]
  have firstOverflow : Usize.max < available layout values residue.val 0 := by
    unfold available
    omega
  constructor
  · obtain ⟨result, run, outcome⟩ := edge_row prepared values length residue inside ⟨1#usize⟩
    have oneBudget : (1#usize).val = 1 := by scalar_tac
    cases result with
    | Ok remaining =>
      have firstFits := (outcome.1 0 countPositive).1
      omega
    | Err failure =>
      obtain ⟨demand, _, prior, failureAt⟩ := outcome
      have firstDemand : demand.val = 0 := by
        by_contra later
        have firstFits := (prior 0 (by omega)).1
        omega
      rcases failureAt with workFailure | ⟨edgeFailure, _⟩
      · dsimp at workFailure
        omega
      · simp only [EdgeFailure, firstDemand] at edgeFailure
        rcases edgeFailure with overflow | ⟨fits, _⟩
        · rw [overflow.2] at run
          exact run
        · omega
  · have targetFits : (value values (edgeTarget layout residue.val 0)).val ≤ Usize.max := by scalar_tac
    omega

end Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.zero_precedes_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.zero_precedes_root

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.root_precedes_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.root_precedes_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.minima_zero_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.minima_zero_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.parents_zero_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.parents_zero_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.edge_zero_work' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.edge_zero_work

/-- info: 'Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.edge_maximum_refuses_nonwinning_addition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.SymbolicForcing.NeutralExamples.edge_maximum_refuses_nonwinning_addition
