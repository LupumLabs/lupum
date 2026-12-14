import Intuit.Dense.Layout

/-! Structural row admission requires representable coordinates, not true assertions. -/

namespace Intuit.Dense.Admission

open Aeneas Aeneas.Std Result intuit

abbrev Exclusions := Slice (Option dense.certificate.DenseExclusion)
abbrev Reasons := Slice dense.certificate.DenseReason

def ExclusionValid (dag : formula.Formula) : Option dense.certificate.DenseExclusion → Prop
  | none => True
  | some entry => 0 < entry.rank.val ∧ entry.implication.val < dag.nodes.val.length ∧
      isImplication (dag.nodes.val.getD entry.implication.val .Bottom) = true

def ReasonValid (worlds : ℕ) : dense.certificate.DenseReason → Prop
  | .Conclusion => True
  | .InvalidLocal world | .Excluded world => world.val < worlds
  | .Nonpersistent source target => source.val < worlds ∧ target.val < worlds

def RowOutcome (valid : Prop) : core.result.Result Unit dense.error.DenseRejection → Prop
  | .Ok _ => valid
  | .Err _ => ¬valid

theorem length_run (table : dense.error.DenseTable) (expected actual : Std.Usize) :
    dense.admit.length table expected actual = ok
      (if actual = expected then .Ok () else .Err (.Length table expected actual)) := by
  by_cases same : actual = expected <;> simp [dense.admit.length, same]

theorem world_run (worlds assignment world : Std.Usize) :
    dense.admit.world worlds assignment world = ok
      (if world.val < worlds.val then .Ok () else .Err (.World assignment world)) := by
  by_cases inside : world.val < worlds.val
  · have raw : ¬world ≥ worlds := by scalar_tac
    simp [dense.admit.world, raw, inside]
  · have raw : world ≥ worlds := by scalar_tac
    simp [dense.admit.world, raw, inside]

theorem exclusion_run (dag : formula.Formula) (signature : Std.Usize)
    (entry : Option dense.certificate.DenseExclusion) :
    ∃ result, dense.admit.exclusion dag signature entry = ok result ∧
      RowOutcome (ExclusionValid dag entry) result := by
  cases entry with
  | none => exact ⟨_, rfl, True.intro⟩
  | some entry =>
    rw [dense.admit.exclusion]
    by_cases zero : entry.rank = 0#usize
    · simp only [zero, ite_true]
      refine ⟨_, rfl, ?_⟩
      intro valid
      have positive := valid.1
      rw [zero] at positive
      exact Nat.lt_irrefl 0 positive
    · simp only [zero, ite_false, formula.Formula.impl.nodes, bind_tc_ok]
      have positive : 0 < entry.rank.val := by scalar_tac
      by_cases outside : entry.implication ≥ Slice.len dag.nodes
      · simp only [outside, ite_true]
        exact ⟨_, rfl, fun valid => (not_lt_of_ge outside) valid.2.1⟩
      · have inside : entry.implication.val < dag.nodes.val.length := lt_of_not_ge outside
        simp only [outside, ite_false, slice_index dag.nodes entry.implication .Bottom inside, bind_tc_ok]
        cases node : dag.nodes.val.getD entry.implication.val .Bottom <;>
          simp only [bind_tc_ok, ite_true, Bool.false_eq_true, ite_false] <;>
          refine ⟨_, rfl, ?_⟩
        all_goals simp only [RowOutcome, ExclusionValid, positive, inside, node, isImplication,
          Bool.false_eq_true, and_self, and_false, not_false_eq_true]

theorem reason_run (worlds assignment : Std.Usize) (entry : dense.certificate.DenseReason) :
    ∃ result, dense.admit.reason worlds assignment entry = ok result ∧
      RowOutcome (ReasonValid worlds.val entry) result := by
  cases entry with
  | Conclusion => exact ⟨_, rfl, True.intro⟩
  | InvalidLocal world | Excluded world =>
    rw [dense.admit.reason, world_run]
    split <;> exact ⟨_, rfl, by assumption⟩
  | Nonpersistent source target =>
    rw [dense.admit.reason, world_run]
    by_cases sourceInside : source.val < worlds.val
    · simp only [if_pos sourceInside, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, world_run]
      split
      · exact ⟨_, rfl, sourceInside, by assumption⟩
      · exact ⟨_, rfl, fun valid => by have := valid.2; contradiction⟩
    · simp only [if_neg sourceInside, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
      exact ⟨_, rfl, fun valid => sourceInside valid.1⟩

end Intuit.Dense.Admission

/-- info: 'Intuit.Dense.Admission.length_run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.length_run

/-- info: 'Intuit.Dense.Admission.world_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.world_run

/-- info: 'Intuit.Dense.Admission.exclusion_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.exclusion_run

/-- info: 'Intuit.Dense.Admission.reason_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Admission.reason_run
