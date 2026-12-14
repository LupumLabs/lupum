import NameWorld.Reindexing

namespace NameWorld.Reindexing.Examples

open Aeneas Aeneas.Std Result name_world MinervaOrder.NameConstraints

def source : Rows :=
  ⟨[⟨[.Equal, .Equal, .Distinct, .Undecided], by scalar_tac⟩,
    ⟨[.Equal, .Equal, .Distinct, .Undecided], by scalar_tac⟩,
    ⟨[.Distinct, .Distinct, .Equal, .Undecided], by scalar_tac⟩,
    ⟨[.Undecided, .Undecided, .Undecided, .Equal], by scalar_tac⟩], by scalar_tac⟩

theorem valid : Validated source := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    unfold RowCoherent PairCoherent
    fin_cases i <;> decide

local instance : NeZero source.val.length := ⟨by decide⟩

def names : Equiv.Perm (Fin source.val.length) := Equiv.swap 0 2

def query : Slice name_world.Clause :=
  ⟨[⟨⟨[.Equal 0#usize 1#usize, .Distinct 0#usize 2#usize], by scalar_tac⟩⟩], by scalar_tac⟩

private theorem run (g : Slice name_world.Clause) (budget : Std.Usize)
    (expected : core.result.Result Bool EvaluationError)
    (model : guardModel (atomValue source valid) g.val budget.val false = erase id expected) :
    World.evaluate ⟨source⟩ g budget = ok expected := by
  obtain ⟨r, hr, hp⟩ := NameWorld.evaluate source valid g budget
  have same : r = expected := by
    have erased := hp.trans model
    cases r <;> cases expected <;> simp only [erase, id_eq] at erased <;> cases erased <;> rfl
  rw [hr, same]

theorem accepts_same_name_budget :
    World.new source 4#usize = ok (.Ok ⟨source⟩) ∧
      World.new (rows source valid names) 4#usize = ok (.Ok ⟨rows source valid names⟩) :=
  ⟨construct_complete _ _ (by decide) valid, construct source valid names _ (by decide)⟩

theorem coherent_query :
    World.evaluate ⟨rows source valid names⟩ (guard source names query) 3#usize = ok (.Ok true) := by
  rw [evaluate]
  exact run query 3#usize (.Ok true) rfl

/-- Moving the guard alone changes its meaning. -/
theorem guard_only_changes_result :
    World.evaluate ⟨source⟩ (guard source names query) 3#usize = ok (.Ok false) :=
  run _ _ _ rfl

def undecided : Slice name_world.Clause :=
  ⟨[⟨⟨[.Equal 0#usize 3#usize], by scalar_tac⟩⟩,
    ⟨⟨[.Distinct 0#usize 3#usize], by scalar_tac⟩⟩], by scalar_tac⟩

theorem undecided_stays_partial :
    World.evaluate ⟨rows source valid names⟩ (guard source names undecided) 4#usize =
      ok (.Ok false) := by
  rw [evaluate]
  exact run _ _ _ rfl

def malformed : Slice name_world.Clause :=
  ⟨[⟨⟨[.Equal 0#usize 1#usize], by scalar_tac⟩⟩,
    ⟨⟨[.Distinct 4#usize 5#usize], by scalar_tac⟩⟩], by scalar_tac⟩

theorem true_branch_retains_name_error :
    World.evaluate ⟨rows source valid names⟩ (guard source names malformed) 4#usize =
      ok (.Err (.Name 4#usize)) := by
  rw [evaluate]
  exact run _ _ _ rfl

theorem exhausted_work_precedes_name_error :
    World.evaluate ⟨rows source valid names⟩ (guard source names malformed) 3#usize =
      ok (.Err .WorkBudget) := by
  rw [evaluate]
  exact run _ _ _ rfl

theorem malformed_round_trip :
    guard source names.symm (guard source names malformed) = malformed :=
  guard_inverse source names malformed

end NameWorld.Reindexing.Examples

/-- info: 'NameWorld.Reindexing.Examples.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.valid

/-- info: 'NameWorld.Reindexing.Examples.accepts_same_name_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.accepts_same_name_budget

/-- info: 'NameWorld.Reindexing.Examples.coherent_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.coherent_query

/-- info: 'NameWorld.Reindexing.Examples.guard_only_changes_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.guard_only_changes_result

/-- info: 'NameWorld.Reindexing.Examples.undecided_stays_partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.undecided_stays_partial

/-- info: 'NameWorld.Reindexing.Examples.true_branch_retains_name_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.true_branch_retains_name_error

/-- info: 'NameWorld.Reindexing.Examples.exhausted_work_precedes_name_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.exhausted_work_precedes_name_error

/-- info: 'NameWorld.Reindexing.Examples.malformed_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NameWorld.Reindexing.Examples.malformed_round_trip
