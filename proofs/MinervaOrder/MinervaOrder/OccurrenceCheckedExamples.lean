import MinervaOrder.OccurrenceChecked
import MinervaOrder.OccurrenceHistoryExamples

/-!
# Checked occurrence-table regressions

The repaired table keeps equal terminal coordinates with different ledgers.
Negative cases exercise initialization, continuations, ledger updates, discovery
parents, and resource refusal. A separate fork checks same-label successors.
-/

namespace MinervaOrder.OccurrenceHistory.Checked.Examples

open Spine OccurrenceHistory.Examples

def limits : Spine.Checked.Limits := ⟨7, 8⟩

def repaired : Candidate (repair false) 6 where
  decode := fun i => (replay (repair false)
    (![[], [X false], [Y₁ false], [X false, Y₁ false], [Y₁ false, Y₂ false],
      [X false, Y₁ false, Y₂ false], [Y₁ false, Y₂ false, X false]] i)
    (initial (repair false))).getD (initial (repair false))
  out := ![[(X false, 1), (Y₁ false, 2)], [(Y₁ false, 3)], [(Y₂ false, 4)],
    [(Y₂ false, 5)], [(X false, 6)], [], []]
  parent := ![none, some (0, X false), some (0, Y₁ false), some (1, Y₁ false),
    some (2, Y₂ false), some (3, Y₂ false), some (4, X false)]

theorem repaired_accepted : (check repaired limits).verdict = .accepted := by decide

def repairedEvidence : Accepted repaired := (check repaired limits).evidence repaired_accepted

theorem repaired_distinct_terminals :
    (repairedEvidence.history 5).state = (repairedEvidence.history 6).state ∧
    repairedEvidence.history 5 ≠ repairedEvidence.history 6 := by
  refine ⟨?_, ?_⟩
  · decide
  · intro heq
    have := repairedEvidence.history_injective heq
    exact (by decide : (5 : Fin 7) ≠ 6) this

theorem missing_continuation_rejected :
    (check { repaired with out := fun i => if i = 0 then [(X false, 1)] else repaired.out i }
      limits).verdict = .rejected := by decide

theorem forbidden_continuation_rejected :
    (check { repaired with out := fun i => if i = 2 then ((X false, 3) :: repaired.out i) else repaired.out i } limits).verdict = .rejected := by decide

theorem dropped_ledger_rejected :
    (check { repaired with decode := fun i => if i = 6 then repaired.decode 5
        else repaired.decode i } limits).verdict = .rejected := by decide

theorem disconnected_parent_rejected :
    (check { repaired with parent := fun i => if i = 6 then none else repaired.parent i }
      limits).verdict = .rejected := by decide

theorem wrong_initial_rejected :
    (check { repaired with decode := fun i => if i = 0 then (seed (repair false), ∅)
        else repaired.decode i } limits).verdict = .rejected := by decide

theorem node_budget_unknown :
    (check repaired ⟨6, 8⟩).verdict = .unknown .nodes := by decide

theorem edge_budget_unknown :
    (check repaired ⟨7, 5⟩).verdict = .unknown .edges := by decide

/-- Lists may repeat edges; repeated entries still count against the budget. -/
theorem duplicate_edge_budgeted :
    (check { repaired with out := fun i => if i = 0 then ((X false, 1) :: repaired.out i) else repaired.out i } ⟨7, 7⟩).verdict = .accepted ∧
    (check { repaired with out := fun i => if i = 0 then ((X false, 1) :: repaired.out i) else repaired.out i } ⟨7, 6⟩).verdict = .unknown .edges := by
  constructor <;> decide

def fork : LTS (Fin 3) Unit := ⟨fun s _ t => s = 0 ∧ (t = 1 ∨ t = 2)⟩

def forkEnumerator : Spine.Checked.Enumerator fork where
  successors := fun s => if s = 0 then {((), 1), ((), 2)} else ∅
  exact := by
    intro s a t
    cases a
    by_cases hs : s = 0 <;> simp [fork, hs]

def fullFork : Spine.Checked.Candidate (Fin 3) Unit 2 where
  decode := id
  out := ![[((), 1), ((), 2)], [], []]
  parent := ![none, some (0, ()), some (0, ())]

theorem same_label_successors_accepted :
    (Spine.Checked.check forkEnumerator 0 fullFork ⟨3, 2⟩).verdict = .accepted := by decide

theorem one_same_label_successor_rejected :
    (Spine.Checked.check forkEnumerator 0
      { fullFork with out := ![[((), 1)], [], []] } ⟨3, 2⟩).verdict = .rejected := by decide

end MinervaOrder.OccurrenceHistory.Checked.Examples

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.repaired_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.repaired_accepted

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.repaired_distinct_terminals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.repaired_distinct_terminals

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.missing_continuation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.missing_continuation_rejected

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.forbidden_continuation_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.forbidden_continuation_rejected

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.dropped_ledger_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.dropped_ledger_rejected

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.disconnected_parent_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.disconnected_parent_rejected

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.wrong_initial_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.wrong_initial_rejected

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.node_budget_unknown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.node_budget_unknown

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.edge_budget_unknown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.edge_budget_unknown

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.duplicate_edge_budgeted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.duplicate_edge_budgeted

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.same_label_successors_accepted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.same_label_successors_accepted

/-- info: 'MinervaOrder.OccurrenceHistory.Checked.Examples.one_same_label_successor_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.OccurrenceHistory.Checked.Examples.one_same_label_successor_rejected
