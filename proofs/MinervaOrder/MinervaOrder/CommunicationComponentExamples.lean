import MinervaOrder.CommunicationComponents
import MinervaOrder.CommunicationFiberExamples

/-! Equal-ledger components remain distinct; a guarded head leaves neutral positions free. -/

namespace MinervaOrder.CommunicationHistory.ComponentExamples

open FiberExamples FiberExamples.Boundary

private def left : CompleteRun blocks := ⟨leftWord, by decide, by decide⟩
private def right : CompleteRun blocks := ⟨rightWord, by decide, by decide⟩

theorem serial_components_distinct :
    left.ledger = right.ledger ∧ ¬CompleteRun.SameComponent left right := by
  refine ⟨by decide, ?_⟩
  rw [left.component_iff_respects right (by decide)]
  intro order
  have inverted := order x b (by decide)
  contradiction

private def headed : CompleteRun FirstArrivalExamples.assembly := ⟨[0, 1, 2], by decide, by decide⟩

theorem head_order (first second : Fin 3) :
    headed.componentEdge first second ↔ first = 0 ∧ second = 1 := by
  fin_cases first <;> fin_cases second <;> decide

theorem neutral_positions (word : List (Fin 3)) :
    word ∈ headed.componentWords ↔ word ∈ [[0, 1, 2], [0, 2, 1], [2, 0, 1]] := by
  rw [headed.componentWords_iff (by decide)]
  constructor
  · rintro ⟨unique, support, order⟩
    have perm : word.Perm [0, 1, 2] := List.perm_of_nodup_nodup_toFinset_eq unique (by decide) (by
      ext event
      fin_cases event <;> simp [support])
    have cases := List.mem_permutations'.mpr perm
    have checked : ∀ w ∈ ([0, 1, 2] : List (Fin 3)).permutations',
        HistoryFibers.Respects headed.componentEdge w → w ∈ [[0, 1, 2], [0, 2, 1], [2, 0, 1]] := by decide
    exact checked word cases order
  · intro member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> decide

end MinervaOrder.CommunicationHistory.ComponentExamples

/-- info: 'MinervaOrder.CommunicationHistory.ComponentExamples.serial_components_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentExamples.serial_components_distinct
/-- info: 'MinervaOrder.CommunicationHistory.ComponentExamples.head_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentExamples.head_order
/-- info: 'MinervaOrder.CommunicationHistory.ComponentExamples.neutral_positions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.ComponentExamples.neutral_positions
