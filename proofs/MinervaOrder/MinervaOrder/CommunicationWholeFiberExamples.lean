import MinervaOrder.CommunicationWholeFibers
import MinervaOrder.CommunicationFiberExamples
import MinervaOrder.CommunicationCSL

/-! One table has both a disconnected serial fiber and a poset fiber beyond CSL. -/

namespace MinervaOrder.CommunicationHistory.WholeFiberExamples

open FiberExamples FiberExamples.Boundary

private def left : CompleteRun blocks := ⟨leftWord, by decide, by decide⟩
private def right : CompleteRun blocks := ⟨rightWord, by decide, by decide⟩
private def overlapping : CompleteRun blocks := ⟨interleaved, by decide, by decide⟩

private theorem observed : ∀ o i, ∃ stamp, Fact.offer (.pair o i) stamp ∈ overlapping.ledger := by decide

theorem poset_without_csl : ¬blocks.CSL ∧
    ∃ order : PartialOrder Boundary, ∀ word, word ∈ overlapping.fiberWords ↔
      word.Nodup ∧ (∀ event, event ∈ word) ∧ HistoryFibers.Respects order.le word := by
  constructor
  · intro separated
    have impossible := left.before (separated (.inl true) (.inl false) rfl b rfl x (by decide))
    contradiction
  · apply (overlapping.fiber_poset_iff_connected (by decide)).mpr
    intro other same
    exact (overlapping.all_pairs_fiber_component other (by decide) observed).mpr same.symm

theorem serial_fiber_not_poset :
    ¬∃ order : PartialOrder Boundary, ∀ word, word ∈ left.fiberWords ↔
      word.Nodup ∧ (∀ event, event ∈ word) ∧ HistoryFibers.Respects order.le word := by
  rw [left.fiber_poset_iff_connected (by decide)]
  intro connected
  have order := (left.component_iff_respects right (by decide)).mp (connected right (by decide))
  have inverted := order x b (by decide)
  contradiction

theorem serial_cover_requires_two {Label : Type*} [Fintype Label]
    (relation : Label → Boundary → Boundary → Prop)
    (closed : ∀ label word, word.Nodup → (∀ event, event ∈ word) →
      HistoryFibers.Respects (relation label) word → word ∈ left.fiberWords)
    (left_covered : ∃ label, HistoryFibers.Respects (relation label) left.word)
    (right_covered : ∃ label, HistoryFibers.Respects (relation label) right.word) : 2 ≤ Fintype.card Label := by
  let representative (side : Bool) := if side then right else left
  have separate : ∀ i j, i ≠ j → ¬CompleteRun.SameComponent (representative i) (representative j) := by
    intro i j distinct
    cases i <;> cases j
    · exact False.elim (distinct rfl)
    · intro component
      have keys := left.component_missing_orientations right (by decide) component
      revert keys
      unfold CompleteRun.SameMissingOrientations
      decide
    · intro component
      have keys := right.component_missing_orientations left (by decide) component
      revert keys
      unfold CompleteRun.SameMissingOrientations
      decide
    · exact False.elim (distinct rfl)
  have covered side : ∃ label, HistoryFibers.Respects (relation label) (representative side).word := by
    cases side
    · exact left_covered
    · exact right_covered
  exact left.fiber_cover_lower_bound representative separate relation closed covered

end MinervaOrder.CommunicationHistory.WholeFiberExamples

/-- info: 'MinervaOrder.CommunicationHistory.WholeFiberExamples.poset_without_csl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.WholeFiberExamples.poset_without_csl
/-- info: 'MinervaOrder.CommunicationHistory.WholeFiberExamples.serial_fiber_not_poset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.WholeFiberExamples.serial_fiber_not_poset
/-- info: 'MinervaOrder.CommunicationHistory.WholeFiberExamples.serial_cover_requires_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CommunicationHistory.WholeFiberExamples.serial_cover_requires_two
