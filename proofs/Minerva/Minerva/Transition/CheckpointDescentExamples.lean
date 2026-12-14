import Minerva.Transition.CheckpointDescent
import Minerva.Transition.CheckpointReplay

/-! # Erasure controls for checkpoint descent

Each `true` occurrence toggles the checkpoint bit. Each occurrence adds one
to the source aggregate. The declared read observes the bit.
-/

namespace Minerva.Transition.CheckpointDescentExamples

open PathCutFeasibility CheckpointDescent

private def step (bit toggle : Bool) : Bool × Nat := (if toggle then !bit else bit, 1)

private def checkpoint (word : List Bool) (entry : Bool) (cut : Cut word.length) : Bool × Nat :=
  CheckpointReplay.boundary step entry word cut.val

private def toggles : List Bool := [true, true]
private def idles : List Bool := [false, false]

private def eraseBoth : Cut 2 →o Cut 0 := prefixMap [0, 0] id

/-- The two words agree on both outer checkpoints and total cost for every
entry bit. Their middle observations differ. The idle word admits a coordinate
reader and the toggling word has two different reads at target cut zero. -/
theorem erased_toggle_same_endpoints_and_aggregate :
    (∀ entry, checkpoint toggles entry 0 = checkpoint idles entry 0 ∧
      checkpoint toggles entry 2 = checkpoint idles entry 2 ∧
      checkpoint toggles entry 2 = (entry, 2)) ∧
    eraseBoth 0 = eraseBoth 1 ∧
    (checkpoint toggles false 1).1 ≠ (checkpoint idles false 1).1 ∧
    IsCoordinateRead eraseBoth (checkpoint idles false) Prod.fst (fun _ => false) ∧
    ¬ ∃ read, IsCoordinateRead eraseBoth (checkpoint toggles false) Prod.fst read := by
  refine ⟨by decide, rfl, by decide, ?_, ?_⟩
  · unfold IsCoordinateRead
    decide
  · rintro ⟨read, correct⟩
    have differ : (checkpoint toggles false 0).1 ≠ (checkpoint toggles false 1).1 := by decide
    exact differ (correct.factorsThrough (a := 0) (b := 1) rfl)

private def oneToggle : List Bool := [true, false]

/-- The toggle expands to two letters and the idle occurrence is erased. -/
private def firstMap : Cut 2 →o Cut 2 :=
  prefixMap oneToggle (fun toggle => if toggle then 2 else 0)

private def firstRead (cut : Set.range firstMap) : Bool := decide (cut.val = 2)

private theorem first_correct : IsCoordinateRead firstMap (checkpoint oneToggle false)
    Prod.fst firstRead := by
  unfold IsCoordinateRead
  decide

/-- The attained intermediate cuts 0 and 2 have distinct reads after sound
first-stage descent. The second erasure sends both to the same final cut. -/
theorem later_erasure_merges_attained_cuts :
    IsCoordinateRead firstMap (checkpoint oneToggle false) Prod.fst firstRead ∧
    firstMap 1 = firstMap 2 ∧ firstMap 0 ≠ firstMap 1 ∧
    checkpoint oneToggle false 1 ≠ checkpoint oneToggle false 2 ∧
    firstRead (Set.rangeFactorization firstMap 0) ≠ firstRead (Set.rangeFactorization firstMap 1) ∧
    eraseBoth (firstMap 0) = eraseBoth (firstMap 1) ∧
    ¬ ∃ read, IsCoordinateRead (eraseBoth.comp firstMap) (checkpoint oneToggle false)
      Prod.fst read := by
  refine ⟨first_correct, rfl, by decide, by decide, by decide, rfl, ?_⟩
  rintro ⟨read, correct⟩
  have differ : (checkpoint oneToggle false 0).1 ≠ (checkpoint oneToggle false 1).1 := by decide
  exact differ (correct.factorsThrough (a := 0) (b := 1) rfl)

private def keepFirst : Cut 2 →o Cut 1 := prefixMap [1, 0] id

/-- Here the second erasure merges an unliftable intermediate cut with an
attained one. The composite observation still descends. -/
theorem merging_unattained_cut_preserves_read :
    (∀ x, firstMap x ≠ 1) ∧ keepFirst 1 = keepFirst (firstMap 1) ∧
    ∃! read, IsCoordinateRead (keepFirst.comp firstMap) (checkpoint oneToggle false)
      Prod.fst read := by
  refine ⟨by decide, rfl, (existsUnique_coordinateRead_comp_iff keepFirst first_correct).mpr ?_⟩
  intro u v same
  obtain ⟨x, rfl⟩ := Set.rangeFactorization_surjective u
  obtain ⟨y, rfl⟩ := Set.rangeFactorization_surjective v
  have fibres : ∀ a b : Cut 2, keepFirst (firstMap a) = keepFirst (firstMap b) →
      firstMap a = firstMap b := by decide
  exact congrArg firstRead (Subtype.ext (fibres x y same))

end Minerva.Transition.CheckpointDescentExamples

/-- info: 'Minerva.Transition.CheckpointDescentExamples.erased_toggle_same_endpoints_and_aggregate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescentExamples.erased_toggle_same_endpoints_and_aggregate

/-- info: 'Minerva.Transition.CheckpointDescentExamples.later_erasure_merges_attained_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescentExamples.later_erasure_merges_attained_cuts

/-- info: 'Minerva.Transition.CheckpointDescentExamples.merging_unattained_cut_preserves_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CheckpointDescentExamples.merging_unattained_cut_preserves_read
