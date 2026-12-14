import Minerva.Affect.DependentCode.SharedSourceMultiplicity
import Minerva.Affect.DependentCode.SharedSourceFamilies

/-! Counts retain repeated uses while actual menus and histories remain distinct. -/

namespace Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples

open Nested
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

private def swappedLevel : Level :=
  ⟨.ordinalRoot, [.ordinalZero], [.emit 0 0, .emit 0 0, .captured [0, 1]],
    [⟨7, 0⟩, ⟨0, 1⟩], 2⟩

theorem swapped_order_keeps_release_multiplicity :
    releaseProfile (swappedLevel.actualCode .original) = [7, 0] ∧
    releaseProfile (swappedLevel.actualCode .swapCapturedPair) = [0, 7] ∧
    (∀ endpoint,
      ((siteBank (swappedLevel.actualCode .swapCapturedPair)).query endpoint).length =
        ((siteBank (swappedLevel.actualCode .original)).query endpoint).length) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro endpoint
  rw [swappedLevel.actual_activeMultiplicity, swappedLevel.actual_activeMultiplicity]

theorem source_order_is_not_release_order :
    ((siteBank (swappedLevel.actualCode .original)).query 0).length = 1 ∧
    ((siteBank (swappedLevel.actualCode .original)).query 7).length = 2 ∧
    swappedLevel.multiplicity = 2 := by decide +kernel

private def duplicateEmissions : Level :=
  ⟨.ordinalRoot, [.ordinalZero], [.emit 0 0, .emit 0 0, .choice 0 1], [], 2⟩

theorem equal_emissions_remain_two_occurrences :
    duplicateEmissions.multiplicity = 2 ∧
    duplicateEmissions.activeMultiplicity 0 = 2 ∧
    List.map siteWord (Scheduled.sites (duplicateEmissions.actualCode .original)) =
      [[.left, .emit], [.right, .emit]] := by decide +kernel

private def duplicateCaptures : Level :=
  ⟨.ordinalRoot, [.ordinalZero], [.emit 0 0, .captured [0, 0]], [⟨0, 0⟩], 1⟩

theorem repeated_capture_entry_keeps_both_indices :
    duplicateCaptures.multiplicity = 2 ∧
    duplicateCaptures.activeMultiplicity 0 = 2 ∧
    List.map siteWord (Scheduled.sites (duplicateCaptures.actualCode .original)) =
      [[.capture 0, .emit], [.capture 1, .emit]] := by decide +kernel

private def associatedLevel : Level :=
  ⟨.ordinalRoot, [.ordinalZero],
    [.emit 7 0, .emit 0 0, .emit 3 0, .choice 0 1, .choice 3 2], [], 4⟩

theorem all_three_head_branches_keep_releases :
    releaseProfile (associatedLevel.actualCode .original) = [7, 0, 3] ∧
    releaseProfile (associatedLevel.actualCode .headAssoc) = [7, 0, 3] ∧
    List.map siteWord (Scheduled.sites (associatedLevel.actualCode .original)) =
      [[.left, .left, .emit], [.left, .right, .emit], [.right, .emit]] ∧
    List.map siteWord (Scheduled.sites (associatedLevel.actualCode .headAssoc)) =
      [[.left, .emit], [.right, .left, .emit], [.right, .right, .emit]] := by decide +kernel

private def selectedCursor (second : Bool) : Cursor (F 2) 1 where
  plan := if second then 3 else 1
  position := by
    cases second with
    | false => exact F_planAt 2 1 (by decide +kernel)
    | true => exact ⟨reversePlan, F_reverse_lookup 2 (by decide +kernel), rfl⟩
  history := [⟨0, firstWord second⟩]
  length := rfl

theorem select_histories_keep_opposite_menus :
    (familyRoute 2 0).eval (selectedCursor false).history = (selectedCursor false).plan ∧
    (familyRoute 2 0).eval (selectedCursor true).history = (selectedCursor true).plan ∧
    (selectedCursor false).history ≠ (selectedCursor true).history ∧
    ((selectedCursor false).callData (F_valid 2) (by decide +kernel)).menu = .original ∧
    ((selectedCursor true).callData (F_valid 2) (by decide +kernel)).menu = .swapCapturedPair := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> rfl

private noncomputable def selectedTail (second : Bool)
    (snapshot : LawfulPackets ((F 2).contextAt 1)) :=
  (F 2).denoteFrom (F_valid 2) 1 1 (by decide +kernel) _ rfl (selectedCursor second) snapshot

theorem selected_histories_have_equal_suffix_counts
    (left right : LawfulPackets ((F 2).contextAt 1)) (depth endpoint : Nat) :
    (((selectedTail false left).take depth).bank.query endpoint).length =
      (((selectedTail true right).take depth).bank.query endpoint).length ∧
    ((selectedTail false left).take depth).bank.length = ((selectedTail true right).take depth).bank.length := by
  unfold selectedTail
  constructor
  · rw [Source.denoteFrom_active_length, Source.denoteFrom_active_length]
  · rw [Source.denoteFrom_length, Source.denoteFrom_length]

theorem zero_and_saturated_actual_cuts :
    (((F 3).denote (F_valid 3)).take 0).bank.length = 1 ∧
    (((((F 3).denote (F_valid 3)).take 0).bank.query 0).length = 1) ∧
    (((F 3).denote (F_valid 3)).take 3).bank.length = 8 ∧
    (((F 3).denote (F_valid 3)).take 9).bank.length = 8 ∧
    (((((F 3).denote (F_valid 3)).take 9).bank.query 0).length = 8) := by
  simp only [Source.denote_length, Source.denote_active_length]
  decide +kernel

theorem dead_tail_does_not_erase_earlier_counts :
    (((((D 3 1).denote (D_valid 3 1)).take 1).bank.query 0).length = 2) ∧
    (((((D 3 1).denote (D_valid 3 1)).take 2).bank.query 0).length = 0) ∧
    (((((D 3 1).denote (D_valid 3 1)).take 9).bank.query 7).length = 0) ∧
    (((D 3 1).denote (D_valid 3 1)).take 9).bank.length = 0 := by
  simp only [Source.denote_length, Source.denote_active_length]
  decide +kernel

theorem incoming_release_controls_actual_prefixes :
    ((Bank.raiseTime 7 (((F 3).denote (F_valid 3)).take 2).bank).query 0).length = 0 ∧
    ((Bank.raiseTime 7 (((F 3).denote (F_valid 3)).take 2).bank).query 7).length = 4 ∧
    ((Bank.raiseTime 7 (((F 3).denote (F_valid 3)).take 0).bank).query 0).length = 0 := by
  simp only [Source.denote_raised_active_length]
  decide +kernel

end Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.swapped_order_keeps_release_multiplicity' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.swapped_order_keeps_release_multiplicity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.source_order_is_not_release_order' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.source_order_is_not_release_order

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.equal_emissions_remain_two_occurrences' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.equal_emissions_remain_two_occurrences

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.repeated_capture_entry_keeps_both_indices' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.repeated_capture_entry_keeps_both_indices

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.all_three_head_branches_keep_releases' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.all_three_head_branches_keep_releases

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.select_histories_keep_opposite_menus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.select_histories_keep_opposite_menus

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.selected_histories_have_equal_suffix_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.selected_histories_have_equal_suffix_counts

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.zero_and_saturated_actual_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.zero_and_saturated_actual_cuts

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.dead_tail_does_not_erase_earlier_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.dead_tail_does_not_erase_earlier_counts

/-- info: 'Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.incoming_release_controls_actual_prefixes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.MultiplicityExamples.incoming_release_controls_actual_prefixes
