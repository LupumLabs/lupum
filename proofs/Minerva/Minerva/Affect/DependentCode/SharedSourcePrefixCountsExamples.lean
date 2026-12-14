import Minerva.Affect.DependentCode.SharedSourcePrefixCounts
import Minerva.Affect.DependentCode.SharedSourceFamilies

/-! Original prefixes remain valid anchors across dead, delayed and saturated cuts. -/

namespace Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples

open Nested

set_option backward.isDefEq.respectTransparency false

private noncomputable def firstParent (second : Bool) :
    (((F 3).denote (F_valid 3)).take 1).Token :=
  ⟨cast (congrArg Scheduled.Site (evenLevel_code true .original).symm)
    (if second then .left (.right (.captured 0 .emit)) else .left (.left (.captured 0 .emit))), ()⟩

private noncomputable def deadParent : (((D 3 1).denote (D_valid 3 1)).take 1).Token :=
  firstParent false

private theorem firstParent_word (second : Bool) : siteWord (firstParent second).1 = firstWord second := by
  unfold firstParent
  rw [siteWord_transport (evenLevel_code true .original).symm]
  cases second <;> simp [siteWord, firstWord]

private theorem firstParent_slot (second : Bool) :
    ((evenLevel true).actualShape .original).slot (firstParent second).1 = ⟨0, by decide⟩ := by
  apply Shape.slot_eq_of_parse
  rw [firstParent_word]
  unfold Level.actualShape
  rw [evenLevel_shape]
  cases second <;> simp [Shape.present, evenShape, firstWord, Shape.parse]

private theorem firstParent_snapshot :
    ((F 3).prefixClosure (F_valid 3) 1 3 0 (by rfl) initialContext rfl
      (Cursor.initial (F 3) (F_valid 3)) ((F 3).seed.snapshot (F_valid 3).seed) (by decide) (firstParent false)).snapshot =
    ((F 3).prefixClosure (F_valid 3) 1 3 0 (by rfl) initialContext rfl
      (Cursor.initial (F 3) (F_valid 3)) ((F 3).seed.snapshot (F_valid 3).seed) (by decide) (firstParent true)).snapshot := by
  change Nested.extendAt (.root : Has initialContext .root (.read .tri))
      ((evenLevel true).actualFormed (evenLevel_valid initialContext true) .original)
      ((F 3).seed.snapshot (F_valid 3).seed) (firstParent false).1 =
    Nested.extendAt .root ((evenLevel true).actualFormed (evenLevel_valid initialContext true) .original)
      ((F 3).seed.snapshot (F_valid 3).seed) (firstParent true).1
  let snapshot := (F 3).seed.snapshot (F_valid 3).seed
  let producer := (evenLevel true).actualFormed (evenLevel_valid initialContext true) .original
  let packet (slot : Fin (evenLevel true).emissions.length) :=
    evalOperation (((evenLevel true).emissions.get slot).formed
      ((evenLevel_valid initialContext true).emissions _ (List.get_mem _ _))) snapshot.env ()
  have first := ((evenLevel true).actualShape .original).evalSite_slot
    (declaration := .ordinalRoot) (evenLevel_valid initialContext true).emissions
    snapshot.env () (firstParent false).1
  have second := ((evenLevel true).actualShape .original).evalSite_slot
    (declaration := .ordinalRoot) (evenLevel_valid initialContext true).emissions
    snapshot.env () (firstParent true).1
  have values := first.trans ((congrArg packet
    ((firstParent_slot false).trans (firstParent_slot true).symm)).trans second.symm)
  have whole := (Nested.whole_childAt (.root : Has initialContext .root (.read .tri))
    producer snapshot (firstParent false).1).trans
      (values.trans (Nested.whole_childAt .root producer snapshot (firstParent true).1).symm)
  have children := eq_of_heq (Sigma.mk.inj whole).2
  exact congrArg (Nested.extend (family := .ordinal) (.root : Has initialContext .root (.read .tri)) snapshot) children

private theorem firstParent_plan (second : Bool) :
    ((F 3).prefixClosure (F_valid 3) 1 3 0 (by rfl) initialContext rfl
      (Cursor.initial (F 3) (F_valid 3)) ((F 3).seed.snapshot (F_valid 3).seed) (by decide) (firstParent second)).cursor.plan =
      if second then 4 else 1 := by
  simp only [Source.prefixClosure]
  rw [Source.cursorAfter_one, Cursor.advance_plan]
  change ((Cursor.initial (F 3) (F_valid 3)).route (F_valid 3) (by decide)
    (((evenLevel true).actualShape .original).slot (firstParent second).1)).eval
      [⟨0, siteWord (firstParent second).1⟩] = _
  rw [firstParent_slot second]
  change (familyRoute 3 0).eval [⟨0, siteWord (firstParent second).1⟩] = _
  rw [firstParent_word]
  cases second <;> decide +kernel

theorem zero_cut_has_the_original_seed_anchor :
    (((F 3).denote (F_valid 3)).descendants 0 0 ()).length = 1 := by
  exact ((F 3).anchored_length (F_valid 3) 0 (by decide) () 0).trans (by decide +kernel)

theorem target_before_anchor_is_empty :
    (((F 3).denote (F_valid 3)).descendants 1 0 (firstParent false)).length = 0 := by
  exact ((F 3).anchored_length (F_valid 3) 1 (by decide) (firstParent false) 0).trans (by decide +kernel)

theorem own_cut_retains_one_anchor :
    (((F 3).denote (F_valid 3)).descendants 1 1 (firstParent false)).length = 1 := by
  exact ((F 3).anchored_length (F_valid 3) 1 (by decide) (firstParent false) 1).trans (by decide +kernel)

theorem later_and_saturated_counts :
    (((F 3).denote (F_valid 3)).descendants 1 3 (firstParent false)).length = 4 ∧
    (((F 3).denote (F_valid 3)).descendants 1 (min 9 (F 3).levels.length) (firstParent false)).length = 4 := by
  have first := (F 3).anchored_length (F_valid 3) 1 (by decide) (firstParent false) 3
  have second := (F 3).anchored_length (F_valid 3) 1 (by decide) (firstParent false) 9
  constructor
  · exact first.trans (by decide +kernel)
  · exact second.trans (by decide +kernel)

theorem dead_row_only_kills_later_cuts :
    (((D 3 1).denote (D_valid 3 1)).descendants 1 1 deadParent).length = 1 ∧
    (((D 3 1).denote (D_valid 3 1)).descendants 1 2 deadParent).length = 0 ∧
    (((D 3 1).denote (D_valid 3 1)).descendants 1 (min 9 (D 3 1).levels.length) deadParent).length = 0 := by
  constructor
  · exact ((D 3 1).anchored_length (D_valid 3 1) 1 (by decide) deadParent 1).trans (by decide +kernel)
  constructor
  · exact ((D 3 1).anchored_length (D_valid 3 1) 1 (by decide) deadParent 2).trans (by decide +kernel)
  · exact ((D 3 1).anchored_length (D_valid 3 1) 1 (by decide) deadParent 9).trans (by decide +kernel)

theorem live_anchor_has_no_complete_descendant :
    ¬∃ token : ((D 3 1).denote (D_valid 3 1)).Token,
      ((D 3 1).denote (D_valid 3 1)).cut 1 token = deadParent := by
  rintro ⟨token, _⟩
  exact (D_token_empty 3 1 (by decide)).false token

theorem same_counts_keep_different_original_histories :
    let first := (F 3).prefixClosure (F_valid 3) 1 3 0 (by rfl) initialContext rfl
      (Cursor.initial (F 3) (F_valid 3)) ((F 3).seed.snapshot (F_valid 3).seed) (by decide) (firstParent false)
    let second := (F 3).prefixClosure (F_valid 3) 1 3 0 (by rfl) initialContext rfl
      (Cursor.initial (F 3) (F_valid 3)) ((F 3).seed.snapshot (F_valid 3).seed) (by decide) (firstParent true)
    first.cursor.plan = 1 ∧ second.cursor.plan = 4 ∧
      first.cursor.history = [⟨0, firstWord false⟩] ∧
      second.cursor.history = [⟨0, firstWord true⟩] ∧
      first.cursor.history ≠ second.cursor.history ∧
      first.snapshot = second.snapshot ∧
      (((F 3).denote (F_valid 3)).descendants 1 3 (firstParent false)).length =
        (((F 3).denote (F_valid 3)).descendants 1 3 (firstParent true)).length := by
  refine ⟨firstParent_plan false, firstParent_plan true, ?_, ?_, ?_, firstParent_snapshot, ?_⟩
  · simp only [Source.prefixClosure]
    rw [Source.cursorAfter_one, Cursor.advance_history, firstParent_word]
    rfl
  · simp only [Source.prefixClosure]
    rw [Source.cursorAfter_one, Cursor.advance_history, firstParent_word]
    rfl
  · decide +kernel
  · exact ((F 3).anchored_length (F_valid 3) 1 (by decide) (firstParent false) 3).trans
      ((F 3).anchored_length (F_valid 3) 1 (by decide) (firstParent true) 3).symm

private def delayedFormed : Nested.Formed initialContext
    (.call .ordinal .root (.emit 7 (.ordinalZero .root)) .done) :=
  .call .root (.emit (.ordinalZero .root)) .done

private noncomputable def delayed := Supplied.canonical delayedFormed
  (familySeed.snapshot (F_valid 0).seed)

private noncomputable def delayedParent : (delayed.take 1).Token := ⟨.emit, ()⟩

theorem delayed_anchor_masks_even_its_empty_suffix :
    (delayed.timedDescendants 1 1 0 delayedParent).length = 0 ∧
    (delayed.timedDescendants 1 1 7 delayedParent).length = 1 := by
  constructor <;> rw [Supplied.timedDescendants_length] <;> decide +kernel

private def lateFormed : Nested.Formed initialContext
    (.call .ordinal .root (.emit 0 (.ordinalZero .root))
      (.call .ordinal .root (.emit 7 (.ordinalZero .root)) .done)) :=
  .call .root (.emit (.ordinalZero .root)) (.call .root (.emit (.ordinalZero .root)) .done)

private noncomputable def late := Supplied.canonical lateFormed
  (familySeed.snapshot (F_valid 0).seed)

private noncomputable def lateParent : (late.take 1).Token := ⟨.emit, ()⟩

theorem zero_active_later_row_retains_the_earlier_anchor :
    (late.timedDescendants 1 1 0 lateParent).length = 1 ∧
    (late.timedDescendants 1 2 0 lateParent).length = 0 ∧
    (late.timedDescendants 1 2 7 lateParent).length = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Supplied.timedDescendants_length] <;> decide +kernel

end Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples

/- Exact public declaration axiom guards. -/

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.zero_cut_has_the_original_seed_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.zero_cut_has_the_original_seed_anchor

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.target_before_anchor_is_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.target_before_anchor_is_empty

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.own_cut_retains_one_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.own_cut_retains_one_anchor

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.later_and_saturated_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.later_and_saturated_counts

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.dead_row_only_kills_later_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.dead_row_only_kills_later_cuts

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.live_anchor_has_no_complete_descendant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.live_anchor_has_no_complete_descendant

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.same_counts_keep_different_original_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.same_counts_keep_different_original_histories

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.delayed_anchor_masks_even_its_empty_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.delayed_anchor_masks_even_its_empty_suffix

/--
info: 'Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.zero_active_later_row_retains_the_earlier_anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.PrefixCountsExamples.zero_active_later_row_retains_the_earlier_anchor
