import Minerva.Transition.Calibration

/-! Calibration controls separate erased storage, hidden history and observation contracts. -/

namespace Minerva.Transition.CalibrationExamples

open MinervaOrder.Spine
open Calibration

private def advance (count : Nat) (event : Bool) : Nat :=
  if event then count + 1 else count

private def concrete : LTS (Nat × Nat) Bool :=
  ⟨fun first event last => last = (advance first.1 event, first.2 + 1)⟩

private def reference : LTS Nat Bool :=
  ⟨fun first event last => last = advance first event⟩

private theorem storage_uniform : Uniform concrete (fun _ => True) Prod.fst id id := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ sameInput
  change last₁ = (advance first₁.1 event₁, first₁.2 + 1) at legal₁
  change last₂ = (advance first₂.1 event₂, first₂.2 + 1) at legal₂
  change event₁ = event₂ at sameInput
  subst last₁
  subst last₂
  exact ⟨by simp only [sameInput, sameStart], sameInput⟩

private theorem storage_samples : Samples concrete reference (fun _ => True) Prod.fst id id := by
  intro state event _
  exact ⟨(state, 0), event, (advance state event, 1), trivial, rfl, rfl, rfl, rfl⟩

private theorem storage_closed {first last : Nat × Nat} {event : Bool}
    (_initial : True) (_legal : concrete.step first event last) : True := trivial

/-- An unbounded erased counter changes without influencing the calibrated rows. -/
theorem erased_storage_calibrates :
    Uniform concrete (fun _ => True) Prod.fst id id ∧
      Samples concrete reference (fun _ => True) Prod.fst id id ∧
      (selector Prod.fst id).Correct concrete reference (Related (fun _ => True) Prod.fst)
        (fun event => [event]) (fun event => [event]) :=
  ⟨storage_uniform, storage_samples,
    correct concrete reference (fun _ => True) Prod.fst id id storage_uniform storage_samples storage_closed⟩

private def recorded : Execution concrete (0, 4) (1, 6) :=
  .cons false rfl (.cons true rfl (.nil _))

/-- This exact recorded execution is folded by the calibrated singleton selector. -/
theorem recorded_execution_is_calibrated :
    (selector Prod.fst id).run recorded 0 () = ⟨[false, true], 1, ()⟩ ∧
      reference.Path [false, true] 0 1 := by
  have certified := run concrete reference (fun _ => True) Prod.fst id id
    storage_uniform storage_samples storage_closed recorded trivial
  exact ⟨selector_run Prod.fst id recorded, certified.1⟩

theorem erased_storage_paths_agree {first₁ last₁ first₂ last₂ : Nat × Nat}
    {word₁ word₂ : List Bool} (left : concrete.Path word₁ first₁ last₁)
    (right : concrete.Path word₂ first₂ last₂) (sameStart : first₁.1 = first₂.1)
    (sameInputs : word₁ = word₂) : word₁ = word₂ ∧ last₁.1 = last₂.1 := by
  simpa only [List.map_id] using paths_agree concrete (fun _ => True) Prod.fst id id
    storage_uniform storage_closed left right trivial trivial sameStart
    (by simpa only [List.map_id] using sameInputs)

private def toggling : LTS Bool Unit := ⟨fun first _ last => last = !first⟩

private def history : LTS (Bool × Bool) Unit :=
  ⟨fun first _ last => last = (if first.2 then first.1 else !first.1, true)⟩

private theorem history_samples : Samples history toggling (fun _ => True) Prod.fst id id := by
  intro state key _
  exact ⟨(state, false), key, (!state, true), trivial, rfl, rfl, rfl, rfl⟩

/-- Passing one row representative does not erase a future-relevant hidden mode. -/
theorem hidden_history_passes_rows_but_fails_uniformity :
    Samples history toggling (fun _ => True) Prod.fst id id ∧
      ¬ Uniform history (fun _ => True) Prod.fst id id ∧
      history.Path [(), ()] (false, false) (true, true) ∧
      ¬ toggling.Path [(), ()] false true := by
  refine ⟨history_samples, ?_, .cons rfl (.cons rfl (.nil _)), ?_⟩
  · intro uniform
    have disagree := uniform (first₁ := (false, false)) (last₁ := (true, true))
      (first₂ := (false, true)) (last₂ := (false, true))
      (event₁ := ()) (event₂ := ()) trivial trivial rfl rfl rfl rfl
    cases disagree.1
  · intro walk
    obtain ⟨middle, first, rest⟩ := (LTS.Path.cons_iff toggling).mp walk
    change middle = true at first
    subst middle
    obtain ⟨last, second, empty⟩ := (LTS.Path.cons_iff toggling).mp rest
    change last = false at second
    subst last
    cases empty

private def wrong : LTS Bool Unit := ⟨fun first _ last => last = first⟩

private theorem wrong_uniform : Uniform wrong (fun _ => True) id id id := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ sameInput
  change last₁ = first₁ at legal₁
  change last₂ = first₂ at legal₂
  subst last₁
  subst last₂
  exact ⟨sameStart, sameInput⟩

/-- Uniformity permits a wrong implementation table, which calibration rejects. -/
theorem uniform_wrong_table_fails_samples :
    Uniform wrong (fun _ => True) id id id ∧
      ¬ Samples wrong toggling (fun _ => True) id id id := by
  refine ⟨wrong_uniform, ?_⟩
  intro samples
  have admitted : AdmittedPair wrong (fun _ => True) id id false () :=
    admitted_pair_of_step wrong (fun _ => True) id id (first := false) (last := false)
      (event := ()) trivial rfl
  obtain ⟨first, event, last, _, source, _, legal, passing⟩ := samples false () admitted
  change first = false at source
  change last = first at legal
  subst first
  subst last
  cases passing

private def late : LTS Nat Unit :=
  ⟨fun first _ last => last = if first < 2 then first + 1 else first⟩

private def increment : LTS Nat Unit := ⟨fun first _ last => last = first + 1⟩

private theorem late_uniform : Uniform late (fun count => count < 2) id id id := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ sameInput
  change first₁ = first₂ at sameStart
  change last₁ = if first₁ < 2 then first₁ + 1 else first₁ at legal₁
  change last₂ = if first₂ < 2 then first₂ + 1 else first₂ at legal₂
  subst first₂
  exact ⟨legal₁.trans legal₂.symm, sameInput⟩

private theorem late_samples : Samples late increment (fun count => count < 2) id id id := by
  intro state key admitted
  obtain ⟨first, event, last, initial, source, sameInput, legal⟩ := admitted
  refine ⟨first, event, last, initial, source, sameInput, legal, ?_⟩
  change last = if first < 2 then first + 1 else first at legal
  change first = state at source
  change last = state + 1
  have target : last = first + 1 := by simpa only [if_pos initial] using legal
  simpa only [source] using target

/-- Samples confined to early states do not certify histories that leave their invariant. -/
theorem sampled_invariant_does_not_close :
    Uniform late (fun count => count < 2) id id id ∧
      Samples late increment (fun count => count < 2) id id id ∧
      ¬ (∀ {first last event}, first < 2 → late.step first event last → last < 2) ∧
      late.Path [(), (), ()] 0 2 ∧ ¬ increment.Path [(), (), ()] 0 2 := by
  refine ⟨late_uniform, late_samples, ?_, .cons rfl (.cons rfl (.cons rfl (.nil _))), ?_⟩
  · intro closed
    have impossible := closed (first := 1) (last := 2) (event := ()) (by decide) rfl
    omega
  · intro walk
    obtain ⟨one, first, rest⟩ := (LTS.Path.cons_iff increment).mp walk
    change one = 1 at first
    subst one
    obtain ⟨two, second, rest⟩ := (LTS.Path.cons_iff increment).mp rest
    change two = 2 at second
    subst two
    obtain ⟨three, third, empty⟩ := (LTS.Path.cons_iff increment).mp rest
    change three = 3 at third
    subst three
    cases empty

private def returns : LTS Bool Bool := ⟨fun first event last => event = first ∧ last = first⟩

private def effect : LTS Unit Unit := ⟨fun _ _ _ => True⟩

private def returnAware : LTS Unit Bool := ⟨fun _ event _ => event = false⟩

private theorem effect_uniform :
    Uniform returns (fun _ => True) (fun _ => ()) (fun _ => ()) (fun _ => ()) := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

private theorem effect_samples :
    Samples returns effect (fun _ => True) (fun _ => ()) (fun _ => ()) (fun _ => ()) := by
  intro state key _
  cases state
  cases key
  exact ⟨false, false, false, trivial, rfl, rfl, ⟨rfl, rfl⟩, trivial⟩

/-- Return-aware conformance can reject a call accepted by the effect-only contract. -/
theorem effect_only_and_return_aware_differ :
    (selector (fun _ : Bool => ()) (fun _ : Bool => ())).Correct returns effect
      (Related (fun _ => True) (fun _ => ())) (fun _ => [()]) (fun label => [label]) ∧
      Samples returns returnAware (fun _ => True) (fun _ => ()) (fun _ => ()) id ∧
      ¬ Uniform returns (fun _ => True) (fun _ => ()) (fun _ => ()) id ∧
      returns.step true true true ∧ effect.step () () () ∧ ¬ returnAware.step () true () := by
  refine ⟨correct returns effect (fun _ => True) (fun _ => ()) (fun _ => ()) (fun _ => ())
    effect_uniform effect_samples (fun _ _ => trivial), ?_, ?_, ⟨rfl, rfl⟩, trivial, ?_⟩
  · intro state key _
    cases state
    cases key
    exact ⟨false, false, false, trivial, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩
  · intro uniform
    have disagree := uniform (first₁ := false) (last₁ := false) (event₁ := false)
      (first₂ := true) (last₂ := true) (event₂ := true) trivial trivial rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
    cases disagree.2
  · intro impossible
    cases impossible

end Minerva.Transition.CalibrationExamples

/-- info: 'Minerva.Transition.CalibrationExamples.erased_storage_calibrates' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.erased_storage_calibrates

/-- info: 'Minerva.Transition.CalibrationExamples.recorded_execution_is_calibrated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.recorded_execution_is_calibrated

/-- info: 'Minerva.Transition.CalibrationExamples.erased_storage_paths_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.erased_storage_paths_agree

/-- info: 'Minerva.Transition.CalibrationExamples.hidden_history_passes_rows_but_fails_uniformity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.hidden_history_passes_rows_but_fails_uniformity

/-- info: 'Minerva.Transition.CalibrationExamples.uniform_wrong_table_fails_samples' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.uniform_wrong_table_fails_samples

/-- info: 'Minerva.Transition.CalibrationExamples.sampled_invariant_does_not_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.sampled_invariant_does_not_close

/-- info: 'Minerva.Transition.CalibrationExamples.effect_only_and_return_aware_differ' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationExamples.effect_only_and_return_aware_differ
