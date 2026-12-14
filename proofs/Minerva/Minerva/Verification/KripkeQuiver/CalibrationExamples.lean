import Minerva.Verification.KripkeQuiver.Calibration
import Minerva.Verification.KripkeQuiver.AdmissionExamples
import Minerva.Verification.KripkeQuiver.ExecutionCompletion

/-! Constructor-derived snapshot samples, with no initial-root or native effect
claim. Equal semantic labels retain distinct numeric occurrences. -/

namespace Minerva.Verification.KripkeQuiver.CalibrationExamples

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Uniform Samples selector Related)

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private def actionEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def model : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := unitEq
  initial _ _ := fail .panic
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private abbrev labels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev quiver : potentia.quiver.Quiv Unit 2#usize 2#usize := ⟨labels, arrows, 0#u8⟩
private abbrev actions : alloc.vec.Vec Std.Usize := ⟨[7#usize, 7#usize], by simp; scalar_tac⟩
private abbrev view : View Unit Unit Std.Usize Unit 2#usize 2#usize := ⟨(), quiver, slots, actions⟩

private def reference : LTS Unit Std.Usize := ⟨fun _ action _ => action = 7#usize⟩
private def wrongReference : LTS Unit Std.Usize := ⟨fun _ action _ => action = 9#usize⟩
private def invariant (_state : Unit) : Prop := True
private def project (_state : Unit) : Unit := ()
private def input (_action : Std.Usize) : Unit := ()
private def observed (action : Std.Usize) : Std.Usize := action

private theorem constructor_returned :
    kripke_quiver.ClosedView.new model actionEq () labels arrows slots 2#usize =
      ok (.Ok view) :=
  AdmissionExamples.equal_labels_constructor.1

private theorem ne_sound : NeAcceptSound model := by
  intro x y _
  cases x
  cases y
  rfl

private theorem state_sound : Kripke.EqSound model := by
  intro x y _
  cases x
  cases y
  rfl

private theorem action_sound : ∀ x y, actionEq.partialEqInst.eq x y = ok true → x = y := by
  intro x y returned
  simpa [actionEq] using returned

private theorem admitted : AdmissionWitness model view 2#usize :=
  (view_new_success model actionEq () labels arrows slots 2#usize ne_sound view
    constructor_returned).2.2.2.2

private theorem comparisons : ViewComparisons model actionEq view := by
  constructor
  · intro arrow incidence target arrowRead targetRead
    simp [model, unitEq]
  · intro arrow action actionRead
    simp [actionEq]

private theorem open_zero : Kripke.Open model () () 0#usize := by
  intro slot earlier
  simp at earlier

private theorem semantic_step : (Kripke.enumerated model ()).step () 7#usize () :=
  ⟨0#usize, rfl, open_zero⟩

private theorem step_action {first last : Unit} {action : Std.Usize}
    (legal : (Kripke.enumerated model ()).step first action last) : action = 7#usize := by
  cases first
  cases last
  obtain ⟨slot, queried, _⟩ := legal
  by_cases zero : slot = 0#usize
  · simp [Kripke.Slot, model, zero] at queried
    exact queried.symm
  · by_cases one : slot = 1#usize
    · simp [Kripke.Slot, model, one] at queried
    · simp [Kripke.Slot, model, zero, one] at queried

private theorem uniform : Uniform (Kripke.enumerated model view.model)
    invariant project input observed := by
  intro first₁ last₁ first₂ last₂ action₁ action₂ _ _ _ left right _
  exact ⟨rfl, (step_action left).trans (step_action right).symm⟩

private theorem closed : ∀ {first last action}, invariant first →
    (Kripke.enumerated model view.model).step first action last → invariant last := by
  intro first last action _ _
  trivial

private theorem singleton_returned :
    ∃ (word : Slice Std.Usize) (execution : Execution Unit Unit Std.Usize Unit
      2#usize 2#usize 1#usize),
      kripke_quiver.ClosedView.interpret_word 1#usize model actionEq view 0#usize word =
        ok (.Ok execution) ∧ execution.actions.val = [7#usize] ∧
      view.quiver.vertices.val[execution.path.target.val]? = some () ∧ word.val.length = 1 := by
  have walk : (Kripke.enumerated model ()).Path [7#usize] () () :=
    .cons semantic_step (.nil _)
  obtain ⟨word, execution, returned, _, exactActions, targetRead, length, _⟩ :=
    bounded_model_path_executes (CAP := 1#usize) model actionEq view 2#usize admitted
      comparisons 0#usize () () [7#usize] rfl walk (by decide)
  exact ⟨word, execution, returned, exactActions, targetRead, length⟩

private theorem returned_samples : Calibration.ReturnedSamples (CAP := 1#usize)
    model actionEq view reference invariant project input observed := by
  intro state key _
  cases state
  cases key
  obtain ⟨word, execution, returned, exactActions, targetRead, _⟩ := singleton_returned
  exact ⟨0#usize, word, execution, (), (), 7#usize, returned, exactActions,
    rfl, targetRead, trivial, rfl, rfl, rfl⟩

/-- Actual generated sample returns build both semantic samples and selector correctness. -/
theorem constructor_samples_and_selector_correct :
    kripke_quiver.ClosedView.new model actionEq () labels arrows slots 2#usize =
      ok (.Ok view) ∧
    Calibration.ReturnedSamples (CAP := 1#usize) model actionEq view reference
      invariant project input observed ∧
    Samples (Kripke.enumerated model view.model) reference invariant project input observed ∧
    (selector project observed).Correct (Kripke.enumerated model view.model) reference
      (Related invariant project) (fun action => [observed action]) (fun label => [label]) := by
  exact ⟨constructor_returned, returned_samples,
    Calibration.samples_of_returns model actionEq () labels arrows slots 2#usize ne_sound view
      constructor_returned state_sound action_sound reference invariant project input observed
      returned_samples,
    Calibration.correct model actionEq () labels arrows slots 2#usize ne_sound view
      constructor_returned state_sound action_sound reference invariant project input observed
      uniform returned_samples closed⟩

/-- Calibration covers every finite model path, not only the chosen sample word. -/
theorem every_model_path_calibrated {first last : Unit} {word : List Std.Usize}
    (walk : (Kripke.enumerated model view.model).Path word first last) :
    reference.Path (word.map observed) (project first) (project last) ∧ invariant last :=
  Calibration.path model actionEq () labels arrows slots 2#usize ne_sound view
    constructor_returned state_sound action_sound reference invariant project input observed
    uniform returned_samples closed walk trivial

/-- The same nonempty required word cannot return a sample at zero capacity. -/
theorem nonempty_sample_has_no_zero_capacity_return :
    ∃ (word : Slice Std.Usize) (execution : Execution Unit Unit Std.Usize Unit
      2#usize 2#usize 1#usize),
      kripke_quiver.ClosedView.interpret_word 1#usize model actionEq view 0#usize word =
        ok (.Ok execution) ∧ execution.actions.val = [7#usize] ∧ word.val.length = 1 ∧
      ∀ refused : Execution Unit Unit Std.Usize Unit 2#usize 2#usize 0#usize,
        kripke_quiver.ClosedView.interpret_word 0#usize model actionEq view 0#usize word ≠
          ok (.Ok refused) := by
  obtain ⟨word, execution, returned, exactActions, _, length⟩ := singleton_returned
  refine ⟨word, execution, returned, exactActions, length, ?_⟩
  intro refused successful
  have witness := interpret_word_success model actionEq view 0#usize word state_sound
    action_sound refused successful
  have exactLength := congrArg UScalar.val witness.length
  change refused.path.length.val = word.val.length at exactLength
  have capacity : refused.path.length.val ≤ 0 := witness.capacity
  omega

/-- Uniformity alone cannot provide a passing sample against the wrong reference row. -/
theorem wrong_reference_has_no_returned_samples :
    Uniform (Kripke.enumerated model view.model) invariant project input observed ∧
    ¬ Calibration.ReturnedSamples (CAP := 1#usize) model actionEq view wrongReference
      invariant project input observed := by
  refine ⟨uniform, ?_⟩
  intro returned
  have samples := Calibration.samples_of_returns model actionEq () labels arrows slots 2#usize
    ne_sound view constructor_returned state_sound action_sound wrongReference invariant project
    input observed returned
  have impossible := Minerva.Transition.Calibration.calibrated_step
    (Kripke.enumerated model view.model) wrongReference invariant project input observed
    uniform samples trivial semantic_step
  change (7#usize : Std.Usize) = 9#usize at impossible
  have values := congrArg UScalar.val impossible
  norm_num at values

end Minerva.Verification.KripkeQuiver.CalibrationExamples

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationExamples.constructor_samples_and_selector_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationExamples.constructor_samples_and_selector_correct

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationExamples.every_model_path_calibrated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationExamples.every_model_path_calibrated

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationExamples.nonempty_sample_has_no_zero_capacity_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationExamples.nonempty_sample_has_no_zero_capacity_return

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationExamples.wrong_reference_has_no_returned_samples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationExamples.wrong_reference_has_no_returned_samples
