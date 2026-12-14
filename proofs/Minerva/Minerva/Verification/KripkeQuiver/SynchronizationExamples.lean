import Minerva.Verification.KripkeQuiver.Synchronization
import Minerva.Verification.KripkeQuiver.AdmissionExamples
import Minerva.Verification.KripkeQuiver.ExecutionCompletion

/-! Actual component words justify a left, right and joint recorded product.
Unit semantic endpoints are trivial; numeric occurrences remain distinct.
The product recording is no generated native product interpreter. -/

namespace Minerva.Verification.KripkeQuiver.SynchronizationExamples

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Uniform Samples selector Related)
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private def actionEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def leftModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := unitEq
  initial _ _ := fail .panic
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private def rightModel : kripke.Model Unit Unit Std.Usize Unit :=
  { leftModel with initial := fun _ _ => div }

private abbrev labels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev quiver : potentia.quiver.Quiv Unit 2#usize 2#usize := ⟨labels, arrows, 0#u8⟩
private abbrev actions : alloc.vec.Vec Std.Usize := ⟨[7#usize, 7#usize], by simp; scalar_tac⟩
private abbrev view : View Unit Unit Std.Usize Unit 2#usize 2#usize := ⟨(), quiver, slots, actions⟩

private def reference : LTS Unit Std.Usize := ⟨fun _ action _ => action = 7#usize⟩
private def invariant (_state : Unit) : Prop := True
private def project (_state : Unit) : Unit := ()
private def input (_action : Std.Usize) : Unit := ()
private def observed (action : Std.Usize) : Std.Usize := action
private def communication (left right : Std.Usize) : Option Std.Usize :=
  if left = 7#usize ∧ right = 7#usize then some 9#usize else none
private def wrongCommunication (left right : Std.Usize) : Option Std.Usize :=
  if left = 7#usize ∧ right = 7#usize then some 10#usize else none

private abbrev product := sync (Kripke.enumerated leftModel view.model)
  (Kripke.enumerated rightModel view.model) communication
private abbrev referenceProduct := sync reference reference communication
private abbrev wrongProduct := sync reference reference wrongCommunication

private theorem left_constructor :
    kripke_quiver.ClosedView.new leftModel actionEq () labels arrows slots 2#usize =
      ok (.Ok view) := AdmissionExamples.equal_labels_constructor.1

private theorem right_constructor :
    kripke_quiver.ClosedView.new rightModel actionEq () labels arrows slots 2#usize =
      ok (.Ok view) := AdmissionExamples.equal_labels_constructor.1

private theorem ne_sound (MI : kripke.Model Unit Unit Std.Usize Unit) : NeAcceptSound MI := by
  intro x y _
  cases x
  cases y
  rfl

private theorem state_sound (MI : kripke.Model Unit Unit Std.Usize Unit) : Kripke.EqSound MI := by
  intro x y _
  cases x
  cases y
  rfl

private theorem action_sound : ∀ x y, actionEq.partialEqInst.eq x y = ok true → x = y := by
  intro x y returned
  simpa [actionEq] using returned

private theorem admitted (MI : kripke.Model Unit Unit Std.Usize Unit)
    (constructed : kripke_quiver.ClosedView.new MI actionEq () labels arrows slots 2#usize =
      ok (.Ok view)) : AdmissionWitness MI view 2#usize :=
  (view_new_success MI actionEq () labels arrows slots 2#usize (ne_sound MI) view
    constructed).2.2.2.2

private theorem open_zero (MI : kripke.Model Unit Unit Std.Usize Unit) :
    Kripke.Open MI () () 0#usize := by
  intro slot earlier
  simp at earlier

private theorem singleton_returned (MI : kripke.Model Unit Unit Std.Usize Unit)
    (constructed : kripke_quiver.ClosedView.new MI actionEq () labels arrows slots 2#usize =
      ok (.Ok view))
    (selfEq : MI.corecmpEqInst.partialEqInst.eq () () = ok true)
    (callback : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ()))) :
    ∃ (word : Slice Std.Usize) (execution : Execution Unit Unit Std.Usize Unit
      2#usize 2#usize 1#usize),
      kripke_quiver.ClosedView.interpret_word 1#usize MI actionEq view 0#usize word =
        ok (.Ok execution) ∧ execution.actions.val = [7#usize] ∧
      view.quiver.vertices.val[execution.path.target.val]? = some () := by
  have comparisons : ViewComparisons MI actionEq view := by
    constructor
    · intro arrow incidence target arrowRead targetRead
      cases target
      exact selfEq
    · intro arrow action actionRead
      simp [actionEq]
  have walk : (Kripke.enumerated MI ()).Path [7#usize] () () :=
    .cons ⟨0#usize, callback, open_zero MI⟩ (.nil _)
  obtain ⟨word, execution, returned, _, exactActions, targetRead, _, _⟩ :=
    bounded_model_path_executes (CAP := 1#usize) MI actionEq view 2#usize
      (admitted MI constructed) comparisons 0#usize () () [7#usize] rfl walk (by decide)
  exact ⟨word, execution, returned, exactActions, targetRead⟩

private theorem step_of_return {CAP : Std.Usize} (MI : kripke.Model Unit Unit Std.Usize Unit)
    (constructed : kripke_quiver.ClosedView.new MI actionEq () labels arrows slots 2#usize =
      ok (.Ok view)) (word : Slice Std.Usize)
    (execution : Execution Unit Unit Std.Usize Unit 2#usize 2#usize CAP) (action : Std.Usize)
    (returned : kripke_quiver.ClosedView.interpret_word CAP MI actionEq view 0#usize word =
      ok (.Ok execution)) (exactActions : execution.actions.val = [action]) :
    (Kripke.enumerated MI view.model).step () action () := by
  obtain ⟨first, last, _, _, walk⟩ := (admitted MI constructed).enumerated_word MI actionEq
    view 2#usize 0#usize word (state_sound MI) action_sound execution returned
  cases first
  cases last
  rw [exactActions] at walk
  cases walk with
  | cons legal rest =>
    cases rest
    exact legal

private theorem returned_samples (MI : kripke.Model Unit Unit Std.Usize Unit)
    (constructed : kripke_quiver.ClosedView.new MI actionEq () labels arrows slots 2#usize =
      ok (.Ok view))
    (selfEq : MI.corecmpEqInst.partialEqInst.eq () () = ok true)
    (callback : MI.successor () () 0#usize = ok (.Ok (.Step 7#usize ()))) :
    Calibration.ReturnedSamples (CAP := 1#usize) MI actionEq view reference
      invariant project input observed := by
  intro state key _
  cases state
  cases key
  obtain ⟨word, execution, returned, exactActions, targetRead⟩ :=
    singleton_returned MI constructed selfEq callback
  exact ⟨0#usize, word, execution, (), (), 7#usize, returned, exactActions,
    rfl, targetRead, trivial, rfl, rfl, rfl⟩

private theorem left_step_action {first last : Unit} {action : Std.Usize}
    (legal : (Kripke.enumerated leftModel view.model).step first action last) : action = 7#usize := by
  cases first
  cases last
  obtain ⟨slot, queried, _⟩ := legal
  by_cases zero : slot = 0#usize
  · simp [Kripke.Slot, leftModel, zero] at queried
    exact queried.symm
  · by_cases one : slot = 1#usize
    · simp [Kripke.Slot, leftModel, one] at queried
    · simp [Kripke.Slot, leftModel, zero, one] at queried

private theorem right_step_action {first last : Unit} {action : Std.Usize}
    (legal : (Kripke.enumerated rightModel view.model).step first action last) : action = 7#usize :=
  left_step_action legal

private theorem left_uniform : Uniform (Kripke.enumerated leftModel view.model)
    invariant project input observed := by
  intro first₁ last₁ first₂ last₂ action₁ action₂ _ _ _ left right _
  exact ⟨rfl, (left_step_action left).trans (left_step_action right).symm⟩

private theorem right_uniform : Uniform (Kripke.enumerated rightModel view.model)
    invariant project input observed := left_uniform

private theorem closed (MI : kripke.Model Unit Unit Std.Usize Unit) :
    ∀ {first last action}, invariant first →
      (Kripke.enumerated MI view.model).step first action last → invariant last := by
  intro first last action _ _
  trivial

private theorem compatible : CommunicationCompatible observed communication communication := by
  intro left right joint replied
  exact replied

private theorem calibrated_recording {first last : Unit × Unit}
    (recorded : Minerva.Transition.Execution product first last) :
    referenceProduct.Path (recorded.word.map observed)
      (pairedProject project project first) (pairedProject project project last) ∧
      pairedInvariant invariant invariant last :=
  Synchronization.run (MI₁ := leftModel) (AE₁ := actionEq) (model₁ := ())
    (states₁ := labels) (arrows₁ := arrows) (slots₁ := slots) (inspections₁ := 2#usize)
    (neSound₁ := ne_sound leftModel) (view₁ := view) (viewReturned₁ := left_constructor)
    (stateSound₁ := state_sound leftModel) (actionSound₁ := action_sound)
    (MI₂ := rightModel) (AE₂ := actionEq) (model₂ := ())
    (states₂ := labels) (arrows₂ := arrows) (slots₂ := slots) (inspections₂ := 2#usize)
    (neSound₂ := ne_sound rightModel) (view₂ := view) (viewReturned₂ := right_constructor)
    (stateSound₂ := state_sound rightModel) (actionSound₂ := action_sound)
    (reference₁ := reference) (reference₂ := reference) (invariant₁ := invariant)
    (invariant₂ := invariant) (project₁ := project) (project₂ := project)
    (input₁ := input) (input₂ := input) (observed := observed)
    (commConcrete := communication) (commReference := communication)
    (uniform₁ := left_uniform) (uniform₂ := right_uniform)
    (samples₁ := returned_samples leftModel left_constructor rfl rfl)
    (samples₂ := returned_samples rightModel right_constructor rfl rfl)
    (compatible := compatible) (closed₁ := closed leftModel) (closed₂ := closed rightModel)
    recorded ⟨trivial, trivial⟩

/-- Two actual component words justify the exact left, right and joint product recording. -/
theorem actual_returns_calibrate_recorded_product :
    kripke_quiver.ClosedView.new leftModel actionEq () labels arrows slots 2#usize =
      ok (.Ok view) ∧
    kripke_quiver.ClosedView.new rightModel actionEq () labels arrows slots 2#usize =
      ok (.Ok view) ∧
    ∃ (leftWord rightWord : Slice Std.Usize)
      (leftExecution rightExecution : Execution Unit Unit Std.Usize Unit 2#usize 2#usize 1#usize),
      kripke_quiver.ClosedView.interpret_word 1#usize leftModel actionEq view 0#usize leftWord =
        ok (.Ok leftExecution) ∧ leftExecution.actions.val = [7#usize] ∧
      kripke_quiver.ClosedView.interpret_word 1#usize rightModel actionEq view 0#usize rightWord =
        ok (.Ok rightExecution) ∧ rightExecution.actions.val = [7#usize] ∧
      ∃ recorded : Minerva.Transition.Execution product ((), ()) ((), ()),
        recorded.word = [7#usize, 7#usize, 9#usize] ∧
        (selector (pairedProject project project) observed).run recorded ((), ()) () =
          ⟨[7#usize, 7#usize, 9#usize], ((), ()), ()⟩ ∧
        referenceProduct.Path [7#usize, 7#usize, 9#usize] ((), ()) ((), ()) := by
  obtain ⟨leftWord, leftExecution, leftReturned, leftActions, _⟩ :=
    singleton_returned leftModel left_constructor rfl rfl
  obtain ⟨rightWord, rightExecution, rightReturned, rightActions, _⟩ :=
    singleton_returned rightModel right_constructor rfl rfl
  have left := step_of_return leftModel left_constructor leftWord leftExecution 7#usize
    leftReturned leftActions
  have right := step_of_return rightModel right_constructor rightWord rightExecution 7#usize
    rightReturned rightActions
  have leftStep : product.step ((), ()) 7#usize ((), ()) := Or.inl ⟨left, rfl⟩
  have rightStep : product.step ((), ()) 7#usize ((), ()) := Or.inr (Or.inl ⟨right, rfl⟩)
  have jointStep : product.step ((), ()) 9#usize ((), ()) :=
    Or.inr (Or.inr ⟨7#usize, 7#usize, by simp [communication], left, right⟩)
  let recorded : Minerva.Transition.Execution product ((), ()) ((), ()) :=
    .cons 7#usize leftStep (.cons 7#usize rightStep (.cons 9#usize jointStep (.nil _)))
  have calibrated := calibrated_recording recorded
  exact ⟨left_constructor, right_constructor, leftWord, rightWord, leftExecution, rightExecution,
    leftReturned, leftActions, rightReturned, rightActions, recorded, rfl, rfl, calibrated.1⟩

/-- The joint product label cannot be reclassified as either independent component action. -/
theorem joint_label_is_not_a_component_step :
    ¬ (Kripke.enumerated leftModel view.model).step () 9#usize () ∧
    ¬ (Kripke.enumerated rightModel view.model).step () 9#usize () := by
  constructor
  · intro legal
    have values := congrArg UScalar.val (left_step_action legal)
    norm_num at values
  · intro legal
    have values := congrArg UScalar.val (right_step_action legal)
    norm_num at values

private theorem actual_joint : product.step ((), ()) 9#usize ((), ()) := by
  obtain ⟨leftWord, leftExecution, leftReturned, leftActions, _⟩ :=
    singleton_returned leftModel left_constructor rfl rfl
  obtain ⟨rightWord, rightExecution, rightReturned, rightActions, _⟩ :=
    singleton_returned rightModel right_constructor rfl rfl
  exact Or.inr (Or.inr ⟨7#usize, 7#usize, by simp [communication],
    step_of_return leftModel left_constructor leftWord leftExecution 7#usize leftReturned leftActions,
    step_of_return rightModel right_constructor rightWord rightExecution 7#usize rightReturned rightActions⟩)

private theorem wrong_joint : ¬ wrongProduct.step ((), ()) 9#usize ((), ()) := by
  rintro (⟨left, _⟩ | ⟨right, _⟩ | ⟨a, b, communicates, left, right⟩)
  · have values := congrArg UScalar.val left
    norm_num at values
  · have values := congrArg UScalar.val right
    norm_num at values
  · change a = 7#usize at left
    change b = 7#usize at right
    subst a
    subst b
    simp [wrongCommunication] at communicates

/-- Passing actual component samples do not repair a changed reference communication row. -/
theorem wrong_reference_joint_rejects_actual_transport :
    Samples (Kripke.enumerated leftModel view.model) reference invariant project input observed ∧
    Samples (Kripke.enumerated rightModel view.model) reference invariant project input observed ∧
    product.step ((), ()) 9#usize ((), ()) ∧ ¬ wrongProduct.step ((), ()) 9#usize ((), ()) ∧
    ¬ CommunicationCompatible observed communication wrongCommunication := by
  refine ⟨Calibration.samples_of_returns leftModel actionEq () labels arrows slots 2#usize
    (ne_sound leftModel) view left_constructor (state_sound leftModel) action_sound reference
    invariant project input observed (returned_samples leftModel left_constructor rfl rfl),
    Calibration.samples_of_returns rightModel actionEq () labels arrows slots 2#usize
      (ne_sound rightModel) view right_constructor (state_sound rightModel) action_sound reference
      invariant project input observed (returned_samples rightModel right_constructor rfl rfl),
    actual_joint, wrong_joint, ?_⟩
  intro accepted
  have mismatch : some (10#usize) = some (9#usize) := by
    simpa [wrongCommunication, observed] using
      accepted (left := 7#usize) (right := 7#usize) (joint := 9#usize)
        (by simp [communication])
  have values := congrArg UScalar.val (Option.some.inj mismatch)
  norm_num at values

/-- No local interpreter successfully returns singleton joint action 9, at any capacity.
This is a lack of accepted evidence, without an invented API refusal classification. -/
theorem joint_label_has_no_local_interpreter_return {CAP : Std.Usize} :
    (∀ (word : Slice Std.Usize)
      (execution : Execution Unit Unit Std.Usize Unit 2#usize 2#usize CAP),
      execution.actions.val = [9#usize] →
      kripke_quiver.ClosedView.interpret_word CAP leftModel actionEq view 0#usize word ≠
        ok (.Ok execution)) ∧
    (∀ (word : Slice Std.Usize)
      (execution : Execution Unit Unit Std.Usize Unit 2#usize 2#usize CAP),
      execution.actions.val = [9#usize] →
      kripke_quiver.ClosedView.interpret_word CAP rightModel actionEq view 0#usize word ≠
        ok (.Ok execution)) := by
  constructor
  · intro word execution exactActions returned
    exact joint_label_is_not_a_component_step.1
      (step_of_return leftModel left_constructor word execution 9#usize returned exactActions)
  · intro word execution exactActions returned
    exact joint_label_is_not_a_component_step.2
      (step_of_return rightModel right_constructor word execution 9#usize returned exactActions)

end Minerva.Verification.KripkeQuiver.SynchronizationExamples

/-- info: 'Minerva.Verification.KripkeQuiver.SynchronizationExamples.actual_returns_calibrate_recorded_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SynchronizationExamples.actual_returns_calibrate_recorded_product

/-- info: 'Minerva.Verification.KripkeQuiver.SynchronizationExamples.joint_label_is_not_a_component_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SynchronizationExamples.joint_label_is_not_a_component_step

/-- info: 'Minerva.Verification.KripkeQuiver.SynchronizationExamples.wrong_reference_joint_rejects_actual_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SynchronizationExamples.wrong_reference_joint_rejects_actual_transport

/-- info: 'Minerva.Verification.KripkeQuiver.SynchronizationExamples.joint_label_has_no_local_interpreter_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SynchronizationExamples.joint_label_has_no_local_interpreter_return
