import Minerva.Transition.Synchronization

/-! Recorded product controls separate branch transport from product uniformity. -/

namespace Minerva.Transition.SynchronizationExamples

open MinervaOrder.Spine
open Synchronization

private def noComm {A : Type} (_ _ : A) : Option A := none

private def toggling : LTS Bool Unit := ⟨fun first _ last => last = !first⟩

private theorem toggle_uniform : Calibration.Uniform toggling (fun _ => True) id id id := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ sameInput
  change first₁ = first₂ at sameStart
  change last₁ = !first₁ at legal₁
  change last₂ = !first₂ at legal₂
  subst first₂
  subst last₁
  subst last₂
  exact ⟨rfl, sameInput⟩

private theorem toggle_samples : Calibration.Samples toggling toggling (fun _ => True) id id id := by
  intro state key _
  exact ⟨state, key, !state, trivial, rfl, rfl, rfl, rfl⟩

private theorem toggle_closed {first last : Bool} {event : Unit}
    (_initial : True) (_legal : toggling.step first event last) : True := trivial

private theorem noComm_compatible {A : Type} : CommunicationCompatible (@id A) noComm noComm := by
  intro left right joint communicates
  cases communicates

/-- Two calibrated components can expose different product successors under the same label. -/
theorem same_label_branches_correct_without_uniformity :
    Calibration.Uniform toggling (fun _ => True) id id id ∧
      Calibration.Samples toggling toggling (fun _ => True) id id id ∧
      (Calibration.selector (pairedProject (@id Bool) (@id Bool)) (@id Unit)).Correct
        (sync toggling toggling noComm) (sync toggling toggling noComm)
        (Calibration.Related (pairedInvariant (fun _ => True) (fun _ => True))
          (pairedProject id id)) (fun event => [event]) (fun label => [label]) ∧
      (sync toggling toggling noComm).step (false, false) () (true, false) ∧
      (sync toggling toggling noComm).step (false, false) () (false, true) ∧
      (true, false) ≠ (false, true) ∧
      ¬ Calibration.Uniform (sync toggling toggling noComm)
        (pairedInvariant (fun _ => True) (fun _ => True)) (pairedProject id id) id id := by
  have left : (sync toggling toggling noComm).step (false, false) () (true, false) :=
    Or.inl ⟨rfl, rfl⟩
  have right : (sync toggling toggling noComm).step (false, false) () (false, true) :=
    Or.inr (Or.inl ⟨rfl, rfl⟩)
  refine ⟨toggle_uniform, toggle_samples,
    correct toggling toggling toggling toggling (fun _ => True) (fun _ => True)
      id id id id id noComm noComm toggle_uniform toggle_uniform toggle_samples toggle_samples
      noComm_compatible toggle_closed toggle_closed, left, right, ?_, ?_⟩
  · intro equal
    have impossible : true = false := congrArg Prod.fst equal
    cases impossible
  · intro uniform
    have disagree := uniform (first₁ := (false, false)) (last₁ := (true, false))
      (first₂ := (false, false)) (last₂ := (false, true)) (event₁ := ()) (event₂ := ())
      ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl left right rfl
    have impossible : true = false := congrArg Prod.fst disagree.1
    cases impossible

private def gate (label : Nat) : LTS Nat Nat :=
  ⟨fun first event last => event = label ∧ last = first + 1⟩

private def observed (event : Nat) : Nat := event + 10

private def concreteComm (left right : Nat) : Option Nat :=
  if left = 0 ∧ right = 1 then some 2 else none

private def referenceComm (left right : Nat) : Option Nat :=
  if left = 10 ∧ right = 11 then some 12 else none

private theorem gate_uniform {I : Type} (label : Nat) (input : Nat → I) :
    Calibration.Uniform (gate label) (fun _ => True) id input observed := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ _
  obtain ⟨rfl, rfl⟩ := legal₁
  obtain ⟨rfl, rfl⟩ := legal₂
  exact ⟨congrArg (fun count => count + 1) sameStart, rfl⟩

private theorem gate_samples {I : Type} (label : Nat) (input : Nat → I) :
    Calibration.Samples (gate label) (gate (observed label)) (fun _ => True) id input observed := by
  intro state key admitted
  obtain ⟨first, event, last, initial, source, sameInput, legal⟩ := admitted
  refine ⟨first, event, last, initial, source, sameInput, legal, ?_⟩
  change event = label ∧ last = first + 1 at legal
  change first = state at source
  change observed event = observed label ∧ last = state + 1
  exact ⟨congrArg observed legal.1, legal.2.trans (congrArg (fun count => count + 1) source)⟩

private theorem gate_closed {label first last event : Nat}
    (_initial : True) (_legal : (gate label).step first event last) : True := trivial

private theorem gates_compatible : CommunicationCompatible observed concreteComm referenceComm := by
  intro left right joint communicates
  unfold concreteComm at communicates
  split at communicates
  · rename_i enabled
    obtain ⟨rfl, rfl⟩ := enabled
    cases communicates
    rfl
  · cases communicates

private def recorded : Execution (sync (gate 0) (gate 1) concreteComm) (0, 0) (2, 2) :=
  .cons (middle := (1, 0)) 0 (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)
    (.cons (middle := (2, 1)) 2 (Or.inr (Or.inr ⟨0, 1, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
      (.cons (middle := (2, 2)) 1 (Or.inr (Or.inl ⟨⟨rfl, rfl⟩, rfl⟩)) (.nil _)))

/-- Left, joint and right steps retain their order under a nontrivial observation map. -/
theorem mixed_recording_retains_word_and_endpoint :
    recorded.word = [0, 2, 1] ∧
      (Calibration.selector (pairedProject (@id Nat) (@id Nat)) observed).run recorded (0, 0) () =
        ⟨[10, 12, 11], (2, 2), ()⟩ ∧
      (sync (gate 10) (gate 11) referenceComm).Path [10, 12, 11] (0, 0) (2, 2) := by
  have certified := run (gate 0) (gate 1) (gate 10) (gate 11) (fun _ => True) (fun _ => True)
    id id (fun _ => ()) id observed concreteComm referenceComm
    (gate_uniform 0 (fun _ => ())) (gate_uniform 1 id)
    (gate_samples 0 (fun _ => ())) (gate_samples 1 id) gates_compatible
    gate_closed gate_closed recorded ⟨trivial, trivial⟩
  exact ⟨rfl, Calibration.selector_run (pairedProject id id) observed recorded, certified.1⟩

/-- Passing component tables do not repair an incompatible reference communication law. -/
theorem incompatible_communication_breaks_transport :
    Calibration.Samples (gate 0) (gate 10) (fun _ => True) id (fun _ => ()) observed ∧
      Calibration.Samples (gate 1) (gate 11) (fun _ => True) id id observed ∧
      (Calibration.selector (@id Nat) observed).Correct (gate 0) (gate 10)
        (Calibration.Related (fun _ => True) id) (fun event => [observed event]) (fun label => [label]) ∧
      (Calibration.selector (@id Nat) observed).Correct (gate 1) (gate 11)
        (Calibration.Related (fun _ => True) id) (fun event => [observed event]) (fun label => [label]) ∧
      (sync (gate 0) (gate 1) concreteComm).step (0, 0) 2 (1, 1) ∧
      ¬ CommunicationCompatible observed concreteComm noComm ∧
      ¬ (sync (gate 10) (gate 11) noComm).step (0, 0) 12 (1, 1) := by
  refine ⟨gate_samples 0 (fun _ => ()), gate_samples 1 id,
    Calibration.correct (gate 0) (gate 10) (fun _ => True) id (fun _ => ()) observed
      (gate_uniform 0 (fun _ => ())) (gate_samples 0 (fun _ => ())) gate_closed,
    Calibration.correct (gate 1) (gate 11) (fun _ => True) id id observed
      (gate_uniform 1 id) (gate_samples 1 id) gate_closed,
    Or.inr (Or.inr ⟨0, 1, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩), ?_, ?_⟩
  · intro compatible
    have impossible := compatible (left := 0) (right := 1) (joint := 2) rfl
    cases impossible
  · intro legal
    rcases legal with ⟨left, _⟩ | ⟨right, _⟩ | ⟨a, b, communicates, _, _⟩
    · have impossible : (12 : Nat) = 10 := left.1
      cases impossible
    · have impossible : (12 : Nat) = 11 := right.1
      cases impossible
    · cases communicates

end Minerva.Transition.SynchronizationExamples

/-- info: 'Minerva.Transition.SynchronizationExamples.same_label_branches_correct_without_uniformity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.SynchronizationExamples.same_label_branches_correct_without_uniformity

/-- info: 'Minerva.Transition.SynchronizationExamples.mixed_recording_retains_word_and_endpoint' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SynchronizationExamples.mixed_recording_retains_word_and_endpoint

/-- info: 'Minerva.Transition.SynchronizationExamples.incompatible_communication_breaks_transport' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SynchronizationExamples.incompatible_communication_breaks_transport
