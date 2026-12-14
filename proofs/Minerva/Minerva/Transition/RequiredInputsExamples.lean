import Minerva.Transition.RequiredInputs

/-! Current-source availability is independent of passing calibration samples.
The joint-input control retains both unrestricted local product steps. -/

namespace Minerva.Transition.RequiredInputsExamples

open MinervaOrder.Spine
open Calibration RequiredInputs
open Minerva.Transition.Synchronization (CommunicationCompatible)

private def toggle : LTS (Bool × Nat) Unit :=
  ⟨fun first _ last => last = (!first.1, first.2 + 1)⟩
private def observed (_ : Unit) : Nat := 17
private def toggleReference : LTS Bool Nat :=
  ⟨fun first event last => event = 17 ∧ last = !first⟩
private def required (_ : Bool) (_ : Unit) : Prop := True

private theorem toggle_evidence : Evidence toggle toggleReference (fun _ => True) Prod.fst id observed := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ _
    change last₁ = (!first₁.1, first₁.2 + 1) at legal₁
    change last₂ = (!first₂.1, first₂.2 + 1) at legal₂
    subst last₁
    subst last₂
    exact ⟨congrArg Bool.not sameStart, rfl⟩
  · intro state key _
    exact ⟨(state, 0), key, (!state, 1), trivial, rfl, rfl, rfl, rfl, rfl⟩

private theorem toggle_reflects : Reflects toggle (fun _ => True) Prod.fst id required := by
  intro source key _ _
  exact ⟨(!source.1, source.2 + 1), key, rfl, rfl⟩

private theorem toggle_covers : Covers toggleReference (fun _ : Bool × Nat => True) Prod.fst required := by
  intro source event target _ _
  exact ⟨(), trivial⟩

/-- Erased unbounded storage does not prevent the required input at this actual source. -/
theorem counter_erasure_reflects_current_input (source : Bool × Nat) :
    Evidence toggle toggleReference (fun _ => True) Prod.fst id observed ∧
      Reflects toggle (fun _ => True) Prod.fst id required ∧
      Covers toggleReference (fun _ : Bool × Nat => True) Prod.fst required ∧
      ∃ event target, toggle.step source event target ∧ event = () ∧
        toggleReference.step source.1 (observed event) target.1 ∧
        True ∧ target = (!source.1, source.2 + 1) := by
  obtain ⟨event, target, legal, sameKey, passing, closed⟩ :=
    required_step toggle_evidence toggle_reflects (source := source) (key := ()) trivial trivial
  exact ⟨toggle_evidence, toggle_reflects, toggle_covers,
    event, target, legal, sameKey, passing, closed, legal⟩

private def aliasSystem : LTS Bool Unit := ⟨fun first _ last => first = true ∧ last = true⟩
private def aliasReference : LTS Unit Nat := ⟨fun _ event _ => event = 17⟩
private def aliasRequired (_ : Unit) (_ : Unit) : Prop := True

private theorem alias_evidence : Evidence aliasSystem aliasReference (fun _ => True)
    (fun _ => ()) id observed := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ _ _ _
    exact ⟨rfl, rfl⟩
  · intro state key _
    cases state
    exact ⟨true, key, true, trivial, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩

private theorem alias_terminal : aliasSystem.Terminal false := by
  intro event target legal
  cases legal.1

/-- A passing source representative does not supply an input at its blocked alias. -/
theorem calibrated_alias_can_lack_required_input :
    Evidence aliasSystem aliasReference (fun _ => True) (fun _ => ()) id observed ∧
      Covers aliasReference (fun _ : Bool => True) (fun _ => ()) aliasRequired ∧
      aliasSystem.Terminal false ∧ aliasReference.step () 17 () ∧
      ¬ Reflects aliasSystem (fun _ => True) (fun _ => ()) id aliasRequired := by
  refine ⟨alias_evidence, ?_, alias_terminal, rfl, ?_⟩
  · intro source event target _ _
    exact ⟨(), trivial⟩
  · intro reflects
    obtain ⟨target, event, legal, _⟩ := reflects false () trivial trivial
    exact alias_terminal event target legal

private def never : LTS Unit Unit := ⟨fun _ _ _ => False⟩
private def noRequired (_ : Unit) (_ : Unit) : Prop := False

private theorem never_evidence : Evidence never aliasReference (fun _ => True) id id observed := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ legal _ _
    cases legal
  · intro state key admitted
    obtain ⟨_, _, _, _, _, _, legal⟩ := admitted
    cases legal

/-- Empty requirements reflect vacuously while leaving an enabled reference uncovered. -/
theorem empty_requirements_do_not_cover_reference :
    Evidence never aliasReference (fun _ => True) id id observed ∧
      Reflects never (fun _ => True) id id noRequired ∧
      never.Terminal () ∧ aliasReference.step () 17 () ∧
      ¬ Covers aliasReference (fun _ : Unit => True) id noRequired := by
  refine ⟨never_evidence, ?_, ?_, rfl, ?_⟩
  · intro source key _ needed
    cases needed
  · intro event target legal
    cases legal
  · intro covers
    obtain ⟨_, impossible⟩ := covers () 17 () trivial rfl
    cases impossible

private def gate (label : Nat) : LTS Unit Nat := ⟨fun _ event _ => event = label⟩
private def tagged (event : Nat) : Nat := event + 10
private def noComm (_ _ : Nat) : Option Nat := none
private def referenceComm (left right : Nat) : Option Nat :=
  if left = 10 ∧ right = 11 then some 12 else none

private theorem gate_evidence (label : Nat) : Evidence (gate label) (gate (tagged label))
    (fun _ => True) id id tagged := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ legal₁ legal₂ _
    cases last₁
    cases last₂
    exact ⟨rfl, congrArg tagged (legal₁.trans legal₂.symm)⟩
  · intro state key admitted
    obtain ⟨first, event, last, initial, source, sameKey, legal⟩ := admitted
    exact ⟨first, event, last, initial, source, sameKey, legal, congrArg tagged legal⟩

private theorem gate_reflects (label : Nat) :
    Reflects (gate label) (fun _ => True) id id (fun _ key => key = label) := by
  intro source key _ needed
  exact ⟨source, key, needed, rfl⟩

private theorem forward_compatible : CommunicationCompatible tagged noComm referenceComm := by
  intro left right joint communicates
  cases communicates

/-- Component inputs and forward compatibility do not lift an absent required joint key. -/
theorem missing_joint_input_preserves_local_interleavings :
    Evidence (gate 0) (gate 10) (fun _ => True) id id tagged ∧
      Evidence (gate 1) (gate 11) (fun _ => True) id id tagged ∧
      Reflects (gate 0) (fun _ => True) id id (fun _ key => key = 0) ∧
      Reflects (gate 1) (fun _ => True) id id (fun _ key => key = 1) ∧
      CommunicationCompatible tagged noComm referenceComm ∧
      (sync (gate 10) (gate 11) referenceComm).step ((), ()) 12 ((), ()) ∧
      (sync (gate 0) (gate 1) noComm).step ((), ()) 0 ((), ()) ∧
      (sync (gate 0) (gate 1) noComm).step ((), ()) 1 ((), ()) ∧
      ¬ Reflects (sync (gate 0) (gate 1) noComm) (fun _ => True) id id
        (fun _ key => key = 2) := by
  refine ⟨gate_evidence 0, gate_evidence 1, gate_reflects 0, gate_reflects 1,
    forward_compatible, Or.inr (Or.inr ⟨10, 11, rfl, rfl, rfl⟩),
    Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
  intro reflects
  obtain ⟨target, event, legal, sameKey⟩ := reflects ((), ()) 2 trivial rfl
  change event = 2 at sameKey
  subst event
  rcases legal with ⟨left, _⟩ | ⟨right, _⟩ | ⟨a, b, communicates, _, _⟩
  · have impossible : (2 : Nat) = 0 := left
    cases impossible
  · have impossible : (2 : Nat) = 1 := right
    cases impossible
  · cases communicates

end Minerva.Transition.RequiredInputsExamples

/-- info: 'Minerva.Transition.RequiredInputsExamples.counter_erasure_reflects_current_input' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RequiredInputsExamples.counter_erasure_reflects_current_input

/-- info: 'Minerva.Transition.RequiredInputsExamples.calibrated_alias_can_lack_required_input' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RequiredInputsExamples.calibrated_alias_can_lack_required_input

/-- info: 'Minerva.Transition.RequiredInputsExamples.empty_requirements_do_not_cover_reference' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RequiredInputsExamples.empty_requirements_do_not_cover_reference

/-- info: 'Minerva.Transition.RequiredInputsExamples.missing_joint_input_preserves_local_interleavings' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RequiredInputsExamples.missing_joint_input_preserves_local_interleavings
