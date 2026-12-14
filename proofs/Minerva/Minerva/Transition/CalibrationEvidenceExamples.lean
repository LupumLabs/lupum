import Minerva.Transition.CalibrationEvidence

/-! One indexed package is reused over supplied histories. Its independent
premises still reject hidden observations, wrong rows and missing closure. -/

namespace Minerva.Transition.CalibrationEvidenceExamples

open MinervaOrder.Spine
open Calibration
open Minerva.Transition.Synchronization

private def concrete : LTS (Bool × Nat) Unit :=
  ⟨fun first _ last => last = (!first.1, first.2 + 1)⟩

private def observed (_ : Unit) : Nat := 17

private def reference : LTS Bool Nat :=
  ⟨fun first label last => label = 17 ∧ last = !first⟩

private theorem uniform : Uniform concrete (fun _ => True) Prod.fst id observed := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ _
  change last₁ = (!first₁.1, first₁.2 + 1) at legal₁
  change last₂ = (!first₂.1, first₂.2 + 1) at legal₂
  subst last₁
  subst last₂
  exact ⟨congrArg Bool.not sameStart, rfl⟩

private theorem samples : Samples concrete reference (fun _ => True) Prod.fst id observed := by
  intro state key _
  exact ⟨(state, 0), key, (!state, 1), trivial, rfl, rfl, rfl, rfl, rfl⟩

private theorem package : Evidence concrete reference (fun _ => True) Prod.fst id observed :=
  ⟨uniform, samples, fun _ _ => trivial⟩

/-- Erased storage does not change either transported word or projected endpoint. -/
theorem package_reuses_supplied_paths {first₁ last₁ first₂ last₂ : Bool × Nat}
    {word₁ word₂ : List Unit} (left : concrete.Path word₁ first₁ last₁)
    (right : concrete.Path word₂ first₂ last₂) (sameStart : first₁.1 = first₂.1)
    (sameInputs : word₁ = word₂) :
    (selector Prod.fst observed).Correct concrete reference (Related (fun _ => True) Prod.fst)
      (fun event => [observed event]) (fun label => [label]) ∧
      reference.Path (word₁.map observed) first₁.1 last₁.1 ∧
      reference.Path (word₂.map observed) first₂.1 last₂.1 ∧
      word₁.map observed = word₂.map observed ∧ last₁.1 = last₂.1 := by
  have agreement := package.paths_agree left right trivial trivial sameStart
    (by simpa only [List.map_id] using sameInputs)
  exact ⟨package.correct, (package.path left trivial).1, (package.path right trivial).1,
    agreement.1, agreement.2⟩

/-- The same package certifies exact recorded histories and their data-only folds. -/
theorem package_reuses_supplied_recordings {first₁ last₁ first₂ last₂ : Bool × Nat}
    (left : Execution concrete first₁ last₁) (right : Execution concrete first₂ last₂)
    (sameStart : first₁.1 = first₂.1) (sameInputs : left.word = right.word) :
    (selector Prod.fst observed).run left first₁.1 () =
      ⟨left.word.map observed, last₁.1, ()⟩ ∧
      reference.Path (left.word.map observed) first₁.1 last₁.1 ∧
      reference.Path (right.word.map observed) first₂.1 last₂.1 ∧
      left.word.map observed = right.word.map observed ∧ last₁.1 = last₂.1 := by
  have agreement := package.executions_agree left right trivial trivial sameStart
    (by simpa only [List.map_id] using sameInputs)
  exact ⟨selector_run Prod.fst observed left, (package.run left trivial).1,
    (package.run right trivial).1, agreement.1, agreement.2⟩

private def wrongReference : LTS Bool Nat :=
  ⟨fun first label last => label = 18 ∧ last = !first⟩

/-- Uniformity and closure cannot supply a passing row for the wrong reference. -/
theorem wrong_reference_rejects_package :
    Uniform concrete (fun _ => True) Prod.fst id observed ∧
      (∀ {first last event}, True → concrete.step first event last → True) ∧
      ¬ Samples concrete wrongReference (fun _ => True) Prod.fst id observed ∧
      ¬ Evidence concrete wrongReference (fun _ => True) Prod.fst id observed := by
  have refused : ¬ Samples concrete wrongReference (fun _ => True) Prod.fst id observed := by
    intro passingSamples
    have admitted : AdmittedPair concrete (fun _ => True) Prod.fst id false () :=
      ⟨(false, 0), (), (true, 1), trivial, rfl, rfl, rfl⟩
    obtain ⟨_, _, _, _, _, _, _, passing⟩ := passingSamples false () admitted
    have impossible : (17 : Nat) = 18 := passing.1
    omega
  exact ⟨uniform, fun _ _ => trivial, refused, fun evidence => refused evidence.samples⟩

private def hidden : LTS Bool Bool :=
  ⟨fun first event last => event = first ∧ last = first⟩
private def coarseObserved (_ : Bool) : Nat := 17
private def fineObserved (event : Bool) : Nat := if event then 18 else 17
private def hiddenReference : LTS Unit Nat := ⟨fun _ label _ => label = 17⟩

private theorem hidden_samples (observation : Bool → Nat) (atFalse : observation false = 17) :
    Samples hidden hiddenReference (fun _ => True) (fun _ => ()) (fun _ => ()) observation := by
  intro state key _
  cases state
  cases key
  exact ⟨false, false, false, trivial, rfl, rfl, ⟨rfl, rfl⟩, atFalse⟩

private theorem coarse_package : Evidence hidden hiddenReference (fun _ => True)
    (fun _ => ()) (fun _ => ()) coarseObserved := by
  refine ⟨?_, hidden_samples coarseObserved rfl, fun _ _ => trivial⟩
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

/-- A richer observation exposes hidden history even though its selected row passes. -/
theorem changed_observation_rejects_hidden_history :
    Evidence hidden hiddenReference (fun _ => True) (fun _ => ()) (fun _ => ()) coarseObserved ∧
      Samples hidden hiddenReference (fun _ => True) (fun _ => ()) (fun _ => ()) fineObserved ∧
      ¬ Uniform hidden (fun _ => True) (fun _ => ()) (fun _ => ()) fineObserved ∧
      ¬ Evidence hidden hiddenReference (fun _ => True) (fun _ => ()) (fun _ => ()) fineObserved := by
  have refused : ¬ Uniform hidden (fun _ => True) (fun _ => ()) (fun _ => ()) fineObserved := by
    intro law
    have disagreement := law (first₁ := false) (last₁ := false) (event₁ := false)
      (first₂ := true) (last₂ := true) (event₂ := true) trivial trivial rfl
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
    have impossible : (17 : Nat) = 18 := disagreement.2
    omega
  exact ⟨coarse_package, hidden_samples fineObserved rfl, refused,
    fun evidence => refused evidence.uniform⟩

private def late : LTS Nat Unit :=
  ⟨fun first _ last => last = if first < 2 then first + 1 else first⟩
private def increment : LTS Nat Nat :=
  ⟨fun first label last => label = 17 ∧ last = first + 1⟩

private theorem late_uniform : Uniform late (fun count => count < 2) id id observed := by
  intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ sameStart legal₁ legal₂ _
  change first₁ = first₂ at sameStart
  change last₁ = if first₁ < 2 then first₁ + 1 else first₁ at legal₁
  change last₂ = if first₂ < 2 then first₂ + 1 else first₂ at legal₂
  subst first₂
  exact ⟨legal₁.trans legal₂.symm, rfl⟩

private theorem late_samples : Samples late increment (fun count => count < 2) id id observed := by
  intro state key admitted
  obtain ⟨first, event, last, initial, source, sameInput, legal⟩ := admitted
  refine ⟨first, event, last, initial, source, sameInput, legal, rfl, ?_⟩
  change last = if first < 2 then first + 1 else first at legal
  change first = state at source
  change last = state + 1
  have target : last = first + 1 := by simpa only [if_pos initial] using legal
  simpa only [source] using target

/-- The package cannot be constructed from rows whose invariant fails to close. -/
theorem missing_closure_rejects_package :
    Uniform late (fun count => count < 2) id id observed ∧
      Samples late increment (fun count => count < 2) id id observed ∧
      ¬ Evidence late increment (fun count => count < 2) id id observed := by
  refine ⟨late_uniform, late_samples, ?_⟩
  intro evidence
  have impossible := evidence.closed (first := 1) (last := 2) (event := ()) (by decide) rfl
  omega

private def concreteComm (_ _ : Unit) : Option Unit := some ()
private def referenceComm (left right : Nat) : Option Nat :=
  if left = 17 ∧ right = 17 then some 17 else none
private def wrongComm (left right : Nat) : Option Nat :=
  if left = 17 ∧ right = 17 then some 18 else none

private theorem compatible : CommunicationCompatible observed concreteComm referenceComm := by
  intro left right joint communicates
  cases left
  cases right
  cases joint
  rfl

private def recordedProduct : Execution (sync concrete concrete concreteComm)
    ((false, 0), (false, 0)) ((true, 3), (false, 2)) :=
  .cons (middle := ((true, 1), (false, 0))) () (Or.inl ⟨rfl, rfl⟩)
    (.cons (middle := ((false, 2), (true, 1))) ()
      (Or.inr (Or.inr ⟨(), (), rfl, rfl, rfl⟩))
      (.cons (middle := ((false, 2), (false, 2))) () (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (.cons (middle := ((true, 3), (false, 2))) () (Or.inl ⟨rfl, rfl⟩) (.nil _))))

/-- Left, joint and right recordings use the two component packages unchanged. -/
theorem component_packages_transport_product_recording :
    recordedProduct.word = [(), (), (), ()] ∧
      (selector (pairedProject Prod.fst Prod.fst) observed).run recordedProduct (false, false) () =
        ⟨[17, 17, 17, 17], (true, false), ()⟩ ∧
      (sync reference reference referenceComm).Path [17, 17, 17, 17] (false, false) (true, false) ∧
      (selector (pairedProject Prod.fst Prod.fst) observed).Correct
        (sync concrete concrete concreteComm) (sync reference reference referenceComm)
        (Related (pairedInvariant (fun _ => True) (fun _ => True)) (pairedProject Prod.fst Prod.fst))
        (fun event => [observed event]) (fun label => [label]) := by
  have transported := package.sync_run package concreteComm referenceComm compatible
    recordedProduct ⟨trivial, trivial⟩
  exact ⟨rfl, selector_run (pairedProject Prod.fst Prod.fst) observed recordedProduct,
    transported.1, package.sync_correct package concreteComm referenceComm compatible⟩

/-- Product correctness does not provide product uniformity for indistinguishable branches. -/
theorem component_packages_do_not_imply_product_uniformity :
    Evidence concrete reference (fun _ => True) Prod.fst id observed ∧
      ¬ Uniform (sync concrete concrete concreteComm)
        (pairedInvariant (fun _ => True) (fun _ => True)) (pairedProject Prod.fst Prod.fst) id observed := by
  refine ⟨package, ?_⟩
  intro law
  have left : (sync concrete concrete concreteComm).step ((false, 0), (false, 0)) ()
      ((true, 1), (false, 0)) := Or.inl ⟨rfl, rfl⟩
  have right : (sync concrete concrete concreteComm).step ((false, 0), (false, 0)) ()
      ((false, 0), (true, 1)) := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have disagreement := law ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ rfl left right rfl
  have impossible : true = false := congrArg Prod.fst disagreement.1
  cases impossible

/-- Passing component packages cannot repair a wrong joint observation. -/
theorem wrong_communication_rejects_transport :
    Evidence concrete reference (fun _ => True) Prod.fst id observed ∧
      (sync concrete concrete concreteComm).step ((false, 0), (false, 0)) ()
        ((true, 1), (true, 1)) ∧
      ¬ CommunicationCompatible observed concreteComm wrongComm ∧
      ¬ (sync reference reference wrongComm).step (false, false) 17 (true, true) := by
  refine ⟨package, Or.inr (Or.inr ⟨(), (), rfl, rfl, rfl⟩), ?_, ?_⟩
  · intro law
    have impossible := law (left := ()) (right := ()) (joint := ()) rfl
    simp [wrongComm, observed] at impossible
  · intro legal
    rcases legal with ⟨_, fixed⟩ | ⟨_, fixed⟩ | ⟨a, b, communicates, left, right⟩
    · cases fixed
    · cases fixed
    · have firstLabel : a = 17 := left.1
      have secondLabel : b = 17 := right.1
      subst a
      subst b
      simp [wrongComm] at communicates

end Minerva.Transition.CalibrationEvidenceExamples

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.package_reuses_supplied_paths' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.package_reuses_supplied_paths

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.package_reuses_supplied_recordings' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.package_reuses_supplied_recordings

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.wrong_reference_rejects_package' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.wrong_reference_rejects_package

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.changed_observation_rejects_hidden_history' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.changed_observation_rejects_hidden_history

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.missing_closure_rejects_package' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.missing_closure_rejects_package

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.component_packages_transport_product_recording' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.component_packages_transport_product_recording

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.component_packages_do_not_imply_product_uniformity' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.component_packages_do_not_imply_product_uniformity

/-- info: 'Minerva.Transition.CalibrationEvidenceExamples.wrong_communication_rejects_transport' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.CalibrationEvidenceExamples.wrong_communication_rejects_transport
