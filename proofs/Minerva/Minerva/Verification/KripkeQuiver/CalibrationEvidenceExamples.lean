import Minerva.Verification.KripkeQuiver.CalibrationEvidence
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Actual constructor, cache and singleton interpreter returns build one
semantic package. Equivalent presentations keep separate native equations;
recorded product paths do not assert a generated product executor. -/

namespace Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Evidence selector Related)
open Minerva.Transition.Synchronization

private def literalEq (T : Type) [DecidableEq T] : core.cmp.Eq T where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def toggleModel : kripke.Model Unit Bool Unit Unit where
  corecmpEqInst := literalEq Bool
  initial _ _ := div
  successor _ source slot :=
    if slot = 0#usize then ok (.Ok (.Step () (!source)))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private abbrev labels (reverse : Bool) : Array Bool 2#usize :=
  Array.make 2#usize [reverse, !reverse]
private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev cache : alloc.vec.Vec Unit := ⟨[(), ()], by scalar_tac⟩
private abbrev toggleView (reverse : Bool) : View Unit Bool Unit Unit 2#usize 2#usize :=
  ⟨(), ⟨labels reverse, arrows, 0#u8⟩, slots, cache⟩

private def observed (_ : Unit) : Nat := 17
private def reference : LTS Bool Nat :=
  ⟨fun first label last => label = 17 ∧ last = !first⟩

private theorem two_indices (index : Std.Usize) (bound : index.val < 2) :
    index = 0#usize ∨ index = 1#usize := by
  have eq_iff (other : Std.Usize) : index = other ↔ index.val = other.val :=
    ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
  simp only [eq_iff]
  change index.val = 0 ∨ index.val = 1
  omega

private theorem toggle_open (source : Bool) (stop : Std.Usize) (bound : stop.val ≤ 1) :
    Kripke.Open toggleModel () source stop := by
  intro earlier before
  have zero : earlier = 0#usize := UScalar.eq_of_val_eq (by change earlier.val = 0; omega)
  subst earlier
  exact ⟨.Step () (!source), rfl, by intro impossible; cases impossible⟩

private theorem toggle_matching (vertex : Std.Usize) (bound : vertex.val < 2) :
    MatchesOccurrence arrows slots vertex 0#usize vertex ∧
      ∀ other, MatchesOccurrence arrows slots vertex 0#usize other → other = vertex := by
  rcases two_indices vertex bound with rfl | rfl
  · refine ⟨⟨⟨0#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩, ?_⟩
    intro other matched
    obtain ⟨incidence, within, read, source, _⟩ := matched
    rcases two_indices other within with rfl | rfl
    · rfl
    · have same := Option.some.inj read
      subst incidence
      simp at source
  · refine ⟨⟨⟨1#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩, ?_⟩
    intro other matched
    obtain ⟨incidence, within, read, source, _⟩ := matched
    rcases two_indices other within with rfl | rfl
    · have same := Option.some.inj read
      subst incidence
      simp at source
    · rfl

private theorem admitted (reverse : Bool) : AdmissionWitness toggleModel (toggleView reverse) 2#usize := by
  constructor
  · rfl
  · intro arrow action read
    cases action
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp read
    have bound : arrow.val < 2 := by simpa [toggleView, cache] using within
    rcases two_indices arrow bound with rfl | rfl
    · exact ⟨⟨0#usize, 1#usize⟩, reverse, !reverse, 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
        toggle_open _ _ (by decide), (toggle_matching _ (by decide)).2⟩
    · exact ⟨⟨1#usize, 0#usize⟩, !reverse, reverse, 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl,
        by cases reverse <;> rfl, toggle_open _ _ (by decide),
        (toggle_matching _ (by decide)).2⟩
  · intro vertex source _ _
    exact ⟨1#usize, by decide, rfl, toggle_open source _ (by decide)⟩
  · intro vertex source bound _ slot action target queried _
    have zero : slot = 0#usize := by
      by_cases zero : slot = 0#usize
      · exact zero
      · by_cases one : slot = 1#usize <;>
          simp [Kripke.Slot, toggleModel, zero, one] at queried
    subst slot
    exact ⟨vertex, (toggle_matching vertex bound).1, (toggle_matching vertex bound).2⟩

private theorem admission_comparisons (reverse : Bool) :
    AdmissionComparisons toggleModel (toggleView reverse) := by
  intro arrow incidence target _ _
  simp [toggleModel, literalEq]

private theorem constructed (reverse : Bool) :
    kripke_quiver.ClosedView.new toggleModel (literalEq Unit) () (labels reverse) arrows slots 2#usize =
      ok (.Ok (toggleView reverse)) :=
  view_new_complete_of_identity toggleModel (literalEq Unit) (toggleView reverse) 2#usize
    (admitted reverse) (admission_comparisons reverse) rfl

private theorem ne_sound : NeAcceptSound toggleModel := by
  intro x y accepted
  simpa [toggleModel, literalEq] using accepted

private theorem state_sound : Kripke.EqSound toggleModel := by
  intro x y accepted
  simpa [toggleModel, literalEq] using accepted

private theorem action_sound : ∀ x y, (literalEq Unit).partialEqInst.eq x y = ok true → x = y := by
  intro x y _
  cases x
  cases y
  rfl

private theorem represented (reverse : Bool) :
    CacheUniformity.RepresentedSources (toggleView reverse) (fun _ => True) := by
  intro state _
  cases reverse <;> cases state
  · exact ⟨0#usize, by decide, rfl⟩
  · exact ⟨1#usize, by decide, rfl⟩
  · exact ⟨1#usize, by decide, rfl⟩
  · exact ⟨0#usize, by decide, rfl⟩

private theorem checked (reverse : Bool) :
    CacheUniformity.check (toggleView reverse) (fun _ => True) id id observed = true := by
  cases reverse <;> rfl

private theorem execution_comparisons (reverse : Bool) :
    ViewComparisons toggleModel (literalEq Unit) (toggleView reverse) := by
  constructor
  · intro arrow incidence target _ _
    simp [toggleModel, literalEq]
  · intro arrow action _
    simp [literalEq]

private def numericSource (reverse first : Bool) : Std.Usize :=
  if first = reverse then 0#usize else 1#usize

private theorem source_read (reverse first : Bool) :
    (toggleView reverse).quiver.vertices.val[(numericSource reverse first).val]? = some first := by
  cases reverse <;> cases first <;> rfl

private theorem singleton_returned (reverse first : Bool) :
    ∃ (word : Slice Std.Usize)
      (execution : Execution Unit Bool Unit Unit 2#usize 2#usize 1#usize),
      kripke_quiver.ClosedView.interpret_word 1#usize toggleModel (literalEq Unit)
        (toggleView reverse) (numericSource reverse first) word = ok (.Ok execution) ∧
      execution.actions.val = [()] ∧
      (toggleView reverse).quiver.vertices.val[execution.path.target.val]? = some (!first) ∧
      word.val.length = 1 := by
  have walk : (Kripke.enumerated toggleModel ()).Path [()] first (!first) :=
    .cons ⟨0#usize, rfl, toggle_open first _ (by decide)⟩ (.nil _)
  obtain ⟨returned, word, execution, _, sameView, interpreted, _, exactActions, targetRead, length, _⟩ :=
    view_new_bounded_path_executes (CAP := 1#usize) toggleModel (literalEq Unit)
      (toggleView reverse) 2#usize (admitted reverse) (admission_comparisons reverse)
      (execution_comparisons reverse) (numericSource reverse first) first (!first) [()]
      (source_read reverse first) walk (by decide)
  have retained : returned = toggleView reverse := sameView
  subst returned
  exact ⟨word, execution, interpreted, exactActions, targetRead, length⟩

private theorem returned_samples : Calibration.ReturnedSamples (CAP := 1#usize) toggleModel
    (literalEq Unit) (toggleView false) reference (fun _ => True) id id observed := by
  intro state key _
  cases key
  obtain ⟨word, execution, returned, actionsRead, targetRead, _⟩ := singleton_returned false state
  exact ⟨numericSource false state, word, execution, state, !state, (), returned, actionsRead,
    source_read false state, targetRead, trivial, rfl, rfl, rfl, rfl⟩

private theorem closed : ∀ {first last action}, True →
    (Kripke.enumerated toggleModel ()).step first action last → True := by
  intro first last action _ _
  trivial

private theorem package : Evidence (Kripke.enumerated toggleModel ()) reference
    (fun _ => True) id id observed :=
  Calibration.evidence_of_checked_returns toggleModel (literalEq Unit) () (labels false) arrows
    slots 2#usize ne_sound (toggleView false) (constructed false) state_sound action_sound
    reference (fun _ => True) id id observed (represented false) (checked false) returned_samples closed

private theorem step_of_return (reverse first : Bool) (word : Slice Std.Usize)
    (execution : Execution Unit Bool Unit Unit 2#usize 2#usize 1#usize)
    (returned : kripke_quiver.ClosedView.interpret_word 1#usize toggleModel (literalEq Unit)
      (toggleView reverse) (numericSource reverse first) word = ok (.Ok execution))
    (actionsRead : execution.actions.val = [()])
    (targetRead : (toggleView reverse).quiver.vertices.val[execution.path.target.val]? = some (!first)) :
    (Kripke.enumerated toggleModel ()).step first () (!first) := by
  obtain ⟨start, finish, startRead, finishRead, walk⟩ :=
    (admitted reverse).enumerated_word toggleModel (literalEq Unit) (toggleView reverse) 2#usize
      (numericSource reverse first) word state_sound action_sound execution returned
  have sameStart : start = first := Option.some.inj (startRead.symm.trans (source_read reverse first))
  have sameFinish : finish = !first := Option.some.inj (finishRead.symm.trans targetRead)
  subst start
  subst finish
  rw [actionsRead] at walk
  cases walk with
  | cons legal rest =>
    cases rest
    exact legal

private theorem returned_step (reverse first : Bool) :
    (Kripke.enumerated toggleModel ()).step first () (!first) := by
  obtain ⟨word, execution, returned, actionsRead, targetRead, _⟩ := singleton_returned reverse first
  exact step_of_return reverse first word execution returned actionsRead targetRead

private def recorded : Minerva.Transition.Execution (Kripke.enumerated toggleModel ()) false false :=
  .cons (middle := true) () (returned_step false false)
    (.cons (middle := false) () (returned_step false true) (.nil _))

/-- Literal source coverage and all actual sample calls discharge the package premises. -/
theorem actual_checked_returns_build_reusable_package :
    kripke_quiver.ClosedView.new toggleModel (literalEq Unit) () (labels false) arrows slots 2#usize =
      ok (.Ok (toggleView false)) ∧
      CacheUniformity.check (toggleView false) (fun _ => True) id id observed = true ∧
      (toggleView false).actions.val.length = 2 ∧
      Calibration.ReturnedSamples (CAP := 1#usize) toggleModel (literalEq Unit) (toggleView false)
        reference (fun _ => True) id id observed ∧
      Evidence (Kripke.enumerated toggleModel ()) reference (fun _ => True) id id observed ∧
      (selector id observed).Correct (Kripke.enumerated toggleModel ()) reference
        (Related (fun _ => True) id) (fun action => [observed action]) (fun label => [label]) ∧
      reference.Path [17] false true ∧
      recorded.word = [(), ()] ∧
      (selector id observed).run recorded false () = ⟨[17, 17], false, ()⟩ ∧
      reference.Path [17, 17] false false := by
  have firstWalk : (Kripke.enumerated toggleModel ()).Path [()] false true :=
    .cons (returned_step false false) (.nil _)
  exact ⟨constructed false, checked false, rfl, returned_samples, package, package.correct,
    (package.path firstWalk trivial).1, rfl,
    Minerva.Transition.Calibration.selector_run id observed recorded, (package.run recorded trivial).1⟩

/-- One semantic package is reused over every supplied history and its exact endpoint. -/
theorem package_reuses_model_histories {first last : Bool}
    (execution : Minerva.Transition.Execution (Kripke.enumerated toggleModel ()) first last) :
    reference.Path (execution.word.map observed) first last ∧
      (selector id observed).run execution first () = ⟨execution.word.map observed, last, ()⟩ :=
  ⟨(package.run execution trivial).1, Minerva.Transition.Calibration.selector_run id observed execution⟩

private def concreteComm (_ _ : Unit) : Option Unit := some ()
private def referenceComm (left right : Nat) : Option Nat :=
  if left = 17 ∧ right = 17 then some 17 else none

private theorem compatible : CommunicationCompatible observed concreteComm referenceComm := by
  intro left right joint _
  cases left
  cases right
  cases joint
  rfl

private def recordedProduct : Minerva.Transition.Execution
    (sync (Kripke.enumerated toggleModel ()) (Kripke.enumerated toggleModel ()) concreteComm)
    (false, false) (true, false) :=
  .cons (middle := (true, false)) () (Or.inl ⟨returned_step false false, rfl⟩)
    (.cons (middle := (false, true)) ()
      (Or.inr (Or.inr ⟨(), (), rfl, returned_step false true, returned_step false false⟩))
      (.cons (middle := (false, false)) () (Or.inr (Or.inl ⟨returned_step false true, rfl⟩))
        (.cons (middle := (true, false)) () (Or.inl ⟨returned_step false false, rfl⟩) (.nil _))))

/-- Return-derived component edges assemble an exact recorded product, not a native executor. -/
theorem actual_component_package_transports_product :
    recordedProduct.word = [(), (), (), ()] ∧
      (selector (pairedProject (@id Bool) (@id Bool)) observed).run recordedProduct (false, false) () =
        ⟨[17, 17, 17, 17], (true, false), ()⟩ ∧
      (sync reference reference referenceComm).Path [17, 17, 17, 17] (false, false) (true, false) := by
  have transported := package.sync_run package concreteComm referenceComm compatible
    recordedProduct ⟨trivial, trivial⟩
  exact ⟨rfl, Minerva.Transition.Calibration.selector_run (pairedProject id id) observed recordedProduct,
    transported.1⟩

/-- Equivalent numeric presentations reuse semantic evidence, with their own actual calls. -/
theorem reversed_presentation_reuses_only_semantic_package :
    kripke_quiver.ClosedView.new toggleModel (literalEq Unit) () (labels false) arrows slots 2#usize =
      ok (.Ok (toggleView false)) ∧
      kripke_quiver.ClosedView.new toggleModel (literalEq Unit) () (labels true) arrows slots 2#usize =
        ok (.Ok (toggleView true)) ∧
      (toggleView false).quiver.vertices.val[0]? = some false ∧
      (toggleView true).quiver.vertices.val[0]? = some true ∧
      numericSource false false = 0#usize ∧ numericSource true false = 1#usize ∧
      Evidence (Kripke.enumerated toggleModel (toggleView true).model) reference
        (fun _ => True) id id observed ∧
      ∃ (word : Slice Std.Usize)
        (execution : Execution Unit Bool Unit Unit 2#usize 2#usize 1#usize),
        kripke_quiver.ClosedView.interpret_word 1#usize toggleModel (literalEq Unit)
          (toggleView true) 1#usize word = ok (.Ok execution) ∧
        execution.actions.val = [()] ∧
        (toggleView true).quiver.vertices.val[execution.path.target.val]? = some true ∧
        reference.Path [17] false true := by
  obtain ⟨word, execution, returned, actionsRead, targetRead, _⟩ := singleton_returned true false
  have walk : (Kripke.enumerated toggleModel ()).Path [()] false true :=
    .cons (step_of_return true false word execution returned actionsRead targetRead) (.nil _)
  exact ⟨constructed false, constructed true, rfl, rfl, rfl, rfl, package,
    word, execution, returned, actionsRead, targetRead, (package.path walk trivial).1⟩

/-- Semantic reuse does not turn a different returned receiver into this constructor result. -/
theorem mismatched_receiver_cannot_supply_constructor_equation :
    Evidence (Kripke.enumerated toggleModel (toggleView true).model) reference
      (fun _ => True) id id observed ∧
      kripke_quiver.ClosedView.new toggleModel (literalEq Unit) () (labels false) arrows slots 2#usize ≠
        ok (.Ok (toggleView true)) := by
  refine ⟨package, ?_⟩
  intro claimed
  rw [constructed false] at claimed
  have equal : toggleView false = toggleView true := by
    injection claimed with inner
    injection inner
  have labelsEqual := congrArg (fun view : View Unit Bool Unit Unit 2#usize 2#usize =>
    view.quiver.vertices.val[0]?) equal
  have impossible : false = true := Option.some.inj labelsEqual
  cases impossible

end Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.actual_checked_returns_build_reusable_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.actual_checked_returns_build_reusable_package

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.package_reuses_model_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.package_reuses_model_histories

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.actual_component_package_transports_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.actual_component_package_transports_product

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.reversed_presentation_reuses_only_semantic_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.reversed_presentation_reuses_only_semantic_package

/-- info: 'Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.mismatched_receiver_cannot_supply_constructor_equation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CalibrationEvidenceExamples.mismatched_receiver_cannot_supply_constructor_equation
