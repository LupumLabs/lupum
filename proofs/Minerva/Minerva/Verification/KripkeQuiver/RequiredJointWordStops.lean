import Minerva.Verification.KripkeQuiver.RequiredJointWords
import Minerva.Verification.KripkeQuiver.RecheckStops

/-! Exact recomputed prefixes belong to the same immutable paired certificate.
Standalone prefix returns are separate from a stopped full-word call. No native
schedule, rollback, domain absence, atomicity or lifecycle claim follows. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointWordStops

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open CacheUniformity (cachedOccurrence cachedOccurrence_eq_some_iff)
open RequiredJointWords (Trace build)
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)

variable {ML SL ErrL MR SR ErrR E IL IR J QL QR B : Type}
  {VL AL VR AR CAPL CAPR : Std.Usize}

section Producer

variable (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
  (projectLeft : SL → QL) (projectRight : SR → QR)
  (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
  (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
  [DecidableEq IL] [DecidableEq IR] [DecidableEq J]

private theorem trace_take {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints)
    (count : Nat) (within : count ≤ joints.length) :
    ∃ leftMid rightMid,
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        count leftSource rightSource (leftWord.take count) leftMid
        (rightWord.take count) rightMid (joints.take count) := by
  induction trace generalizing count with
  | stop leftRead rightRead _ =>
      have zero : count = 0 := Nat.le_zero.mp within
      subst count
      exact ⟨_, _, .stop leftRead rightRead (Or.inl rfl)⟩
  | step leftRead rightRead head selected leftIncidenceRead leftRow leftCache leftKey
      rightIncidenceRead rightRow rightCache rightKey communicates jointKey _ ih =>
      cases count with
      | zero => exact ⟨_, _, .stop leftRead rightRead (Or.inl rfl)⟩
      | succ count =>
          obtain ⟨leftMid, rightMid, shortTrace⟩ := ih count (Nat.le_of_succ_le_succ within)
          exact ⟨leftMid, rightMid, .step leftRead rightRead head selected leftIncidenceRead leftRow
            leftCache leftKey rightIncidenceRead rightRow rightCache rightKey communicates jointKey shortTrace⟩

/-- Recomputing with a shorter fuel preserves the exact occurrence and joint
prefixes, including their literal numeric midpoint endpoints. -/
theorem build_prefix (fuel leftSource rightSource : Std.Usize)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (built : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints))
    (count : Std.Usize) (within : count.val ≤ joints.length) :
    ∃ (leftPrefix : Slice Std.Usize) (leftMid : Std.Usize)
      (rightPrefix : Slice Std.Usize) (rightMid : Std.Usize),
      build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        count leftSource rightSource = some ((leftPrefix, leftMid), (rightPrefix, rightMid), joints.take count.val) ∧
      leftPrefix.val = leftWord.val.take count.val ∧ rightPrefix.val = rightWord.val.take count.val ∧
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        count.val leftSource rightSource leftPrefix.val leftMid rightPrefix.val rightMid (joints.take count.val) := by
  have fullTrace := RequiredJointWords.build_sound leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  obtain ⟨leftMid, rightMid, prefixTrace⟩ := trace_take leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required fullTrace count.val within
  let leftPrefix : Slice Std.Usize := ⟨leftWord.val.take count.val, by
    have bound := leftWord.property
    simp only [List.length_take]
    omega⟩
  let rightPrefix : Slice Std.Usize := ⟨rightWord.val.take count.val, by
    have bound := rightWord.property
    simp only [List.length_take]
    omega⟩
  exact ⟨leftPrefix, leftMid, rightPrefix, rightMid,
    RequiredJointWords.build_complete_of_trace leftView rightView projectLeft projectRight inputLeft inputRight
      commConcrete jointInput required count leftSource rightSource leftPrefix leftMid rightPrefix rightMid
      (joints.take count.val) prefixTrace, rfl, rfl, prefixTrace⟩

private theorem incidence_step {S : Type} {V A : Std.Usize} (quiver : potentia.quiver.Quiv S V A)
    (source index : Std.Usize) (incidence : potentia.quiver.Incidence)
    (read : quiver.arrows.val[index.val]? = some incidence) (row : incidence.source = source) :
    (incidenceSystem quiver.arrows.val).step source index incidence.target := by
  obtain ⟨bound, value⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨bound, by simpa only [value] using row, by simp only [value]⟩

private theorem trace_paths {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints) :
    (incidenceSystem leftView.quiver.arrows.val).Path leftWord leftSource leftLast ∧
      (incidenceSystem rightView.quiver.arrows.val).Path rightWord rightSource rightLast := by
  induction trace with
  | stop => exact ⟨.nil _, .nil _⟩
  | step _ _ _ _ leftRead leftRow _ _ rightRead rightRow _ _ _ _ _ ih =>
      exact ⟨.cons (incidence_step _ _ _ _ leftRead leftRow) ih.1,
        .cons (incidence_step _ _ _ _ rightRead rightRow) ih.2⟩

private theorem cached_rechecked {M S Err : Type} {V A : Std.Usize}
    (MI : kripke.Model M S E Err) (view : View M S E Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (arrow : Std.Usize)
    (start : S) (action : E) (last : S)
    (cacheRead : cachedOccurrence view arrow.val = some (start, action, last)) :
    Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions) arrow action := by
  obtain ⟨incidence, _, _, actionRead, _⟩ := (cachedOccurrence_eq_some_iff view arrow.val start action last).mp cacheRead
  obtain ⟨found, source, target, slot, arrowBound, sourceBound, targetBound,
    incidenceRead, sourceRead, targetRead, slotRead, queried, _, _⟩ :=
    admitted.occurrences arrow action actionRead
  have cacheBound := (List.getElem?_eq_some_iff.mp actionRead).1
  exact ⟨found, source, target, slot, action, arrowBound, sourceBound, targetBound,
    cacheBound, incidenceRead, sourceRead, targetRead, slotRead, actionRead, queried, rfl⟩

private theorem trace_rechecked (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints) :
    ∃ leftActions rightActions,
      List.Forall₂ (Rechecked MILeft leftView.model leftView.quiver leftView.slots
        (alloc.vec.Vec.deref leftView.actions)) leftWord leftActions ∧
      List.Forall₂ (Rechecked MIRight rightView.model rightView.quiver rightView.slots
        (alloc.vec.Vec.deref rightView.actions)) rightWord rightActions := by
  induction trace with
  | stop => exact ⟨[], [], .nil, .nil⟩
  | step _ _ _ _ _ _ leftCache _ _ _ rightCache _ _ _ _ ih =>
      obtain ⟨leftActions, rightActions, leftPairs, rightPairs⟩ := ih
      exact ⟨_ :: leftActions, _ :: rightActions,
        .cons (cached_rechecked MILeft leftView leftInspections leftAdmitted _ _ _ _ leftCache) leftPairs,
        .cons (cached_rechecked MIRight rightView rightInspections rightAdmitted _ _ _ _ rightCache) rightPairs⟩

private theorem pairs_take {X Y : Type} {relation : X → Y → Prop} {xs : List X} {ys : List Y}
    (pairs : List.Forall₂ relation xs ys) (count : Nat) :
    List.Forall₂ relation (xs.take count) (ys.take count) := by
  induction pairs generalizing count with
  | nil => simpa only [List.take_nil] using (List.Forall₂.nil : List.Forall₂ relation [] [])
  | cons head _ ih =>
      cases count with
      | zero => exact .nil
      | succ count => exact .cons head (ih count)

/-- A proposition retaining the computed prefix and actual standalone returns
on the existing generated carriers. It is not a returned prefix of a failed call. -/
def CalibratedPrefix (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (AELeft AERight : core.cmp.Eq E) (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B) (observed : E → B)
    (commReference : B → B → Option B) (count leftSource rightSource : Std.Usize)
    (leftStart : SL) (rightStart : SR) (leftWord rightWord : Slice Std.Usize) (joints : List E) : Prop :=
  ∃ (leftPrefix : Slice Std.Usize) (leftMid : Std.Usize)
    (rightPrefix : Slice Std.Usize) (rightMid : Std.Usize)
    (leftActions rightActions : List E) (leftFinal : SL) (rightFinal : SR)
    (leftExecution : Execution ML SL E ErrL VL AL CAPL) (rightExecution : Execution MR SR E ErrR VR AR CAPR),
    build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      count leftSource rightSource = some ((leftPrefix, leftMid), (rightPrefix, rightMid), joints.take count.val) ∧
    leftPrefix.val = leftWord.val.take count.val ∧ rightPrefix.val = rightWord.val.take count.val ∧
    Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      count.val leftSource rightSource leftPrefix.val leftMid rightPrefix.val rightMid (joints.take count.val) ∧
    kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource leftPrefix = ok (.Ok leftExecution) ∧
    WordWitness MILeft leftView leftSource leftPrefix leftExecution ∧
    leftExecution.actions.val = leftActions ∧ leftExecution.path.target = leftMid ∧
    leftView.quiver.vertices.val[leftMid.val]? = some leftFinal ∧
    kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource rightPrefix = ok (.Ok rightExecution) ∧
    WordWitness MIRight rightView rightSource rightPrefix rightExecution ∧
    rightExecution.actions.val = rightActions ∧ rightExecution.path.target = rightMid ∧
    rightView.quiver.vertices.val[rightMid.val]? = some rightFinal ∧
    leftPrefix.val.length = count.val ∧ rightPrefix.val.length = count.val ∧
    (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
      commConcrete).Path (joints.take count.val) (leftStart, rightStart) (leftFinal, rightFinal) ∧
    (sync referenceLeft referenceRight commReference).Path ((joints.take count.val).map observed)
      (projectLeft leftStart, projectRight rightStart) (projectLeft leftFinal, projectRight rightFinal) ∧
    pairedInvariant invariantLeft invariantRight (leftFinal, rightFinal) ∧
    leftView.quiver.vertices.val[leftSource.val]? = some leftStart ∧
    rightView.quiver.vertices.val[rightSource.val]? = some rightStart

/-- Prefix execution and calibration require comparisons only at the selected
prefix occurrences. A checked demand policy is unnecessary after the build equation. -/
theorem built_prefix_calibrates (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (AELeft AERight : core.cmp.Eq E) (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (fuel leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (built : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints))
    (count : Std.Usize) (within : count.val ≤ joints.length)
    (leftCapacity : count.val ≤ CAPL.val) (rightCapacity : count.val ≤ CAPR.val)
    (leftComparisons : WordComparisons MILeft AELeft leftView.quiver (alloc.vec.Vec.deref leftView.actions)
      (leftWord.val.take count.val))
    (rightComparisons : WordComparisons MIRight AERight rightView.quiver (alloc.vec.Vec.deref rightView.actions)
      (rightWord.val.take count.val))
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B) (observed : E → B)
    (leftEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MILeft leftView.model)
      referenceLeft invariantLeft projectLeft inputLeft observed)
    (rightEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MIRight rightView.model)
      referenceRight invariantRight projectRight inputRight observed)
    (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference) :
    CalibratedPrefix (CAPL := CAPL) (CAPR := CAPR) leftView rightView projectLeft projectRight inputLeft inputRight
      commConcrete jointInput required MILeft MIRight AELeft AERight invariantLeft invariantRight
      referenceLeft referenceRight observed commReference count leftSource rightSource leftStart rightStart
      leftWord rightWord joints := by
  obtain ⟨leftPrefix, leftMid, rightPrefix, rightMid, prefixBuilt, leftEq, rightEq, _⟩ :=
    build_prefix leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built count within
  have prefixLeftCapacity : leftPrefix.val.length ≤ CAPL.val := by
    rw [leftEq, List.length_take]
    omega
  have prefixRightCapacity : rightPrefix.val.length ≤ CAPR.val := by
    rw [rightEq, List.length_take]
    omega
  obtain ⟨leftActions, rightActions, leftFinal, rightFinal, leftExecution, rightExecution,
    prefixTrace, leftReturned, leftWitness, leftActionsEq, leftEndpoint, leftFinalRead,
    rightReturned, rightWitness, rightActionsEq, rightEndpoint, rightFinalRead,
    lengths, jointLength, _, _, jointPath⟩ := RequiredJointWords.built_interpreters_complete
      leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      MILeft MIRight AELeft AERight leftInspections rightInspections leftAdmitted rightAdmitted
      count leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
      leftPrefix leftMid rightPrefix rightMid (joints.take count.val) prefixBuilt prefixLeftCapacity prefixRightCapacity
      (by simpa only [leftEq] using leftComparisons) (by simpa only [rightEq] using rightComparisons)
  have leftLength : leftPrefix.val.length = count.val := by
    rw [jointLength, List.length_take, Nat.min_eq_left within]
  have rightLength : rightPrefix.val.length = count.val := lengths.symm.trans leftLength
  have calibrated := leftEvidence.sync_path rightEvidence commConcrete commReference compatible jointPath
    ⟨initialLeft, initialRight⟩
  exact ⟨leftPrefix, leftMid, rightPrefix, rightMid, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, prefixBuilt, leftEq, rightEq, prefixTrace,
    leftReturned, leftWitness, leftActionsEq, leftEndpoint, leftFinalRead,
    rightReturned, rightWitness, rightActionsEq, rightEndpoint, rightFinalRead,
    leftLength, rightLength, jointPath, by simpa only [pairedProject] using calibrated.1,
    calibrated.2, leftSourceRead, rightSourceRead⟩

/-- The exact full-left stop retains its outcome channel and numeric arrow.
The count is a word position; arrowAt identifies the reported occurrence.
The common prefix is certified by separate actual calls, with no suffix readiness. -/
theorem built_left_action_stop_calibrates_prefix
    (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (AELeft AERight : core.cmp.Eq E) (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (fuel leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (built : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints))
    (count : Std.Usize) (before : count.val < joints.length)
    (leftCapacity : leftWord.val.length ≤ CAPL.val) (rightCapacity : count.val ≤ CAPR.val)
    (leftComparisons : WordComparisons MILeft AELeft leftView.quiver (alloc.vec.Vec.deref leftView.actions)
      (leftWord.val.take count.val))
    (rightComparisons : WordComparisons MIRight AERight rightView.quiver (alloc.vec.Vec.deref rightView.actions)
      (rightWord.val.take count.val))
    (arrow : Std.Usize) (arrowAt : leftWord.val[count.val]? = some arrow) (outcome : Result Bool)
    (stopping : ActionComparisonAt MILeft AELeft leftView.model leftView.quiver leftView.slots
      (alloc.vec.Vec.deref leftView.actions) arrow outcome)
    (denied : outcome ≠ ok true)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B) (observed : E → B)
    (leftEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MILeft leftView.model)
      referenceLeft invariantLeft projectLeft inputLeft observed)
    (rightEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MIRight rightView.model)
      referenceRight invariantRight projectRight inputRight observed)
    (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference) :
    kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource leftWord =
      actionComparisonStop (.Recheck (.ChangedOccurrence arrow)) outcome denied ∧
      CalibratedPrefix (CAPL := CAPL) (CAPR := CAPR) leftView rightView projectLeft projectRight inputLeft inputRight
        commConcrete jointInput required MILeft MIRight AELeft AERight invariantLeft invariantRight
        referenceLeft referenceRight observed commReference count leftSource rightSource leftStart rightStart
        leftWord rightWord joints := by
  have fullTrace := RequiredJointWords.build_sound leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  have paths := trace_paths leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required fullTrace
  obtain ⟨leftActions, rightActions, leftPairs, rightPairs⟩ := trace_rechecked
    leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
    MILeft MIRight leftInspections rightInspections leftAdmitted rightAdmitted fullTrace
  have sourceBound : leftSource.val < VL.val := by
    simpa only [leftView.quiver.vertices.property] using (List.getElem?_eq_some_iff.mp leftSourceRead).1
  have stopped := interpret_word_action_stop MILeft AELeft leftView leftSource leftLast leftWord
    count.val arrow (leftActions.take count.val) outcome sourceBound leftCapacity paths.1 arrowAt
    (pairs_take leftPairs count.val) leftComparisons stopping denied
  have bounds := RequiredJointWords.build_bounds leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  have leftPrefixCapacity : count.val ≤ CAPL.val := by omega
  exact ⟨stopped, built_prefix_calibrates leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required MILeft MIRight AELeft AERight leftInspections rightInspections
    leftAdmitted rightAdmitted fuel leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
    leftWord leftLast rightWord rightLast joints built count (Nat.le_of_lt before)
    leftPrefixCapacity rightCapacity leftComparisons rightComparisons invariantLeft invariantRight initialLeft initialRight
    referenceLeft referenceRight observed leftEvidence rightEvidence commReference compatible⟩

/-- The exact full-right stop retains its outcome channel and numeric arrow.
The count is a word position; arrowAt identifies the reported occurrence.
The common prefix is certified by separate actual calls, with no suffix readiness. -/
theorem built_right_action_stop_calibrates_prefix
    (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (AELeft AERight : core.cmp.Eq E) (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (fuel leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (built : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints))
    (count : Std.Usize) (before : count.val < joints.length)
    (rightCapacity : rightWord.val.length ≤ CAPR.val) (leftCapacity : count.val ≤ CAPL.val)
    (leftComparisons : WordComparisons MILeft AELeft leftView.quiver (alloc.vec.Vec.deref leftView.actions)
      (leftWord.val.take count.val))
    (rightComparisons : WordComparisons MIRight AERight rightView.quiver (alloc.vec.Vec.deref rightView.actions)
      (rightWord.val.take count.val))
    (arrow : Std.Usize) (arrowAt : rightWord.val[count.val]? = some arrow) (outcome : Result Bool)
    (stopping : ActionComparisonAt MIRight AERight rightView.model rightView.quiver rightView.slots
      (alloc.vec.Vec.deref rightView.actions) arrow outcome)
    (denied : outcome ≠ ok true)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B) (observed : E → B)
    (leftEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MILeft leftView.model)
      referenceLeft invariantLeft projectLeft inputLeft observed)
    (rightEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MIRight rightView.model)
      referenceRight invariantRight projectRight inputRight observed)
    (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference) :
    kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource rightWord =
      actionComparisonStop (.Recheck (.ChangedOccurrence arrow)) outcome denied ∧
      CalibratedPrefix (CAPL := CAPL) (CAPR := CAPR) leftView rightView projectLeft projectRight inputLeft inputRight
        commConcrete jointInput required MILeft MIRight AELeft AERight invariantLeft invariantRight
        referenceLeft referenceRight observed commReference count leftSource rightSource leftStart rightStart
        leftWord rightWord joints := by
  have fullTrace := RequiredJointWords.build_sound leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  have paths := trace_paths leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required fullTrace
  obtain ⟨leftActions, rightActions, leftPairs, rightPairs⟩ := trace_rechecked
    leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
    MILeft MIRight leftInspections rightInspections leftAdmitted rightAdmitted fullTrace
  have sourceBound : rightSource.val < VR.val := by
    simpa only [rightView.quiver.vertices.property] using (List.getElem?_eq_some_iff.mp rightSourceRead).1
  have stopped := interpret_word_action_stop MIRight AERight rightView rightSource rightLast rightWord
    count.val arrow (rightActions.take count.val) outcome sourceBound rightCapacity paths.2 arrowAt
    (pairs_take rightPairs count.val) rightComparisons stopping denied
  have bounds := RequiredJointWords.build_bounds leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  have rightPrefixCapacity : count.val ≤ CAPR.val := by omega
  exact ⟨stopped, built_prefix_calibrates leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required MILeft MIRight AELeft AERight leftInspections rightInspections
    leftAdmitted rightAdmitted fuel leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
    leftWord leftLast rightWord rightLast joints built count (Nat.le_of_lt before)
    leftCapacity rightPrefixCapacity leftComparisons rightComparisons invariantLeft invariantRight initialLeft initialRight
    referenceLeft referenceRight observed leftEvidence rightEvidence commReference compatible⟩

end Producer

end Minerva.Verification.KripkeQuiver.RequiredJointWordStops

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStops.build_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStops.build_prefix

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStops.CalibratedPrefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStops.CalibratedPrefix

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStops.built_prefix_calibrates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStops.built_prefix_calibrates

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStops.built_left_action_stop_calibrates_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStops.built_left_action_stop_calibrates_prefix

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStops.built_right_action_stop_calibrates_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStops.built_right_action_stop_calibrates_prefix
