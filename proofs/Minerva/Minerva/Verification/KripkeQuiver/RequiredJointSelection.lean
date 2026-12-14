import Minerva.Verification.KripkeQuiver.RequiredInputSelection

/-! Compatible occurrence pairs are computed by refining the existing unary
current-row selector. The result belongs to the declared cartesian snapshot
product. It establishes no native rendezvous, atomicity, persistence or desired
outcome; `none` excludes readable compatible stored pairs, not a global input
domain. The scans are finite, with list-backed reads, repeated right scans and
unconstrained cost for the supplied pure communication function. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointSelection

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open CacheUniformity (cachedOccurrence)
open RequiredInputSelection (singletonWord)
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)

variable {ML SL ErrL MR SR ErrR E IL IR J QL QR B : Type}
  {VL AL VR AR CAPL CAPR : Std.Usize}

private def accepts (commConcrete : E → E → Option E) (jointInput : E → J)
    (jointKey : J) [DecidableEq J] (left right : E) : Bool :=
  match commConcrete left right with
  | none => false
  | some joint => decide (jointInput joint = jointKey)

private theorem accepts_iff (commConcrete : E → E → Option E) (jointInput : E → J)
    (jointKey : J) [DecidableEq J] (left right : E) :
    accepts commConcrete jointInput jointKey left right = true ↔
      ∃ joint, commConcrete left right = some joint ∧ jointInput joint = jointKey := by
  cases communicates : commConcrete left right <;> simp [accepts, communicates]

private def rightInput (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (jointKey : J) [DecidableEq J] (left right : E) : IR × Bool :=
  (inputRight right, accepts commConcrete jointInput jointKey left right)

private def rightSelect (rightView : View MR SR E ErrR VR AR) (rightSource : Std.Usize)
    (inputRight : E → IR) (rightKey : IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (jointKey : J) [DecidableEq IR] [DecidableEq J] (left : E) :
    Option Std.Usize :=
  RequiredInputSelection.select rightView rightSource
    (rightInput inputRight commConcrete jointInput jointKey left) (rightKey, true)

private def leftInput (rightView : View MR SR E ErrR VR AR) (rightSource : Std.Usize)
    (inputLeft : E → IL) (inputRight : E → IR) (rightKey : IR)
    (commConcrete : E → E → Option E) (jointInput : E → J) (jointKey : J)
    [DecidableEq IR] [DecidableEq J] (left : E) : IL × Bool :=
  (inputLeft left, (rightSelect rightView rightSource inputRight rightKey
    commConcrete jointInput jointKey left).isSome)

private def leftSelect (leftView : View ML SL E ErrL VL AL)
    (rightView : View MR SR E ErrR VR AR) (leftSource rightSource : Std.Usize)
    (inputLeft : E → IL) (inputRight : E → IR) (leftKey : IL) (rightKey : IR)
    (commConcrete : E → E → Option E) (jointInput : E → J) (jointKey : J)
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J] : Option Std.Usize :=
  RequiredInputSelection.select leftView leftSource
    (leftInput rightView rightSource inputLeft inputRight rightKey commConcrete jointInput jointKey)
    (leftKey, true)

/-- First choose the earliest left occurrence with a matching right partner,
then the earliest compatible right occurrence. All final reads and the actual
communication result remain optional and are checked without defaults. -/
def select (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (leftSource rightSource : Std.Usize) (inputLeft : E → IL) (inputRight : E → IR)
    (leftKey : IL) (rightKey : IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (jointKey : J) [DecidableEq IL] [DecidableEq IR] [DecidableEq J] :
    Option (Std.Usize × Std.Usize × E) :=
  (leftSelect leftView rightView leftSource rightSource inputLeft inputRight
    leftKey rightKey commConcrete jointInput jointKey).bind fun left =>
  (cachedOccurrence leftView left.val).bind fun leftOccurrence =>
  (rightSelect rightView rightSource inputRight rightKey commConcrete jointInput
    jointKey leftOccurrence.2.1).bind fun right =>
  (cachedOccurrence rightView right.val).bind fun rightOccurrence =>
  (commConcrete leftOccurrence.2.1 rightOccurrence.2.1).bind fun joint =>
  if jointInput joint = jointKey then some (left, right, joint) else none

private theorem unary_complete (view : View ML SL E ErrL VL AL) (source : Std.Usize)
    (input : E → IL) (key : IL) [DecidableEq IL] (index : Std.Usize)
    (incidence : potentia.quiver.Incidence) (occurrence : SL × E × SL)
    (incidenceRead : view.quiver.arrows.val[index.val]? = some incidence)
    (occurrenceRead : cachedOccurrence view index.val = some occurrence)
    (sameSource : incidence.source = source) (sameKey : input occurrence.2.1 = key) :
    ∃ selected, RequiredInputSelection.select view source input key = some selected := by
  cases selectedEq : RequiredInputSelection.select view source input key with
  | none =>
      exact False.elim ((RequiredInputSelection.select_none_iff view source input key).mp selectedEq
        ⟨index.val, incidence, occurrence, (List.getElem?_eq_some_iff.mp incidenceRead).1,
          incidenceRead, occurrenceRead, sameSource, sameKey⟩)
  | some selected => exact ⟨selected, rfl⟩

section Selection

variable (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
  (leftSource rightSource : Std.Usize) (inputLeft : E → IL) (inputRight : E → IR)
  (leftKey : IL) (rightKey : IR) (commConcrete : E → E → Option E)
  (jointInput : E → J) (jointKey : J) [DecidableEq IL] [DecidableEq IR] [DecidableEq J]

private theorem select_reads (selectedLeft selectedRight : Std.Usize) (joint : E)
    (selectedEq : select leftView rightView leftSource rightSource inputLeft inputRight
      leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint)) :
    ∃ leftOccurrence rightOccurrence,
      leftSelect leftView rightView leftSource rightSource inputLeft inputRight
        leftKey rightKey commConcrete jointInput jointKey = some selectedLeft ∧
      cachedOccurrence leftView selectedLeft.val = some leftOccurrence ∧
      rightSelect rightView rightSource inputRight rightKey commConcrete jointInput jointKey
        leftOccurrence.2.1 = some selectedRight ∧
      cachedOccurrence rightView selectedRight.val = some rightOccurrence ∧
      commConcrete leftOccurrence.2.1 rightOccurrence.2.1 = some joint ∧
      jointInput joint = jointKey := by
  simp only [select, Option.bind_eq_some_iff] at selectedEq
  obtain ⟨left, leftSelected, leftOccurrence, leftRead, right, rightSelected,
    rightOccurrence, rightRead, foundJoint, communicates, returned⟩ := selectedEq
  by_cases sameKey : jointInput foundJoint = jointKey
  · simp only [if_pos sameKey, Option.some.injEq, Prod.mk.injEq] at returned
    rcases returned with ⟨rfl, rfl, rfl⟩
    exact ⟨leftOccurrence, rightOccurrence, leftSelected, leftRead, rightSelected,
      rightRead, communicates, sameKey⟩
  · simp only [if_neg sameKey, reduceCtorEq] at returned

/-- Both selected occurrences are bounded, readable, and in the literal supplied
rows. Their original keys and exact communication result are retained. -/
theorem select_sound (selectedLeft selectedRight : Std.Usize) (joint : E)
    (selectedEq : select leftView rightView leftSource rightSource inputLeft inputRight
      leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint)) :
    selectedLeft.val < AL.val ∧ selectedRight.val < AR.val ∧
      ∃ leftIncidence leftOccurrence rightIncidence rightOccurrence,
        leftView.quiver.arrows.val[selectedLeft.val]? = some leftIncidence ∧
        cachedOccurrence leftView selectedLeft.val = some leftOccurrence ∧
        leftIncidence.source = leftSource ∧ inputLeft leftOccurrence.2.1 = leftKey ∧
        rightView.quiver.arrows.val[selectedRight.val]? = some rightIncidence ∧
        cachedOccurrence rightView selectedRight.val = some rightOccurrence ∧
        rightIncidence.source = rightSource ∧ inputRight rightOccurrence.2.1 = rightKey ∧
        commConcrete leftOccurrence.2.1 rightOccurrence.2.1 = some joint ∧
        jointInput joint = jointKey := by
  obtain ⟨leftOccurrence, rightOccurrence, leftSelected, leftRead, rightSelected,
    rightRead, communicates, sameJointKey⟩ := select_reads leftView rightView leftSource rightSource
      inputLeft inputRight leftKey rightKey commConcrete jointInput jointKey
      selectedLeft selectedRight joint selectedEq
  obtain ⟨leftBound, leftIncidence, foundLeft, leftIncidenceRead, foundLeftRead,
    leftRow, leftKeyEq⟩ := RequiredInputSelection.select_sound leftView leftSource
      (leftInput rightView rightSource inputLeft inputRight rightKey commConcrete jointInput jointKey)
      (leftKey, true) selectedLeft leftSelected
  have sameLeft : foundLeft = leftOccurrence := Option.some.inj (foundLeftRead.symm.trans leftRead)
  subst foundLeft
  obtain ⟨rightBound, rightIncidence, foundRight, rightIncidenceRead, foundRightRead,
    rightRow, rightKeyEq⟩ := RequiredInputSelection.select_sound rightView rightSource
      (rightInput inputRight commConcrete jointInput jointKey leftOccurrence.2.1)
      (rightKey, true) selectedRight rightSelected
  have sameRight : foundRight = rightOccurrence := Option.some.inj (foundRightRead.symm.trans rightRead)
  subst foundRight
  exact ⟨leftBound, rightBound, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
    leftIncidenceRead, leftRead, leftRow, congrArg Prod.fst leftKeyEq,
    rightIncidenceRead, rightRead, rightRow, congrArg Prod.fst rightKeyEq, communicates, sameJointKey⟩

private theorem right_complete (index : Std.Usize) (incidence : potentia.quiver.Incidence)
    (occurrence : SR × E × SR) (left joint : E)
    (incidenceRead : rightView.quiver.arrows.val[index.val]? = some incidence)
    (occurrenceRead : cachedOccurrence rightView index.val = some occurrence)
    (sameSource : incidence.source = rightSource) (sameKey : inputRight occurrence.2.1 = rightKey)
    (communicates : commConcrete left occurrence.2.1 = some joint)
    (sameJointKey : jointInput joint = jointKey) :
    ∃ selected, rightSelect rightView rightSource inputRight rightKey commConcrete jointInput
      jointKey left = some selected := by
  apply unary_complete rightView rightSource
    (rightInput inputRight commConcrete jointInput jointKey left) (rightKey, true)
    index incidence occurrence incidenceRead occurrenceRead sameSource
  exact Prod.ext sameKey ((accepts_iff commConcrete jointInput jointKey left occurrence.2.1).mpr
    ⟨joint, communicates, sameJointKey⟩)

private theorem return_of_left (selectedLeft : Std.Usize)
    (leftSelected : leftSelect leftView rightView leftSource rightSource inputLeft inputRight
      leftKey rightKey commConcrete jointInput jointKey = some selectedLeft) :
    ∃ selectedRight joint,
      select leftView rightView leftSource rightSource inputLeft inputRight leftKey rightKey
        commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint) := by
  obtain ⟨_, _, leftOccurrence, _, leftRead, _, keyEq⟩ :=
    RequiredInputSelection.select_sound leftView leftSource
      (leftInput rightView rightSource inputLeft inputRight rightKey commConcrete jointInput jointKey)
      (leftKey, true) selectedLeft leftSelected
  have rightExists : (rightSelect rightView rightSource inputRight rightKey commConcrete jointInput
      jointKey leftOccurrence.2.1).isSome = true := congrArg Prod.snd keyEq
  cases rightSelected : rightSelect rightView rightSource inputRight rightKey commConcrete
      jointInput jointKey leftOccurrence.2.1 with
  | none => simp only [rightSelected, Option.isSome_none, Bool.false_eq_true] at rightExists
  | some selectedRight =>
      obtain ⟨_, _, rightOccurrence, _, rightRead, _, keyEq⟩ :=
        RequiredInputSelection.select_sound rightView rightSource
          (rightInput inputRight commConcrete jointInput jointKey leftOccurrence.2.1)
          (rightKey, true) selectedRight rightSelected
      obtain ⟨joint, communicates, sameJointKey⟩ :=
        (accepts_iff commConcrete jointInput jointKey leftOccurrence.2.1 rightOccurrence.2.1).mp
          (congrArg Prod.snd keyEq)
      exact ⟨selectedRight, joint, by
        simp only [select, leftSelected, leftRead, rightSelected, rightRead, communicates,
          Option.bind_some, if_pos sameJointKey]⟩

/-- Any readable compatible pair makes the refined scan return a pair. The two
independent unary first matches need not communicate. -/
theorem select_complete (left right : Std.Usize)
    (leftIncidence : potentia.quiver.Incidence) (leftOccurrence : SL × E × SL)
    (rightIncidence : potentia.quiver.Incidence) (rightOccurrence : SR × E × SR) (joint : E)
    (leftIncidenceRead : leftView.quiver.arrows.val[left.val]? = some leftIncidence)
    (leftRead : cachedOccurrence leftView left.val = some leftOccurrence)
    (leftRow : leftIncidence.source = leftSource) (leftKeyEq : inputLeft leftOccurrence.2.1 = leftKey)
    (rightIncidenceRead : rightView.quiver.arrows.val[right.val]? = some rightIncidence)
    (rightRead : cachedOccurrence rightView right.val = some rightOccurrence)
    (rightRow : rightIncidence.source = rightSource) (rightKeyEq : inputRight rightOccurrence.2.1 = rightKey)
    (communicates : commConcrete leftOccurrence.2.1 rightOccurrence.2.1 = some joint)
    (sameJointKey : jointInput joint = jointKey) :
    ∃ selectedLeft selectedRight selectedJoint,
      select leftView rightView leftSource rightSource inputLeft inputRight leftKey rightKey
        commConcrete jointInput jointKey = some (selectedLeft, selectedRight, selectedJoint) := by
  obtain ⟨rightSelected, rightSelectedEq⟩ := right_complete rightView rightSource inputRight rightKey
    commConcrete jointInput jointKey right rightIncidence rightOccurrence leftOccurrence.2.1 joint
    rightIncidenceRead rightRead rightRow rightKeyEq communicates sameJointKey
  obtain ⟨leftSelected, leftSelectedEq⟩ := unary_complete leftView leftSource
    (leftInput rightView rightSource inputLeft inputRight rightKey commConcrete jointInput jointKey)
    (leftKey, true) left leftIncidence leftOccurrence leftIncidenceRead leftRead leftRow
    (Prod.ext leftKeyEq (by simp only [leftInput, rightSelectedEq, Option.isSome_some]))
  obtain ⟨rightSelected, jointSelected, selectedEq⟩ := return_of_left leftView rightView
    leftSource rightSource inputLeft inputRight leftKey rightKey commConcrete jointInput jointKey
    leftSelected leftSelectedEq
  exact ⟨leftSelected, rightSelected, jointSelected, selectedEq⟩

/-- `none` means precisely that these stored numeric rows have no readable
operand pair communicating to the requested joint key. -/
theorem select_none_iff :
    select leftView rightView leftSource rightSource inputLeft inputRight leftKey rightKey
      commConcrete jointInput jointKey = none ↔
      ¬ ∃ (left right : Std.Usize) (leftIncidence : potentia.quiver.Incidence)
        (leftOccurrence : SL × E × SL) (rightIncidence : potentia.quiver.Incidence)
        (rightOccurrence : SR × E × SR) (joint : E),
        leftView.quiver.arrows.val[left.val]? = some leftIncidence ∧
        cachedOccurrence leftView left.val = some leftOccurrence ∧
        leftIncidence.source = leftSource ∧ inputLeft leftOccurrence.2.1 = leftKey ∧
        rightView.quiver.arrows.val[right.val]? = some rightIncidence ∧
        cachedOccurrence rightView right.val = some rightOccurrence ∧
        rightIncidence.source = rightSource ∧ inputRight rightOccurrence.2.1 = rightKey ∧
        commConcrete leftOccurrence.2.1 rightOccurrence.2.1 = some joint ∧
        jointInput joint = jointKey := by
  constructor
  · rintro absent ⟨left, right, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
      joint, leftIncidenceRead, leftRead, leftRow, leftKeyEq, rightIncidenceRead, rightRead,
      rightRow, rightKeyEq, communicates, sameJointKey⟩
    obtain ⟨selectedLeft, selectedRight, selectedJoint, selectedEq⟩ := select_complete leftView rightView
      leftSource rightSource inputLeft inputRight leftKey rightKey commConcrete jointInput jointKey
      left right leftIncidence leftOccurrence rightIncidence rightOccurrence joint
      leftIncidenceRead leftRead leftRow leftKeyEq rightIncidenceRead rightRead rightRow rightKeyEq
      communicates sameJointKey
    rw [absent] at selectedEq
    cases selectedEq
  · intro absent
    cases selectedEq : select leftView rightView leftSource rightSource inputLeft inputRight
        leftKey rightKey commConcrete jointInput jointKey with
    | none => rfl
    | some pair =>
        rcases pair with ⟨selectedLeft, selectedRight, joint⟩
        obtain ⟨_, _, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
          leftIncidenceRead, leftRead, leftRow, leftKeyEq, rightIncidenceRead, rightRead,
          rightRow, rightKeyEq, communicates, sameJointKey⟩ := select_sound leftView rightView
            leftSource rightSource inputLeft inputRight leftKey rightKey commConcrete jointInput jointKey
            selectedLeft selectedRight joint selectedEq
        exact False.elim (absent ⟨selectedLeft, selectedRight, leftIncidence, leftOccurrence,
          rightIncidence, rightOccurrence, joint, leftIncidenceRead, leftRead, leftRow, leftKeyEq,
          rightIncidenceRead, rightRead, rightRow, rightKeyEq, communicates, sameJointKey⟩)

/-- The returned pair is lexicographically first among readable compatible
pairs. Numeric occurrence order and repeated cached actions remain distinct. -/
theorem select_minimal (selectedLeft selectedRight : Std.Usize) (selectedJoint : E)
    (selectedEq : select leftView rightView leftSource rightSource inputLeft inputRight
      leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, selectedJoint))
    (left right : Std.Usize) (leftIncidence : potentia.quiver.Incidence) (leftOccurrence : SL × E × SL)
    (rightIncidence : potentia.quiver.Incidence) (rightOccurrence : SR × E × SR) (joint : E)
    (leftIncidenceRead : leftView.quiver.arrows.val[left.val]? = some leftIncidence)
    (leftRead : cachedOccurrence leftView left.val = some leftOccurrence)
    (leftRow : leftIncidence.source = leftSource) (leftKeyEq : inputLeft leftOccurrence.2.1 = leftKey)
    (rightIncidenceRead : rightView.quiver.arrows.val[right.val]? = some rightIncidence)
    (rightRead : cachedOccurrence rightView right.val = some rightOccurrence)
    (rightRow : rightIncidence.source = rightSource) (rightKeyEq : inputRight rightOccurrence.2.1 = rightKey)
    (communicates : commConcrete leftOccurrence.2.1 rightOccurrence.2.1 = some joint)
    (sameJointKey : jointInput joint = jointKey) :
    selectedLeft.val < left.val ∨ selectedLeft = left ∧ selectedRight.val ≤ right.val := by
  obtain ⟨selectedLeftOccurrence, _, leftSelected, selectedLeftRead, rightSelected, _, _, _⟩ :=
    select_reads leftView rightView leftSource rightSource inputLeft inputRight leftKey rightKey
      commConcrete jointInput jointKey selectedLeft selectedRight selectedJoint selectedEq
  obtain ⟨rightPartner, rightPartnerEq⟩ := right_complete rightView rightSource inputRight rightKey
    commConcrete jointInput jointKey right rightIncidence rightOccurrence leftOccurrence.2.1 joint
    rightIncidenceRead rightRead rightRow rightKeyEq communicates sameJointKey
  have leftLe : selectedLeft.val ≤ left.val := RequiredInputSelection.select_le_of_match
    leftView leftSource
    (leftInput rightView rightSource inputLeft inputRight rightKey commConcrete jointInput jointKey)
    (leftKey, true) selectedLeft leftSelected left.val leftIncidence leftOccurrence
    (List.getElem?_eq_some_iff.mp leftIncidenceRead).1 leftIncidenceRead leftRead leftRow
    (Prod.ext leftKeyEq (by simp only [leftInput, rightPartnerEq, Option.isSome_some]))
  by_cases sameLeft : selectedLeft = left
  · refine Or.inr ⟨sameLeft, ?_⟩
    have sameRead : cachedOccurrence leftView left.val = some selectedLeftOccurrence := by
      simpa only [sameLeft] using selectedLeftRead
    have sameOccurrence : selectedLeftOccurrence = leftOccurrence :=
      Option.some.inj (sameRead.symm.trans leftRead)
    rw [sameOccurrence] at rightSelected
    exact RequiredInputSelection.select_le_of_match rightView rightSource
      (rightInput inputRight commConcrete jointInput jointKey leftOccurrence.2.1)
      (rightKey, true) selectedRight rightSelected right.val rightIncidence rightOccurrence
      (List.getElem?_eq_some_iff.mp rightIncidenceRead).1 rightIncidenceRead rightRead rightRow
      (Prod.ext rightKeyEq ((accepts_iff commConcrete jointInput jointKey
        leftOccurrence.2.1 rightOccurrence.2.1).mpr ⟨joint, communicates, sameJointKey⟩))
  · exact Or.inl (by
      have distinct : selectedLeft.val ≠ left.val := fun same => sameLeft (UScalar.eq_of_val_eq same)
      omega)

end Selection

/-- Separate admitted snapshots execute the two selected singleton words. The
joint product step is a semantic declaration, not a generated product executor. -/
theorem selected_interpreters_complete (MILeft : kripke.Model ML SL E ErrL)
    (MIRight : kripke.Model MR SR E ErrR) (AELeft AERight : core.cmp.Eq E)
    (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (inputLeft : E → IL) (inputRight : E → IR) (leftKey : IL) (rightKey : IR)
    (commConcrete : E → E → Option E) (jointInput : E → J) (jointKey : J)
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J]
    (selectedLeft selectedRight : Std.Usize) (joint : E)
    (selectedEq : select leftView rightView leftSource rightSource inputLeft inputRight
      leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint))
    (leftCapacity : 1 ≤ CAPL.val) (rightCapacity : 1 ≤ CAPR.val)
    (leftComparisons : WordComparisons MILeft AELeft leftView.quiver
      (alloc.vec.Vec.deref leftView.actions) (singletonWord selectedLeft).val)
    (rightComparisons : WordComparisons MIRight AERight rightView.quiver
      (alloc.vec.Vec.deref rightView.actions) (singletonWord selectedRight).val) :
    ∃ (leftIncidence : potentia.quiver.Incidence) (leftAction : E) (leftTarget : SL)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL)
      (rightIncidence : potentia.quiver.Incidence) (rightAction : E) (rightTarget : SR)
      (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource
        (singletonWord selectedLeft) = ok (.Ok leftExecution) ∧
      WordWitness MILeft leftView leftSource (singletonWord selectedLeft) leftExecution ∧
      leftExecution.actions.val = [leftAction] ∧
      leftView.quiver.arrows.val[selectedLeft.val]? = some leftIncidence ∧
      leftIncidence.source = leftSource ∧ leftExecution.path.target = leftIncidence.target ∧
      leftView.quiver.vertices.val[leftExecution.path.target.val]? = some leftTarget ∧
      cachedOccurrence leftView selectedLeft.val = some (leftStart, leftAction, leftTarget) ∧
      inputLeft leftAction = leftKey ∧
      (Kripke.enumerated MILeft leftView.model).step leftStart leftAction leftTarget ∧
      kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource
        (singletonWord selectedRight) = ok (.Ok rightExecution) ∧
      WordWitness MIRight rightView rightSource (singletonWord selectedRight) rightExecution ∧
      rightExecution.actions.val = [rightAction] ∧
      rightView.quiver.arrows.val[selectedRight.val]? = some rightIncidence ∧
      rightIncidence.source = rightSource ∧ rightExecution.path.target = rightIncidence.target ∧
      rightView.quiver.vertices.val[rightExecution.path.target.val]? = some rightTarget ∧
      cachedOccurrence rightView selectedRight.val = some (rightStart, rightAction, rightTarget) ∧
      inputRight rightAction = rightKey ∧
      (Kripke.enumerated MIRight rightView.model).step rightStart rightAction rightTarget ∧
      commConcrete leftAction rightAction = some joint ∧ jointInput joint = jointKey ∧
      (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
        commConcrete).step (leftStart, rightStart) joint (leftTarget, rightTarget) := by
  obtain ⟨leftOccurrence, rightOccurrence, leftSelected, leftRead, rightSelected,
    rightRead, communicates, sameJointKey⟩ := select_reads leftView rightView leftSource rightSource
      inputLeft inputRight leftKey rightKey commConcrete jointInput jointKey
      selectedLeft selectedRight joint selectedEq
  obtain ⟨leftIncidence, leftAction, leftTarget, leftExecution, leftReturned, leftWitness,
    leftActions, leftIncidenceRead, leftRow, leftEndpoint, leftTargetRead, leftCacheRead,
    leftRefinedKey, leftLegal⟩ := RequiredInputSelection.selected_interpret_word_complete
      MILeft AELeft leftView leftInspections leftAdmitted leftSource leftStart leftSourceRead
      (leftInput rightView rightSource inputLeft inputRight rightKey commConcrete jointInput jointKey)
      (leftKey, true) selectedLeft leftSelected leftCapacity leftComparisons
  have sameLeft : leftOccurrence = (leftStart, leftAction, leftTarget) :=
    Option.some.inj (leftRead.symm.trans leftCacheRead)
  rw [sameLeft] at rightSelected communicates
  obtain ⟨rightIncidence, rightAction, rightTarget, rightExecution, rightReturned, rightWitness,
    rightActions, rightIncidenceRead, rightRow, rightEndpoint, rightTargetRead, rightCacheRead,
    rightRefinedKey, rightLegal⟩ := RequiredInputSelection.selected_interpret_word_complete
      MIRight AERight rightView rightInspections rightAdmitted rightSource rightStart rightSourceRead
      (rightInput inputRight commConcrete jointInput jointKey leftAction)
      (rightKey, true) selectedRight rightSelected rightCapacity rightComparisons
  have sameRight : rightOccurrence = (rightStart, rightAction, rightTarget) :=
    Option.some.inj (rightRead.symm.trans rightCacheRead)
  rw [sameRight] at communicates
  exact ⟨leftIncidence, leftAction, leftTarget, leftExecution, rightIncidence, rightAction,
    rightTarget, rightExecution, leftReturned, leftWitness, leftActions, leftIncidenceRead,
    leftRow, leftEndpoint, leftTargetRead, leftCacheRead, congrArg Prod.fst leftRefinedKey,
    leftLegal, rightReturned, rightWitness, rightActions, rightIncidenceRead, rightRow,
    rightEndpoint, rightTargetRead, rightCacheRead, congrArg Prod.fst rightRefinedKey,
    rightLegal, communicates, sameJointKey, Or.inr (Or.inr
      ⟨leftAction, rightAction, communicates, leftLegal, rightLegal⟩)⟩

/-- Supplied component evidence transports this exact declared joint step and
closes the paired invariant. No product evidence or product uniformity is needed. -/
theorem selected_calibration (MILeft : kripke.Model ML SL E ErrL)
    (MIRight : kripke.Model MR SR E ErrR) (AELeft AERight : core.cmp.Eq E)
    (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (inputLeft : E → IL) (inputRight : E → IR) (leftKey : IL) (rightKey : IR)
    (commConcrete : E → E → Option E) (jointInput : E → J) (jointKey : J)
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J]
    (selectedLeft selectedRight : Std.Usize) (joint : E)
    (selectedEq : select leftView rightView leftSource rightSource inputLeft inputRight
      leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint))
    (leftCapacity : 1 ≤ CAPL.val) (rightCapacity : 1 ≤ CAPR.val)
    (leftComparisons : WordComparisons MILeft AELeft leftView.quiver
      (alloc.vec.Vec.deref leftView.actions) (singletonWord selectedLeft).val)
    (rightComparisons : WordComparisons MIRight AERight rightView.quiver
      (alloc.vec.Vec.deref rightView.actions) (singletonWord selectedRight).val)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR) (observed : E → B)
    (leftEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MILeft leftView.model)
      referenceLeft invariantLeft projectLeft inputLeft observed)
    (rightEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MIRight rightView.model)
      referenceRight invariantRight projectRight inputRight observed)
    (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart) :
    ∃ (leftIncidence : potentia.quiver.Incidence) (leftAction : E) (leftTarget : SL)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL)
      (rightIncidence : potentia.quiver.Incidence) (rightAction : E) (rightTarget : SR)
      (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource
        (singletonWord selectedLeft) = ok (.Ok leftExecution) ∧
      WordWitness MILeft leftView leftSource (singletonWord selectedLeft) leftExecution ∧
      leftExecution.actions.val = [leftAction] ∧
      leftView.quiver.arrows.val[selectedLeft.val]? = some leftIncidence ∧
      leftIncidence.source = leftSource ∧ leftExecution.path.target = leftIncidence.target ∧
      leftView.quiver.vertices.val[leftExecution.path.target.val]? = some leftTarget ∧
      cachedOccurrence leftView selectedLeft.val = some (leftStart, leftAction, leftTarget) ∧
      inputLeft leftAction = leftKey ∧
      (Kripke.enumerated MILeft leftView.model).step leftStart leftAction leftTarget ∧
      kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource
        (singletonWord selectedRight) = ok (.Ok rightExecution) ∧
      WordWitness MIRight rightView rightSource (singletonWord selectedRight) rightExecution ∧
      rightExecution.actions.val = [rightAction] ∧
      rightView.quiver.arrows.val[selectedRight.val]? = some rightIncidence ∧
      rightIncidence.source = rightSource ∧ rightExecution.path.target = rightIncidence.target ∧
      rightView.quiver.vertices.val[rightExecution.path.target.val]? = some rightTarget ∧
      cachedOccurrence rightView selectedRight.val = some (rightStart, rightAction, rightTarget) ∧
      inputRight rightAction = rightKey ∧
      (Kripke.enumerated MIRight rightView.model).step rightStart rightAction rightTarget ∧
      commConcrete leftAction rightAction = some joint ∧ jointInput joint = jointKey ∧
      (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
        commConcrete).step (leftStart, rightStart) joint (leftTarget, rightTarget) ∧
      (sync referenceLeft referenceRight commReference).step
        (projectLeft leftStart, projectRight rightStart) (observed joint)
        (projectLeft leftTarget, projectRight rightTarget) ∧
      pairedInvariant invariantLeft invariantRight (leftTarget, rightTarget) := by
  obtain ⟨leftIncidence, leftAction, leftTarget, leftExecution, rightIncidence, rightAction,
    rightTarget, rightExecution, leftReturned, leftWitness, leftActions, leftIncidenceRead,
    leftRow, leftEndpoint, leftTargetRead, leftCacheRead, leftKeyEq, leftLegal,
    rightReturned, rightWitness, rightActions, rightIncidenceRead, rightRow, rightEndpoint,
    rightTargetRead, rightCacheRead, rightKeyEq, rightLegal, communicates, sameJointKey, jointLegal⟩ :=
    selected_interpreters_complete MILeft MIRight AELeft AERight leftView rightView
      leftInspections rightInspections leftAdmitted rightAdmitted leftSource rightSource
      leftStart rightStart leftSourceRead rightSourceRead inputLeft inputRight leftKey rightKey
      commConcrete jointInput jointKey selectedLeft selectedRight joint selectedEq
      leftCapacity rightCapacity leftComparisons rightComparisons
  have transported := leftEvidence.sync_path rightEvidence commConcrete commReference compatible
    (LTS.Path.cons jointLegal (.nil _)) ⟨initialLeft, initialRight⟩
  have referenceStep : (sync referenceLeft referenceRight commReference).step
      (projectLeft leftStart, projectRight rightStart) (observed joint)
      (projectLeft leftTarget, projectRight rightTarget) := by
    have singletonPath : (sync referenceLeft referenceRight commReference).Path [observed joint]
        (projectLeft leftStart, projectRight rightStart) (projectLeft leftTarget, projectRight rightTarget) := by
      simpa only [List.map_cons, List.map_nil, pairedProject] using transported.1
    cases singletonPath with
    | cons head tail =>
        cases tail
        exact head
  exact ⟨leftIncidence, leftAction, leftTarget, leftExecution, rightIncidence, rightAction,
    rightTarget, rightExecution, leftReturned, leftWitness, leftActions, leftIncidenceRead,
    leftRow, leftEndpoint, leftTargetRead, leftCacheRead, leftKeyEq, leftLegal,
    rightReturned, rightWitness, rightActions, rightIncidenceRead, rightRow, rightEndpoint,
    rightTargetRead, rightCacheRead, rightKeyEq, rightLegal, communicates, sameJointKey,
    jointLegal, referenceStep, transported.2⟩

end Minerva.Verification.KripkeQuiver.RequiredJointSelection

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.select' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.select

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_sound

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_none_iff

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_complete

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_minimal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.select_minimal

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.selected_interpreters_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.selected_interpreters_complete

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelection.selected_calibration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelection.selected_calibration
