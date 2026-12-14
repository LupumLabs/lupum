import Minerva.Verification.KripkeQuiver.RequiredJointSelection

/-! Finite product demands are checked at every literal represented invariant
row pair. Acceptance certifies readable compatible pairs only for listed
demands; unrelated unreadable cache entries may remain. Actual admission is
separate. No global source coverage, complete offer domain, global refusal,
native rendezvous, atomicity, persistence, lifecycle or CPU cost is claimed. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointInputs

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open CacheUniformity (cachedOccurrence)
open RequiredInputSelection (singletonWord)
open Minerva.Transition.Synchronization (pairedInvariant CommunicationCompatible)

variable {ML SL ErrL MR SR ErrR E IL IR J QL QR B : Type}
  {VL AL VR AR CAPL CAPR : Std.Usize}

private def HasPair (leftView : View ML SL E ErrL VL AL)
    (rightView : View MR SR E ErrR VR AR) (leftSource rightSource : Std.Usize)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (keys : IL × IR × J) : Prop :=
  ∃ (left right : Std.Usize) (leftIncidence : potentia.quiver.Incidence)
    (leftOccurrence : SL × E × SL) (rightIncidence : potentia.quiver.Incidence)
    (rightOccurrence : SR × E × SR) (joint : E),
    leftView.quiver.arrows.val[left.val]? = some leftIncidence ∧
    cachedOccurrence leftView left.val = some leftOccurrence ∧
    leftIncidence.source = leftSource ∧ inputLeft leftOccurrence.2.1 = keys.1 ∧
    rightView.quiver.arrows.val[right.val]? = some rightIncidence ∧
    cachedOccurrence rightView right.val = some rightOccurrence ∧
    rightIncidence.source = rightSource ∧ inputRight rightOccurrence.2.1 = keys.2.1 ∧
    commConcrete leftOccurrence.2.1 rightOccurrence.2.1 = some joint ∧
    jointInput joint = keys.2.2

/-- Each listed demand has a readable compatible stored pair at these exact
numeric rows, retaining both original local keys and the communication result. -/
def CacheOffers (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J)) : Prop :=
  ∀ (leftSource rightSource : Std.Usize) leftStart rightStart,
    leftView.quiver.vertices.val[leftSource.val]? = some leftStart →
    rightView.quiver.vertices.val[rightSource.val]? = some rightStart →
    invariantLeft leftStart → invariantRight rightStart →
    ∀ keys ∈ required (projectLeft leftStart, projectRight rightStart),
      HasPair leftView rightView leftSource rightSource inputLeft inputRight commConcrete jointInput keys

private def numericVertex (view : View ML SL E ErrL VL AL)
    (vertex : Fin view.quiver.vertices.val.length) : Std.Usize :=
  Std.Usize.ofNatCore vertex.val (by
    have arrayLength := view.quiver.vertices.property
    have scalarBound := VL.hBounds
    have vertexBound := vertex.isLt
    omega)

private theorem numericVertex_val (view : View ML SL E ErrL VL AL)
    (vertex : Fin view.quiver.vertices.val.length) : (numericVertex view vertex).val = vertex.val := by
  simp [numericVertex]

private theorem hasPair_iff (leftView : View ML SL E ErrL VL AL)
    (rightView : View MR SR E ErrR VR AR) (leftSource rightSource : Std.Usize)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (keys : IL × IR × J)
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J] :
    (RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
      keys.1 keys.2.1 commConcrete jointInput keys.2.2).isSome = true ↔
      HasPair leftView rightView leftSource rightSource inputLeft inputRight commConcrete jointInput keys := by
  constructor
  · intro found
    cases selectedEq : RequiredJointSelection.select leftView rightView leftSource rightSource
        inputLeft inputRight keys.1 keys.2.1 commConcrete jointInput keys.2.2 with
    | none => simp only [selectedEq, Option.isSome_none, Bool.false_eq_true] at found
    | some pair =>
        rcases pair with ⟨left, right, joint⟩
        obtain ⟨_, _, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
          leftIncidenceRead, leftRead, leftRow, leftKey, rightIncidenceRead, rightRead,
          rightRow, rightKey, communicates, jointKey⟩ := RequiredJointSelection.select_sound
            leftView rightView leftSource rightSource inputLeft inputRight keys.1 keys.2.1
            commConcrete jointInput keys.2.2 left right joint selectedEq
        exact ⟨left, right, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
          joint, leftIncidenceRead, leftRead, leftRow, leftKey, rightIncidenceRead,
          rightRead, rightRow, rightKey, communicates, jointKey⟩
  · rintro ⟨left, right, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
      joint, leftIncidenceRead, leftRead, leftRow, leftKey, rightIncidenceRead,
      rightRead, rightRow, rightKey, communicates, jointKey⟩
    obtain ⟨selectedLeft, selectedRight, selectedJoint, selectedEq⟩ :=
      RequiredJointSelection.select_complete leftView rightView leftSource rightSource
        inputLeft inputRight keys.1 keys.2.1 commConcrete jointInput keys.2.2
        left right leftIncidence leftOccurrence rightIncidence rightOccurrence joint
        leftIncidenceRead leftRead leftRow leftKey rightIncidenceRead rightRead rightRow rightKey
        communicates jointKey
    simp only [selectedEq, Option.isSome_some]

/-- Nested bounded numeric row scans check every declared demand with the
existing computed selector. Missing reads reject; excluded invariants are vacuous.
Repeated list reads and pure communication calls carry no runtime cost bound. -/
def check (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J] : Bool :=
  (List.finRange leftView.quiver.vertices.val.length).all fun leftVertex =>
  (List.finRange rightView.quiver.vertices.val.length).all fun rightVertex =>
    match leftView.quiver.vertices.val[leftVertex.val]?, rightView.quiver.vertices.val[rightVertex.val]? with
    | some leftStart, some rightStart =>
        if invariantLeft leftStart ∧ invariantRight rightStart then
          (required (projectLeft leftStart, projectRight rightStart)).all fun keys =>
            (RequiredJointSelection.select leftView rightView
              (numericVertex leftView leftVertex) (numericVertex rightView rightVertex)
              inputLeft inputRight keys.1 keys.2.1 commConcrete jointInput keys.2.2).isSome
        else true
    | _, _ => false

theorem check_iff (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J] :
    check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true ↔
      CacheOffers leftView rightView invariantLeft invariantRight projectLeft projectRight
        inputLeft inputRight commConcrete jointInput required := by
  simp only [check, List.all_eq_true]
  constructor
  · intro checked leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
      initialLeft initialRight keys needed
    let leftVertex : Fin leftView.quiver.vertices.val.length :=
      ⟨leftSource.val, (List.getElem?_eq_some_iff.mp leftSourceRead).1⟩
    let rightVertex : Fin rightView.quiver.vertices.val.length :=
      ⟨rightSource.val, (List.getElem?_eq_some_iff.mp rightSourceRead).1⟩
    have leftNumeric : numericVertex leftView leftVertex = leftSource :=
      UScalar.eq_of_val_eq (numericVertex_val leftView leftVertex)
    have rightNumeric : numericVertex rightView rightVertex = rightSource :=
      UScalar.eq_of_val_eq (numericVertex_val rightView rightVertex)
    have current := checked leftVertex (List.mem_finRange leftVertex)
      rightVertex (List.mem_finRange rightVertex)
    have leftValue : leftVertex.val = leftSource.val := rfl
    have rightValue : rightVertex.val = rightSource.val := rfl
    have initial : invariantLeft leftStart ∧ invariantRight rightStart := ⟨initialLeft, initialRight⟩
    simp only [leftValue, rightValue, leftSourceRead, rightSourceRead,
      if_pos initial, List.all_eq_true, leftNumeric, rightNumeric] at current
    exact (hasPair_iff leftView rightView leftSource rightSource inputLeft inputRight
      commConcrete jointInput keys).mp (current keys needed)
  · intro offered leftVertex _ rightVertex _
    cases leftRead : leftView.quiver.vertices.val[leftVertex.val]? with
    | none =>
        have outside := List.getElem?_eq_none_iff.mp leftRead
        have inside := leftVertex.isLt
        omega
    | some leftStart =>
        cases rightRead : rightView.quiver.vertices.val[rightVertex.val]? with
        | none =>
            have outside := List.getElem?_eq_none_iff.mp rightRead
            have inside := rightVertex.isLt
            omega
        | some rightStart =>
            by_cases initial : invariantLeft leftStart ∧ invariantRight rightStart
            · simp only [if_pos initial, List.all_eq_true]
              intro keys needed
              exact (hasPair_iff leftView rightView (numericVertex leftView leftVertex)
                (numericVertex rightView rightVertex) inputLeft inputRight commConcrete jointInput keys).mpr
                (offered _ _ leftStart rightStart
                  (by simpa only [numericVertex_val] using leftRead)
                  (by simpa only [numericVertex_val] using rightRead) initial.1 initial.2 keys needed)
            · simp only [if_neg initial]

/-- A listed product demand is selectable at the supplied literal current rows. -/
theorem select_complete_of_offers (leftView : View ML SL E ErrL VL AL)
    (rightView : View MR SR E ErrR VR AR) (leftSource rightSource : Std.Usize)
    (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J]
    (offered : CacheOffers leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (leftKey : IL) (rightKey : IR) (jointKey : J)
    (needed : (leftKey, rightKey, jointKey) ∈ required (projectLeft leftStart, projectRight rightStart)) :
    ∃ selectedLeft selectedRight joint,
      RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
        leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint) := by
  have found := (hasPair_iff leftView rightView leftSource rightSource inputLeft inputRight
    commConcrete jointInput (leftKey, rightKey, jointKey)).mpr
    (offered leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
      initialLeft initialRight _ needed)
  cases selectedEq : RequiredJointSelection.select leftView rightView leftSource rightSource
      inputLeft inputRight leftKey rightKey commConcrete jointInput jointKey with
  | none => simp only [selectedEq, Option.isSome_none, Bool.false_eq_true] at found
  | some pair =>
      rcases pair with ⟨selectedLeft, selectedRight, joint⟩
      exact ⟨selectedLeft, selectedRight, joint, rfl⟩

/-- Passing finite checks supply the exact current-row completeness premise. -/
theorem select_complete_of_checked (leftView : View ML SL E ErrL VL AL)
    (rightView : View MR SR E ErrR VR AR) (leftSource rightSource : Std.Usize)
    (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J]
    (checked : check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (leftKey : IL) (rightKey : IR) (jointKey : J)
    (needed : (leftKey, rightKey, jointKey) ∈ required (projectLeft leftStart, projectRight rightStart)) :
    ∃ selectedLeft selectedRight joint,
      RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
        leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint) :=
  select_complete_of_offers leftView rightView leftSource rightSource leftStart rightStart
    leftSourceRead rightSourceRead invariantLeft invariantRight projectLeft projectRight
    inputLeft inputRight commConcrete jointInput required
    ((check_iff leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required).mp checked)
    initialLeft initialRight leftKey rightKey jointKey needed


/-- Actual constructor returns, finite demands and comparison readiness supply
both actual singleton interpreter returns for the computed compatible pair. -/
theorem required_interpreters_of_new_checked
    (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (AELeft AERight : core.cmp.Eq E) (leftModel : ML) (rightModel : MR)
    (leftStates : Array SL VL) (rightStates : Array SR VR)
    (leftArrows : Array potentia.quiver.Incidence AL) (rightArrows : Array potentia.quiver.Incidence AR)
    (leftSlots : Array Std.Usize AL) (rightSlots : Array Std.Usize AR)
    (leftInspections rightInspections : Std.Usize)
    (leftNeSound : NeAcceptSound MILeft) (rightNeSound : NeAcceptSound MIRight)
    (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (leftReturned : kripke_quiver.ClosedView.new MILeft AELeft leftModel leftStates
      leftArrows leftSlots leftInspections = ok (.Ok leftView))
    (rightReturned : kripke_quiver.ClosedView.new MIRight AERight rightModel rightStates
      rightArrows rightSlots rightInspections = ok (.Ok rightView))
    (leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J]
    (checked : check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (leftKey : IL) (rightKey : IR) (jointKey : J)
    (needed : (leftKey, rightKey, jointKey) ∈ required (projectLeft leftStart, projectRight rightStart))
    (leftCapacity : 1 ≤ CAPL.val) (rightCapacity : 1 ≤ CAPR.val)
    (leftComparisons : ViewComparisons MILeft AELeft leftView)
    (rightComparisons : ViewComparisons MIRight AERight rightView) :
    ∃ (selectedLeft selectedRight : Std.Usize) (joint : E)
      (leftIncidence : potentia.quiver.Incidence) (leftAction : E) (leftTarget : SL)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL)
      (rightIncidence : potentia.quiver.Incidence) (rightAction : E) (rightTarget : SR)
      (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
        leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint) ∧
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
  obtain ⟨selectedLeft, selectedRight, joint, selectedEq⟩ := select_complete_of_checked
    leftView rightView leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
    invariantLeft invariantRight projectLeft projectRight inputLeft inputRight commConcrete jointInput
    required checked initialLeft initialRight leftKey rightKey jointKey needed
  have leftAdmitted := (view_new_success MILeft AELeft leftModel leftStates leftArrows leftSlots
    leftInspections leftNeSound leftView leftReturned).2.2.2.2
  have rightAdmitted := (view_new_success MIRight AERight rightModel rightStates rightArrows rightSlots
    rightInspections rightNeSound rightView rightReturned).2.2.2.2
  have leftWordComparisons : WordComparisons MILeft AELeft leftView.quiver
      (alloc.vec.Vec.deref leftView.actions) (singletonWord selectedLeft).val := by
    intro arrow _
    exact ⟨leftComparisons.1 arrow, leftComparisons.2 arrow⟩
  have rightWordComparisons : WordComparisons MIRight AERight rightView.quiver
      (alloc.vec.Vec.deref rightView.actions) (singletonWord selectedRight).val := by
    intro arrow _
    exact ⟨rightComparisons.1 arrow, rightComparisons.2 arrow⟩
  obtain ⟨leftIncidence, leftAction, leftTarget, leftExecution, rightIncidence, rightAction,
    rightTarget, rightExecution, completed⟩ := RequiredJointSelection.selected_interpreters_complete
      MILeft MIRight AELeft AERight leftView rightView leftInspections rightInspections
      leftAdmitted rightAdmitted leftSource rightSource leftStart rightStart
      leftSourceRead rightSourceRead inputLeft inputRight leftKey rightKey commConcrete jointInput
      jointKey selectedLeft selectedRight joint selectedEq leftCapacity rightCapacity
      leftWordComparisons rightWordComparisons
  exact ⟨selectedLeft, selectedRight, joint, leftIncidence, leftAction, leftTarget, leftExecution,
    rightIncidence, rightAction, rightTarget, rightExecution, selectedEq, completed⟩

/-- Original-map component evidence calibrates that exact computed pair,
retaining both generated returns, the reference joint step and paired invariant. -/
theorem required_calibration_of_new_checked
    (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (AELeft AERight : core.cmp.Eq E) (leftModel : ML) (rightModel : MR)
    (leftStates : Array SL VL) (rightStates : Array SR VR)
    (leftArrows : Array potentia.quiver.Incidence AL) (rightArrows : Array potentia.quiver.Incidence AR)
    (leftSlots : Array Std.Usize AL) (rightSlots : Array Std.Usize AR)
    (leftInspections rightInspections : Std.Usize)
    (leftNeSound : NeAcceptSound MILeft) (rightNeSound : NeAcceptSound MIRight)
    (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (leftReturned : kripke_quiver.ClosedView.new MILeft AELeft leftModel leftStates
      leftArrows leftSlots leftInspections = ok (.Ok leftView))
    (rightReturned : kripke_quiver.ClosedView.new MIRight AERight rightModel rightStates
      rightArrows rightSlots rightInspections = ok (.Ok rightView))
    (leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J]
    (checked : check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (leftKey : IL) (rightKey : IR) (jointKey : J)
    (needed : (leftKey, rightKey, jointKey) ∈ required (projectLeft leftStart, projectRight rightStart))
    (leftCapacity : 1 ≤ CAPL.val) (rightCapacity : 1 ≤ CAPR.val)
    (leftComparisons : ViewComparisons MILeft AELeft leftView)
    (rightComparisons : ViewComparisons MIRight AERight rightView)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B) (observed : E → B)
    (leftEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MILeft leftView.model)
      referenceLeft invariantLeft projectLeft inputLeft observed)
    (rightEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MIRight rightView.model)
      referenceRight invariantRight projectRight inputRight observed)
    (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference) :
    ∃ (selectedLeft selectedRight : Std.Usize) (joint : E)
      (leftIncidence : potentia.quiver.Incidence) (leftAction : E) (leftTarget : SL)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL)
      (rightIncidence : potentia.quiver.Incidence) (rightAction : E) (rightTarget : SR)
      (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
        leftKey rightKey commConcrete jointInput jointKey = some (selectedLeft, selectedRight, joint) ∧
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
  obtain ⟨selectedLeft, selectedRight, joint, selectedEq⟩ := select_complete_of_checked
    leftView rightView leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
    invariantLeft invariantRight projectLeft projectRight inputLeft inputRight commConcrete jointInput
    required checked initialLeft initialRight leftKey rightKey jointKey needed
  have leftAdmitted := (view_new_success MILeft AELeft leftModel leftStates leftArrows leftSlots
    leftInspections leftNeSound leftView leftReturned).2.2.2.2
  have rightAdmitted := (view_new_success MIRight AERight rightModel rightStates rightArrows rightSlots
    rightInspections rightNeSound rightView rightReturned).2.2.2.2
  have leftWordComparisons : WordComparisons MILeft AELeft leftView.quiver
      (alloc.vec.Vec.deref leftView.actions) (singletonWord selectedLeft).val := by
    intro arrow _
    exact ⟨leftComparisons.1 arrow, leftComparisons.2 arrow⟩
  have rightWordComparisons : WordComparisons MIRight AERight rightView.quiver
      (alloc.vec.Vec.deref rightView.actions) (singletonWord selectedRight).val := by
    intro arrow _
    exact ⟨rightComparisons.1 arrow, rightComparisons.2 arrow⟩
  obtain ⟨leftIncidence, leftAction, leftTarget, leftExecution, rightIncidence, rightAction,
    rightTarget, rightExecution, completed⟩ := RequiredJointSelection.selected_calibration
      MILeft MIRight AELeft AERight leftView rightView leftInspections rightInspections
      leftAdmitted rightAdmitted leftSource rightSource leftStart rightStart
      leftSourceRead rightSourceRead inputLeft inputRight leftKey rightKey commConcrete jointInput
      jointKey selectedLeft selectedRight joint selectedEq leftCapacity rightCapacity
      leftWordComparisons rightWordComparisons
      referenceLeft referenceRight invariantLeft invariantRight projectLeft projectRight observed
      leftEvidence rightEvidence commReference compatible initialLeft initialRight
  exact ⟨selectedLeft, selectedRight, joint, leftIncidence, leftAction, leftTarget, leftExecution,
    rightIncidence, rightAction, rightTarget, rightExecution, selectedEq, completed⟩

end Minerva.Verification.KripkeQuiver.RequiredJointInputs

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.CacheOffers' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.CacheOffers

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.check

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.check_iff

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.select_complete_of_offers' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.select_complete_of_offers

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.select_complete_of_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.select_complete_of_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.required_interpreters_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.required_interpreters_of_new_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputs.required_calibration_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputs.required_calibration_of_new_checked
