import Minerva.Verification.KripkeQuiver.RequiredJointInputs

/-! A pure finite producer follows first listed demands at the exact evolving
numeric row pair of two immutable snapshots. Both source labels are read even
at zero fuel. Empty policy is no terminality claim; finite fuel gives no
fairness, lifecycle, atomicity, native adequacy or CPU-cost guarantee. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointWords

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open CacheUniformity (cachedOccurrence cachedOccurrence_eq_some_iff)
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)

variable {ML SL ErrL MR SR ErrR E IL IR J QL QR B : Type}
  {VL AL VR AR CAPL CAPR : Std.Usize}

/-- Ordered first-head selections retain original keys, communication and exact
numeric endpoint chaining. This is proof evidence, not an execution carrier. -/
inductive Trace (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
    (projectLeft : SL → QL) (projectRight : SR → QR)
    (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
    (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
    [DecidableEq IL] [DecidableEq IR] [DecidableEq J] :
    Nat → Std.Usize → Std.Usize → List Std.Usize → Std.Usize →
      List Std.Usize → Std.Usize → List E → Prop where
  | stop {fuel leftSource rightSource leftStart rightStart}
      (leftRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
      (rightRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
      (stopped : fuel = 0 ∨ required (projectLeft leftStart, projectRight rightStart) = []) :
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel leftSource rightSource [] leftSource [] rightSource []
  | step {fuel leftSource rightSource leftStart rightStart keys rest left right joint
      leftIncidence leftAction leftNext rightIncidence rightAction rightNext
      leftWord leftLast rightWord rightLast joints}
      (leftRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
      (rightRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
      (head : required (projectLeft leftStart, projectRight rightStart) = keys :: rest)
      (selected : RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
        keys.1 keys.2.1 commConcrete jointInput keys.2.2 = some (left, right, joint))
      (leftIncidenceRead : leftView.quiver.arrows.val[left.val]? = some leftIncidence)
      (leftRow : leftIncidence.source = leftSource)
      (leftCache : cachedOccurrence leftView left.val = some (leftStart, leftAction, leftNext))
      (leftKey : inputLeft leftAction = keys.1)
      (rightIncidenceRead : rightView.quiver.arrows.val[right.val]? = some rightIncidence)
      (rightRow : rightIncidence.source = rightSource)
      (rightCache : cachedOccurrence rightView right.val = some (rightStart, rightAction, rightNext))
      (rightKey : inputRight rightAction = keys.2.1)
      (communicates : commConcrete leftAction rightAction = some joint)
      (jointKey : jointInput joint = keys.2.2)
      (tail : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel leftIncidence.target rightIncidence.target leftWord leftLast rightWord rightLast joints) :
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        (fuel + 1) leftSource rightSource (left :: leftWord) leftLast (right :: rightWord) rightLast (joint :: joints)

private theorem cached_endpoints {M S Err : Type} {V A : Std.Usize}
    (view : View M S E Err V A) (index : Std.Usize) (incidence : potentia.quiver.Incidence)
    (start : S) (action : E) (last : S)
    (incidenceRead : view.quiver.arrows.val[index.val]? = some incidence)
    (cacheRead : cachedOccurrence view index.val = some (start, action, last)) :
    view.quiver.vertices.val[incidence.source.val]? = some start ∧
      view.actions.val[index.val]? = some action ∧
      view.quiver.vertices.val[incidence.target.val]? = some last := by
  obtain ⟨found, foundRead, sourceRead, actionRead, targetRead⟩ :=
    (cachedOccurrence_eq_some_iff view index.val start action last).mp cacheRead
  have same : found = incidence := Option.some.inj (foundRead.symm.trans incidenceRead)
  subst found
  exact ⟨sourceRead, actionRead, targetRead⟩

section Producer

variable (leftView : View ML SL E ErrL VL AL) (rightView : View MR SR E ErrR VR AR)
  (projectLeft : SL → QL) (projectRight : SR → QR)
  (inputLeft : E → IL) (inputRight : E → IR) (commConcrete : E → E → Option E)
  (jointInput : E → J) (required : (QL × QR) → List (IL × IR × J))
  [DecidableEq IL] [DecidableEq IR] [DecidableEq J]

private def buildLists : Nat → Std.Usize → Std.Usize →
    Option ((List Std.Usize × Std.Usize) × (List Std.Usize × Std.Usize) × List E)
  | fuel, leftSource, rightSource =>
    match leftView.quiver.vertices.val[leftSource.val]?, rightView.quiver.vertices.val[rightSource.val]? with
    | some leftStart, some rightStart =>
      match fuel with
      | 0 => some (([], leftSource), ([], rightSource), [])
      | fuel + 1 =>
        match required (projectLeft leftStart, projectRight rightStart) with
        | [] => some (([], leftSource), ([], rightSource), [])
        | keys :: _ =>
          (RequiredJointSelection.select leftView rightView leftSource rightSource
            inputLeft inputRight keys.1 keys.2.1 commConcrete jointInput keys.2.2).bind fun selected =>
          (leftView.quiver.arrows.val[selected.1.val]?).bind fun leftIncidence =>
          (rightView.quiver.arrows.val[selected.2.1.val]?).bind fun rightIncidence =>
          (buildLists fuel leftIncidence.target rightIncidence.target).bind fun tail =>
          some ((selected.1 :: tail.1.1, tail.1.2),
            (selected.2.1 :: tail.2.1.1, tail.2.1.2), selected.2.2 :: tail.2.2)
    | _, _ => none

private theorem selection_data (leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (keys : IL × IR × J) (left right : Std.Usize) (joint : E)
    (selected : RequiredJointSelection.select leftView rightView leftSource rightSource inputLeft inputRight
      keys.1 keys.2.1 commConcrete jointInput keys.2.2 = some (left, right, joint)) :
    ∃ leftIncidence leftAction leftNext rightIncidence rightAction rightNext,
      leftView.quiver.arrows.val[left.val]? = some leftIncidence ∧ leftIncidence.source = leftSource ∧
      cachedOccurrence leftView left.val = some (leftStart, leftAction, leftNext) ∧ inputLeft leftAction = keys.1 ∧
      leftView.quiver.vertices.val[leftIncidence.target.val]? = some leftNext ∧
      rightView.quiver.arrows.val[right.val]? = some rightIncidence ∧ rightIncidence.source = rightSource ∧
      cachedOccurrence rightView right.val = some (rightStart, rightAction, rightNext) ∧ inputRight rightAction = keys.2.1 ∧
      rightView.quiver.vertices.val[rightIncidence.target.val]? = some rightNext ∧
      commConcrete leftAction rightAction = some joint ∧ jointInput joint = keys.2.2 := by
  obtain ⟨_, _, leftIncidence, leftOccurrence, rightIncidence, rightOccurrence,
    leftIncidenceRead, leftCache, leftRow, leftKey, rightIncidenceRead, rightCache,
    rightRow, rightKey, communicates, jointKey⟩ := RequiredJointSelection.select_sound
      leftView rightView leftSource rightSource inputLeft inputRight keys.1 keys.2.1
      commConcrete jointInput keys.2.2 left right joint selected
  obtain ⟨leftSourceRead, _, leftTargetRead⟩ := cached_endpoints leftView left leftIncidence
    leftOccurrence.1 leftOccurrence.2.1 leftOccurrence.2.2 leftIncidenceRead leftCache
  obtain ⟨rightSourceRead, _, rightTargetRead⟩ := cached_endpoints rightView right rightIncidence
    rightOccurrence.1 rightOccurrence.2.1 rightOccurrence.2.2 rightIncidenceRead rightCache
  have sameLeft : leftOccurrence.1 = leftStart :=
    Option.some.inj (leftSourceRead.symm.trans (by simpa only [leftRow] using leftRead))
  have sameRight : rightOccurrence.1 = rightStart :=
    Option.some.inj (rightSourceRead.symm.trans (by simpa only [rightRow] using rightRead))
  refine ⟨leftIncidence, leftOccurrence.2.1, leftOccurrence.2.2,
    rightIncidence, rightOccurrence.2.1, rightOccurrence.2.2,
    leftIncidenceRead, leftRow, ?_, leftKey, leftTargetRead,
    rightIncidenceRead, rightRow, ?_, rightKey, rightTargetRead, communicates, jointKey⟩
  · simpa only [← sameLeft] using leftCache
  · simpa only [← sameRight] using rightCache

private theorem buildLists_sound (fuel : Nat) (leftSource rightSource : Std.Usize)
    (leftWord : List Std.Usize) (leftLast : Std.Usize) (rightWord : List Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (returned : buildLists leftView rightView projectLeft projectRight inputLeft inputRight commConcrete
      jointInput required fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints)) :
    Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints := by
  induction fuel generalizing leftSource rightSource leftWord leftLast rightWord rightLast joints with
  | zero =>
      cases leftRead : leftView.quiver.vertices.val[leftSource.val]? with
      | none => simp only [buildLists, leftRead, reduceCtorEq] at returned
      | some leftStart =>
          cases rightRead : rightView.quiver.vertices.val[rightSource.val]? with
          | none => simp only [buildLists, leftRead, rightRead, reduceCtorEq] at returned
          | some rightStart =>
              simp only [buildLists, leftRead, rightRead, Option.some.injEq, Prod.mk.injEq] at returned
              rcases returned with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
              exact .stop leftRead rightRead (Or.inl rfl)
  | succ fuel ih =>
      cases leftRead : leftView.quiver.vertices.val[leftSource.val]? with
      | none => simp only [buildLists, leftRead, reduceCtorEq] at returned
      | some leftStart =>
          cases rightRead : rightView.quiver.vertices.val[rightSource.val]? with
          | none => simp only [buildLists, leftRead, rightRead, reduceCtorEq] at returned
          | some rightStart =>
              cases head : required (projectLeft leftStart, projectRight rightStart) with
              | nil =>
                  simp only [buildLists, leftRead, rightRead, head, Option.some.injEq, Prod.mk.injEq] at returned
                  rcases returned with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
                  exact .stop leftRead rightRead (Or.inr head)
              | cons keys rest =>
                  rw [buildLists] at returned
                  simp only [leftRead, rightRead, head, Option.bind_eq_some_iff] at returned
                  obtain ⟨⟨left, right, joint⟩, selected, leftIncidence, leftIncidenceRead,
                    rightIncidence, rightIncidenceRead, ⟨⟨tailLeft, tailLeftLast⟩, ⟨tailRight, tailRightLast⟩, tailJoints⟩,
                    tailReturned, returned⟩ := returned
                  simp only [Option.some.injEq, Prod.mk.injEq] at returned
                  rcases returned with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
                  obtain ⟨foundLeft, leftAction, leftNext, foundRight, rightAction, rightNext,
                    foundLeftRead, leftRow, leftCache, leftKey, _, foundRightRead, rightRow,
                    rightCache, rightKey, _, communicates, jointKey⟩ := selection_data
                      leftView rightView inputLeft inputRight commConcrete jointInput leftSource rightSource
                      leftStart rightStart leftRead rightRead keys left right joint selected
                  have sameLeft : foundLeft = leftIncidence := Option.some.inj (foundLeftRead.symm.trans leftIncidenceRead)
                  have sameRight : foundRight = rightIncidence := Option.some.inj (foundRightRead.symm.trans rightIncidenceRead)
                  subst foundLeft foundRight
                  exact .step leftRead rightRead head selected leftIncidenceRead leftRow leftCache leftKey
                    rightIncidenceRead rightRow rightCache rightKey communicates jointKey
                    (ih _ _ _ _ _ _ _ tailReturned)

private theorem trace_lengths {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints) :
    leftWord.length = rightWord.length ∧ leftWord.length = joints.length ∧ leftWord.length ≤ fuel := by
  induction trace with
  | stop => exact ⟨rfl, rfl, Nat.zero_le _⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2.1, Nat.add_le_add_right ih.2.2 1⟩

private theorem trace_stop {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints) :
    ∃ leftFinal rightFinal,
      leftView.quiver.vertices.val[leftLast.val]? = some leftFinal ∧
      rightView.quiver.vertices.val[rightLast.val]? = some rightFinal ∧
      (leftWord.length = fuel ∨ required (projectLeft leftFinal, projectRight rightFinal) = []) := by
  induction trace with
  | stop leftRead rightRead stopped =>
      exact ⟨_, _, leftRead, rightRead, stopped.imp (fun zero => by simpa only [List.length_nil] using zero.symm) id⟩
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      obtain ⟨leftFinal, rightFinal, leftRead, rightRead, stopped⟩ := ih
      exact ⟨leftFinal, rightFinal, leftRead, rightRead,
        stopped.imp (fun exhausted => by simpa only [List.length_cons] using congrArg (· + 1) exhausted) id⟩

private theorem buildLists_of_trace {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints) :
    buildLists leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput
      required fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints) := by
  induction trace with
  | @stop fuel leftSource rightSource leftStart rightStart leftRead rightRead stopped =>
      cases fuel with
      | zero => simp only [buildLists, leftRead, rightRead]
      | succ fuel =>
          have empty : required (projectLeft leftStart, projectRight rightStart) = [] :=
            stopped.resolve_left (by omega)
          simp only [buildLists, leftRead, rightRead, empty]
  | step leftRead rightRead head selected leftIncidenceRead _ _ _
      rightIncidenceRead _ _ _ _ _ _ ih =>
      rw [buildLists]
      simp only [leftRead, rightRead, head, selected, Option.bind_some,
        leftIncidenceRead, rightIncidenceRead, ih]

/-- Both labels are validated before either stopping rule. Checked packing only
certifies already computed list data in the existing Slice carrier. -/
def build (fuel leftSource rightSource : Std.Usize) :
    Option ((Slice Std.Usize × Std.Usize) × (Slice Std.Usize × Std.Usize) × List E) :=
  (buildLists leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput
    required fuel.val leftSource rightSource).bind fun result =>
  if bounded : result.1.1.length ≤ fuel.val ∧ result.2.1.1.length ≤ fuel.val then
    some ((⟨result.1.1, by have bound := bounded.1; scalar_tac⟩, result.1.2),
      (⟨result.2.1.1, by have bound := bounded.2; scalar_tac⟩, result.2.1.2), result.2.2)
  else none

theorem build_sound (fuel leftSource rightSource : Std.Usize)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (returned : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints)) :
    Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel.val leftSource rightSource leftWord.val leftLast rightWord.val rightLast joints := by
  unfold build at returned
  cases listsReturned : buildLists leftView rightView projectLeft projectRight inputLeft inputRight commConcrete
      jointInput required fuel.val leftSource rightSource with
  | none => simp only [listsReturned, Option.bind_none, reduceCtorEq] at returned
  | some result =>
      rcases result with ⟨⟨leftList, leftEnd⟩, ⟨rightList, rightEnd⟩, jointList⟩
      simp only [listsReturned, Option.bind_some] at returned
      split at returned
      · simp only [Option.some.injEq, Prod.mk.injEq] at returned
        rcases returned with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
        exact buildLists_sound leftView rightView projectLeft projectRight inputLeft inputRight
          commConcrete jointInput required _ _ _ _ _ _ _ _ listsReturned
      · cases returned

/-- Ordered trace evidence determines the exact computed certificate, without
admission or a checked demand policy. -/
theorem build_complete_of_trace (fuel leftSource rightSource : Std.Usize)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel.val leftSource rightSource leftWord.val leftLast rightWord.val rightLast joints) :
    build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints) := by
  have computed := buildLists_of_trace leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required trace
  have lengths := trace_lengths leftView rightView projectLeft projectRight inputLeft inputRight
    commConcrete jointInput required trace
  have rightBound : rightWord.val.length ≤ fuel.val := by
    rw [← lengths.1]
    exact lengths.2.2
  simp only [build, computed, Option.bind_some, lengths.2.2, rightBound, and_self, ↓reduceDIte]
  rfl

/-- Equal paired lengths are fuel-bounded. The exact readable final labels
either exhaust fuel or have an empty policy; no terminality follows. -/
theorem build_bounds (fuel leftSource rightSource : Std.Usize)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (returned : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints)) :
    leftWord.val.length = rightWord.val.length ∧ leftWord.val.length = joints.length ∧
      leftWord.val.length ≤ fuel.val ∧ ∃ leftFinal rightFinal,
        leftView.quiver.vertices.val[leftLast.val]? = some leftFinal ∧
        rightView.quiver.vertices.val[rightLast.val]? = some rightFinal ∧
        (leftWord.val.length = fuel.val ∨ required (projectLeft leftFinal, projectRight rightFinal) = []) := by
  have trace := build_sound leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput
    required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints returned
  have lengths := trace_lengths leftView rightView projectLeft projectRight inputLeft inputRight commConcrete
    jointInput required trace
  exact ⟨lengths.1, lengths.2.1, lengths.2.2,
    trace_stop leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required trace⟩

private theorem cached_admitted {M S Err : Type} {V A : Std.Usize}
    (MI : kripke.Model M S E Err) (view : View M S E Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (index : Std.Usize)
    (incidence : potentia.quiver.Incidence) (start : S) (action : E) (last : S)
    (incidenceRead : view.quiver.arrows.val[index.val]? = some incidence)
    (cacheRead : cachedOccurrence view index.val = some (start, action, last)) :
    Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions) index action ∧
      (Kripke.enumerated MI view.model).step start action last := by
  obtain ⟨sourceRead, actionRead, targetRead⟩ :=
    cached_endpoints view index incidence start action last incidenceRead cacheRead
  obtain ⟨found, foundSource, foundTarget, slot, arrowBound, sourceBound, targetBound,
    foundRead, foundSourceRead, foundTargetRead, slotRead, queried, opened, _⟩ :=
    admitted.occurrences index action actionRead
  have sameIncidence : found = incidence := Option.some.inj (foundRead.symm.trans incidenceRead)
  subst found
  have sameSource : foundSource = start := Option.some.inj (foundSourceRead.symm.trans sourceRead)
  have sameTarget : foundTarget = last := Option.some.inj (foundTargetRead.symm.trans targetRead)
  subst foundSource foundTarget
  have actionBound := (List.getElem?_eq_some_iff.mp actionRead).1
  exact ⟨⟨incidence, start, last, slot, action, arrowBound, sourceBound, targetBound, actionBound,
    incidenceRead, sourceRead, targetRead, slotRead, actionRead, queried, rfl⟩, ⟨slot, queried, opened⟩⟩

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

private theorem trace_admitted (MILeft : kripke.Model ML SL E ErrL) (MIRight : kripke.Model MR SR E ErrR)
    (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    {fuel leftSource rightSource leftWord leftLast rightWord rightLast joints}
    (trace : Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource leftWord leftLast rightWord rightLast joints)
    (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart) :
    ∃ leftActions rightActions leftFinal rightFinal,
      List.Forall₂ (Rechecked MILeft leftView.model leftView.quiver leftView.slots
        (alloc.vec.Vec.deref leftView.actions)) leftWord leftActions ∧
      List.Forall₂ (Rechecked MIRight rightView.model rightView.quiver rightView.slots
        (alloc.vec.Vec.deref rightView.actions)) rightWord rightActions ∧
      leftView.quiver.vertices.val[leftLast.val]? = some leftFinal ∧
      rightView.quiver.vertices.val[rightLast.val]? = some rightFinal ∧
      (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
        commConcrete).Path joints (leftStart, rightStart) (leftFinal, rightFinal) := by
  induction trace generalizing leftStart rightStart with
  | stop _ _ _ => exact ⟨[], [], leftStart, rightStart, .nil, .nil, leftSourceRead, rightSourceRead, .nil _⟩
  | @step fuel leftSource rightSource hereLeft hereRight keys rest left right joint
      leftIncidence leftAction leftNext rightIncidence rightAction rightNext
      leftWord leftLast rightWord rightLast joints leftRead rightRead _ _
      leftIncidenceRead _ leftCache _ rightIncidenceRead _ rightCache _ communicates _ _ ih =>
      have sameLeft : hereLeft = leftStart := Option.some.inj (leftRead.symm.trans leftSourceRead)
      have sameRight : hereRight = rightStart := Option.some.inj (rightRead.symm.trans rightSourceRead)
      subst hereLeft hereRight
      obtain ⟨_, _, leftTargetRead⟩ := cached_endpoints leftView left leftIncidence
        leftStart leftAction leftNext leftIncidenceRead leftCache
      obtain ⟨_, _, rightTargetRead⟩ := cached_endpoints rightView right rightIncidence
        rightStart rightAction rightNext rightIncidenceRead rightCache
      obtain ⟨leftRechecked, leftLegal⟩ := cached_admitted MILeft leftView leftInspections leftAdmitted
        left leftIncidence leftStart leftAction leftNext leftIncidenceRead leftCache
      obtain ⟨rightRechecked, rightLegal⟩ := cached_admitted MIRight rightView rightInspections rightAdmitted
        right rightIncidence rightStart rightAction rightNext rightIncidenceRead rightCache
      obtain ⟨leftActions, rightActions, leftFinal, rightFinal, leftPairs, rightPairs,
        leftFinalRead, rightFinalRead, path⟩ := ih leftNext rightNext leftTargetRead rightTargetRead
      exact ⟨leftAction :: leftActions, rightAction :: rightActions, leftFinal, rightFinal,
        .cons leftRechecked leftPairs, .cons rightRechecked rightPairs, leftFinalRead, rightFinalRead,
        .cons (Or.inr (Or.inr ⟨leftAction, rightAction, communicates, leftLegal, rightLegal⟩)) path⟩

private theorem buildLists_complete (MILeft : kripke.Model ML SL E ErrL)
    (MIRight : kripke.Model MR SR E ErrR) (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    (checked : RequiredJointInputs.check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (closedLeft : ∀ {first last event}, invariantLeft first →
      (Kripke.enumerated MILeft leftView.model).step first event last → invariantLeft last)
    (closedRight : ∀ {first last event}, invariantRight first →
      (Kripke.enumerated MIRight rightView.model).step first event last → invariantRight last)
    (fuel : Nat) (leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart) :
    ∃ leftWord leftLast rightWord rightLast joints,
      buildLists leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints) := by
  induction fuel generalizing leftSource rightSource leftStart rightStart with
  | zero => exact ⟨[], leftSource, [], rightSource, [], by simp only [buildLists, leftSourceRead, rightSourceRead]⟩
  | succ fuel ih =>
      cases head : required (projectLeft leftStart, projectRight rightStart) with
      | nil => exact ⟨[], leftSource, [], rightSource, [], by simp only [buildLists, leftSourceRead, rightSourceRead, head]⟩
      | cons keys rest =>
          have needed : keys ∈ required (projectLeft leftStart, projectRight rightStart) := by
            rw [head]
            exact List.mem_cons_self
          obtain ⟨left, right, joint, selected⟩ := RequiredJointInputs.select_complete_of_checked
            leftView rightView leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
            invariantLeft invariantRight projectLeft projectRight inputLeft inputRight commConcrete jointInput required
            checked initialLeft initialRight keys.1 keys.2.1 keys.2.2 needed
          obtain ⟨leftIncidence, leftAction, leftNext, rightIncidence, rightAction, rightNext,
            leftIncidenceRead, _, leftCache, _, leftTargetRead, rightIncidenceRead, _,
            rightCache, _, rightTargetRead, _, _⟩ := selection_data leftView rightView
              inputLeft inputRight commConcrete jointInput leftSource rightSource leftStart rightStart
              leftSourceRead rightSourceRead keys left right joint selected
          have leftLegal := (cached_admitted MILeft leftView leftInspections leftAdmitted left leftIncidence
            leftStart leftAction leftNext leftIncidenceRead leftCache).2
          have rightLegal := (cached_admitted MIRight rightView rightInspections rightAdmitted right rightIncidence
            rightStart rightAction rightNext rightIncidenceRead rightCache).2
          obtain ⟨leftWord, leftLast, rightWord, rightLast, joints, tailReturned⟩ :=
            ih leftIncidence.target rightIncidence.target leftNext rightNext leftTargetRead rightTargetRead
              (closedLeft initialLeft leftLegal) (closedRight initialRight rightLegal)
          refine ⟨left :: leftWord, leftLast, right :: rightWord, rightLast, joint :: joints, ?_⟩
          rw [buildLists]
          simp only [leftSourceRead, rightSourceRead, head, selected, leftIncidenceRead,
            rightIncidenceRead, tailReturned, Option.bind_some]

/-- Admission and legal-step closure keep each evolving row pair inside the
checked invariant domain. No existing path or interpreter success is supplied. -/
theorem build_complete_of_checked (MILeft : kripke.Model ML SL E ErrL)
    (MIRight : kripke.Model MR SR E ErrR) (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (invariantLeft : SL → Prop) (invariantRight : SR → Prop)
    [DecidablePred invariantLeft] [DecidablePred invariantRight]
    (checked : RequiredJointInputs.check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (closedLeft : ∀ {first last event}, invariantLeft first →
      (Kripke.enumerated MILeft leftView.model).step first event last → invariantLeft last)
    (closedRight : ∀ {first last event}, invariantRight first →
      (Kripke.enumerated MIRight rightView.model).step first event last → invariantRight last)
    (fuel leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart) :
    ∃ (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize) (rightLast : Std.Usize) (joints : List E),
      build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints) := by
  obtain ⟨leftList, leftEnd, rightList, rightEnd, jointList, listsReturned⟩ := buildLists_complete
    leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
    MILeft MIRight leftInspections rightInspections leftAdmitted rightAdmitted invariantLeft invariantRight
    checked closedLeft closedRight fuel.val leftSource rightSource leftStart rightStart
    leftSourceRead rightSourceRead initialLeft initialRight
  have trace := buildLists_sound leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput
    required _ _ _ _ _ _ _ _ listsReturned
  have lengths := trace_lengths leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required trace
  have bounded : leftList.length ≤ fuel.val ∧ rightList.length ≤ fuel.val := ⟨lengths.2.2, by omega⟩
  have existsResult : (build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput
      required fuel leftSource rightSource).isSome = true := by
    simp only [build, listsReturned, Option.bind_some, dif_pos bounded, Option.isSome_some]
  cases returned : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource with
  | none => simp only [returned, Option.isSome_none, Bool.false_eq_true] at existsResult
  | some result =>
      rcases result with ⟨⟨leftWord, leftLast⟩, ⟨rightWord, rightLast⟩, joints⟩
      exact ⟨leftWord, leftLast, rightWord, rightLast, joints, rfl⟩

/-- Exact computed occurrence words return both generated executions. The
incidence paths and ordered callback equations are derived from the trace. -/
theorem built_interpreters_complete (MILeft : kripke.Model ML SL E ErrL)
    (MIRight : kripke.Model MR SR E ErrR) (AELeft AERight : core.cmp.Eq E)
    (leftInspections rightInspections : Std.Usize)
    (leftAdmitted : AdmissionWitness MILeft leftView leftInspections)
    (rightAdmitted : AdmissionWitness MIRight rightView rightInspections)
    (fuel leftSource rightSource : Std.Usize) (leftStart : SL) (rightStart : SR)
    (leftSourceRead : leftView.quiver.vertices.val[leftSource.val]? = some leftStart)
    (rightSourceRead : rightView.quiver.vertices.val[rightSource.val]? = some rightStart)
    (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
    (rightLast : Std.Usize) (joints : List E)
    (built : build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints))
    (leftCapacity : leftWord.val.length ≤ CAPL.val) (rightCapacity : rightWord.val.length ≤ CAPR.val)
    (leftComparisons : WordComparisons MILeft AELeft leftView.quiver (alloc.vec.Vec.deref leftView.actions) leftWord.val)
    (rightComparisons : WordComparisons MIRight AERight rightView.quiver (alloc.vec.Vec.deref rightView.actions) rightWord.val) :
    ∃ (leftActions rightActions : List E) (leftFinal : SL) (rightFinal : SR)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL) (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel.val leftSource rightSource leftWord.val leftLast rightWord.val rightLast joints ∧
      kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource leftWord = ok (.Ok leftExecution) ∧
      WordWitness MILeft leftView leftSource leftWord leftExecution ∧ leftExecution.actions.val = leftActions ∧
      leftExecution.path.target = leftLast ∧ leftView.quiver.vertices.val[leftLast.val]? = some leftFinal ∧
      kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource rightWord = ok (.Ok rightExecution) ∧
      WordWitness MIRight rightView rightSource rightWord rightExecution ∧ rightExecution.actions.val = rightActions ∧
      rightExecution.path.target = rightLast ∧ rightView.quiver.vertices.val[rightLast.val]? = some rightFinal ∧
      leftWord.val.length = rightWord.val.length ∧ leftWord.val.length = joints.length ∧ leftWord.val.length ≤ fuel.val ∧
      (leftWord.val.length = fuel.val ∨ required (projectLeft leftFinal, projectRight rightFinal) = []) ∧
      (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
        commConcrete).Path joints (leftStart, rightStart) (leftFinal, rightFinal) := by
  have trace := build_sound leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
    fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  have paths := trace_paths leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required trace
  obtain ⟨leftActions, rightActions, leftFinal, rightFinal, leftPairs, rightPairs,
    leftFinalRead, rightFinalRead, jointPath⟩ := trace_admitted leftView rightView projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required MILeft MIRight leftInspections rightInspections
      leftAdmitted rightAdmitted trace leftStart rightStart leftSourceRead rightSourceRead
  have leftSourceBound : leftSource.val < VL.val := by
    simpa only [leftView.quiver.vertices.property] using (List.getElem?_eq_some_iff.mp leftSourceRead).1
  have rightSourceBound : rightSource.val < VR.val := by
    simpa only [rightView.quiver.vertices.property] using (List.getElem?_eq_some_iff.mp rightSourceRead).1
  obtain ⟨leftExecution, leftReturned, leftWitness, leftEndpoint, leftActionsEq⟩ :=
    interpret_word_complete MILeft AELeft leftView leftSource leftLast leftWord leftActions leftSourceBound
      leftCapacity paths.1 leftPairs leftComparisons
  obtain ⟨rightExecution, rightReturned, rightWitness, rightEndpoint, rightActionsEq⟩ :=
    interpret_word_complete MIRight AERight rightView rightSource rightLast rightWord rightActions rightSourceBound
      rightCapacity paths.2 rightPairs rightComparisons
  have lengths := trace_lengths leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required trace
  obtain ⟨stopLeft, stopRight, stopLeftRead, stopRightRead, stopped⟩ :=
    trace_stop leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required trace
  have sameLeft : stopLeft = leftFinal := Option.some.inj (stopLeftRead.symm.trans leftFinalRead)
  have sameRight : stopRight = rightFinal := Option.some.inj (stopRightRead.symm.trans rightFinalRead)
  subst stopLeft stopRight
  exact ⟨leftActions, rightActions, leftFinal, rightFinal, leftExecution, rightExecution, trace,
    leftReturned, leftWitness, leftActionsEq, leftEndpoint, leftFinalRead,
    rightReturned, rightWitness, rightActionsEq, rightEndpoint, rightFinalRead,
    lengths.1, lengths.2.1, lengths.2.2, stopped, jointPath⟩

end Producer

/-- Both actual constructors anchor a total producer and the generated full-word
returns for its exact words. Capacities may be zero when fuel is zero. -/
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
    (checked : RequiredJointInputs.check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (closedLeft : ∀ {first last event}, invariantLeft first →
      (Kripke.enumerated MILeft leftView.model).step first event last → invariantLeft last)
    (closedRight : ∀ {first last event}, invariantRight first →
      (Kripke.enumerated MIRight rightView.model).step first event last → invariantRight last)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (fuel : Std.Usize) (leftCapacity : fuel.val ≤ CAPL.val) (rightCapacity : fuel.val ≤ CAPR.val)
    (leftComparisons : ViewComparisons MILeft AELeft leftView)
    (rightComparisons : ViewComparisons MIRight AERight rightView) :
    ∃ (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
      (rightLast : Std.Usize) (joints : List E) (leftActions rightActions : List E) (leftFinal : SL) (rightFinal : SR)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL) (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints) ∧
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel.val leftSource rightSource leftWord.val leftLast rightWord.val rightLast joints ∧
      kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource leftWord = ok (.Ok leftExecution) ∧
      WordWitness MILeft leftView leftSource leftWord leftExecution ∧ leftExecution.actions.val = leftActions ∧
      leftExecution.path.target = leftLast ∧ leftView.quiver.vertices.val[leftLast.val]? = some leftFinal ∧
      kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource rightWord = ok (.Ok rightExecution) ∧
      WordWitness MIRight rightView rightSource rightWord rightExecution ∧ rightExecution.actions.val = rightActions ∧
      rightExecution.path.target = rightLast ∧ rightView.quiver.vertices.val[rightLast.val]? = some rightFinal ∧
      leftWord.val.length = rightWord.val.length ∧ leftWord.val.length = joints.length ∧ leftWord.val.length ≤ fuel.val ∧
      (leftWord.val.length = fuel.val ∨ required (projectLeft leftFinal, projectRight rightFinal) = []) ∧
      (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
        commConcrete).Path joints (leftStart, rightStart) (leftFinal, rightFinal) := by
  have leftAdmitted := (view_new_success MILeft AELeft leftModel leftStates leftArrows leftSlots
    leftInspections leftNeSound leftView leftReturned).2.2.2.2
  have rightAdmitted := (view_new_success MIRight AERight rightModel rightStates rightArrows rightSlots
    rightInspections rightNeSound rightView rightReturned).2.2.2.2
  obtain ⟨leftWord, leftLast, rightWord, rightLast, joints, built⟩ := build_complete_of_checked
    leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
    MILeft MIRight leftInspections rightInspections leftAdmitted rightAdmitted invariantLeft invariantRight
    checked closedLeft closedRight fuel leftSource rightSource leftStart rightStart
    leftSourceRead rightSourceRead initialLeft initialRight
  have bounds := build_bounds leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput
    required fuel leftSource rightSource leftWord leftLast rightWord rightLast joints built
  have leftWordCapacity : leftWord.val.length ≤ CAPL.val := Nat.le_trans bounds.2.2.1 leftCapacity
  have rightWordCapacity : rightWord.val.length ≤ CAPR.val := by
    rw [← bounds.1]
    exact Nat.le_trans bounds.2.2.1 rightCapacity
  have leftWordComparisons : WordComparisons MILeft AELeft leftView.quiver
      (alloc.vec.Vec.deref leftView.actions) leftWord.val := by
    intro arrow _
    exact ⟨leftComparisons.1 arrow, leftComparisons.2 arrow⟩
  have rightWordComparisons : WordComparisons MIRight AERight rightView.quiver
      (alloc.vec.Vec.deref rightView.actions) rightWord.val := by
    intro arrow _
    exact ⟨rightComparisons.1 arrow, rightComparisons.2 arrow⟩
  obtain ⟨leftActions, rightActions, leftFinal, rightFinal, leftExecution, rightExecution, completed⟩ :=
    built_interpreters_complete leftView rightView projectLeft projectRight inputLeft inputRight commConcrete
      jointInput required MILeft MIRight AELeft AERight leftInspections rightInspections leftAdmitted rightAdmitted
      fuel leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
      leftWord leftLast rightWord rightLast joints built leftWordCapacity rightWordCapacity
      leftWordComparisons rightWordComparisons
  exact ⟨leftWord, leftLast, rightWord, rightLast, joints, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, built, completed⟩

/-- Existing original-map component evidence calibrates the exact computed
joint labels and closes the paired invariant without product uniformity. -/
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
    (checked : RequiredJointInputs.check leftView rightView invariantLeft invariantRight projectLeft projectRight
      inputLeft inputRight commConcrete jointInput required = true)
    (initialLeft : invariantLeft leftStart) (initialRight : invariantRight rightStart)
    (fuel : Std.Usize) (leftCapacity : fuel.val ≤ CAPL.val) (rightCapacity : fuel.val ≤ CAPR.val)
    (leftComparisons : ViewComparisons MILeft AELeft leftView)
    (rightComparisons : ViewComparisons MIRight AERight rightView)
    (referenceLeft : LTS QL B) (referenceRight : LTS QR B) (observed : E → B)
    (leftEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MILeft leftView.model)
      referenceLeft invariantLeft projectLeft inputLeft observed)
    (rightEvidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MIRight rightView.model)
      referenceRight invariantRight projectRight inputRight observed)
    (commReference : B → B → Option B)
    (compatible : CommunicationCompatible observed commConcrete commReference) :
    ∃ (leftWord : Slice Std.Usize) (leftLast : Std.Usize) (rightWord : Slice Std.Usize)
      (rightLast : Std.Usize) (joints : List E) (leftActions rightActions : List E) (leftFinal : SL) (rightFinal : SR)
      (leftExecution : Execution ML SL E ErrL VL AL CAPL) (rightExecution : Execution MR SR E ErrR VR AR CAPR),
      build leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel leftSource rightSource = some ((leftWord, leftLast), (rightWord, rightLast), joints) ∧
      Trace leftView rightView projectLeft projectRight inputLeft inputRight commConcrete jointInput required
        fuel.val leftSource rightSource leftWord.val leftLast rightWord.val rightLast joints ∧
      kripke_quiver.ClosedView.interpret_word CAPL MILeft AELeft leftView leftSource leftWord = ok (.Ok leftExecution) ∧
      WordWitness MILeft leftView leftSource leftWord leftExecution ∧ leftExecution.actions.val = leftActions ∧
      leftExecution.path.target = leftLast ∧ leftView.quiver.vertices.val[leftLast.val]? = some leftFinal ∧
      kripke_quiver.ClosedView.interpret_word CAPR MIRight AERight rightView rightSource rightWord = ok (.Ok rightExecution) ∧
      WordWitness MIRight rightView rightSource rightWord rightExecution ∧ rightExecution.actions.val = rightActions ∧
      rightExecution.path.target = rightLast ∧ rightView.quiver.vertices.val[rightLast.val]? = some rightFinal ∧
      leftWord.val.length = rightWord.val.length ∧ leftWord.val.length = joints.length ∧ leftWord.val.length ≤ fuel.val ∧
      (leftWord.val.length = fuel.val ∨ required (projectLeft leftFinal, projectRight rightFinal) = []) ∧
      (sync (Kripke.enumerated MILeft leftView.model) (Kripke.enumerated MIRight rightView.model)
        commConcrete).Path joints (leftStart, rightStart) (leftFinal, rightFinal) ∧
      (sync referenceLeft referenceRight commReference).Path (joints.map observed)
        (projectLeft leftStart, projectRight rightStart) (projectLeft leftFinal, projectRight rightFinal) ∧
      pairedInvariant invariantLeft invariantRight (leftFinal, rightFinal) := by
  obtain ⟨leftWord, leftLast, rightWord, rightLast, joints, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, built, trace,
    leftInterpreted, leftWitness, leftActionsEq, leftEndpoint, leftFinalRead,
    rightInterpreted, rightWitness, rightActionsEq, rightEndpoint, rightFinalRead,
    sameLengths, jointLength, fuelBound, stopped, jointPath⟩ := required_interpreters_of_new_checked
      MILeft MIRight AELeft AERight leftModel rightModel leftStates rightStates leftArrows rightArrows
      leftSlots rightSlots leftInspections rightInspections leftNeSound rightNeSound leftView rightView
      leftReturned rightReturned leftSource rightSource leftStart rightStart leftSourceRead rightSourceRead
      invariantLeft invariantRight projectLeft projectRight inputLeft inputRight commConcrete jointInput required
      checked leftEvidence.closed rightEvidence.closed initialLeft initialRight fuel leftCapacity rightCapacity
      leftComparisons rightComparisons
  have transported := leftEvidence.sync_path rightEvidence commConcrete commReference compatible
    jointPath ⟨initialLeft, initialRight⟩
  exact ⟨leftWord, leftLast, rightWord, rightLast, joints, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, built, trace,
    leftInterpreted, leftWitness, leftActionsEq, leftEndpoint, leftFinalRead,
    rightInterpreted, rightWitness, rightActionsEq, rightEndpoint, rightFinalRead,
    sameLengths, jointLength, fuelBound, stopped, jointPath,
    by simpa only [pairedProject] using transported.1, transported.2⟩

end Minerva.Verification.KripkeQuiver.RequiredJointWords

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.Trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.Trace

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.Trace.stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.Trace.stop

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.Trace.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.Trace.step

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.build' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.build

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.build_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.build_sound

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.build_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.build_bounds

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.build_complete_of_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.build_complete_of_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.built_interpreters_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.built_interpreters_complete

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.required_interpreters_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.required_interpreters_of_new_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.required_calibration_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.required_calibration_of_new_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWords.build_complete_of_trace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWords.build_complete_of_trace
