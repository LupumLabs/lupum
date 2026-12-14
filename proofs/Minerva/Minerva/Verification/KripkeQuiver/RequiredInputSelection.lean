import Minerva.Verification.KripkeQuiver.RequiredInputs
import Minerva.Verification.KripkeQuiver.ExecutionCompletion
import Minerva.Transition.CalibrationEvidence

/-! A finite ascending scan selects a readable cached occurrence at the literal
current numeric row. Selection is local cache evidence. It neither certifies
global cache admission nor controls a native branch; `none` means that this
scan found no readable row/key match, not that the model refuses the key.
Complete admission and accepted selected comparisons then return an actual
generated singleton execution on the same view. -/

namespace Minerva.Verification.KripkeQuiver.RequiredInputSelection

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open CacheUniformity (cachedOccurrence cachedOccurrence_eq_some_iff)

variable {M S Action Err Q I B : Type} {V A CAP : Std.Usize}

private def candidate (view : View M S Action Err V A) (source : Std.Usize)
    (input : Action → I) (key : I) [DecidableEq I] (index : Nat) : Bool :=
  match view.quiver.arrows.val[index]?, cachedOccurrence view index with
  | some incidence, some occurrence =>
      decide (incidence.source.val = source.val ∧ input occurrence.2.1 = key)
  | _, _ => false

private theorem candidate_iff (view : View M S Action Err V A) (source : Std.Usize)
    (input : Action → I) (key : I) [DecidableEq I] (index : Nat) :
    candidate view source input key index = true ↔
      ∃ incidence occurrence, view.quiver.arrows.val[index]? = some incidence ∧
        cachedOccurrence view index = some occurrence ∧ incidence.source = source ∧
        input occurrence.2.1 = key := by
  cases incidenceRead : view.quiver.arrows.val[index]? with
  | none => simp [candidate, incidenceRead]
  | some incidence =>
      cases occurrenceRead : cachedOccurrence view index with
      | none => simp [candidate, incidenceRead, occurrenceRead]
      | some occurrence =>
          simp only [candidate, incidenceRead, occurrenceRead, decide_eq_true_eq]
          constructor
          · rintro ⟨sameSource, sameKey⟩
            exact ⟨incidence, occurrence, rfl, rfl, UScalar.eq_of_val_eq sameSource, sameKey⟩
          · rintro ⟨found, cached, foundRead, cachedRead, sameSource, sameKey⟩
            have sameIncidence : found = incidence := Option.some.inj foundRead.symm
            have sameOccurrence : cached = occurrence := Option.some.inj cachedRead.symm
            subst found cached
            exact ⟨congrArg UScalar.val sameSource, sameKey⟩

private def numericIndex (view : View M S Action Err V A)
    (index : Fin view.quiver.arrows.val.length) : Std.Usize :=
  Std.Usize.ofNatCore index.val (by
    have arrayLength := view.quiver.arrows.property
    have scalarBound := A.hBounds
    have indexBound := index.isLt
    omega)

private theorem numericIndex_val (view : View M S Action Err V A)
    (index : Fin view.quiver.arrows.val.length) : (numericIndex view index).val = index.val := by
  simp [numericIndex]

/-- The first readable row/key match, in ascending numeric occurrence order.
`Fin` carries the array bound before its explicit, bounded `Usize` conversion.
Unreadable candidates are skipped. No model callback is evaluated. Cache and
endpoint reads are list-backed; this bound on candidates is not a CPU cost law. -/
def select (view : View M S Action Err V A) (source : Std.Usize)
    (input : Action → I) (key : I) [DecidableEq I] : Option Std.Usize :=
  ((List.finRange view.quiver.arrows.val.length).find?
    (fun index => candidate view source input key index.val)).map (numericIndex view)

/-- A computed selection retains its readable cache tuple, exact row and key. -/
theorem select_sound (view : View M S Action Err V A) (source : Std.Usize)
    (input : Action → I) (key : I) [DecidableEq I] (selected : Std.Usize)
    (selectedEq : select view source input key = some selected) :
    selected.val < A.val ∧
      ∃ incidence occurrence, view.quiver.arrows.val[selected.val]? = some incidence ∧
        cachedOccurrence view selected.val = some occurrence ∧ incidence.source = source ∧
        input occurrence.2.1 = key := by
  obtain ⟨index, found, sameSelected⟩ := Option.map_eq_some_iff.mp selectedEq
  have selectedValue : selected.val = index.val := by
    rw [← sameSelected, numericIndex_val]
  constructor
  · rw [selectedValue]
    simpa only [view.quiver.arrows.property] using index.isLt
  · rw [selectedValue]
    exact (candidate_iff view source input key index.val).mp
      (List.find?_some (p := fun (index : Fin view.quiver.arrows.val.length) =>
        candidate view source input key index.val) found)

/-- `none` excludes readable row/key matches in this finite stored view only. -/
theorem select_none_iff (view : View M S Action Err V A) (source : Std.Usize)
    (input : Action → I) (key : I) [DecidableEq I] :
    select view source input key = none ↔
      ¬ ∃ index incidence occurrence, index < view.quiver.arrows.val.length ∧
        view.quiver.arrows.val[index]? = some incidence ∧
        cachedOccurrence view index = some occurrence ∧ incidence.source = source ∧
        input occurrence.2.1 = key := by
  rw [select, Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · rintro absent ⟨index, incidence, occurrence, bound, incidenceRead, occurrenceRead,
      sameSource, sameKey⟩
    exact absent ⟨index, bound⟩ (List.mem_finRange _) ((candidate_iff view source input key index).mpr
      ⟨incidence, occurrence, incidenceRead, occurrenceRead, sameSource, sameKey⟩)
  · intro absent index _ matched
    obtain ⟨incidence, occurrence, incidenceRead, occurrenceRead, sameSource, sameKey⟩ :=
      (candidate_iff view source input key index.val).mp matched
    exact absent ⟨index.val, incidence, occurrence, index.isLt, incidenceRead, occurrenceRead,
      sameSource, sameKey⟩

/-- Every readable match is at or after the selected occurrence. -/
theorem select_le_of_match (view : View M S Action Err V A) (source : Std.Usize)
    (input : Action → I) (key : I) [DecidableEq I] (selected : Std.Usize)
    (selectedEq : select view source input key = some selected)
    (index : Nat) (incidence : potentia.quiver.Incidence) (occurrence : S × Action × S)
    (_bound : index < view.quiver.arrows.val.length)
    (incidenceRead : view.quiver.arrows.val[index]? = some incidence)
    (occurrenceRead : cachedOccurrence view index = some occurrence)
    (sameSource : incidence.source = source) (sameKey : input occurrence.2.1 = key) :
    selected.val ≤ index := by
  obtain ⟨chosen, found, sameSelected⟩ := Option.map_eq_some_iff.mp selectedEq
  obtain ⟨_, position, positionBound, samePosition, earlier⟩ :=
    List.find?_eq_some_iff_getElem.mp found
  have chosenValue : chosen.val = position := by
    simpa only [List.getElem_finRange, Fin.val_cast] using congrArg Fin.val samePosition.symm
  have selectedValue : selected.val = position := by
    rw [← sameSelected, numericIndex_val, chosenValue]
  rw [selectedValue]
  apply Nat.le_of_not_gt
  intro before
  have rejected := earlier index before
  have matched : candidate view source input key index = true :=
    (candidate_iff view source input key index).mpr
      ⟨incidence, occurrence, incidenceRead, occurrenceRead, sameSource, sameKey⟩
  have impossible : false = true := by
    simpa only [List.getElem_finRange, Fin.val_cast, matched, Bool.not_true] using rejected
  cases impossible

/-- A listed key at an actually represented invariant current row is selectable. -/
theorem select_complete_of_offers (view : View M S Action Err V A) (source : Std.Usize)
    (start : S) (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (invariant : S → Prop) (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidableEq I] (offered : RequiredInputs.CacheOffers view invariant project input required)
    (initial : invariant start) (key : I) (needed : key ∈ required (project start)) :
    ∃ selected, select view source input key = some selected := by
  obtain ⟨sourceBound, _⟩ := List.getElem?_eq_some_iff.mp sourceRead
  obtain ⟨index, incidence, occurrence, indexBound, incidenceRead, occurrenceRead,
    sameSource, sameKey⟩ := offered.2.2 source.val start sourceBound sourceRead initial key needed
  cases selectedEq : select view source input key with
  | none =>
      exact False.elim ((select_none_iff view source input key).mp selectedEq
        ⟨index, incidence, occurrence, indexBound, incidenceRead, occurrenceRead,
          UScalar.eq_of_val_eq sameSource, sameKey⟩)
  | some selected => exact ⟨selected, rfl⟩

/-- Finite checker acceptance supplies the local completeness premise. -/
theorem select_complete_of_checked (view : View M S Action Err V A) (source : Std.Usize)
    (start : S) (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (invariant : S → Prop) (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I]
    (checked : RequiredInputs.check view invariant project input required = true)
    (initial : invariant start) (key : I) (needed : key ∈ required (project start)) :
    ∃ selected, select view source input key = some selected :=
  select_complete_of_offers view source start sourceRead invariant project input required
    ((RequiredInputs.check_iff view invariant project input required).mp checked) initial key needed

/-- The existing slice carrier stores the one selected occurrence. -/
def singletonWord (selected : Std.Usize) : Slice Std.Usize :=
  ⟨[selected], by scalar_tac⟩

private theorem selected_occurrence (MI : kripke.Model M S Action Err)
    (view : View M S Action Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (source : Std.Usize) (start : S)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (input : Action → I) (key : I) [DecidableEq I] (selected : Std.Usize)
    (selectedEq : select view source input key = some selected) :
    ∃ incidence action target,
      view.quiver.arrows.val[selected.val]? = some incidence ∧ incidence.source = source ∧
      cachedOccurrence view selected.val = some (start, action, target) ∧ input action = key ∧
      view.quiver.vertices.val[incidence.target.val]? = some target ∧
      Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions)
        selected action ∧ (Kripke.enumerated MI view.model).step start action target := by
  obtain ⟨_, incidence, occurrence, incidenceRead, occurrenceRead, sameSource, sameKey⟩ :=
    select_sound view source input key selected selectedEq
  obtain ⟨cachedIncidence, cachedIncidenceRead, cachedSourceRead, actionRead, cachedTargetRead⟩ :=
    (cachedOccurrence_eq_some_iff view selected.val occurrence.1 occurrence.2.1 occurrence.2.2).mp
      occurrenceRead
  have sameIncidence : cachedIncidence = incidence :=
    Option.some.inj (cachedIncidenceRead.symm.trans incidenceRead)
  subst cachedIncidence
  have sameStart : occurrence.1 = start :=
    Option.some.inj (cachedSourceRead.symm.trans (by simpa only [sameSource] using sourceRead))
  obtain ⟨found, foundSource, target, slot, arrowBound, sourceBound, targetBound,
    foundRead, foundSourceRead, targetRead, slotRead, queried, opened, _⟩ :=
    admitted.occurrences selected occurrence.2.1 actionRead
  have sameFound : found = incidence := Option.some.inj (foundRead.symm.trans incidenceRead)
  subst found
  have sameFoundSource : foundSource = start :=
    Option.some.inj (foundSourceRead.symm.trans (by simpa only [sameSource] using sourceRead))
  subst foundSource
  have sameTarget : occurrence.2.2 = target :=
    Option.some.inj (cachedTargetRead.symm.trans targetRead)
  have cacheBound : selected.val < view.actions.val.length :=
    (List.getElem?_eq_some_iff.mp actionRead).1
  refine ⟨incidence, occurrence.2.1, target, incidenceRead, sameSource, ?_, sameKey,
    targetRead, ?_, ?_⟩
  · rw [← sameStart, ← sameTarget]
    exact occurrenceRead
  · exact ⟨incidence, start, target, slot, occurrence.2.1, arrowBound, sourceBound,
      targetBound, cacheBound, incidenceRead, foundSourceRead, targetRead, slotRead,
      actionRead, queried, rfl⟩
  · exact ⟨slot, queried, opened⟩

/-- Selected cache evidence and local readiness return the exact generated singleton.
The returned target is the selected incidence's target, with its literal label. -/
theorem selected_interpret_word_complete (MI : kripke.Model M S Action Err)
    (AE : core.cmp.Eq Action) (view : View M S Action Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (source : Std.Usize) (start : S)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (input : Action → I) (key : I) [DecidableEq I] (selected : Std.Usize)
    (selectedEq : select view source input key = some selected) (capacity : 1 ≤ CAP.val)
    (comparisons : WordComparisons MI AE view.quiver (alloc.vec.Vec.deref view.actions)
      (singletonWord selected).val) :
    ∃ (incidence : potentia.quiver.Incidence) (action : Action) (target : S)
      (execution : Execution M S Action Err V A CAP),
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source (singletonWord selected) =
        ok (.Ok execution) ∧ WordWitness MI view source (singletonWord selected) execution ∧
      execution.actions.val = [action] ∧
      view.quiver.arrows.val[selected.val]? = some incidence ∧ incidence.source = source ∧
      execution.path.target = incidence.target ∧
      view.quiver.vertices.val[execution.path.target.val]? = some target ∧
      cachedOccurrence view selected.val = some (start, action, target) ∧ input action = key ∧
      (Kripke.enumerated MI view.model).step start action target := by
  obtain ⟨incidence, action, target, incidenceRead, sameSource, occurrenceRead, sameKey,
    targetRead, rechecked, legal⟩ :=
    selected_occurrence MI view inspections admitted source start sourceRead input key selected selectedEq
  have sourceBound : source.val < V.val := by
    simpa only [view.quiver.vertices.property] using (List.getElem?_eq_some_iff.mp sourceRead).1
  obtain ⟨arrowBound, arrowValue⟩ := List.getElem?_eq_some_iff.mp incidenceRead
  have incidenceStep : (incidenceSystem view.quiver.arrows.val).step source selected incidence.target :=
    ⟨arrowBound, by simpa only [arrowValue] using sameSource, by simp only [arrowValue]⟩
  have path : (incidenceSystem view.quiver.arrows.val).Path
      (singletonWord selected).val source incidence.target := .cons incidenceStep (.nil _)
  have pairs : List.Forall₂
      (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
      (singletonWord selected).val [action] := .cons rechecked .nil
  obtain ⟨execution, returned, witness, endpoint, actionsEqual⟩ :=
    interpret_word_complete MI AE view source incidence.target (singletonWord selected) [action]
      sourceBound (by simpa only [singletonWord, List.length_cons, List.length_nil] using capacity)
      path pairs comparisons
  exact ⟨incidence, action, target, execution, returned, witness, actionsEqual, incidenceRead,
    sameSource, endpoint, by simpa only [endpoint] using targetRead, occurrenceRead, sameKey, legal⟩

/-- Actual construction and a passing required-input check execute each listed
key at this supplied current row. No global source representation is required. -/
theorem required_interpret_word_of_new_checked (MI : kripke.Model M S Action Err)
    (AE : core.cmp.Eq Action) (model : M) (states : Array S V)
    (arrows : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (inspections : Std.Usize) (neSound : NeAcceptSound MI) (view : View M S Action Err V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view))
    (source : Std.Usize) (start : S)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (invariant : S → Prop) (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I]
    (checked : RequiredInputs.check view invariant project input required = true)
    (initial : invariant start) (key : I) (needed : key ∈ required (project start))
    (capacity : 1 ≤ CAP.val) (comparisons : ViewComparisons MI AE view) :
    ∃ (selected : Std.Usize) (incidence : potentia.quiver.Incidence) (action : Action) (target : S)
      (execution : Execution M S Action Err V A CAP),
      select view source input key = some selected ∧
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source (singletonWord selected) =
        ok (.Ok execution) ∧ WordWitness MI view source (singletonWord selected) execution ∧
      execution.actions.val = [action] ∧
      view.quiver.arrows.val[selected.val]? = some incidence ∧ incidence.source = source ∧
      execution.path.target = incidence.target ∧
      view.quiver.vertices.val[execution.path.target.val]? = some target ∧
      cachedOccurrence view selected.val = some (start, action, target) ∧ input action = key ∧
      (Kripke.enumerated MI view.model).step start action target := by
  obtain ⟨selected, selectedEq⟩ := select_complete_of_checked view source start sourceRead
    invariant project input required checked initial key needed
  have admitted := (view_new_success MI AE model states arrows slots inspections neSound view
    viewReturned).2.2.2.2
  have wordComparisons : WordComparisons MI AE view.quiver (alloc.vec.Vec.deref view.actions)
      (singletonWord selected).val := by
    intro arrow _
    exact ⟨comparisons.1 arrow, comparisons.2 arrow⟩
  obtain ⟨incidence, action, target, execution, returned, witness, actionsEqual, incidenceRead,
    sameSource, endpoint, targetRead, occurrenceRead, sameKey, legal⟩ :=
    selected_interpret_word_complete MI AE view inspections admitted source start sourceRead
      input key selected selectedEq capacity wordComparisons
  exact ⟨selected, incidence, action, target, execution, selectedEq, returned, witness,
    actionsEqual, incidenceRead, sameSource, endpoint, targetRead, occurrenceRead, sameKey, legal⟩

/-- Already supplied calibration evidence transports this exact selected action
and represented target and supplies invariant closure. A required list does not
construct the full calibration sample premise. -/
theorem selected_calibration (MI : kripke.Model M S Action Err) (AE : core.cmp.Eq Action)
    (view : View M S Action Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (source : Std.Usize) (start : S)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (input : Action → I) (key : I) [DecidableEq I] (selected : Std.Usize)
    (selectedEq : select view source input key = some selected) (capacity : 1 ≤ CAP.val)
    (comparisons : WordComparisons MI AE view.quiver (alloc.vec.Vec.deref view.actions)
      (singletonWord selected).val)
    (reference : LTS Q B) (invariant : S → Prop) (project : S → Q) (observed : Action → B)
    (evidence : Minerva.Transition.Calibration.Evidence (Kripke.enumerated MI view.model)
      reference invariant project input observed) (initial : invariant start) :
    ∃ (incidence : potentia.quiver.Incidence) (action : Action) (target : S)
      (execution : Execution M S Action Err V A CAP),
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source (singletonWord selected) =
        ok (.Ok execution) ∧ WordWitness MI view source (singletonWord selected) execution ∧
      execution.actions.val = [action] ∧
      view.quiver.arrows.val[selected.val]? = some incidence ∧ incidence.source = source ∧
      execution.path.target = incidence.target ∧
      view.quiver.vertices.val[execution.path.target.val]? = some target ∧
      cachedOccurrence view selected.val = some (start, action, target) ∧ input action = key ∧
      reference.Path (execution.actions.val.map observed) (project start) (project target) ∧
      invariant target := by
  obtain ⟨incidence, action, target, execution, returned, witness, actionsEqual, incidenceRead,
    sameSource, endpoint, targetRead, occurrenceRead, sameKey, legal⟩ :=
    selected_interpret_word_complete MI AE view inspections admitted source start sourceRead
      input key selected selectedEq capacity comparisons
  have transported := evidence.path (LTS.Path.cons legal (.nil _)) initial
  exact ⟨incidence, action, target, execution, returned, witness, actionsEqual, incidenceRead,
    sameSource, endpoint, targetRead, occurrenceRead, sameKey,
    by simpa only [actionsEqual] using transported.1, transported.2⟩

end Minerva.Verification.KripkeQuiver.RequiredInputSelection

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.select' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.select

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_sound

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_none_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_none_iff

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_le_of_match' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_le_of_match

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_complete_of_offers' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_complete_of_offers

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_complete_of_checked' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.select_complete_of_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.singletonWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.singletonWord

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.selected_interpret_word_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.selected_interpret_word_complete

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.required_interpret_word_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.required_interpret_word_of_new_checked

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelection.selected_calibration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelection.selected_calibration
