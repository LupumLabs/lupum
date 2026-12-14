import Minerva.Transition.RequiredInputs
import Minerva.Verification.KripkeQuiver.CacheUniformity

/-! Finite stored rows certify required inputs at the literal current source.
The check reads no callbacks; global source representation remains separate. -/

namespace Minerva.Verification.KripkeQuiver.RequiredInputs

open Aeneas Aeneas.Std Result
open minerva
open CacheUniformity (cachedOccurrence cachedOccurrence_eq_some_iff RepresentedSources)

variable {M S Action Err Q I : Type} {V A : Std.Usize}

private def HasKey (view : View M S Action Err V A) (vertex : Nat)
    (input : Action → I) (key : I) : Prop :=
  ∃ index incidence occurrence,
    index < view.quiver.arrows.val.length ∧
    view.quiver.arrows.val[index]? = some incidence ∧
    cachedOccurrence view index = some occurrence ∧
    incidence.source.val = vertex ∧ input occurrence.2.1 = key

/-- All occurrences decode, and every invariant numeric row offers each declared key. -/
def CacheOffers (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (required : Q → List I) : Prop :=
  view.actions.val.length = view.quiver.arrows.val.length ∧
    (∀ index, index < view.quiver.arrows.val.length →
      ∃ occurrence, cachedOccurrence view index = some occurrence) ∧
    ∀ vertex source, vertex < view.quiver.vertices.val.length →
      view.quiver.vertices.val[vertex]? = some source → invariant source →
      ∀ key ∈ required (project source), HasKey view vertex input key

private def readableCheck (view : View M S Action Err V A) : Bool :=
  (List.range view.quiver.arrows.val.length).all (fun index => (cachedOccurrence view index).isSome)

private theorem readableCheck_iff (view : View M S Action Err V A) :
    readableCheck view = true ↔
      ∀ index, index < view.quiver.arrows.val.length →
        ∃ occurrence, cachedOccurrence view index = some occurrence := by
  simp only [readableCheck, List.all_eq_true]
  constructor
  · intro readable index bound
    have found := readable index (List.mem_range.mpr bound)
    cases read : cachedOccurrence view index with
    | none => simp [read] at found
    | some occurrence => exact ⟨occurrence, rfl⟩
  · intro readable index member
    obtain ⟨occurrence, read⟩ := readable index (List.mem_range.mp member)
    simp only [read, Option.isSome_some]

private def hasKey (view : View M S Action Err V A) (vertex : Nat)
    (input : Action → I) (key : I) [DecidableEq I] : Bool :=
  (List.range view.quiver.arrows.val.length).any (fun index =>
    match view.quiver.arrows.val[index]?, cachedOccurrence view index with
    | some incidence, some occurrence =>
        decide (incidence.source.val = vertex ∧ input occurrence.2.1 = key)
    | _, _ => false)

private theorem hasKey_iff (view : View M S Action Err V A) (vertex : Nat)
    (input : Action → I) (key : I) [DecidableEq I] :
    hasKey view vertex input key = true ↔ HasKey view vertex input key := by
  simp only [hasKey, List.any_eq_true]
  constructor
  · rintro ⟨index, member, found⟩
    cases incidenceRead : view.quiver.arrows.val[index]? with
    | none => simp [incidenceRead] at found
    | some incidence =>
        cases occurrenceRead : cachedOccurrence view index with
        | none => simp [incidenceRead, occurrenceRead] at found
        | some occurrence =>
            have agreement : incidence.source.val = vertex ∧ input occurrence.2.1 = key := by
              simpa only [incidenceRead, occurrenceRead, decide_eq_true_eq] using found
            exact ⟨index, incidence, occurrence, List.mem_range.mp member,
              incidenceRead, occurrenceRead, agreement.1, agreement.2⟩
  · rintro ⟨index, incidence, occurrence, bound, incidenceRead, occurrenceRead, source, keyRead⟩
    exact ⟨index, List.mem_range.mpr bound, by simp [incidenceRead, occurrenceRead, source, keyRead]⟩

private def rowsCheck (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I] : Bool :=
  (List.range view.quiver.vertices.val.length).all (fun vertex =>
    match view.quiver.vertices.val[vertex]? with
    | none => false
    | some source =>
        if invariant source then
          (required (project source)).all (fun key => hasKey view vertex input key) else true)

private theorem rowsCheck_iff (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I] :
    rowsCheck view invariant project input required = true ↔
      ∀ vertex source, vertex < view.quiver.vertices.val.length →
        view.quiver.vertices.val[vertex]? = some source → invariant source →
        ∀ key ∈ required (project source), HasKey view vertex input key := by
  simp only [rowsCheck, List.all_eq_true]
  constructor
  · intro checked vertex source bound sourceRead initial key member
    have current := checked vertex (List.mem_range.mpr bound)
    simp only [sourceRead, if_pos initial, List.all_eq_true] at current
    exact (hasKey_iff view vertex input key).mp (current key member)
  · intro offered vertex member
    have bound := List.mem_range.mp member
    cases sourceRead : view.quiver.vertices.val[vertex]? with
    | none =>
        have outside := List.getElem?_eq_none_iff.mp sourceRead
        omega
    | some source =>
        by_cases initial : invariant source
        · simp only [if_pos initial, List.all_eq_true]
          intro key member
          exact (hasKey_iff view vertex input key).mpr
            (offered vertex source bound sourceRead initial key member)
        · simp only [if_neg initial]

/-- Bounded all/any scans retain numeric occurrences and reject every missing read.
List-backed reads and repeated row scans do not have constant-time array cost. -/
def check (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I] : Bool :=
  decide (view.actions.val.length = view.quiver.arrows.val.length) &&
    (readableCheck view && rowsCheck view invariant project input required)

theorem check_iff (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I] :
    check view invariant project input required = true ↔
      CacheOffers view invariant project input required := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, readableCheck_iff, rowsCheck_iff, CacheOffers]

/-- Current-row matches and exact admission produce legal required inputs. -/
theorem reflects_of_admitted (MI : kripke.Model M S Action Err)
    (view : View M S Action Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (required : Q → List I)
    (represented : RepresentedSources view invariant)
    (offered : CacheOffers view invariant project input required) :
    Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated MI view.model)
      invariant project input (fun state key => key ∈ required state) := by
  intro source key initial needed
  obtain ⟨vertex, vertexBound, sourceRead⟩ := represented source initial
  have numericBound : vertex.val < view.quiver.vertices.val.length := by
    simpa only [view.quiver.vertices.property] using vertexBound
  obtain ⟨index, incidence, occurrence, indexBound, incidenceRead, occurrenceRead,
    incidenceSource, sameKey⟩ := offered.2.2 vertex.val source numericBound sourceRead initial key needed
  obtain ⟨_, _, _, actionRead, _⟩ :=
    (cachedOccurrence_eq_some_iff view index occurrence.1 occurrence.2.1 occurrence.2.2).mp occurrenceRead
  let arrow := Std.Usize.ofNatCore index (by
    have arrayLength := view.quiver.arrows.property
    have scalarBound := A.hBounds
    omega)
  have arrowValue : arrow.val = index := by simp [arrow]
  obtain ⟨foundIncidence, foundSource, target, slot, _, _, _, foundIncidenceRead,
    foundSourceRead, _, _, queried, opened, _⟩ :=
    admitted.occurrences arrow occurrence.2.1 (by simpa only [arrowValue] using actionRead)
  have sameIncidence : foundIncidence = incidence :=
    Option.some.inj (foundIncidenceRead.symm.trans (by simpa only [arrowValue] using incidenceRead))
  subst foundIncidence
  have sameSource : foundSource = source :=
    Option.some.inj (foundSourceRead.symm.trans (by simpa only [incidenceSource] using sourceRead))
  refine ⟨target, occurrence.2.1, ⟨slot, ?_, ?_⟩, sameKey⟩
  · simpa only [Kripke.Slot, sameSource] using queried
  · simpa only [sameSource] using opened

/-- The certificate is bound to the actual returned view and its literal sources. -/
theorem reflects_of_new_checked (MI : kripke.Model M S Action Err) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action Err V A)
    (returned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections = ok (.Ok view))
    (invariant : S → Prop) (project : S → Q) (input : Action → I) (required : Q → List I)
    [DecidablePred invariant] [DecidableEq I]
    (represented : RepresentedSources view invariant)
    (checked : check view invariant project input required = true) :
    Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated MI view.model)
      invariant project input (fun state key => key ∈ required state) :=
  reflects_of_admitted MI view inspections
    (view_new_success MI AE model states arrows slots inspections neSound view returned).2.2.2.2
    invariant project input required represented ((check_iff view invariant project input required).mp checked)

end Minerva.Verification.KripkeQuiver.RequiredInputs

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputs.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputs.check_iff

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputs.reflects_of_admitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputs.reflects_of_admitted

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputs.reflects_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputs.reflects_of_new_checked
