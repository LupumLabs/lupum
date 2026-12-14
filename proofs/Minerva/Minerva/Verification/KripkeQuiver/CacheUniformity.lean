import Minerva.Verification.KripkeQuiver.Admission
import Minerva.Transition.Calibration

/-! Finite cache agreement certifies uniformity on represented invariant sources. -/

namespace Minerva.Verification.KripkeQuiver.CacheUniformity

open Aeneas Aeneas.Std Result
open minerva

variable {M S Action Err Q I B : Type} {V A : Std.Usize}

/-- Read one numeric occurrence without defaults or model calls. -/
def cachedOccurrence (view : View M S Action Err V A) (index : Nat) : Option (S × Action × S) := do
  let incidence ← view.quiver.arrows.val[index]?
  let source ← view.quiver.vertices.val[incidence.source.val]?
  let action ← view.actions.val[index]?
  let target ← view.quiver.vertices.val[incidence.target.val]?
  some (source, action, target)

theorem cachedOccurrence_eq_some_iff (view : View M S Action Err V A) (index : Nat)
    (source : S) (action : Action) (target : S) :
    cachedOccurrence view index = some (source, action, target) ↔
      ∃ incidence, view.quiver.arrows.val[index]? = some incidence ∧
        view.quiver.vertices.val[incidence.source.val]? = some source ∧
        view.actions.val[index]? = some action ∧
        view.quiver.vertices.val[incidence.target.val]? = some target := by
  simp [cachedOccurrence, Option.bind_eq_some_iff]

/-- Every invariant source has a literal, bounded vertex representation. -/
def RepresentedSources (view : View M S Action Err V A) (invariant : S → Prop) : Prop :=
  ∀ state, invariant state → ∃ vertex : Std.Usize, vertex.val < V.val ∧
    view.quiver.vertices.val[vertex.val]? = some state

private abbrev PairAgrees (invariant : S → Prop) (project : S → Q) (input : Action → I)
    (observed : Action → B) (left right : S × Action × S) : Prop :=
  invariant left.1 → invariant right.1 → project left.1 = project right.1 →
    input left.2.1 = input right.2.1 →
    project left.2.2 = project right.2.2 ∧ observed left.2.1 = observed right.2.1

/-- Every occurrence decodes; equal projected sources and keys agree on their outcomes. -/
def CacheConsistent (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (observed : Action → B) : Prop :=
  view.actions.val.length = view.quiver.arrows.val.length ∧
    (∀ index, index < view.quiver.arrows.val.length →
      ∃ occurrence, cachedOccurrence view index = some occurrence) ∧
    ∀ first second left right,
      first < view.quiver.arrows.val.length → second < view.quiver.arrows.val.length →
      cachedOccurrence view first = some left → cachedOccurrence view second = some right →
      invariant left.1 → invariant right.1 → project left.1 = project right.1 →
      input left.2.1 = input right.2.1 →
      project left.2.2 = project right.2.2 ∧ observed left.2.1 = observed right.2.1

private def decode (view : View M S Action Err V A) : List Nat → Option (List (S × Action × S))
  | [] => some []
  | index :: rest => do
      let first ← cachedOccurrence view index
      let suffix ← decode view rest
      some (first :: suffix)

private theorem decode_readable (view : View M S Action Err V A)
    {indices : List Nat} {rows : List (S × Action × S)}
    (decoded : decode view indices = some rows) :
    ∀ index ∈ indices, ∃ occurrence, cachedOccurrence view index = some occurrence := by
  induction indices generalizing rows with
  | nil => simp
  | cons index rest ih =>
      cases firstRead : cachedOccurrence view index with
      | none => simp [decode, firstRead] at decoded
      | some first =>
          cases suffixRead : decode view rest with
          | none => simp [decode, firstRead, suffixRead] at decoded
          | some suffix =>
              intro queried member
              rcases List.mem_cons.mp member with rfl | later
              · exact ⟨first, firstRead⟩
              · exact ih suffixRead queried later

private theorem decode_exists (view : View M S Action Err V A) (indices : List Nat)
    (readable : ∀ index ∈ indices, ∃ occurrence, cachedOccurrence view index = some occurrence) :
    ∃ rows, decode view indices = some rows := by
  induction indices with
  | nil => exact ⟨[], rfl⟩
  | cons index rest ih =>
      obtain ⟨first, firstRead⟩ := readable index (List.mem_cons_self ..)
      obtain ⟨suffix, suffixRead⟩ := ih (fun queried member =>
        readable queried (List.mem_cons_of_mem _ member))
      exact ⟨first :: suffix, by simp [decode, firstRead, suffixRead]⟩

private theorem decode_mem_iff (view : View M S Action Err V A)
    {indices : List Nat} {rows : List (S × Action × S)}
    (decoded : decode view indices = some rows) (occurrence : S × Action × S) :
    occurrence ∈ rows ↔ ∃ index, index ∈ indices ∧ cachedOccurrence view index = some occurrence := by
  induction indices generalizing rows with
  | nil =>
      have empty : rows = [] := by simpa [decode] using decoded.symm
      subst rows
      simp
  | cons index rest ih =>
      cases firstRead : cachedOccurrence view index with
      | none => simp [decode, firstRead] at decoded
      | some first =>
          cases suffixRead : decode view rest with
          | none => simp [decode, firstRead, suffixRead] at decoded
          | some suffix =>
              have same : first :: suffix = rows := by simpa [decode, firstRead, suffixRead] using decoded
              subst rows
              constructor
              · intro member
                rcases List.mem_cons.mp member with rfl | later
                · exact ⟨index, List.mem_cons_self .., firstRead⟩
                · obtain ⟨queried, inside, read⟩ := (ih suffixRead).mp later
                  exact ⟨queried, List.mem_cons_of_mem _ inside, read⟩
              · rintro ⟨queried, member, read⟩
                rcases List.mem_cons.mp member with sameIndex | later
                · subst queried
                  have sameRow : first = occurrence := Option.some.inj (firstRead.symm.trans read)
                  exact List.mem_cons.mpr (Or.inl sameRow.symm)
                · exact List.mem_cons_of_mem _ ((ih suffixRead).mpr ⟨queried, later, read⟩)

private def pairsCheck (invariant : S → Prop) (project : S → Q) (input : Action → I)
    (observed : Action → B) [DecidablePred invariant] [DecidableEq Q] [DecidableEq I] [DecidableEq B]
    (rows : List (S × Action × S)) : Bool :=
  rows.all (fun left => rows.all (fun right => decide (PairAgrees invariant project input observed left right)))

private theorem pairsCheck_eq_true (invariant : S → Prop) (project : S → Q) (input : Action → I)
    (observed : Action → B) [DecidablePred invariant] [DecidableEq Q] [DecidableEq I] [DecidableEq B]
    (rows : List (S × Action × S)) :
    pairsCheck invariant project input observed rows = true ↔
      ∀ left ∈ rows, ∀ right ∈ rows, PairAgrees invariant project input observed left right := by
  simp only [pairsCheck, List.all_eq_true, decide_eq_true_eq]

/-- Decode every stored occurrence once, then compare all pairs without callbacks. -/
def check (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (observed : Action → B)
    [DecidablePred invariant] [DecidableEq Q] [DecidableEq I] [DecidableEq B] : Bool :=
  if view.actions.val.length = view.quiver.arrows.val.length then
    match decode view (List.range view.quiver.arrows.val.length) with
    | none => false
    | some rows => pairsCheck invariant project input observed rows
  else false

theorem check_iff (view : View M S Action Err V A) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (observed : Action → B)
    [DecidablePred invariant] [DecidableEq Q] [DecidableEq I] [DecidableEq B] :
    check view invariant project input observed = true ↔ CacheConsistent view invariant project input observed := by
  unfold check
  by_cases aligned : view.actions.val.length = view.quiver.arrows.val.length
  · simp only [if_pos aligned]
    cases decoded : decode view (List.range view.quiver.arrows.val.length) with
    | none =>
        constructor
        · intro impossible
          cases impossible
        · intro consistent
          obtain ⟨rows, returned⟩ := decode_exists view (List.range view.quiver.arrows.val.length)
            (fun index member => consistent.2.1 index (List.mem_range.mp member))
          rw [decoded] at returned
          cases returned
    | some rows =>
        rw [pairsCheck_eq_true]
        constructor
        · intro agrees
          refine ⟨aligned, ?_, ?_⟩
          · intro index bound
            exact decode_readable view decoded index (List.mem_range.mpr bound)
          · intro first second left right firstBound secondBound firstRead secondRead
            exact agrees left ((decode_mem_iff view decoded left).mpr
              ⟨first, List.mem_range.mpr firstBound, firstRead⟩)
              right ((decode_mem_iff view decoded right).mpr
                ⟨second, List.mem_range.mpr secondBound, secondRead⟩)
        · intro consistent left leftMember right rightMember
          obtain ⟨first, firstMember, firstRead⟩ := (decode_mem_iff view decoded left).mp leftMember
          obtain ⟨second, secondMember, secondRead⟩ := (decode_mem_iff view decoded right).mp rightMember
          exact consistent.2.2 first second left right (List.mem_range.mp firstMember)
            (List.mem_range.mp secondMember) firstRead secondRead
  · simp only [if_neg aligned]
    constructor
    · intro impossible
      cases impossible
    · intro consistent
      exact False.elim (aligned consistent.1)

/-- Complete admitted rows transfer finite cache agreement to the semantic domain. -/
theorem uniform_of_admitted_cache (MI : kripke.Model M S Action Err)
    (view : View M S Action Err V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (invariant : S → Prop)
    (project : S → Q) (input : Action → I) (observed : Action → B)
    (represented : RepresentedSources view invariant)
    (consistent : CacheConsistent view invariant project input observed) :
    Minerva.Transition.Calibration.Uniform (Kripke.enumerated MI view.model)
      invariant project input observed := by
  intro first₁ last₁ first₂ last₂ action₁ action₂ initial₁ initial₂ sameStart legal₁ legal₂ sameInput
  obtain ⟨vertex₁, bound₁, source₁⟩ := represented first₁ initial₁
  obtain ⟨vertex₂, bound₂, source₂⟩ := represented first₂ initial₂
  obtain ⟨slot₁, queried₁, open₁⟩ := legal₁
  obtain ⟨slot₂, queried₂, open₂⟩ := legal₂
  obtain ⟨arrow₁, incidence₁, arrowBound₁, incidenceRead₁, incidenceSource₁, _, _, targetRead₁, actionRead₁, _⟩ :=
    admitted.coverage MI view inspections vertex₁ first₁ slot₁ action₁ last₁ bound₁ source₁ queried₁ open₁
  obtain ⟨arrow₂, incidence₂, arrowBound₂, incidenceRead₂, incidenceSource₂, _, _, targetRead₂, actionRead₂, _⟩ :=
    admitted.coverage MI view inspections vertex₂ first₂ slot₂ action₂ last₂ bound₂ source₂ queried₂ open₂
  have sourceRead₁ : view.quiver.vertices.val[incidence₁.source.val]? = some first₁ := by
    simpa only [incidenceSource₁] using source₁
  have sourceRead₂ : view.quiver.vertices.val[incidence₂.source.val]? = some first₂ := by
    simpa only [incidenceSource₂] using source₂
  have read₁ : cachedOccurrence view arrow₁.val = some (first₁, action₁, last₁) :=
    (cachedOccurrence_eq_some_iff view arrow₁.val first₁ action₁ last₁).mpr
      ⟨incidence₁, incidenceRead₁, sourceRead₁, actionRead₁, targetRead₁⟩
  have read₂ : cachedOccurrence view arrow₂.val = some (first₂, action₂, last₂) :=
    (cachedOccurrence_eq_some_iff view arrow₂.val first₂ action₂ last₂).mpr
      ⟨incidence₂, incidenceRead₂, sourceRead₂, actionRead₂, targetRead₂⟩
  exact consistent.2.2 arrow₁.val arrow₂.val (first₁, action₁, last₁) (first₂, action₂, last₂)
    (by simpa only [view.quiver.arrows.property] using arrowBound₁)
    (by simpa only [view.quiver.arrows.property] using arrowBound₂)
    read₁ read₂ initial₁ initial₂ sameStart sameInput

/-- The exact generated constructor return anchors the checked cache certificate. -/
theorem uniform_of_new_checked (MI : kripke.Model M S Action Err) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action Err V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections = ok (.Ok view))
    (invariant : S → Prop) (project : S → Q) (input : Action → I) (observed : Action → B)
    [DecidablePred invariant] [DecidableEq Q] [DecidableEq I] [DecidableEq B]
    (represented : RepresentedSources view invariant)
    (checked : check view invariant project input observed = true) :
    Minerva.Transition.Calibration.Uniform (Kripke.enumerated MI view.model)
      invariant project input observed :=
  uniform_of_admitted_cache MI view inspections
    (view_new_success MI AE model states arrows slots inspections neSound view viewReturned).2.2.2.2
    invariant project input observed represented ((check_iff view invariant project input observed).mp checked)

end Minerva.Verification.KripkeQuiver.CacheUniformity

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformity.cachedOccurrence_eq_some_iff' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformity.cachedOccurrence_eq_some_iff

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformity.check_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformity.check_iff

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformity.uniform_of_admitted_cache' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformity.uniform_of_admitted_cache

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformity.uniform_of_new_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformity.uniform_of_new_checked
