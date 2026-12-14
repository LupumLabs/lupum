import Kripke.Funs
import Kripke.Semantics
import Minerva.Verification.KripkeQuiver.Basic
import Minerva.Verification.KripkeQuiver.Matching

/-! Successful row admission retains actual callbacks before a genuine first end.
    The state inequality method has its own one-way soundness premise. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- An accepted false inequality answer is literal state equality. -/
def NeAcceptSound (MI : kripke.Model M S Action E) : Prop :=
  ∀ x y, MI.corecmpEqInst.partialEqInst.ne x y = ok false → x = y

/-- Equality soundness suffices when the actual inequality method is the default. -/
theorem NeAcceptSound.of_default (MI : kripke.Model M S Action E)
    (stateSound : Kripke.EqSound MI)
    (usesDefault : ∀ x y, MI.corecmpEqInst.partialEqInst.ne x y =
      core.cmp.PartialEq.ne.trait_default MI.corecmpEqInst.partialEqInst x y) :
    NeAcceptSound MI := by
  intro x y accepted
  rw [usesDefault x y] at accepted
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at accepted
  cases answered : MI.corecmpEqInst.partialEqInst.eq x y with
  | fail error => simp [answered] at accepted
  | div => simp [answered] at accepted
  | ok equal =>
    cases equal with
    | false => simp [answered] at accepted
    | true => exact stateSound x y answered

/-- One retained action has its exact numeric occurrence, endpoints, callback,
and open earlier-slot prefix. Equal state labels do not identify occurrences. -/
def ObservedOccurrence (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (arrow : Std.Usize) (action : Action) : Prop :=
  ∃ incidence source target slot,
    arrow.val < A.val ∧ incidence.source.val < V.val ∧ incidence.target.val < V.val ∧
    quiver.arrows.val[arrow.val]? = some incidence ∧
    quiver.vertices.val[incidence.source.val]? = some source ∧
    quiver.vertices.val[incidence.target.val]? = some target ∧
    slots.val[arrow.val]? = some slot ∧
    MI.successor model source slot = ok (.Ok (.Step action target)) ∧
    Kripke.Open MI model source slot ∧
    ∀ other, MatchesOccurrence quiver.arrows slots incidence.source slot other → other = arrow

/-- Every occupied observation slot records a sound occurrence. -/
def ObservationsSound (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (observed : Array (Option Action) A) : Prop :=
  ∀ arrow action, observed.val[arrow.val]? = some (some action) →
    ObservedOccurrence MI model quiver slots arrow action

/-- A real end marker occurs within the budget, after only non-end answers. -/
def RowEnded (MI : kripke.Model M S Action E) (model : M)
    (source : S) (inspections : Std.Usize) : Prop :=
  ∃ stop, stop.val < inspections.val ∧
    MI.successor model source stop = ok (.Ok .End) ∧ Kripke.Open MI model source stop

/-- Every enabled slot has a unique numeric source/slot occurrence. -/
def RowMatches (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) : Prop :=
  ∀ slot action target, Kripke.Slot MI model source slot (.Step action target) →
    Kripke.Open MI model source slot →
    ∃ arrow, MatchesOccurrence quiver.arrows slots vertex slot arrow ∧
      ∀ other, MatchesOccurrence quiver.arrows slots vertex slot other → other = arrow

/-- Exact reads recover openness without exposing the occurrence's field order. -/
theorem ObservedOccurrence.open (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (arrow : Std.Usize) (action : Action) (incidence : potentia.quiver.Incidence)
    (source : S) (slot : Std.Usize)
    (observed : ObservedOccurrence MI model quiver slots arrow action)
    (readIncidence : quiver.arrows.val[arrow.val]? = some incidence)
    (readSource : quiver.vertices.val[incidence.source.val]? = some source)
    (readSlot : slots.val[arrow.val]? = some slot) : Kripke.Open MI model source slot := by
  obtain ⟨found, foundSource, _, foundSlot, _, _, _, foundIncidence, foundLabel,
    _, foundSlotRead, _, opened, _⟩ := observed
  have sameIncidence : found = incidence := Option.some.inj (foundIncidence.symm.trans readIncidence)
  subst found
  have sameSource : foundSource = source := Option.some.inj (foundLabel.symm.trans readSource)
  have sameSlot : foundSlot = slot := Option.some.inj (foundSlotRead.symm.trans readSlot)
  simpa only [sameSource, sameSlot] using opened

private theorem array_read {T : Type} {N : Std.Usize} (array : Array T N)
    (index : Std.Usize) (value : T) (returned : Array.index_usize array index = ok value) :
    index.val < N.val ∧ array.val[index.val]? = some value := by
  cases read : array[index]? with
  | none => simp [Array.index_usize, read] at returned
  | some found =>
    have same : found = value := by simpa [Array.index_usize, read] using returned
    subst value
    have readValue : array.val[index.val]? = some found := by simpa using read
    have bound := (List.getElem?_eq_some_iff.mp readValue).choose
    exact ⟨by simpa only [array.property] using bound, rfl⟩

private theorem open_next (MI : kripke.Model M S Action E) (model : M)
    (source : S) (slot next : Std.Usize) (reply : kripke.Successor S Action)
    (opened : Kripke.Open MI model source slot) (nextValue : next.val = slot.val + 1)
    (queried : MI.successor model source slot = ok (.Ok reply)) (notEnd : reply ≠ .End) :
    Kripke.Open MI model source next := by
  intro earlier before
  by_cases old : earlier.val < slot.val
  · exact opened earlier old
  · have same : earlier = slot := UScalar.eq_of_val_eq (by omega)
    subst earlier
    exact ⟨reply, queried, notEnd⟩

private theorem observations_set (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (observed : Array (Option Action) A) (arrow : Std.Usize) (action : Action)
    (sound : ObservationsSound MI model quiver slots observed)
    (occurrence : ObservedOccurrence MI model quiver slots arrow action) :
    ObservationsSound MI model quiver slots (observed.set arrow (some action)) := by
  intro other value read
  by_cases same : other = arrow
  · subst other
    have bound : arrow.val < A.val := by
      obtain ⟨_, _, _, _, bound, _⟩ := occurrence
      exact bound
    have within : arrow.val < observed.val.length := by simpa only [observed.property] using bound
    have valueEqual : action = value := by
      simpa only [Array.set_val_eq, List.getElem?_set_self within, Option.some.injEq] using read
    exact valueEqual ▸ occurrence
  · have different : arrow.val ≠ other.val := by
      intro equal
      exact same (UScalar.eq_of_val_eq equal.symm)
    apply sound other value
    simpa only [Array.set_val_eq, List.getElem?_set_ne different] using read

private def RowMatchedPrefix (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) (count : Nat) : Prop :=
  ∀ slot action target, slot.val < count →
    Kripke.Slot MI model source slot (.Step action target) →
    ∃ arrow, MatchesOccurrence quiver.arrows slots vertex slot arrow ∧
      ∀ other, MatchesOccurrence quiver.arrows slots vertex slot other → other = arrow

private theorem matches_next (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) (current next : Std.Usize)
    (matched : RowMatchedPrefix MI model quiver slots vertex source current.val)
    (nextValue : next.val = current.val + 1)
    (currentMatch : ∀ action target, Kripke.Slot MI model source current (.Step action target) →
      ∃ arrow, MatchesOccurrence quiver.arrows slots vertex current arrow ∧
        ∀ other, MatchesOccurrence quiver.arrows slots vertex current other → other = arrow) :
    RowMatchedPrefix MI model quiver slots vertex source next.val := by
  intro slot action target before stepped
  by_cases earlier : slot.val < current.val
  · exact matched slot action target earlier stepped
  · have same : slot = current := UScalar.eq_of_val_eq (by omega)
    subst slot
    exact currentMatch action target stepped

private structure RowInvariant (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) (inspections : Std.Usize)
    (state : core.ops.range.Range Std.Usize × Array (Option Action) A) : Prop where
  ending : state.1.end = inspections
  within : state.1.start.val ≤ inspections.val
  opened : Kripke.Open MI model source state.1.start
  observations : ObservationsSound MI model quiver slots state.2
  matchedPrefix : RowMatchedPrefix MI model quiver slots vertex source state.1.start.val

private def RowResult (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) (inspections : Std.Usize)
    (result : core.result.Result (Array (Option Action) A) (kripke_quiver.AdmissionError E)) :
    Prop :=
  match result with
  | .Err _ => True
  | .Ok observed => ObservationsSound MI model quiver slots observed ∧
      RowEnded MI model source inspections ∧ RowMatches MI model quiver slots vertex source

private theorem row_body (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) (inspections : Std.Usize)
    (sourceRead : quiver.vertices.val[vertex.val]? = some source)
    (stateSound : NeAcceptSound MI)
    (iter : core.ops.range.Range Std.Usize) (observed : Array (Option Action) A)
    (valid : RowInvariant MI model quiver slots vertex source inspections (iter, observed)) :
    Returns (kripke_quiver.ClosedView.admit_row_loop.body MI AE model quiver slots
      vertex inspections iter observed) (fun result => match result with
      | .cont next => RowInvariant MI model quiver slots vertex source inspections next
      | .done value => RowResult MI model quiver slots vertex source inspections value) := by
  unfold kripke_quiver.ClosedView.admit_row_loop.body
  by_cases before : iter.start.val < iter.end.val
  · obtain ⟨⟨selected, next⟩, advanced, chosen, nextValue, nextEnd⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter before)
    subst selected
    rw [advanced]
    simp only [bind_tc_ok, potentia.quiver.Quiv.labels]
    dsimp! only
    rw [returns_bind]
    intro foundSource indexedSource
    have ⟨vertexBound, labelRead⟩ := array_read quiver.vertices vertex foundSource indexedSource
    have labelEqual : foundSource = source := Option.some.inj (labelRead.symm.trans sourceRead)
    subst foundSource
    have ending : iter.end = inspections := valid.ending
    have slotBound : iter.start.val < inspections.val := by simpa only [ending] using before
    have nextBound : next.start.val ≤ inspections.val := by omega
    have nextEnding : next.end = inspections := nextEnd.trans valid.ending
    rw [returns_bind]
    intro reply queried
    cases reply with
    | Err error => simp [Returns, RowResult]
    | Ok reply =>
      cases reply with
      | Disabled =>
        rw [returns_ok]
        refine ⟨nextEnding, nextBound,
          open_next MI model source iter.start next.start .Disabled valid.opened nextValue
            queried (by simp), valid.observations, ?_⟩
        apply matches_next MI model quiver slots vertex source iter.start next.start
          valid.matchedPrefix nextValue
        intro action target stepped
        cases Kripke.Slot.unique MI model stepped queried
      | End =>
        rw [returns_ok]
        refine ⟨valid.observations, ⟨iter.start, slotBound, queried, valid.opened⟩, ?_⟩
        intro slot action target stepped opened
        exact valid.matchedPrefix slot action target
          (Kripke.step_lt_end MI model stepped opened queried) stepped
      | Step action state =>
        simp only [potentia.quiver.Quiv.incidences, bind_tc_ok]
        rw [returns_bind]
        intro matchResult matched
        cases matchResult with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            Returns, RowResult]
        | Ok arrow =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
          have ⟨matching, unique⟩ := matching_arrow_success MI AE quiver.arrows slots
            vertex iter.start arrow matched
          have currentMatch : ∃ selected,
              MatchesOccurrence quiver.arrows slots vertex iter.start selected ∧
              ∀ other, MatchesOccurrence quiver.arrows slots vertex iter.start other →
                other = selected := ⟨arrow, matching, unique⟩
          obtain ⟨matchingIncidence, arrowBound, matchingRead, matchingSource, slotRead⟩ := matching
          rw [returns_bind]
          intro incidence indexedIncidence
          have ⟨_, incidenceRead⟩ := array_read quiver.arrows arrow incidence indexedIncidence
          have sameIncidence : matchingIncidence = incidence :=
            Option.some.inj (matchingRead.symm.trans incidenceRead)
          subst matchingIncidence
          simp only [potentia.quiver.Incidence.impl.target, bind_tc_ok]
          rw [returns_bind]
          intro target indexedTarget
          have ⟨targetBound, targetRead⟩ :=
            array_read quiver.vertices incidence.target target indexedTarget
          rw [returns_bind]
          intro unequal checkedTarget
          cases unequal with
          | true => simp [Returns, RowResult]
          | false =>
            have targetEqual : state = target := stateSound state target checkedTarget
            have occurrence : ObservedOccurrence MI model quiver slots arrow action := by
              refine ⟨incidence, source, target, iter.start, arrowBound, ?_, targetBound,
                incidenceRead, ?_, targetRead, slotRead, ?_, valid.opened, ?_⟩
              · simpa only [matchingSource] using vertexBound
              · simpa only [matchingSource] using sourceRead
              · simpa only [targetEqual] using queried
              · simpa only [matchingSource] using unique
            have observedBound : arrow.val < observed.length := by
              simpa only [Array.length, observed.property] using arrowBound
            simp only [Bool.false_or, UScalar.lt_equiv, arrowBound, decide_true,
              massert, bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨⟨old, back⟩, mutableRead, oldValue, backValue⟩ := spec_imp_exists
              (Array.index_mut_usize_spec observed arrow observedBound)
            rw [mutableRead]
            simp only [bind_tc_ok]
            dsimp! only
            have restored : back old = observed := by
              rw [backValue, oldValue]
              exact Array.set_getElem_eq observed arrow observedBound
            rw [restored]
            obtain ⟨updated, updateRead, updatedValue⟩ := spec_imp_exists
              (Array.update_spec observed arrow (some action) observedBound)
            rw [updateRead]
            simp only [bind_tc_ok]
            rw [returns_ok]
            refine ⟨nextEnding, nextBound,
              open_next MI model source iter.start next.start (.Step action state)
                valid.opened nextValue queried (by simp), ?_, ?_⟩
            · rw [updatedValue]
              exact observations_set MI model quiver slots observed arrow action
                valid.observations occurrence
            · exact matches_next MI model quiver slots vertex source iter.start next.start
                valid.matchedPrefix nextValue (fun _ _ _ => currentMatch)
  · obtain ⟨⟨selected, next⟩, exhausted, noneSelected, sameRange⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    subst selected
    rw [exhausted]
    simp [Returns, RowResult]

private theorem row_loop (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (vertex : Std.Usize) (source : S) (inspections : Std.Usize)
    (sourceRead : quiver.vertices.val[vertex.val]? = some source)
    (stateSound : NeAcceptSound MI)
    (state : core.ops.range.Range Std.Usize × Array (Option Action) A)
    (valid : RowInvariant MI model quiver slots vertex source inspections state) :
    Returns (kripke_quiver.ClosedView.admit_row_loop MI AE state.1 model quiver slots
      state.2 vertex inspections) (RowResult MI model quiver slots vertex source inspections) := by
  unfold kripke_quiver.ClosedView.admit_row_loop
  apply returns_loop (inv := RowInvariant MI model quiver slots vertex source inspections)
  · rintro ⟨iter, observed⟩ valid
    dsimp only
    intro result returned
    have checked := row_body MI AE model quiver slots vertex source inspections sourceRead
      stateSound iter observed valid result returned
    cases result <;> exact checked
  · exact valid

/-- One actual loop proves cache soundness, first end, and numeric match coverage. -/
theorem admit_row_evidence (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (observed output : Array (Option Action) A) (vertex : Std.Usize) (source : S)
    (inspections : Std.Usize)
    (sourceRead : quiver.vertices.val[vertex.val]? = some source)
    (stateSound : NeAcceptSound MI)
    (incoming : ObservationsSound MI model quiver slots observed)
    (returned : kripke_quiver.ClosedView.admit_row MI AE model quiver slots observed
      vertex inspections = ok (.Ok output)) :
    ObservationsSound MI model quiver slots output ∧ RowEnded MI model source inspections ∧
      RowMatches MI model quiver slots vertex source := by
  unfold kripke_quiver.ClosedView.admit_row at returned
  have valid : RowInvariant MI model quiver slots vertex source inspections
      (⟨0#usize, inspections⟩, observed) := by
    refine ⟨rfl, by simp, ?_, incoming, ?_⟩
    · intro earlier before
      simp at before
    · intro slot action target before _
      simp at before
  exact row_loop MI AE model quiver slots vertex source inspections sourceRead stateSound
    _ valid _ returned

/-- Successful generated admission preserves observation soundness, records
exact open callback occurrences, and reaches a real end before its budget. -/
theorem admit_row_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (observed output : Array (Option Action) A) (vertex : Std.Usize) (source : S)
    (inspections : Std.Usize)
    (sourceRead : quiver.vertices.val[vertex.val]? = some source)
    (stateSound : NeAcceptSound MI)
    (incoming : ObservationsSound MI model quiver slots observed)
    (returned : kripke_quiver.ClosedView.admit_row MI AE model quiver slots observed
      vertex inspections = ok (.Ok output)) :
    ObservationsSound MI model quiver slots output ∧ RowEnded MI model source inspections := by
  have evidence := admit_row_evidence MI AE model quiver slots observed output vertex source
    inspections sourceRead stateSound incoming returned
  exact ⟨evidence.1, evidence.2.1⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.NeAcceptSound.of_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.NeAcceptSound.of_default

/-- info: 'Minerva.Verification.KripkeQuiver.ObservedOccurrence.open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.ObservedOccurrence.open

/-- info: 'Minerva.Verification.KripkeQuiver.admit_row_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_row_success

/-- info: 'Minerva.Verification.KripkeQuiver.admit_row_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_row_evidence
