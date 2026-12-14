import Kripke.Funs
import Minerva.Verification.KripkeQuiver.Basic
import Minerva.Verification.KripkeQuiver.Row
import Minerva.Verification.KripkeQuiver.Collection
import Minerva.Verification.KripkeQuiver.Word
import ResultModel.Dependent

/-! Successful constructor admission retains its inputs and observed occurrences.
    Native realization and initial-root admission remain separate obligations. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

private def QuiverRetained (vertices : Array S V)
    (arrows : Array potentia.quiver.Incidence A)
    (result : core.result.Result (potentia.quiver.Quiv S V A) potentia.error.QuivError) : Prop :=
  match result with
  | .Err _ => True
  | .Ok quiver => quiver.vertices = vertices ∧ quiver.arrows = arrows

private theorem quiver_body_retains (vertices : Array S V)
    (arrows : Array potentia.quiver.Incidence A)
    (iter : core.iter.adapters.enumerate.Enumerate
      (core.slice.iter.Iter potentia.quiver.Incidence)) :
    Returns (potentia.quiver.Quiv.new_loop.body vertices arrows iter)
      (fun result => match result with
        | .cont _ => True
        | .done value => QuiverRetained vertices arrows value) := by
  unfold potentia.quiver.Quiv.new_loop.body
  rw [returns_bind]
  rintro ⟨reply, nextIter⟩ _
  cases reply with
  | none => simp [Returns, QuiverRetained]
  | some pair =>
    rcases pair with ⟨arrow, incidence⟩
    dsimp! only
    rw [returns_bind]
    intro source _
    cases source with
    | Err error =>
      simp [Returns, QuiverRetained, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok accepted =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      rw [returns_bind]
      intro target _
      cases target <;>
        simp [Returns, QuiverRetained,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Successful actual incidence validation returns the original arrays. -/
theorem quiver_new_retains (vertices : Array S V)
    (arrows : Array potentia.quiver.Incidence A) (quiver : potentia.quiver.Quiv S V A)
    (returned : potentia.quiver.Quiv.new vertices arrows = ok (.Ok quiver)) :
    quiver.vertices = vertices ∧ quiver.arrows = arrows := by
  unfold potentia.quiver.Quiv.new at returned
  simp only [Array.to_slice, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok] at returned
  unfold potentia.quiver.Quiv.new_loop at returned
  have retained : ∀ iter, Returns
      (loop (fun iter => potentia.quiver.Quiv.new_loop.body vertices arrows iter) iter)
      (QuiverRetained vertices arrows) := by
    intro iter
    exact returns_loop _ (fun _ => True) _
      (fun iter _ result returned => by
        have retained := quiver_body_retains vertices arrows iter result returned
        cases result <;> exact retained) iter trivial
  exact retained _ _ returned

private def RowsEnded (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (inspections : Std.Usize) (count : Nat) : Prop :=
  ∀ (vertex : Std.Usize) (source : S), vertex.val < count →
    quiver.vertices.val[vertex.val]? = some source → RowEnded MI model source inspections

private def RowsMatched (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A) (count : Nat) : Prop :=
  ∀ (vertex : Std.Usize) (source : S), vertex.val < count →
    quiver.vertices.val[vertex.val]? = some source →
      RowMatches MI model quiver slots vertex source

private def RowsInvariant (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (inspections : Std.Usize)
    (state : core.ops.range.Range Std.Usize × Array (Option Action) A) : Prop :=
  state.1.end = V ∧ state.1.start.val ≤ V.val ∧
    ObservationsSound MI model quiver slots state.2 ∧
    RowsEnded MI model quiver inspections state.1.start.val ∧
    RowsMatched MI model quiver slots state.1.start.val

private def RowsResult (MI : kripke.Model M S Action E) (model : M)
    (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (inspections : Std.Usize)
    (result : core.result.Result (Array (Option Action) A)
      (kripke_quiver.AdmissionError E)) : Prop :=
  match result with
  | .Err _ => True
  | .Ok observed => ObservationsSound MI model quiver slots observed ∧
      RowsEnded MI model quiver inspections V.val ∧
      RowsMatched MI model quiver slots V.val

private theorem rows_body (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (iter : core.ops.range.Range Std.Usize) (observed : Array (Option Action) A)
    (valid : RowsInvariant MI model quiver slots inspections (iter, observed)) :
    Returns (kripke_quiver.ClosedView.admit_rows_loop.body MI AE model quiver slots
      inspections iter observed) (fun result => match result with
        | .cont next => RowsInvariant MI model quiver slots inspections next
        | .done value => RowsResult MI model quiver slots inspections value) := by
  obtain ⟨endValue, within, sound, ended, matched⟩ := valid
  dsimp only at endValue within ended matched
  unfold kripke_quiver.ClosedView.admit_rows_loop.body
  rw [returns_bind]
  rintro ⟨reply, nextIter⟩ advanced
  by_cases before : iter.start.val < iter.end.val
  · have step := core.iter.range.IteratorRange.next_Usize_some_spec iter before
    simp only [advanced, WP.spec_ok] at step
    obtain ⟨sameReply, nextValue, sameEnd⟩ := step
    subst reply
    dsimp! only
    rw [returns_bind]
    intro result rowRun
    cases result with
    | Err error =>
      simp [Returns, RowsResult, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | Ok nextObserved =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      rw [returns_ok]
      have sourceBound : iter.start.val < quiver.vertices.val.length := by
        simpa only [endValue, quiver.vertices.property] using before
      have sourceRead := List.getElem?_eq_getElem sourceBound
      obtain ⟨nextSound, rowEnded, rowMatched⟩ := admit_row_evidence MI AE model quiver slots
        observed nextObserved iter.start _ inspections sourceRead neSound sound rowRun
      refine ⟨sameEnd.trans endValue, ?_, nextSound, ?_, ?_⟩
      · dsimp only at nextValue ⊢
        change nextIter.start.val ≤ V.val
        have beforeVertex : iter.start.val < V.val := by simpa only [endValue] using before
        omega
      · intro vertex source below readSource
        change vertex.val < nextIter.start.val at below
        by_cases earlier : vertex.val < iter.start.val
        · exact ended vertex source earlier readSource
        · have sameVertex : vertex = iter.start := UScalar.eq_of_val_eq (by omega)
          subst vertex
          have sameSource := Option.some.inj (sourceRead.symm.trans readSource)
          simpa only [sameSource] using rowEnded
      · intro vertex source below readSource
        change vertex.val < nextIter.start.val at below
        by_cases earlier : vertex.val < iter.start.val
        · exact matched vertex source earlier readSource
        · have sameVertex : vertex = iter.start := UScalar.eq_of_val_eq (by omega)
          subst vertex
          have sameSource := Option.some.inj (sourceRead.symm.trans readSource)
          simpa only [sameSource] using rowMatched
  · have step := core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega)
    simp only [advanced, WP.spec_ok] at step
    obtain ⟨sameReply, sameIter⟩ := step
    subst reply
    dsimp! only
    rw [returns_ok]
    have reached : V.val ≤ iter.start.val := by simpa only [endValue] using Nat.le_of_not_gt before
    refine ⟨sound, ?_, ?_⟩
    · intro vertex source below readSource
      exact ended vertex source (by omega) readSource
    · intro vertex source below readSource
      exact matched vertex source (by omega) readSource

/-- The actual row sweep retains sound observations and covers each numeric row. -/
theorem admit_rows_evidence (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (observed : Array (Option Action) A)
    (returned : kripke_quiver.ClosedView.admit_rows MI AE model quiver slots inspections =
      ok (.Ok observed)) :
    ObservationsSound MI model quiver slots observed ∧
      (∀ (vertex : Std.Usize) (source : S), vertex.val < V.val →
        quiver.vertices.val[vertex.val]? = some source → RowEnded MI model source inspections) ∧
      ∀ (vertex : Std.Usize) (source : S), vertex.val < V.val →
        quiver.vertices.val[vertex.val]? = some source →
          RowMatches MI model quiver slots vertex source := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    at returned
  have initial : RowsInvariant MI model quiver slots inspections
      (⟨0#usize, V⟩, Array.repeat A none) := by
    refine ⟨rfl, by simp, ?_, ?_, ?_⟩
    · intro arrow action read
      simp only [Array.repeat, List.getElem?_replicate] at read
      split at read <;> simp_all
    · intro vertex source before _
      simp at before
    · intro vertex source before _
      simp at before
  have sound := returns_loop
    (fun state => kripke_quiver.ClosedView.admit_rows_loop.body MI AE model quiver slots
      inspections state.1 state.2)
    (RowsInvariant MI model quiver slots inspections)
    (RowsResult MI model quiver slots inspections)
    (fun state valid result returned => by
      have next := rows_body MI AE model quiver slots inspections neSound state.1 state.2
        valid result returned
      cases result <;> exact next) _ initial
  exact sound _ returned

/-- Successful actual row sweep retains only observed open occurrences, and every
vertex row reaches its first end within the supplied inspection budget. -/
theorem admit_rows_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (quiver : potentia.quiver.Quiv S V A) (slots : Array Std.Usize A)
    (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (observed : Array (Option Action) A)
    (returned : kripke_quiver.ClosedView.admit_rows MI AE model quiver slots inspections =
      ok (.Ok observed)) :
    ObservationsSound MI model quiver slots observed ∧
      ∀ (vertex : Std.Usize) (source : S), vertex.val < V.val →
        quiver.vertices.val[vertex.val]? = some source → RowEnded MI model source inspections := by
  have evidence := admit_rows_evidence MI AE model quiver slots inspections neSound observed returned
  exact ⟨evidence.1, evidence.2.1⟩

/-- Admission evidence belongs to the actual returned view and its cached word. -/
structure AdmissionWitness (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize) : Prop where
  actions_length : view.actions.val.length = A.val
  occurrences : ∀ (arrow : Std.Usize) (action : Action), view.actions.val[arrow.val]? = some action →
    ObservedOccurrence MI view.model view.quiver view.slots arrow action
  rows : ∀ (vertex : Std.Usize) (source : S), vertex.val < V.val →
    view.quiver.vertices.val[vertex.val]? = some source →
    RowEnded MI view.model source inspections
  row_matches : ∀ (vertex : Std.Usize) (source : S), vertex.val < V.val →
    view.quiver.vertices.val[vertex.val]? = some source →
    RowMatches MI view.model view.quiver view.slots vertex source

/-- Every enabled slot of each numeric row has its unique, exact cached occurrence. -/
def EnabledCoverage (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) : Prop :=
  ∀ (vertex : Std.Usize) (source : S) (slot : Std.Usize) (action : Action) (target : S),
    vertex.val < V.val → view.quiver.vertices.val[vertex.val]? = some source →
    Kripke.Slot MI view.model source slot (.Step action target) →
    Kripke.Open MI view.model source slot →
    ∃ arrow incidence, arrow.val < A.val ∧
      view.quiver.arrows.val[arrow.val]? = some incidence ∧ incidence.source = vertex ∧
      incidence.target.val < V.val ∧ view.slots.val[arrow.val]? = some slot ∧
      view.quiver.vertices.val[incidence.target.val]? = some target ∧
      view.actions.val[arrow.val]? = some action ∧
      ∀ other, MatchesOccurrence view.quiver.arrows view.slots vertex slot other → other = arrow

/-- Match coverage and the complete cache recover the literal callback action and target. -/
theorem AdmissionWitness.coverage (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) : EnabledCoverage MI view := by
  intro vertex source slot action target vertexBound sourceRead queried opened
  obtain ⟨arrow, matching, unique⟩ :=
    witness.row_matches vertex source vertexBound sourceRead slot action target queried opened
  obtain ⟨incidence, arrowBound, incidenceRead, incidenceSource, slotRead⟩ := matching
  have cachedBound : arrow.val < view.actions.val.length := by
    simpa only [witness.actions_length] using arrowBound
  have actionRead := List.getElem?_eq_getElem cachedBound
  obtain ⟨found, foundSource, foundTarget, foundSlot, _, _, targetBound,
    foundIncidence, foundSourceRead, targetRead, foundSlotRead, observed, _, _⟩ :=
    witness.occurrences arrow _ actionRead
  have sameIncidence : found = incidence := Option.some.inj (foundIncidence.symm.trans incidenceRead)
  subst found
  have sameSource : foundSource = source := by
    rw [incidenceSource] at foundSourceRead
    exact Option.some.inj (foundSourceRead.symm.trans sourceRead)
  have sameSlot : foundSlot = slot := Option.some.inj (foundSlotRead.symm.trans slotRead)
  have sameReply := Kripke.Slot.unique MI view.model
    (show Kripke.Slot MI view.model source slot (.Step _ foundTarget) from
      by simpa only [Kripke.Slot, sameSource, sameSlot] using observed) queried
  have sameAction := kripke.Successor.Step.inj sameReply
  refine ⟨arrow, incidence, arrowBound, incidenceRead, incidenceSource, targetBound,
    slotRead, ?_, ?_, unique⟩
  · simpa only [sameAction.2] using targetRead
  · simpa only [sameAction.1] using actionRead

/-- Absence of outgoing numeric occurrences is exact enumerated terminality.
Reachability and the policy that distinguishes completion from deadlock are separate. -/
theorem AdmissionWitness.terminal_iff_no_outgoing (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) (vertex : Std.Usize) (source : S)
    (vertexBound : vertex.val < V.val)
    (sourceRead : view.quiver.vertices.val[vertex.val]? = some source) :
    (Kripke.enumerated MI view.model).Terminal source ↔
      ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence),
        view.quiver.arrows.val[arrow.val]? = some incidence → incidence.source ≠ vertex := by
  constructor
  · intro terminal arrow incidence incidenceRead sameVertex
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp incidenceRead
    have cachedBound : arrow.val < view.actions.val.length := by
      simpa only [view.quiver.arrows.property, witness.actions_length] using bound
    have actionRead := List.getElem?_eq_getElem cachedBound
    obtain ⟨found, foundSource, foundTarget, foundSlot, _, _, _, foundIncidence,
      foundSourceRead, _, _, observed, opened, _⟩ := witness.occurrences arrow _ actionRead
    have sameIncidence : found = incidence :=
      Option.some.inj (foundIncidence.symm.trans incidenceRead)
    subst found
    have sameSource : foundSource = source := by
      rw [sameVertex] at foundSourceRead
      exact Option.some.inj (foundSourceRead.symm.trans sourceRead)
    apply terminal _ foundTarget
    refine ⟨foundSlot, ?_, ?_⟩
    · simpa only [Kripke.Slot, sameSource] using observed
    · simpa only [sameSource] using opened
  · rintro noOutgoing action target ⟨slot, queried, opened⟩
    obtain ⟨arrow, incidence, _, incidenceRead, incidenceSource, _⟩ :=
      witness.coverage MI view inspections vertex source slot action target vertexBound
        sourceRead queried opened
    exact noOutgoing arrow incidence incidenceRead incidenceSource

/-- Every selected occurrence of an admitted view has an open earlier-slot prefix. -/
theorem AdmissionWitness.word_open (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (witness : AdmissionWitness MI view inspections) (word : List Std.Usize) :
    WordOpen MI view word := by
  intro arrow _ incidence source slot readIncidence readSource readSlot
  have bound : arrow.val < A.val := by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp readIncidence
    simpa only [view.quiver.arrows.property] using bound
  have cachedBound : arrow.val < view.actions.val.length := by
    simpa only [witness.actions_length] using bound
  have readAction := List.getElem?_eq_getElem cachedBound
  exact (witness.occurrences arrow _ readAction).open MI view.model view.quiver view.slots
    arrow _ incidence source slot readIncidence readSource readSlot

/-- Successful actual admission retains the inputs and derives its cached witness.
Only the false inequality answers used by admission require state soundness. -/
theorem view_new_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action E V A)
    (returned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view)) :
    view.model = model ∧ view.quiver.vertices = states ∧ view.quiver.arrows = arrows ∧
      view.slots = slots ∧ AdmissionWitness MI view inspections := by
  unfold kripke_quiver.ClosedView.new at returned
  cases quiverRun : potentia.quiver.Quiv.new states arrows with
  | fail error => simp [quiverRun] at returned
  | div => simp [quiverRun] at returned
  | ok result =>
    cases result with
    | Err error => simp [quiverRun] at returned
    | Ok quiver =>
      simp only [quiverRun, bind_tc_ok] at returned
      cases rowsRun : kripke_quiver.ClosedView.admit_rows MI AE model quiver slots inspections with
      | fail error => simp [rowsRun] at returned
      | div => simp [rowsRun] at returned
      | ok result =>
        cases result with
        | Err error =>
          simp [rowsRun, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
            at returned
        | Ok observed =>
          simp only [rowsRun, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch] at returned
          cases collectionRun : kripke_quiver.ClosedView.collect_actions V MI AE observed slots with
          | fail error => simp [collectionRun] at returned
          | div => simp [collectionRun] at returned
          | ok result =>
            cases result with
            | Err error =>
              simp [collectionRun,
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
                at returned
            | Ok actions =>
              simp only [collectionRun, bind_tc_ok,
                Result.ok.injEq, core.result.Result.Ok.injEq] at returned
              subst view
              obtain ⟨verticesRetained, arrowsRetained⟩ :=
                quiver_new_retains states arrows quiver quiverRun
              have rows := admit_rows_evidence MI AE model quiver slots inspections neSound
                observed rowsRun
              have collected := collect_actions_success MI AE observed slots actions collectionRun
              refine ⟨rfl, verticesRetained, arrowsRetained, rfl, ?_⟩
              refine ⟨collect_actions_length MI AE observed slots actions collectionRun, ?_,
                rows.2.1, rows.2.2⟩
              intro arrow action cached
              apply rows.1 arrow action
              rw [← collected, List.getElem?_map, cached]
              rfl

/-- Actual successful construction covers every enabled slot in its supplied numeric rows. -/
theorem view_new_covers (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action E V A)
    (returned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view)) : EnabledCoverage MI view := by
  have witness := (view_new_success MI AE model states arrows slots inspections
    neSound view returned).2.2.2.2
  exact witness.coverage MI view inspections

/-- Admission supplies row openness for the actual returned interpreter result. -/
theorem AdmissionWitness.enumerated_word {CAP : Std.Usize}
    (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (source : Std.Usize) (word : Slice Std.Usize) (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (execution : Execution M S Action E V A CAP)
    (returned : kripke_quiver.ClosedView.interpret_word CAP MI AE view source word =
      ok (.Ok execution)) :
    ∃ start final, view.quiver.vertices.val[source.val]? = some start ∧
      view.quiver.vertices.val[execution.path.target.val]? = some final ∧
      (Kripke.enumerated MI view.model).Path execution.actions.val start final := by
  have interpreted := interpret_word_success MI AE view source word stateSound actionSound
    execution returned
  exact interpreted.enumerated_path MI view source word execution
    (admitted.word_open MI view inspections word.val)

/-- Attach admission evidence to the exact returned view. -/
noncomputable def certify_view (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI) :
    MinervaExtract.ResultModel.Dependent.Computation
      {view : View M S Action E V A // AdmissionWitness MI view inspections}
      (kripke_quiver.AdmissionError E) :=
  MinervaExtract.ResultModel.Dependent.certify (fun view => AdmissionWitness MI view inspections)
    (kripke_quiver.ClosedView.new MI AE model states arrows slots inspections)
    (fun view returned => (view_new_success MI AE model states arrows slots inspections
      neSound view returned).2.2.2.2)

/-- Erasure retains every normal refusal, outer failure and divergence branch. -/
theorem certify_view_erases (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (states : Array S V) (arrows : Array potentia.quiver.Incidence A)
    (slots : Array Std.Usize A) (inspections : Std.Usize) (neSound : NeAcceptSound MI) :
    MinervaExtract.ResultModel.Dependent.chain
      (certify_view MI AE model states arrows slots inspections neSound)
      (fun view => ok (.Ok view.val)) =
      kripke_quiver.ClosedView.new MI AE model states arrows slots inspections := by
  exact MinervaExtract.ResultModel.Dependent.certify_erases _ _ _

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.quiver_new_retains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.quiver_new_retains

/-- info: 'Minerva.Verification.KripkeQuiver.admit_rows_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_rows_success

/-- info: 'Minerva.Verification.KripkeQuiver.admit_rows_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_rows_evidence

/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionWitness.coverage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionWitness.coverage

/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionWitness.terminal_iff_no_outgoing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionWitness.terminal_iff_no_outgoing

/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionWitness.word_open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionWitness.word_open

/-- info: 'Minerva.Verification.KripkeQuiver.view_new_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_success

/-- info: 'Minerva.Verification.KripkeQuiver.view_new_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_covers

/--
info: 'Minerva.Verification.KripkeQuiver.AdmissionWitness.enumerated_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionWitness.enumerated_word

/-- info: 'Minerva.Verification.KripkeQuiver.certify_view_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.certify_view_erases
