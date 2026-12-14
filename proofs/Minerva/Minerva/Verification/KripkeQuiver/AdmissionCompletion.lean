import Minerva.Verification.KripkeQuiver.QuiverCompletion
import Minerva.Verification.KripkeQuiver.CollectionCompletion
import Minerva.Verification.KripkeQuiver.RowCompletion
import Minerva.Verification.KripkeQuiver.ExecutionCompletion

/-! Complete finite presentation evidence makes the actual constructor return.
    Its quiver byte is normalized; native identity and realization are separate. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine

variable {M S Action E : Type} {V A CAP : Std.Usize}

private def RowsFilled (view : View M S Action E V A) (count : Nat)
    (observed : Array (Option Action) A) : Prop :=
  ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence) (action : Action),
    view.quiver.arrows.val[arrow.val]? = some incidence →
    view.actions.val[arrow.val]? = some action → incidence.source.val < count →
    observed.val[arrow.val]? = some (some action)

private theorem rows_loop_complete (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (comparisons : AdmissionComparisons MI view)
    (iter : core.ops.range.Range Std.Usize) (observed : Array (Option Action) A)
    (endValue : iter.end = V) (within : iter.start.val ≤ V.val)
    (filled : RowsFilled view iter.start.val observed) :
    ∃ returned : Array (Option Action) A,
      kripke_quiver.ClosedView.admit_rows_loop MI AE iter view.model view.quiver
        view.slots inspections observed = ok (.Ok returned) ∧ RowsFilled view V.val returned := by
  by_cases before : iter.start.val < V.val
  · obtain ⟨⟨reply, nextIter⟩, advanced, sameReply, nextValue, sameEnd⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter (by simpa [endValue] using before))
    subst reply
    have sourceBound : iter.start.val < view.quiver.vertices.val.length := by
      simpa only [view.quiver.vertices.property] using before
    have sourceRead := List.getElem?_eq_getElem sourceBound
    obtain ⟨nextObserved, rowReturned, rowFilled⟩ := admit_row_complete MI AE view inspections
      admitted comparisons observed iter.start _ before sourceRead
    have nextFilled : RowsFilled view nextIter.start.val nextObserved := by
      intro arrow incidence action incidenceRead actionRead below
      have updated := rowFilled arrow incidence action incidenceRead actionRead
      by_cases sameSource : incidence.source = iter.start
      · simpa [sameSource] using updated
      · have earlier : incidence.source.val < iter.start.val := by
          have different : incidence.source.val ≠ iter.start.val := by
            intro equal
            exact sameSource (UScalar.eq_of_val_eq equal)
          omega
        simpa only [if_neg sameSource, filled arrow incidence action incidenceRead actionRead earlier]
          using updated
    have nextWithin : nextIter.start.val ≤ V.val := by omega
    obtain ⟨returned, completed, allFilled⟩ := rows_loop_complete MI AE view inspections
      admitted comparisons nextIter nextObserved (sameEnd.trans endValue) nextWithin nextFilled
    refine ⟨returned, ?_, allFilled⟩
    have bodyStep : kripke_quiver.ClosedView.admit_rows_loop.body MI AE view.model
        view.quiver view.slots inspections iter observed = ok (.cont (nextIter, nextObserved)) := by
      unfold kripke_quiver.ClosedView.admit_rows_loop.body
      rw [advanced]
      simp only [bind_tc_ok]
      dsimp! only
      rw [rowReturned]
      rfl
    unfold kripke_quiver.ClosedView.admit_rows_loop at completed ⊢
    rw [loop.eq_1]
    dsimp! only
    rw [bodyStep]
    exact completed
  · obtain ⟨⟨reply, nextIter⟩, advanced, sameReply, _⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter (by simpa [endValue] using Nat.le_of_not_gt before))
    subst reply
    refine ⟨observed, ?_, ?_⟩
    · unfold kripke_quiver.ClosedView.admit_rows_loop
      rw [loop.eq_1]
      simp [kripke_quiver.ClosedView.admit_rows_loop.body, advanced]
    · have reached : iter.start.val = V.val := by omega
      simpa only [reached] using filled
termination_by V.val - iter.start.val
decreasing_by omega

/-- The finite row sweep fills every occurrence with its exact cached action. -/
theorem admit_rows_complete (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (comparisons : AdmissionComparisons MI view) :
    ∃ observed : Array (Option Action) A,
      kripke_quiver.ClosedView.admit_rows MI AE view.model view.quiver view.slots inspections =
        ok (.Ok observed) ∧ observed.val = view.actions.val.map some := by
  have emptyFilled : RowsFilled view 0 (Array.repeat A none) := by
    intro _ _ _ _ _ below
    omega
  obtain ⟨observed, returned, filled⟩ := rows_loop_complete MI AE view inspections admitted
    comparisons ⟨0#usize, V⟩ (Array.repeat A none) rfl (by simp) emptyFilled
  refine ⟨observed, returned, ?_⟩
  apply List.ext_getElem?
  intro index
  by_cases before : index < A.val
  · let arrow := Std.Usize.ofNatCore index (Nat.lt_trans before A.hBounds)
    have arrowValue : arrow.val = index := by simp [arrow]
    have actionBound : index < view.actions.val.length := by simpa [admitted.actions_length] using before
    have incidenceBound : index < view.quiver.arrows.val.length := by simpa [view.quiver.arrows.property] using before
    have actionRead : view.actions.val[arrow.val]? = some view.actions.val[index] := by
      simpa only [arrowValue] using List.getElem?_eq_getElem actionBound
    have incidenceRead : view.quiver.arrows.val[arrow.val]? = some view.quiver.arrows.val[index] := by
      simpa only [arrowValue] using List.getElem?_eq_getElem incidenceBound
    obtain ⟨incidence, source, target, slot, _, sourceBound, _, readIncidence, _⟩ :=
      admitted.occurrences arrow _ actionRead
    have sameIncidence : incidence = view.quiver.arrows.val[index] :=
      Option.some.inj (readIncidence.symm.trans incidenceRead)
    have exactRead := filled arrow _ _ incidenceRead actionRead (by simpa [sameIncidence] using sourceBound)
    have cacheRead := List.getElem?_eq_getElem actionBound
    simpa only [arrowValue, List.getElem?_map, cacheRead, Option.map_some] using exactRead
  · have actionLength : (view.actions.val.map some).length = A.val := by
      simp only [List.length_map, admitted.actions_length]
    rw [List.getElem?_eq_none_iff.mpr (by rw [observed.property]; omega),
      List.getElem?_eq_none_iff.mpr (by rw [actionLength]; omega)]

/-- Construction retains all semantic payloads and sets the canonical quiver byte.
An admission witness is input evidence, not an assumed constructor return. -/
theorem view_new_complete (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (comparisons : AdmissionComparisons MI view) :
    kripke_quiver.ClosedView.new MI AE view.model view.quiver.vertices view.quiver.arrows
      view.slots inspections =
      ok (.Ok { view with quiver := { view.quiver with _identity := 0#u8 } }) := by
  have bounds : ∀ (index : Nat) (before : index < view.quiver.arrows.val.length),
      (view.quiver.arrows.val[index]).source.val < V.val ∧
        (view.quiver.arrows.val[index]).target.val < V.val := by
    intro index before
    let arrow := Std.Usize.ofNatCore index (by
      have arrayLength := view.quiver.arrows.property
      have scalarBound := A.hBounds
      omega)
    have arrowValue : arrow.val = index := by simp [arrow]
    have actionBound : index < view.actions.val.length := by
      have arrayLength := view.quiver.arrows.property
      rw [admitted.actions_length]
      omega
    have actionRead : view.actions.val[arrow.val]? = some view.actions.val[index] := by
      simpa only [arrowValue] using List.getElem?_eq_getElem actionBound
    obtain ⟨incidence, _, _, _, _, sourceBound, targetBound, readIncidence, _⟩ :=
      admitted.occurrences arrow _ actionRead
    have sameIncidence : incidence = view.quiver.arrows.val[index] := by
      apply Option.some.inj
      exact readIncidence.symm.trans (by simp [arrowValue])
    simpa only [sameIncidence] using And.intro sourceBound targetBound
  have quiverReturned := quiver_new_complete view.quiver.vertices view.quiver.arrows bounds
  let normalized : View M S Action E V A :=
    { view with quiver := { view.quiver with _identity := 0#u8 } }
  have normalizedAdmitted : AdmissionWitness MI normalized inspections :=
    ⟨admitted.actions_length, admitted.occurrences, admitted.rows, admitted.row_matches⟩
  have normalizedComparisons : AdmissionComparisons MI normalized := comparisons
  obtain ⟨observed, rowsNormalized, complete⟩ :=
    admit_rows_complete MI AE normalized inspections normalizedAdmitted normalizedComparisons
  dsimp only [normalized] at rowsNormalized complete
  obtain ⟨actions, collected, actionsValue⟩ := collect_actions_complete (V := V) MI AE observed
    view.slots view.actions.val complete
  have sameActions : actions = view.actions := by
    exact Subtype.ext actionsValue
  simp [kripke_quiver.ClosedView.new, quiverReturned, rowsNormalized, collected, sameActions,
    core.result.Result.Insts.CoreOpsTry.branch]

/-- A supplied view with the constructor's byte is returned exactly. -/
theorem view_new_complete_of_identity (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (comparisons : AdmissionComparisons MI view) (identity : view.quiver._identity = 0#u8) :
    kripke_quiver.ClosedView.new MI AE view.model view.quiver.vertices view.quiver.arrows
      view.slots inspections = ok (.Ok view) := by
  have normalized : { view with quiver := { view.quiver with _identity := 0#u8 } } = view := by
    cases view
    rename_i model quiver slots actions
    cases quiver
    simp_all
  simpa only [normalized] using view_new_complete MI AE view inspections admitted comparisons

/-- A complete presentation constructs its actual view and executes every
bounded enumerated path from a represented start on that returned carrier. -/
theorem view_new_bounded_path_executes (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections)
    (admissionComparisons : AdmissionComparisons MI view)
    (executionComparisons : ViewComparisons MI AE view)
    (source : Std.Usize) (start final : S) (actions : List Action)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (path : (Kripke.enumerated MI view.model).Path actions start final)
    (capacity : actions.length ≤ CAP.val) :
    ∃ (returned : View M S Action E V A) (word : Slice Std.Usize)
      (execution : Execution M S Action E V A CAP),
      kripke_quiver.ClosedView.new MI AE view.model view.quiver.vertices view.quiver.arrows
        view.slots inspections = ok (.Ok returned) ∧
      returned = { view with quiver := { view.quiver with _identity := 0#u8 } } ∧
      kripke_quiver.ClosedView.interpret_word CAP MI AE returned source word =
        ok (.Ok execution) ∧ WordWitness MI returned source word execution ∧
      execution.actions.val = actions ∧
      returned.quiver.vertices.val[execution.path.target.val]? = some final ∧
      word.val.length = actions.length ∧ WordOpen MI returned word.val := by
  let returned : View M S Action E V A :=
    { view with quiver := { view.quiver with _identity := 0#u8 } }
  have constructed := view_new_complete MI AE view inspections admitted admissionComparisons
  have returnedAdmitted : AdmissionWitness MI returned inspections :=
    ⟨admitted.actions_length, admitted.occurrences, admitted.rows, admitted.row_matches⟩
  have returnedComparisons : ViewComparisons MI AE returned := executionComparisons
  obtain ⟨word, execution, interpreted, wordWitness, actionsEqual, endpoint, length, opened⟩ :=
    bounded_model_path_executes MI AE returned inspections returnedAdmitted returnedComparisons
      source start final actions sourceRead path capacity
  exact ⟨returned, word, execution, constructed, rfl, interpreted, wordWitness, actionsEqual,
    endpoint, length, opened⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.admit_rows_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_rows_complete
/-- info: 'Minerva.Verification.KripkeQuiver.view_new_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_complete
/-- info: 'Minerva.Verification.KripkeQuiver.view_new_complete_of_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_complete_of_identity
/-- info: 'Minerva.Verification.KripkeQuiver.view_new_bounded_path_executes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_bounded_path_executes
