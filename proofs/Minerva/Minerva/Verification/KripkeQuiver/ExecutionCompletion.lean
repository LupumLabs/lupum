import Minerva.Verification.KripkeQuiver.PathCompletion
import Minerva.Verification.KripkeQuiver.RecheckCompletion
import Minerva.Verification.KripkeQuiver.RootedCoverage

/-! Bounded admitted paths return actual generated executions when their
    visited comparisons answer normally and accept. Native realization
    and mutable callback stability remain separate obligations. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

variable {M S Action E : Type} {V A CAP : Std.Usize}

/-- Normal self-comparison on the finite view's target labels and cached actions. -/
def ViewComparisons (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) : Prop :=
  (∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence) (target : S),
    view.quiver.arrows.val[arrow.val]? = some incidence →
    view.quiver.vertices.val[incidence.target.val]? = some target →
    MI.corecmpEqInst.partialEqInst.eq target target = ok true) ∧
  (∀ (arrow : Std.Usize) (action : Action), view.actions.val[arrow.val]? = some action →
    AE.partialEqInst.eq action action = ok true)

/-- Valid bounded words execute using only exact callback/cache equations and
normal accepted comparisons at their selected occurrences. -/
theorem interpret_word_complete (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (source target : Std.Usize) (word : Slice Std.Usize)
    (actions : List Action) (sourceBound : source.val < V.val)
    (capacity : word.val.length ≤ CAP.val)
    (path : (incidenceSystem view.quiver.arrows.val).Path word.val source target)
    (pairs : List.Forall₂
      (Rechecked MI view.model view.quiver view.slots (alloc.vec.Vec.deref view.actions))
      word.val actions)
    (comparisons : WordComparisons MI AE view.quiver (alloc.vec.Vec.deref view.actions)
      word.val) :
    ∃ execution : Execution M S Action E V A CAP,
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source word = ok (.Ok execution) ∧
      WordWitness MI view source word execution ∧ execution.path.target = target ∧
      execution.actions.val = actions := by
  obtain ⟨nativePath, pathReturned, carrier, start, final, length, within, retained, indices⟩ :=
    view_path_complete CAP MI AE view source target word sourceBound capacity path
  obtain ⟨nativeActions, actionsReturned, actionsEqual⟩ :=
    recheck_actions_complete MI AE view.model view.quiver view.slots
      (alloc.vec.Vec.deref view.actions) word actions pairs comparisons
  let execution : Execution M S Action E V A CAP := ⟨nativePath, nativeActions⟩
  refine ⟨execution, ?_, ?_, final, actionsEqual⟩
  · simp [kripke_quiver.ClosedView.interpret_word, pathReturned, indices,
      actionsReturned, execution]
  · refine ⟨carrier, start, sourceBound, length, within, retained, ?_, ?_⟩
    · simpa only [execution, final] using path
    · simpa only [execution, actionsEqual] using pairs

/-- Complete rows make every bounded enumerated path executable on the same view.
Readiness covers only represented targets and cached actions, not arbitrary callbacks. -/
theorem bounded_model_path_executes (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (view : View M S Action E V A) (inspections : Std.Usize)
    (admitted : AdmissionWitness MI view inspections) (comparisons : ViewComparisons MI AE view)
    (source : Std.Usize) (start final : S) (actions : List Action)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (path : (Kripke.enumerated MI view.model).Path actions start final)
    (capacity : actions.length ≤ CAP.val) :
    ∃ (word : Slice Std.Usize) (execution : Execution M S Action E V A CAP),
      kripke_quiver.ClosedView.interpret_word CAP MI AE view source word = ok (.Ok execution) ∧
      WordWitness MI view source word execution ∧ execution.actions.val = actions ∧
      view.quiver.vertices.val[execution.path.target.val]? = some final ∧
      word.val.length = actions.length ∧ WordOpen MI view word.val := by
  obtain ⟨target, wordList, targetRead, incidencePath, pairs, length, opened⟩ :=
    lift_path MI view inspections admitted source start final actions sourceRead path
  have wordCapacity : wordList.length ≤ CAP.val := by simpa only [length] using capacity
  let word : Slice Std.Usize := ⟨wordList, by scalar_tac⟩
  have sourceBound : source.val < V.val := by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp sourceRead
    simpa only [view.quiver.vertices.property] using bound
  have wordComparisons : WordComparisons MI AE view.quiver
      (alloc.vec.Vec.deref view.actions) word.val := by
    intro arrow _
    exact ⟨comparisons.1 arrow, comparisons.2 arrow⟩
  obtain ⟨execution, returned, witness, endpoint, actionsEqual⟩ :=
    interpret_word_complete MI AE view source target word actions sourceBound wordCapacity
      incidencePath pairs wordComparisons
  refine ⟨word, execution, returned, witness, actionsEqual, ?_, length, opened⟩
  simpa only [endpoint] using targetRead

/-- Actual constructor and selected-root returns anchor bounded interpreter success. -/
theorem view_new_rooted_paths_execute (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (states : Array S V)
    (arrows : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (inspections : Std.Usize) (neSound : NeAcceptSound MI) (view : View M S Action E V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots inspections =
      ok (.Ok view))
    (comparisons : ViewComparisons MI AE view) (source requested initialInspections : Std.Usize)
    (stateSound : Kripke.EqSound MI) (root : potentia.quiver.Vertex S V A)
    (rootReturned : kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
      ok (.Ok root)) :
    view.model = model ∧ view.quiver.vertices = states ∧ view.quiver.arrows = arrows ∧
      view.slots = slots ∧ root.quiv = view.quiver ∧ root.index = source ∧
      ∃ start, view.quiver.vertices.val[source.val]? = some start ∧
        MI.initial view.model requested = ok (.Ok (some start)) ∧
        InitialPrefix MI view.model requested.val ∧ Kripke.Root MI view.model start ∧
        ∀ (actions : List Action) (final : S),
          (Kripke.enumerated MI view.model).Path actions start final →
          actions.length ≤ CAP.val →
          ∃ (word : Slice Std.Usize) (execution : Execution M S Action E V A CAP),
            kripke_quiver.ClosedView.interpret_word CAP MI AE view source word =
              ok (.Ok execution) ∧ WordWitness MI view source word execution ∧
            execution.actions.val = actions ∧
            view.quiver.vertices.val[execution.path.target.val]? = some final ∧
            word.val.length = actions.length ∧ WordOpen MI view word.val := by
  obtain ⟨modelRetained, statesRetained, arrowsRetained, slotsRetained, admitted⟩ :=
    view_new_success MI AE model states arrows slots inspections neSound view viewReturned
  obtain ⟨carrier, index, _, start, sourceRead, _, initial, successfulPrefix, rooted⟩ :=
    root_success MI AE view source requested initialInspections stateSound root rootReturned
  refine ⟨modelRetained, statesRetained, arrowsRetained, slotsRetained, carrier, index,
    start, sourceRead, initial, successfulPrefix, rooted, ?_⟩
  intro actions final path capacity
  exact bounded_model_path_executes MI AE view inspections admitted comparisons source start
    final actions sourceRead path capacity

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.interpret_word_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.interpret_word_complete
/-- info: 'Minerva.Verification.KripkeQuiver.bounded_model_path_executes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.bounded_model_path_executes
/-- info: 'Minerva.Verification.KripkeQuiver.view_new_rooted_paths_execute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_rooted_paths_execute
