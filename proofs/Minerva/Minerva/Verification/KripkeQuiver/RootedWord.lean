import Minerva.Verification.KripkeQuiver.Root
import Minerva.Verification.KripkeQuiver.Admission

/-! Two actual successes on the same admitted view establish rooted reachability.
    Completion policy and native realization remain separate obligations. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva

variable {M S Action E : Type} {V A CAP : Std.Usize}

/-- The returned root and word retain their carrier, selected prefix and exact actions. -/
structure RootedWordWitness (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (source requested initialInspections : Std.Usize)
    (word : Slice Std.Usize) (root : potentia.quiver.Vertex S V A)
    (execution : Execution M S Action E V A CAP) : Prop where
  root_carrier : root.quiv = view.quiver
  root_index : root.index = source
  word : WordWitness MI view source word execution
  initial_bound : requested.val < initialInspections.val
  endpoints : ∃ start final, view.quiver.vertices.val[source.val]? = some start ∧
    view.quiver.vertices.val[execution.path.target.val]? = some final ∧
    MI.initial view.model requested = ok (.Ok (some start)) ∧
    InitialPrefix MI view.model requested.val ∧ Kripke.Root MI view.model start ∧
    (Kripke.enumerated MI view.model).Path execution.actions.val start final ∧
    Kripke.Reachable MI view.model final

/-- Admission supplies row openness; root and word success share the exact source read. -/
theorem rooted_word_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (actionSound : ∀ x y, AE.partialEqInst.eq x y = ok true → x = y)
    (root : potentia.quiver.Vertex S V A) (execution : Execution M S Action E V A CAP)
    (rootReturned : kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
      ok (.Ok root))
    (wordReturned : kripke_quiver.ClosedView.interpret_word CAP MI AE view source word =
      ok (.Ok execution)) :
    RootedWordWitness MI view source requested initialInspections word root execution := by
  obtain ⟨carrier, index, _, start, sourceRead, bound, initial, successfulPrefix, rooted⟩ :=
    root_success MI AE view source requested initialInspections stateSound root rootReturned
  have interpreted := interpret_word_success MI AE view source word stateSound actionSound
    execution wordReturned
  obtain ⟨foundStart, final, foundRead, finalRead, path⟩ :=
    admitted.enumerated_word MI AE view rowInspections source word stateSound actionSound
      execution wordReturned
  have sameStart : foundStart = start := Option.some.inj (foundRead.symm.trans sourceRead)
  subst foundStart
  exact ⟨carrier, index, interpreted, bound, start, final, sourceRead, finalRead, initial,
    successfulPrefix, rooted, path, start, rooted, path.reach⟩

/-- The exact reachable endpoint is terminal precisely when its numeric row has no arrows. -/
theorem RootedWordWitness.reachable_terminal_iff (MI : kripke.Model M S Action E)
    (view : View M S Action E V A) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (word : Slice Std.Usize)
    (root : potentia.quiver.Vertex S V A) (execution : Execution M S Action E V A CAP)
    (witness : RootedWordWitness MI view source requested initialInspections word root execution) :
    ∃ final, view.quiver.vertices.val[execution.path.target.val]? = some final ∧
      Kripke.Reachable MI view.model final ∧
      ((Kripke.enumerated MI view.model).Terminal final ↔
        ∀ (arrow : Std.Usize) (incidence : potentia.quiver.Incidence),
          view.quiver.arrows.val[arrow.val]? = some incidence →
            incidence.source ≠ execution.path.target) := by
  obtain ⟨_, final, _, finalRead, _, _, _, _, reachable⟩ := witness.endpoints
  have targetBound : execution.path.target.val < V.val := by
    obtain ⟨bounded, _⟩ := List.getElem?_eq_some_iff.mp finalRead
    simpa only [view.quiver.vertices.property] using bounded
  exact ⟨final, finalRead, reachable,
    admitted.terminal_iff_no_outgoing MI view rowInspections execution.path.target final
      targetBound finalRead⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.rooted_word_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.rooted_word_success

/-- info: 'Minerva.Verification.KripkeQuiver.RootedWordWitness.reachable_terminal_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootedWordWitness.reachable_terminal_iff
