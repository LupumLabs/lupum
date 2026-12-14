import Minerva.Verification.KripkeQuiver.Root
import Minerva.Verification.KripkeQuiver.Coverage

/-! Selected root admission anchors universal finite path representation.
    Representation does not promise bounded native word execution. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- Every enumerated path from the actual selected root has an occurrence word. -/
theorem rooted_paths_covered (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : View M S Action E V A) (rowInspections : Std.Usize)
    (admitted : AdmissionWitness MI view rowInspections)
    (source requested initialInspections : Std.Usize) (stateSound : Kripke.EqSound MI)
    (root : potentia.quiver.Vertex S V A)
    (rootReturned : kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
      ok (.Ok root)) :
    root.quiv = view.quiver ∧ root.index = source ∧
      ∃ start, view.quiver.vertices.val[source.val]? = some start ∧
        MI.initial view.model requested = ok (.Ok (some start)) ∧
        InitialPrefix MI view.model requested.val ∧ Kripke.Root MI view.model start ∧
        ∀ (actions : List Action) (final : S),
          (Kripke.enumerated MI view.model).Path actions start final →
            ∃ (target : Std.Usize) (word : List Std.Usize),
              view.quiver.vertices.val[target.val]? = some final ∧
              (incidenceSystem view.quiver.arrows.val).Path word source target ∧
              List.Forall₂ (Rechecked MI view.model view.quiver view.slots
                (alloc.vec.Vec.deref view.actions)) word actions ∧
              word.length = actions.length ∧ WordOpen MI view word := by
  obtain ⟨carrier, index, _, start, sourceRead, _, initial, successfulPrefix, rooted⟩ :=
    root_success MI AE view source requested initialInspections stateSound root rootReturned
  refine ⟨carrier, index, start, sourceRead, initial, successfulPrefix, rooted, ?_⟩
  intro actions final path
  exact lift_path MI view rowInspections admitted source start final actions sourceRead path

/-- Actual constructor and root successes cover paths on that exact returned view. -/
theorem view_new_rooted_paths_covered (MI : kripke.Model M S Action E)
    (AE : core.cmp.Eq Action) (model : M) (states : Array S V)
    (arrows : Array potentia.quiver.Incidence A) (slots : Array Std.Usize A)
    (rowInspections : Std.Usize) (neSound : NeAcceptSound MI)
    (view : View M S Action E V A)
    (viewReturned : kripke_quiver.ClosedView.new MI AE model states arrows slots rowInspections =
      ok (.Ok view))
    (source requested initialInspections : Std.Usize) (stateSound : Kripke.EqSound MI)
    (root : potentia.quiver.Vertex S V A)
    (rootReturned : kripke_quiver.ClosedView.root MI AE view source requested initialInspections =
      ok (.Ok root)) :
    view.model = model ∧ view.quiver.vertices = states ∧ view.quiver.arrows = arrows ∧
      view.slots = slots ∧ root.quiv = view.quiver ∧ root.index = source ∧
      ∃ start, view.quiver.vertices.val[source.val]? = some start ∧
        MI.initial view.model requested = ok (.Ok (some start)) ∧
        InitialPrefix MI view.model requested.val ∧ Kripke.Root MI view.model start ∧
        ∀ (actions : List Action) (final : S),
          (Kripke.enumerated MI view.model).Path actions start final →
            ∃ (target : Std.Usize) (word : List Std.Usize),
              view.quiver.vertices.val[target.val]? = some final ∧
              (incidenceSystem view.quiver.arrows.val).Path word source target ∧
              List.Forall₂ (Rechecked MI view.model view.quiver view.slots
                (alloc.vec.Vec.deref view.actions)) word actions ∧
              word.length = actions.length ∧ WordOpen MI view word := by
  obtain ⟨modelRetained, statesRetained, arrowsRetained, slotsRetained, admitted⟩ :=
    view_new_success MI AE model states arrows slots rowInspections neSound view viewReturned
  exact ⟨modelRetained, statesRetained, arrowsRetained, slotsRetained,
    rooted_paths_covered MI AE view rowInspections admitted source requested initialInspections
      stateSound root rootReturned⟩

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.rooted_paths_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.rooted_paths_covered
/-- info: 'Minerva.Verification.KripkeQuiver.view_new_rooted_paths_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.view_new_rooted_paths_covered
