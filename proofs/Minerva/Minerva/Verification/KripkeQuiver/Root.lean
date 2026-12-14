import Kripke.Funs
import Kripke.Semantics
import Minerva.Verification.KripkeQuiver.Basic

/-! Initial admission classifies normal refusals by their actual first prefix.
    Outer failure and divergence supply no returned root witness. -/

namespace Minerva.Verification.KripkeQuiver

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

variable {M S Action E : Type} {V A : Std.Usize}

/-- Every initial slot below the count returned a state normally. -/
def InitialPrefix (MI : kripke.Model M S Action E) (model : M) (count : Nat) : Prop :=
  ∀ slot : Std.Usize, slot.val < count →
    ∃ state, MI.initial model slot = ok (.Ok (some state))

/-- Normal scan results retain the prefix and the exact callback or comparison.
False comparison answers are recorded without asserting literal disequality. -/
def InitialAdmissionResult (MI : kripke.Model M S Action E) (model : M)
    (expected : S) (vertex requested inspections : Std.Usize)
    (result : core.result.Result Unit (kripke_quiver.RootError E)) : Prop :=
  match result with
  | .Ok _ => requested.val < inspections.val ∧ InitialPrefix MI model requested.val ∧
      ∃ state, MI.initial model requested = ok (.Ok (some state)) ∧
        MI.corecmpEqInst.partialEqInst.eq state expected = ok true
  | .Err (.MissingInitial slot) => slot.val ≤ requested.val ∧ slot.val < inspections.val ∧
      InitialPrefix MI model slot.val ∧ MI.initial model slot = ok (.Ok none)
  | .Err (.Model slot error) => slot.val ≤ requested.val ∧ slot.val < inspections.val ∧
      InitialPrefix MI model slot.val ∧ MI.initial model slot = ok (.Err error)
  | .Err (.WrongState foundVertex slot) => foundVertex = vertex ∧ slot = requested ∧
      slot.val < inspections.val ∧ InitialPrefix MI model slot.val ∧
      ∃ state, MI.initial model slot = ok (.Ok (some state)) ∧
        MI.corecmpEqInst.partialEqInst.eq state expected = ok false
  | .Err (.InspectionBudget foundRequested foundInspections) =>
      foundRequested = requested ∧ foundInspections = inspections ∧
      inspections.val ≤ requested.val ∧ InitialPrefix MI model inspections.val
  | .Err (.UnknownVertex _) => False

private structure InitialInvariant (MI : kripke.Model M S Action E) (model : M)
    (requested inspections : Std.Usize) (iter : core.ops.range.Range Std.Usize) : Prop where
  ending : iter.end = inspections
  within : iter.start.val ≤ inspections.val
  requested : iter.start.val ≤ requested.val
  successful : InitialPrefix MI model iter.start.val

private theorem initial_prefix_next (MI : kripke.Model M S Action E) (model : M)
    (current next : Std.Usize) (state : S)
    (successful : InitialPrefix MI model current.val)
    (nextValue : next.val = current.val + 1)
    (queried : MI.initial model current = ok (.Ok (some state))) :
    InitialPrefix MI model next.val := by
  intro slot before
  by_cases earlier : slot.val < current.val
  · exact successful slot earlier
  · have same : slot = current := UScalar.eq_of_val_eq (by omega)
    subst slot
    exact ⟨state, queried⟩

private theorem initial_body (MI : kripke.Model M S Action E) (model : M)
    (expected : S) (vertex requested inspections : Std.Usize)
    (iter : core.ops.range.Range Std.Usize)
    (valid : InitialInvariant MI model requested inspections iter) :
    Returns (kripke_quiver.ClosedView.admit_initial_loop.body MI model expected vertex
      requested inspections iter) (fun result => match result with
        | .cont next => InitialInvariant MI model requested inspections next
        | .done value => InitialAdmissionResult MI model expected vertex requested inspections value) := by
  unfold kripke_quiver.ClosedView.admit_initial_loop.body
  by_cases before : iter.start.val < iter.end.val
  · obtain ⟨⟨selected, next⟩, advanced, chosen, nextValue, nextEnd⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_some_spec iter before)
    subst selected
    rw [advanced]
    simp only [bind_tc_ok]
    dsimp! only
    have ending : iter.end = inspections := valid.ending
    have slotBound : iter.start.val < inspections.val := by simpa only [ending] using before
    rw [returns_bind]
    intro reply queried
    cases reply with
    | Err error =>
      rw [returns_ok]
      exact ⟨valid.requested, slotBound, valid.successful, queried⟩
    | Ok reply =>
      cases reply with
      | none =>
        rw [returns_ok]
        exact ⟨valid.requested, slotBound, valid.successful, queried⟩
      | some state =>
        dsimp! only
        split
        · rename_i selectedSlot
          rw [returns_bind]
          intro equal checked
          cases equal with
          | true =>
            simp only [↓reduceIte]
            rw [returns_ok]
            refine ⟨?_, ?_, state, ?_, checked⟩
            · simpa only [selectedSlot] using slotBound
            · simpa only [selectedSlot] using valid.successful
            · simpa only [selectedSlot] using queried
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [returns_ok]
            exact ⟨rfl, selectedSlot, slotBound, valid.successful, state, queried, checked⟩
        · rename_i notSelected
          rw [returns_ok]
          have requestedBound : iter.start.val < requested.val := by
            have currentBound := valid.requested
            by_contra notBefore
            apply notSelected
            exact UScalar.eq_of_val_eq (by omega)
          refine ⟨nextEnd.trans valid.ending, ?_, ?_, ?_⟩
          · omega
          · omega
          · exact initial_prefix_next MI model iter.start next.start state
              valid.successful nextValue queried
  · obtain ⟨⟨selected, next⟩, exhausted, noneSelected, sameRange⟩ := spec_imp_exists
      (core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega))
    subst selected
    rw [exhausted]
    simp only [bind_tc_ok]
    dsimp! only
    rw [returns_ok]
    have sameCount : iter.start.val = inspections.val := by
      have ending : iter.end = inspections := valid.ending
      have within := valid.within
      rw [ending] at before
      omega
    refine ⟨rfl, rfl, ?_, ?_⟩
    · have requestedBound := valid.requested
      omega
    · simpa only [sameCount] using valid.successful

private theorem initial_loop (MI : kripke.Model M S Action E) (model : M)
    (expected : S) (vertex requested inspections : Std.Usize)
    (iter : core.ops.range.Range Std.Usize)
    (valid : InitialInvariant MI model requested inspections iter) :
    Returns (kripke_quiver.ClosedView.admit_initial_loop MI iter model expected vertex
      requested inspections) (InitialAdmissionResult MI model expected vertex requested inspections) := by
  unfold kripke_quiver.ClosedView.admit_initial_loop
  apply returns_loop (inv := InitialInvariant MI model requested inspections)
  · intro iter valid result returned
    have checked := initial_body MI model expected vertex requested inspections iter valid
      result returned
    cases result <;> exact checked
  · exact valid

/-- One actual loop classifies every normally returned admission result. -/
theorem admit_initial_classified (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (expected : S) (vertex requested inspections : Std.Usize)
    (result : core.result.Result Unit (kripke_quiver.RootError E))
    (returned : kripke_quiver.ClosedView.admit_initial V A MI AE model expected vertex
      requested inspections = ok result) :
    InitialAdmissionResult MI model expected vertex requested inspections result := by
  unfold kripke_quiver.ClosedView.admit_initial at returned
  have valid : InitialInvariant MI model requested inspections ⟨0#usize, inspections⟩ := by
    refine ⟨rfl, by simp, by simp, ?_⟩
    intro slot before
    simp at before
  exact initial_loop MI model expected vertex requested inspections _ valid _ returned

private theorem initial_success (MI : kripke.Model M S Action E) (model : M)
    (expected : S) (vertex requested inspections : Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (classified : InitialAdmissionResult MI model expected vertex requested inspections (.Ok ())) :
    requested.val < inspections.val ∧ MI.initial model requested = ok (.Ok (some expected)) ∧
      InitialPrefix MI model requested.val ∧ Kripke.Root MI model expected := by
  obtain ⟨bound, successful, state, queried, checked⟩ := classified
  have sameState : state = expected := stateSound state expected checked
  have initial : MI.initial model requested = ok (.Ok (some expected)) := by
    simpa only [sameState] using queried
  exact ⟨bound, initial, successful, requested, initial, successful⟩

/-- True comparison soundness identifies the selected initial value literally. -/
theorem admit_initial_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (model : M) (expected : S) (vertex requested inspections : Std.Usize)
    (stateSound : Kripke.EqSound MI)
    (returned : kripke_quiver.ClosedView.admit_initial V A MI AE model expected vertex
      requested inspections = ok (.Ok ())) :
    requested.val < inspections.val ∧ MI.initial model requested = ok (.Ok (some expected)) ∧
      InitialPrefix MI model requested.val ∧ Kripke.Root MI model expected :=
  initial_success MI model expected vertex requested inspections stateSound
    (admit_initial_classified MI AE model expected vertex requested inspections (.Ok ()) returned)

/-- Root lookup retains the selected carrier and numeric index before the scan. -/
def RootAdmissionResult (MI : kripke.Model M S Action E)
    (view : kripke_quiver.ClosedView M S Action E V A) (vertex requested inspections : Std.Usize)
    (result : core.result.Result (potentia.quiver.Vertex S V A) (kripke_quiver.RootError E)) : Prop :=
  match result with
  | .Ok admitted => admitted.quiv = view.quiver ∧ admitted.index = vertex ∧ vertex.val < V.val ∧
      ∃ source, view.quiver.vertices.val[vertex.val]? = some source ∧
        InitialAdmissionResult MI view.model source vertex requested inspections (.Ok ())
  | .Err (.UnknownVertex foundVertex) => foundVertex = vertex ∧ ¬ vertex.val < V.val
  | .Err error => vertex.val < V.val ∧
      ∃ source, view.quiver.vertices.val[vertex.val]? = some source ∧
        InitialAdmissionResult MI view.model source vertex requested inspections (.Err error)

/-- Actual root results retain the source read and the classified initial prefix. -/
theorem root_classified (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : kripke_quiver.ClosedView M S Action E V A) (vertex requested inspections : Std.Usize)
    (result : core.result.Result (potentia.quiver.Vertex S V A) (kripke_quiver.RootError E))
    (returned : kripke_quiver.ClosedView.root MI AE view vertex requested inspections = ok result) :
    RootAdmissionResult MI view vertex requested inspections result := by
  unfold kripke_quiver.ClosedView.root at returned
  by_cases within : vertex.val < V.val
  · simp only [potentia.quiver.Quiv.vertex, core.bool.Bool.then_some, UScalar.lt_equiv,
      within, decide_true, ↓reduceIte, bind_tc_ok, potentia.quiver.Vertex.label] at returned
    have sourceBound : vertex.val < view.quiver.vertices.val.length := by
      simpa only [view.quiver.vertices.property] using within
    have sourceRead := List.getElem?_eq_getElem sourceBound
    have indexed : Array.index_usize view.quiver.vertices vertex =
        ok (view.quiver.vertices.val[vertex.val]) := by
      simp [Array.index_usize, sourceRead]
    rw [indexed] at returned
    simp only [bind_tc_ok] at returned
    cases initialRun : kripke_quiver.ClosedView.admit_initial V A MI AE view.model
        (view.quiver.vertices.val[vertex.val]) vertex requested inspections with
    | fail error => simp [initialRun] at returned
    | div => simp [initialRun] at returned
    | ok reply =>
      have classified := admit_initial_classified MI AE view.model
        (view.quiver.vertices.val[vertex.val]) vertex requested inspections reply initialRun
      cases reply with
      | Ok acceptedUnit =>
        cases acceptedUnit
        simp only [initialRun, bind_tc_ok, Result.ok.injEq] at returned
        subst result
        exact ⟨rfl, rfl, within, _, sourceRead, classified⟩
      | Err error =>
        simp only [initialRun, bind_tc_ok, Result.ok.injEq] at returned
        subst result
        cases error with
        | UnknownVertex foundVertex => exact False.elim classified
        | Model slot error => exact ⟨within, _, sourceRead, classified⟩
        | MissingInitial slot => exact ⟨within, _, sourceRead, classified⟩
        | WrongState foundVertex slot => exact ⟨within, _, sourceRead, classified⟩
        | InspectionBudget foundRequested foundInspections => exact ⟨within, _, sourceRead, classified⟩
  · simp [potentia.quiver.Quiv.vertex, core.bool.Bool.then_some, UScalar.lt_equiv, within] at returned
    subst result
    exact ⟨rfl, within⟩

/-- Successful root admission retains its exact returned vertex and literal initial value. -/
theorem root_success (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : kripke_quiver.ClosedView M S Action E V A) (vertex requested inspections : Std.Usize)
    (stateSound : Kripke.EqSound MI) (admitted : potentia.quiver.Vertex S V A)
    (returned : kripke_quiver.ClosedView.root MI AE view vertex requested inspections =
      ok (.Ok admitted)) :
    admitted.quiv = view.quiver ∧ admitted.index = vertex ∧ vertex.val < V.val ∧
      ∃ source, view.quiver.vertices.val[vertex.val]? = some source ∧ requested.val < inspections.val ∧
        MI.initial view.model requested = ok (.Ok (some source)) ∧
        InitialPrefix MI view.model requested.val ∧ Kripke.Root MI view.model source := by
  obtain ⟨carrier, index, bound, source, sourceRead, classified⟩ :=
    root_classified MI AE view vertex requested inspections (.Ok admitted) returned
  exact ⟨carrier, index, bound, source, sourceRead,
    initial_success MI view.model source vertex requested inspections stateSound classified⟩

/-- Unknown vertex refusal precedes every initial callback, including zero budgets. -/
theorem root_unknown_vertex_iff (MI : kripke.Model M S Action E) (AE : core.cmp.Eq Action)
    (view : kripke_quiver.ClosedView M S Action E V A) (vertex requested inspections : Std.Usize) :
    kripke_quiver.ClosedView.root MI AE view vertex requested inspections =
      ok (.Err (.UnknownVertex vertex)) ↔ ¬ vertex.val < V.val := by
  constructor
  · intro returned
    exact (root_classified MI AE view vertex requested inspections
      (.Err (.UnknownVertex vertex)) returned).2
  · intro outside
    simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex,
      core.bool.Bool.then_some, UScalar.lt_equiv, outside]

end Minerva.Verification.KripkeQuiver

/-- info: 'Minerva.Verification.KripkeQuiver.admit_initial_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_initial_classified

/-- info: 'Minerva.Verification.KripkeQuiver.admit_initial_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.admit_initial_success

/-- info: 'Minerva.Verification.KripkeQuiver.root_classified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.root_classified

/-- info: 'Minerva.Verification.KripkeQuiver.root_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.root_success

/-- info: 'Minerva.Verification.KripkeQuiver.root_unknown_vertex_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.root_unknown_vertex_iff
