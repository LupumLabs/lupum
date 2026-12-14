import Minerva.Verification.KripkeQuiver.Root

/-! Finite controls for the actual generated root wrapper and initial-prefix loop.
Receivers and callbacks are supplied values; no native construction or addressing
adequacy is asserted. -/

namespace Minerva.Verification.KripkeQuiver.RootExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private abbrev Model := kripke.Model Unit Std.Usize Unit Unit

private def poisonedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def literalEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def prefixModel : Model where
  corecmpEqInst := literalEq
  initial _ slot :=
    if slot = 0#usize then ok (.Ok (some 7#usize))
    else if slot = 1#usize then ok (.Ok (some 7#usize))
    else div
  successor _ _ _ := div

private def noneModel : Model where
  corecmpEqInst := literalEq
  initial _ slot :=
    if slot = 0#usize then ok (.Ok (some 7#usize))
    else if slot = 1#usize then ok (.Ok none)
    else if slot = 2#usize then ok (.Ok (some 9#usize))
    else div
  successor _ _ _ := div

private def errorModel : Model where
  corecmpEqInst := literalEq
  initial _ slot :=
    if slot = 0#usize then ok (.Ok (some 7#usize))
    else if slot = 1#usize then ok (.Err ())
    else if slot = 2#usize then ok (.Ok (some 9#usize))
    else div
  successor _ _ _ := div

private def poisonedModel : Model where
  corecmpEqInst := poisonedEq Std.Usize
  initial _ _ := div
  successor _ _ _ := div

private def maximumRequestModel : Model where
  corecmpEqInst := poisonedEq Std.Usize
  initial _ slot := if slot = 0#usize then ok (.Ok (some 7#usize)) else div
  successor _ _ _ := div

private def falseEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun _ _ => ok false, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def falseEqModel : Model where
  corecmpEqInst := falseEq
  initial _ slot := if slot = 0#usize then ok (.Ok (some 7#usize)) else div
  successor _ _ _ := div

private abbrev carrier : potentia.quiver.Quiv Std.Usize 3#usize 0#usize :=
  ⟨Array.make 3#usize [7#usize, 7#usize, 9#usize], Array.make 0#usize [], 0#u8⟩

private abbrev view : kripke_quiver.ClosedView Unit Std.Usize Unit Unit 3#usize 0#usize :=
  ⟨(), carrier, Array.make 0#usize [], alloc.vec.Vec.new Unit⟩

private abbrev vertex (index : Std.Usize) : potentia.quiver.Vertex Std.Usize 3#usize 0#usize :=
  ⟨carrier, index⟩

private abbrev emptyView : kripke_quiver.ClosedView Unit Std.Usize Unit Unit 0#usize 0#usize :=
  ⟨(), ⟨Array.make 0#usize [], Array.make 0#usize [], 0#u8⟩,
    Array.make 0#usize [], alloc.vec.Vec.new Unit⟩

private abbrev maximum : Std.Usize := Std.Usize.ofNatCore Std.Usize.max (by scalar_tac)

private abbrev range (start finish : Std.Usize) : core.ops.range.Range Std.Usize :=
  ⟨start, finish⟩

private theorem range_step (start finish nextStart : Std.Usize)
    (before : start.val < finish.val) (value : nextStart.val = start.val + 1) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (range start finish) =
      ok (some start, range nextStart finish) := by
  obtain ⟨⟨selected, next⟩, returned, selectedValue, nextValue, nextEnd⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_some_spec (range start finish) before)
  have sameStart : next.start = nextStart :=
    UScalar.eq_of_val_eq (by simpa only [range] using nextValue.trans value.symm)
  have sameNext : next = range nextStart finish := by
    cases next
    simp_all only [range]
  simpa only [selectedValue, sameNext] using returned

private theorem range_done (start finish : Std.Usize) (after : finish.val ≤ start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (range start finish) =
      ok (none, range start finish) := by
  obtain ⟨⟨selected, next⟩, returned, selectedValue, nextValue⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec (range start finish) after)
  simpa only [selectedValue, nextValue] using returned

private def initialBody (MI : Model) (expected object requested inspections : Std.Usize)
    (iter : core.ops.range.Range Std.Usize) :=
  kripke_quiver.ClosedView.admit_initial_loop.body MI () expected object requested inspections iter

private theorem initial_done (MI : Model) (expected object requested inspections : Std.Usize)
    (answer : core.result.Result Unit (kripke_quiver.RootError Unit))
    (finish : initialBody MI expected object requested inspections (range 0#usize inspections) =
      ok (.done answer)) :
    kripke_quiver.ClosedView.admit_initial 3#usize 0#usize MI (poisonedEq Unit) ()
      expected object requested inspections = ok answer := by
  unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
  change loop (initialBody MI expected object requested inspections)
    (range 0#usize inspections) = _
  rw [loop.eq_1, finish]

private theorem initial_one (MI : Model) (expected object requested inspections : Std.Usize)
    (answer : core.result.Result Unit (kripke_quiver.RootError Unit))
    (first : initialBody MI expected object requested inspections (range 0#usize inspections) =
      ok (.cont (range 1#usize inspections)))
    (finish : initialBody MI expected object requested inspections (range 1#usize inspections) =
      ok (.done answer)) :
    kripke_quiver.ClosedView.admit_initial 3#usize 0#usize MI (poisonedEq Unit) ()
      expected object requested inspections = ok answer := by
  unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
  change loop (initialBody MI expected object requested inspections)
    (range 0#usize inspections) = _
  calc
    loop (initialBody MI expected object requested inspections) (range 0#usize inspections) =
        loop (initialBody MI expected object requested inspections) (range 1#usize inspections) := by
      rw [loop.eq_1, first]
    _ = ok answer := by rw [loop.eq_1, finish]

private theorem root_from_initial (MI : Model) (object expected requested inspections : Std.Usize)
    (within : object.val < (3#usize).val)
    (read : Array.index_usize carrier.vertices object = ok expected)
    (answer : core.result.Result Unit (kripke_quiver.RootError Unit))
    (returned : kripke_quiver.ClosedView.admit_initial 3#usize 0#usize MI (poisonedEq Unit) ()
      expected object requested inspections = ok answer) :
    kripke_quiver.ClosedView.root MI (poisonedEq Unit) view object requested inspections =
      ok (match answer with | .Ok _ => .Ok (vertex object) | .Err error => .Err error) := by
  have found : potentia.quiver.Quiv.vertex carrier object = ok (some (vertex object)) := by
    simp [potentia.quiver.Quiv.vertex, core.bool.Bool.then_some,
      show object < 3#usize from by scalar_tac]
  unfold kripke_quiver.ClosedView.root
  rw [found]
  simp only [bind_tc_ok, potentia.quiver.Vertex.label]
  rw [read]
  simp only [bind_tc_ok]
  cases answer <;> simp only [returned, bind_tc_ok]

private theorem selected_zero :
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view 0#usize 0#usize maximum =
      ok (.Ok (vertex 0#usize)) := by
  apply root_from_initial prefixModel 0#usize 7#usize 0#usize maximum (by simp) rfl (.Ok ())
  apply initial_done
  simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
    range_step 0#usize maximum 1#usize (by scalar_tac) rfl, prefixModel, literalEq]

private theorem selected_one (expected object : Std.Usize)
    (within : object.val < (3#usize).val)
    (read : Array.index_usize carrier.vertices object = ok expected) :
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view object 1#usize maximum =
      ok (if 7#usize = expected then .Ok (vertex object) else .Err (.WrongState object 1#usize)) := by
  have admitted : kripke_quiver.ClosedView.admit_initial 3#usize 0#usize prefixModel
      (poisonedEq Unit) () expected object 1#usize maximum =
      ok (if 7#usize = expected then .Ok () else .Err (.WrongState object 1#usize)) := by
    apply initial_one
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 0#usize maximum 1#usize (by scalar_tac) rfl, prefixModel]
    · by_cases same : 7#usize = expected <;>
        simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
          range_step 1#usize maximum 2#usize (by scalar_tac) rfl, prefixModel, literalEq, same]
  by_cases same : 7#usize = expected
  · simp only [same, ↓reduceIte] at admitted ⊢
    exact root_from_initial prefixModel object expected 1#usize maximum within read (.Ok ()) admitted
  · simp only [same, ↓reduceIte] at admitted ⊢
    exact root_from_initial prefixModel object expected 1#usize maximum within read
      (.Err (.WrongState object 1#usize)) admitted

/-- Equal labels retain their separately selected numeric vertices and carrier value. -/
theorem equal_label_vertices :
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view 0#usize 0#usize maximum =
      ok (.Ok (vertex 0#usize)) ∧
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view 1#usize 1#usize maximum =
      ok (.Ok (vertex 1#usize)) ∧
    potentia.quiver.Vertex.label (vertex 0#usize) = ok 7#usize ∧
    potentia.quiver.Vertex.label (vertex 1#usize) = ok 7#usize ∧
    (vertex 0#usize).quiv = view.quiver ∧ (vertex 1#usize).quiv = view.quiver ∧
    vertex 0#usize ≠ vertex 1#usize := by
  refine ⟨selected_zero, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simpa using selected_one 7#usize 1#usize (by simp) rfl
  · intro same
    have indices := congrArg potentia.quiver.Vertex.index same
    have values := congrArg UScalar.val indices
    simp at values

/-- An earlier None or error refuses the selected later Some with the first slot's diagnostic. -/
theorem earlier_prefix_refusals :
    kripke_quiver.ClosedView.root noneModel (poisonedEq Unit) view 2#usize 2#usize 3#usize =
      ok (.Err (.MissingInitial 1#usize)) ∧
    kripke_quiver.ClosedView.root errorModel (poisonedEq Unit) view 2#usize 2#usize 3#usize =
      ok (.Err (.Model 1#usize ())) ∧
    noneModel.initial () 2#usize = ok (.Ok (some 9#usize)) ∧
    errorModel.initial () 2#usize = ok (.Ok (some 9#usize)) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · apply root_from_initial noneModel 2#usize 9#usize 2#usize 3#usize (by simp) rfl
      (.Err (.MissingInitial 1#usize))
    apply initial_one
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 0#usize 3#usize 1#usize (by simp) rfl, noneModel]
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 1#usize 3#usize 2#usize (by simp) rfl, noneModel]
  · apply root_from_initial errorModel 2#usize 9#usize 2#usize 3#usize (by simp) rfl
      (.Err (.Model 1#usize ()))
    apply initial_one
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 0#usize 3#usize 1#usize (by simp) rfl, errorModel]
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 1#usize 3#usize 2#usize (by simp) rfl, errorModel]

/-- Both selected success and selected mismatch stop before a divergent suffix. -/
theorem selected_result_stops_before_suffix :
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view 1#usize 1#usize maximum =
      ok (.Ok (vertex 1#usize)) ∧
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view 2#usize 1#usize maximum =
      ok (.Err (.WrongState 2#usize 1#usize)) ∧ prefixModel.initial () 2#usize = div := by
  refine ⟨?_, ?_, rfl⟩
  · simpa using selected_one 7#usize 1#usize (by simp) rfl
  · simpa using selected_one 9#usize 2#usize (by simp) rfl

private theorem zero_budget (requested : Std.Usize) :
    kripke_quiver.ClosedView.root poisonedModel (poisonedEq Unit) view 0#usize requested 0#usize =
      ok (.Err (.InspectionBudget requested 0#usize)) := by
  apply root_from_initial poisonedModel 0#usize 7#usize requested 0#usize (by simp) rfl
    (.Err (.InspectionBudget requested 0#usize))
  apply initial_done
  simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
    range_done 0#usize 0#usize (by simp)]

/-- Zero inspections never call initial; a maximum request with one inspection
does not overflow or accidentally select zero. The selected slot also consumes budget. -/
theorem budget_boundaries :
    kripke_quiver.ClosedView.root poisonedModel (poisonedEq Unit) view 0#usize 0#usize 0#usize =
      ok (.Err (.InspectionBudget 0#usize 0#usize)) ∧
    kripke_quiver.ClosedView.root poisonedModel (poisonedEq Unit) view 0#usize maximum 0#usize =
      ok (.Err (.InspectionBudget maximum 0#usize)) ∧
    kripke_quiver.ClosedView.root maximumRequestModel (poisonedEq Unit) view 0#usize maximum 1#usize =
      ok (.Err (.InspectionBudget maximum 1#usize)) ∧
    kripke_quiver.ClosedView.root prefixModel (poisonedEq Unit) view 1#usize 1#usize 1#usize =
      ok (.Err (.InspectionBudget 1#usize 1#usize)) := by
  refine ⟨zero_budget _, zero_budget _, ?_, ?_⟩
  · apply root_from_initial maximumRequestModel 0#usize 7#usize maximum 1#usize (by simp) rfl
      (.Err (.InspectionBudget maximum 1#usize))
    apply initial_one
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 0#usize 1#usize 1#usize (by simp) rfl, maximumRequestModel,
        show (0#usize : Std.Usize) ≠ maximum from by scalar_tac]
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_done 1#usize 1#usize (by simp)]
  · apply root_from_initial prefixModel 1#usize 7#usize 1#usize 1#usize (by simp) rfl
      (.Err (.InspectionBudget 1#usize 1#usize))
    apply initial_one
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_step 0#usize 1#usize 1#usize (by simp) rfl, prefixModel]
    · simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
        range_done 1#usize 1#usize (by simp)]

/-- Unknown vertices refuse before poisoned initial callbacks, including an empty carrier. -/
theorem unknown_vertex_precedes_initial :
    kripke_quiver.ClosedView.root poisonedModel (poisonedEq Unit) view 3#usize maximum maximum =
      ok (.Err (.UnknownVertex 3#usize)) ∧
    kripke_quiver.ClosedView.root poisonedModel (poisonedEq Unit) emptyView 0#usize maximum maximum =
      ok (.Err (.UnknownVertex 0#usize)) := by
  constructor <;>
    simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex,
      core.bool.Bool.then_some]

/-- True-answer equality soundness permits this false negative: the label is a
semantic root and is literally equal to the returned initial state, but admission refuses. -/
theorem equal_state_false_negative :
    Kripke.EqSound falseEqModel ∧ Kripke.Root falseEqModel () 7#usize ∧
    falseEqModel.initial () 0#usize = ok (.Ok (some 7#usize)) ∧
    potentia.quiver.Vertex.label (vertex 0#usize) = ok 7#usize ∧
    kripke_quiver.ClosedView.root falseEqModel (poisonedEq Unit) view 0#usize 0#usize 1#usize =
      ok (.Err (.WrongState 0#usize 0#usize)) := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · intro x y returned
    simp [falseEqModel, falseEq] at returned
  · refine ⟨0#usize, rfl, ?_⟩
    intro earlier before
    simp at before
  · apply root_from_initial falseEqModel 0#usize 7#usize 0#usize 1#usize (by simp) rfl
      (.Err (.WrongState 0#usize 0#usize))
    apply initial_done
    simp [initialBody, kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, falseEqModel, falseEq]

end Minerva.Verification.KripkeQuiver.RootExamples

/--
info: 'Minerva.Verification.KripkeQuiver.RootExamples.equal_label_vertices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootExamples.equal_label_vertices

/--
info: 'Minerva.Verification.KripkeQuiver.RootExamples.earlier_prefix_refusals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootExamples.earlier_prefix_refusals

/--
info: 'Minerva.Verification.KripkeQuiver.RootExamples.selected_result_stops_before_suffix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootExamples.selected_result_stops_before_suffix

/--
info: 'Minerva.Verification.KripkeQuiver.RootExamples.budget_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootExamples.budget_boundaries

/--
info: 'Minerva.Verification.KripkeQuiver.RootExamples.unknown_vertex_precedes_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootExamples.unknown_vertex_precedes_initial

/--
info: 'Minerva.Verification.KripkeQuiver.RootExamples.equal_state_false_negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RootExamples.equal_state_false_negative
