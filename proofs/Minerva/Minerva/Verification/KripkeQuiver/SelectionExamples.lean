import Minerva.Verification.KripkeQuiver.Selection

/-! Finite controls for selected-root packets over actual generated calls.
The empty receiver has actual constructor evidence. The one-arrow receivers
are supplied generated values used to test propagation, without native claims. -/

namespace Minerva.Verification.KripkeQuiver.SelectionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private abbrev Model := kripke.Model Unit Unit Unit Unit

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private def admittedModel : Model where
  corecmpEqInst := unitEq
  initial _ slot := if slot = 0#usize then ok (.Ok (some ())) else div
  successor _ _ slot := if slot = 0#usize then ok (.Ok .End) else fail .panic

private def refusedRootModel : Model where
  corecmpEqInst := unitEq
  initial _ _ := ok (.Ok none)
  successor _ _ _ := fail .panic

private def failedRootModel : Model where
  corecmpEqInst := unitEq
  initial _ _ := fail .panic
  successor _ _ _ := div

private def divergentRootModel : Model where
  corecmpEqInst := unitEq
  initial _ _ := div
  successor _ _ _ := fail .panic

private def failedWordModel : Model where
  corecmpEqInst := unitEq
  initial _ slot := if slot = 0#usize then ok (.Ok (some ())) else div
  successor _ _ _ := fail .panic

private def divergentWordModel : Model where
  corecmpEqInst := unitEq
  initial _ slot := if slot = 0#usize then ok (.Ok (some ())) else div
  successor _ _ _ := div

private abbrev labels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev noArrows : Array potentia.quiver.Incidence 0#usize := Array.make 0#usize []
private abbrev noSlots : Array Std.Usize 0#usize := Array.make 0#usize []
private abbrev emptyObserved : Array (Option Unit) 0#usize := Array.repeat 0#usize none
private abbrev emptyCarrier : potentia.quiver.Quiv Unit 2#usize 0#usize :=
  ⟨labels, noArrows, 0#u8⟩
private abbrev emptyView : View Unit Unit Unit Unit 2#usize 0#usize :=
  ⟨(), emptyCarrier, noSlots, alloc.vec.Vec.new Unit⟩

private abbrev edgeCarrier : potentia.quiver.Quiv Unit 2#usize 1#usize :=
  ⟨labels, Array.make 1#usize [⟨0#usize, 1#usize⟩], 0#u8⟩
private abbrev edgeView : View Unit Unit Unit Unit 2#usize 1#usize :=
  ⟨(), edgeCarrier, Array.make 1#usize [0#usize], ⟨[()], by simp; scalar_tac⟩⟩

private abbrev rootAt {A : Std.Usize} (view : View Unit Unit Unit Unit 2#usize A)
    (source : Std.Usize) : potentia.quiver.Vertex Unit 2#usize A := ⟨view.quiver, source⟩

private abbrev emptyWord : Slice Std.Usize := ⟨[], by simp⟩
private abbrev oneWord : Slice Std.Usize := ⟨[0#usize], by simp; scalar_tac⟩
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

private theorem empty_quiver_new :
    potentia.quiver.Quiv.new labels noArrows = ok (.Ok emptyCarrier) := by
  unfold potentia.quiver.Quiv.new potentia.quiver.Quiv.new_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [loop.eq_1]
  simp [potentia.quiver.Quiv.new_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, Array.to_slice, noArrows, Array.make,
    emptyCarrier]

private theorem empty_row (source : Std.Usize) (within : source.val < (2#usize).val) :
    kripke_quiver.ClosedView.admit_row admittedModel unitEq () emptyCarrier noSlots
      emptyObserved source 1#usize = ok (.Ok emptyObserved) := by
  have indexed : Array.index_usize labels source = ok () := by
    have read : labels.val[source.val]? = some () := by
      have cases : source.val = 0 ∨ source.val = 1 := by scalar_tac
      rcases cases with zero | one <;> simp_all [labels, Array.make]
    simp [Array.index_usize, read]
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_row_loop.body,
    range_step 0#usize 1#usize 1#usize (by simp) rfl,
    potentia.quiver.Quiv.labels, emptyCarrier, indexed, admittedModel]

private theorem empty_rows :
    kripke_quiver.ClosedView.admit_rows admittedModel unitEq () emptyCarrier noSlots 1#usize =
      ok (.Ok emptyObserved) := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
  let body := fun state : core.ops.range.Range Std.Usize × Array (Option Unit) 0#usize =>
    kripke_quiver.ClosedView.admit_rows_loop.body admittedModel unitEq () emptyCarrier
      noSlots 1#usize state.1 state.2
  change loop body (range 0#usize 2#usize, emptyObserved) = _
  have first : body (range 0#usize 2#usize, emptyObserved) =
      ok (.cont (range 1#usize 2#usize, emptyObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl,
      empty_row 0#usize (by simp), core.result.Result.Insts.CoreOpsTry.branch]
  have second : body (range 1#usize 2#usize, emptyObserved) =
      ok (.cont (range 2#usize 2#usize, emptyObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 1#usize 2#usize 2#usize (by simp) rfl,
      empty_row 1#usize (by simp), core.result.Result.Insts.CoreOpsTry.branch]
  have finish : body (range 2#usize 2#usize, emptyObserved) =
      ok (.done (.Ok emptyObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_done 2#usize 2#usize (by simp)]
  calc
    loop body (range 0#usize 2#usize, emptyObserved) =
        loop body (range 1#usize 2#usize, emptyObserved) := by rw [loop.eq_1, first]
    _ = loop body (range 2#usize 2#usize, emptyObserved) := by rw [loop.eq_1, second]
    _ = ok (.Ok emptyObserved) := by rw [loop.eq_1, finish]

private theorem empty_collection :
    kripke_quiver.ClosedView.collect_actions 2#usize admittedModel unitEq emptyObserved noSlots =
      ok (.Ok (alloc.vec.Vec.new Unit)) := by
  unfold kripke_quiver.ClosedView.collect_actions kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    bind_tc_ok, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.collect_actions_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    emptyObserved, Array.repeat, alloc.vec.Vec.with_capacity]

private theorem empty_constructor :
    kripke_quiver.ClosedView.new admittedModel unitEq () labels noArrows noSlots 1#usize =
      ok (.Ok emptyView) := by
  simp [kripke_quiver.ClosedView.new, empty_quiver_new, empty_rows, empty_collection,
    core.result.Result.Insts.CoreOpsTry.branch, emptyView]

private theorem state_sound : Kripke.EqSound admittedModel := by
  intro x y _
  cases x
  cases y
  rfl

private theorem action_sound (x y : Unit) (_ : unitEq.partialEqInst.eq x y = ok true) : x = y := by
  cases x
  cases y
  rfl

private theorem ne_sound : NeAcceptSound admittedModel := by
  intro x y _
  cases x
  cases y
  rfl

private theorem empty_admitted : AdmissionWitness admittedModel emptyView 1#usize :=
  (view_new_success admittedModel unitEq () labels noArrows noSlots 1#usize ne_sound
    emptyView empty_constructor).2.2.2.2

private theorem initial_return {A : Std.Usize} (MI : Model) (source : Std.Usize)
    (answer : core.result.Result Unit (kripke_quiver.RootError Unit))
    (finish : kripke_quiver.ClosedView.admit_initial_loop.body MI () () source 0#usize 1#usize
      (range 0#usize 1#usize) = ok (.done answer)) :
    kripke_quiver.ClosedView.admit_initial 2#usize A MI unitEq () () source 0#usize 1#usize =
      ok answer := by
  unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
  rw [loop.eq_1, finish]

private theorem root_success_at {A : Std.Usize} (MI : Model)
    (view : View Unit Unit Unit Unit 2#usize A) (source : Std.Usize)
    (within : source.val < (2#usize).val) (vertices : view.quiver.vertices = labels)
    (model : view.model = ()) (initial : MI.initial () 0#usize = ok (.Ok (some ())))
    (checked : MI.corecmpEqInst.partialEqInst.eq () () = ok true) :
    kripke_quiver.ClosedView.root MI unitEq view source 0#usize 1#usize =
      ok (.Ok (rootAt view source)) := by
  have read : Array.index_usize view.quiver.vertices source = ok () := by
    rw [vertices]
    have cases : source.val = 0 ∨ source.val = 1 := by scalar_tac
    rcases cases with zero | one <;> simp_all [Array.index_usize, labels, Array.make]
  have admitted : kripke_quiver.ClosedView.admit_initial 2#usize A MI unitEq () ()
      source 0#usize 1#usize = ok (.Ok ()) := by
    apply initial_return
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, initial, checked]
  unfold kripke_quiver.ClosedView.root
  simp [potentia.quiver.Quiv.vertex, core.bool.Bool.then_some,
    show source < 2#usize from by scalar_tac, potentia.quiver.Vertex.label,
    read, model, admitted, rootAt]

private abbrev zeroPath (source : Std.Usize) : potentia.path.Path Unit 2#usize 0#usize 0#usize :=
  ⟨emptyCarrier, source, source, Array.repeat 0#usize 0#usize, 0#usize⟩
private abbrev emptyExecution (source : Std.Usize) : Execution Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨zeroPath source, alloc.vec.Vec.new Unit⟩

private theorem empty_path (source : Std.Usize) (within : source.val < (2#usize).val) :
    potentia.path.Path.new 0#usize emptyCarrier source emptyWord = ok (.Ok (zeroPath source)) := by
  have admitted : potentia.path.Path.admit_word Unit 2#usize 0#usize noArrows source emptyWord =
      ok (.Ok (Array.repeat 0#usize 0#usize, source)) := by
    unfold potentia.path.Path.admit_word potentia.path.Path.admit_word_loop
    simp only [core.slice.Slice.iter, bind_tc_ok,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    rw [loop.eq_1]
    simp [potentia.path.Path.admit_word_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next, emptyWord]
  simp [potentia.path.Path.new, potentia.path.Path.check_capacity,
    show ¬ source ≥ 2#usize from by scalar_tac, Slice.len, emptyWord,
    potentia.quiver.Quiv.incidences, admitted,
    core.result.Result.Insts.CoreOpsTry.branch, zeroPath]
  scalar_tac

private theorem empty_interpretation (source : Std.Usize) (within : source.val < (2#usize).val) :
    kripke_quiver.ClosedView.interpret_word 0#usize admittedModel unitEq emptyView source emptyWord =
      ok (.Ok (emptyExecution source)) := by
  have checked : kripke_quiver.ClosedView.recheck_actions admittedModel unitEq () emptyCarrier
      noSlots (alloc.vec.Vec.deref (alloc.vec.Vec.new Unit)) emptyWord =
      ok (.Ok (alloc.vec.Vec.new Unit)) := by
    unfold kripke_quiver.ClosedView.recheck_actions
      kripke_quiver.ClosedView.recheck_actions_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
      core.slice.iter.IteratorSliceIter.next, emptyWord, alloc.vec.Vec.with_capacity]
  have indices : potentia.path.Path.arrow_indices (zeroPath source) = ok emptyWord := by
    simp [potentia.path.Path.arrow_indices, Array.to_slice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,
      emptyWord, Array.repeat]
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, empty_path source within, indices,
    checked, emptyExecution]

private theorem capacity_refusal :
    kripke_quiver.ClosedView.interpret_word 0#usize admittedModel unitEq emptyView 1#usize oneWord =
      ok (.Err (.Path (.Capacity 1#usize 0#usize))) := by
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    oneWord, Slice.len, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  scalar_tac

private theorem refused_root :
    kripke_quiver.ClosedView.root refusedRootModel unitEq edgeView 0#usize 0#usize 1#usize =
      ok (.Err (.MissingInitial 0#usize)) := by
  have admitted : kripke_quiver.ClosedView.admit_initial 2#usize 1#usize refusedRootModel
      unitEq () () 0#usize 0#usize 1#usize = ok (.Err (.MissingInitial 0#usize)) := by
    apply initial_return
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, refusedRootModel]
  simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, potentia.quiver.Vertex.label, Array.index_usize, admitted]

private theorem failed_root :
    kripke_quiver.ClosedView.root failedRootModel unitEq edgeView 0#usize 0#usize 1#usize =
      fail .panic := by
  have failed : kripke_quiver.ClosedView.admit_initial 2#usize 1#usize failedRootModel
      unitEq () () 0#usize 0#usize 1#usize = fail .panic := by
    unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, failedRootModel]
  simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, potentia.quiver.Vertex.label, Array.index_usize, failed]

private theorem divergent_root :
    kripke_quiver.ClosedView.root divergentRootModel unitEq edgeView 0#usize 0#usize 1#usize =
      div := by
  have divergent : kripke_quiver.ClosedView.admit_initial 2#usize 1#usize divergentRootModel
      unitEq () () 0#usize 0#usize 1#usize = div := by
    unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, divergentRootModel]
  simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, potentia.quiver.Vertex.label, Array.index_usize, divergent]

private theorem count_step : 0#usize + 1#usize = ok 1#usize := by
  obtain ⟨count, returned, value⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have same : count = 1#usize := by scalar_tac
  simpa only [same] using returned

private abbrev WordIter :=
  core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)

private theorem one_slice_step :
    core.slice.iter.IteratorSliceIter.next ⟨oneWord, 0⟩ =
      ok (some 0#usize, ⟨oneWord, 1⟩) := rfl

private theorem one_enumerate_step :
    core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) ⟨⟨oneWord, 0⟩, 0#usize⟩ =
      ok (some (0#usize, 0#usize), ⟨⟨oneWord, 1⟩, 1#usize⟩) := by
  simp [core.iter.adapters.enumerate.IteratorEnumerate.next, one_slice_step, count_step]

private abbrev edgePath : potentia.path.Path Unit 2#usize 1#usize 1#usize :=
  ⟨edgeCarrier, 0#usize, 1#usize, Array.repeat 1#usize 0#usize, 1#usize⟩

private theorem one_path :
    potentia.path.Path.new 1#usize edgeCarrier 0#usize oneWord = ok (.Ok edgePath) := by
  have admitted : potentia.path.Path.admit_word Unit 2#usize 1#usize edgeCarrier.arrows
      0#usize oneWord = ok (.Ok (Array.repeat 1#usize 0#usize, 1#usize)) := by
    unfold potentia.path.Path.admit_word potentia.path.Path.admit_word_loop
    simp only [core.slice.Slice.iter, bind_tc_ok,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    let body := fun state : WordIter × Array Std.Usize 1#usize × Std.Usize =>
      potentia.path.Path.admit_word_loop.body edgeCarrier.arrows state.1 state.2.1 state.2.2
    let start : WordIter := ⟨⟨oneWord, 0⟩, 0#usize⟩
    let finish : WordIter := ⟨⟨oneWord, 1⟩, 1#usize⟩
    change loop body (start, Array.repeat 1#usize 0#usize, 0#usize) = _
    have first : body (start, Array.repeat 1#usize 0#usize, 0#usize) =
        ok (.cont (finish, Array.repeat 1#usize 0#usize, 1#usize)) := by
      simp [body, start, finish, potentia.path.Path.admit_word_loop.body,
        one_enumerate_step, lift,
        core.slice.Slice.get, core.slice.index.Usize.get, Array.to_slice,
        core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
        Array.make, Array.repeat, Array.update]
    have done : body (finish, Array.repeat 1#usize 0#usize, 1#usize) =
        ok (.done (.Ok (Array.repeat 1#usize 0#usize, 1#usize))) := by
      simp [body, finish, potentia.path.Path.admit_word_loop.body,
        core.iter.adapters.enumerate.IteratorEnumerate.next,
        core.slice.iter.IteratorSliceIter.next, oneWord]
    calc
      loop body (start, Array.repeat 1#usize 0#usize, 0#usize) =
          loop body (finish, Array.repeat 1#usize 0#usize, 1#usize) := by rw [loop.eq_1, first]
      _ = ok (.Ok (Array.repeat 1#usize 0#usize, 1#usize)) := by rw [loop.eq_1, done]
  simp [potentia.path.Path.new, potentia.path.Path.check_capacity,
    Slice.len, oneWord, potentia.quiver.Quiv.incidences, admitted,
    core.result.Result.Insts.CoreOpsTry.branch, edgePath]
  scalar_tac

private theorem edge_indices : potentia.path.Path.arrow_indices edgePath = ok oneWord := by
  simp [potentia.path.Path.arrow_indices, Array.to_slice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, oneWord, Array.repeat]

private theorem failed_word (MI : Model) (failed : MI.successor () () 0#usize = fail .panic) :
    kripke_quiver.ClosedView.interpret_word 1#usize MI unitEq edgeView 0#usize oneWord =
      fail .panic := by
  have checked : kripke_quiver.ClosedView.recheck_actions MI unitEq () edgeCarrier
      edgeView.slots (alloc.vec.Vec.deref edgeView.actions) oneWord = fail .panic := by
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
      one_slice_step, potentia.quiver.Quiv.incidences,
      potentia.quiver.Quiv.labels, potentia.quiver.Incidence.impl.source,
      labels, Array.make, Array.index_usize, failed]
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, one_path, edge_indices, checked]

private theorem divergent_word :
    kripke_quiver.ClosedView.interpret_word 1#usize divergentWordModel unitEq edgeView
      0#usize oneWord = div := by
  have checked : kripke_quiver.ClosedView.recheck_actions divergentWordModel unitEq () edgeCarrier
      edgeView.slots (alloc.vec.Vec.deref edgeView.actions) oneWord = div := by
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
      one_slice_step, potentia.quiver.Quiv.incidences,
      potentia.quiver.Quiv.labels, potentia.quiver.Incidence.impl.source,
      labels, Array.make, Array.index_usize, divergentWordModel]
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, one_path, edge_indices, checked]

private abbrev refusedAttempt : WordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨rootAt emptyView 1#usize, .Err (.Path (.Capacity 1#usize 0#usize))⟩

private abbrev emptyAttempt (source : Std.Usize) :
    WordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨rootAt emptyView source, .Ok (emptyExecution source)⟩

private theorem refused_selection :
    select_word admittedModel unitEq emptyView 1#usize 0#usize 1#usize oneWord =
      ok (.Ok refusedAttempt) := by
  apply (select_word_returned_iff admittedModel unitEq emptyView 1#usize 0#usize
    1#usize oneWord refusedAttempt).mpr
  exact ⟨root_success_at admittedModel emptyView 1#usize (by simp) rfl rfl rfl rfl,
    capacity_refusal⟩

private theorem empty_selection (source : Std.Usize) (within : source.val < (2#usize).val) :
    select_word admittedModel unitEq emptyView source 0#usize 1#usize emptyWord =
      ok (.Ok (emptyAttempt source)) := by
  apply (select_word_returned_iff admittedModel unitEq emptyView source 0#usize
    1#usize emptyWord (emptyAttempt source)).mpr
  exact ⟨root_success_at admittedModel emptyView source within rfl rfl rfl rfl,
    empty_interpretation source within⟩

/-- Root refusal bypasses a genuine valid word whose actual successor would panic.
The one-arrow receiver is supplied, with no constructor or native assurance. -/
theorem root_refusal_skips_poisoned_word :
    select_word (CAP := 1#usize) refusedRootModel unitEq edgeView 0#usize 0#usize 1#usize oneWord =
      ok (.Err (.MissingInitial 0#usize)) ∧
    kripke_quiver.ClosedView.interpret_word 1#usize refusedRootModel unitEq edgeView
      0#usize oneWord = fail .panic := by
  refine ⟨?_, failed_word refusedRootModel rfl⟩
  exact (select_word_refusal_iff refusedRootModel unitEq edgeView 0#usize 0#usize
    1#usize oneWord (.MissingInitial 0#usize)).mpr refused_root

/-- Actual constructor admission retains selected initial semantics on a normal
word refusal. Erasing its certificate returns the same root and exact Capacity error. -/
theorem admitted_word_refusal_retains_initial :
    kripke_quiver.ClosedView.new admittedModel unitEq () labels noArrows noSlots 1#usize =
      ok (.Ok emptyView) ∧
    select_word admittedModel unitEq emptyView 1#usize 0#usize 1#usize oneWord =
      ok (.Ok refusedAttempt) ∧
    WordAttemptWitness admittedModel unitEq emptyView 1#usize 0#usize 1#usize oneWord refusedAttempt ∧
    refusedAttempt.root.index = 1#usize ∧
    refusedAttempt.result = .Err (.Path (.Capacity 1#usize 0#usize)) ∧
    admittedModel.initial emptyView.model 0#usize = ok (.Ok (some ())) ∧
    InitialPrefix admittedModel emptyView.model (0#usize).val ∧
    Kripke.Root admittedModel emptyView.model () ∧
    MinervaExtract.ResultModel.Dependent.chain
      (certify_selected_word admittedModel unitEq emptyView 1#usize empty_admitted
        1#usize 0#usize 1#usize oneWord state_sound action_sound)
      (fun certified => ok (.Ok certified.val)) = ok (.Ok refusedAttempt) := by
  have witness := select_word_witness admittedModel unitEq emptyView 1#usize empty_admitted
    1#usize 0#usize 1#usize oneWord state_sound action_sound refusedAttempt refused_selection
  obtain ⟨start, _, _, queried, earlier, rooted⟩ := witness.initial
  cases start
  refine ⟨empty_constructor, refused_selection, witness, rfl, rfl, queried, earlier, rooted, ?_⟩
  rw [certify_selected_word_erases, refused_selection]

/-- An actual admitted receiver returns an empty action word and its exact
selected identity path, with the successful rooted-word evidence attached. -/
theorem admitted_empty_word_success :
    kripke_quiver.ClosedView.new admittedModel unitEq () labels noArrows noSlots 1#usize =
      ok (.Ok emptyView) ∧
    select_word admittedModel unitEq emptyView 1#usize 0#usize 1#usize emptyWord =
      ok (.Ok (emptyAttempt 1#usize)) ∧
    WordAttemptWitness admittedModel unitEq emptyView 1#usize 0#usize 1#usize emptyWord
      (emptyAttempt 1#usize) ∧
    RootedWordWitness admittedModel emptyView 1#usize 0#usize 1#usize emptyWord
      (rootAt emptyView 1#usize) (emptyExecution 1#usize) ∧
    (emptyExecution 1#usize).path.source = 1#usize ∧
    (emptyExecution 1#usize).path.target = 1#usize ∧
    (emptyExecution 1#usize).path.length = 0#usize ∧
    (emptyExecution 1#usize).path.word.val = [] ∧
    (emptyExecution 1#usize).actions.val = [] := by
  have selected := empty_selection 1#usize (by simp)
  have witness := select_word_witness admittedModel unitEq emptyView 1#usize empty_admitted
    1#usize 0#usize 1#usize emptyWord state_sound action_sound (emptyAttempt 1#usize) selected
  exact ⟨empty_constructor, selected, witness, witness.word, rfl, rfl, rfl, rfl, rfl⟩

/-- An initial callback's outer failure or divergence produces no selected packet.
These are supplied receivers, not constructor-derived callback instances. -/
theorem outer_root_channels :
    select_word (CAP := 1#usize) failedRootModel unitEq edgeView 0#usize 0#usize 1#usize oneWord =
      fail .panic ∧
    select_word (CAP := 1#usize) divergentRootModel unitEq edgeView 0#usize 0#usize 1#usize oneWord =
      div ∧
    (∀ attempt : WordAttempt Unit Unit Unit Unit 2#usize 1#usize 1#usize,
      select_word failedRootModel unitEq edgeView 0#usize 0#usize 1#usize oneWord ≠ ok (.Ok attempt)) ∧
    (∀ attempt : WordAttempt Unit Unit Unit Unit 2#usize 1#usize 1#usize,
      select_word divergentRootModel unitEq edgeView 0#usize 0#usize 1#usize oneWord ≠ ok (.Ok attempt)) := by
  simp [select_word, MinervaExtract.ResultModel.Dependent.chain, failed_root, divergent_root]

/-- After actual root success, successor failure or divergence stays outer and
produces no normal packet. The supplied one-arrow receivers carry no admission claim. -/
theorem outer_word_channels :
    kripke_quiver.ClosedView.root failedWordModel unitEq edgeView 0#usize 0#usize 1#usize =
      ok (.Ok (rootAt edgeView 0#usize)) ∧
    kripke_quiver.ClosedView.root divergentWordModel unitEq edgeView 0#usize 0#usize 1#usize =
      ok (.Ok (rootAt edgeView 0#usize)) ∧
    select_word (CAP := 1#usize) failedWordModel unitEq edgeView 0#usize 0#usize 1#usize oneWord =
      fail .panic ∧
    select_word (CAP := 1#usize) divergentWordModel unitEq edgeView 0#usize 0#usize 1#usize oneWord =
      div ∧
    (∀ attempt : WordAttempt Unit Unit Unit Unit 2#usize 1#usize 1#usize,
      select_word failedWordModel unitEq edgeView 0#usize 0#usize 1#usize oneWord ≠ ok (.Ok attempt)) ∧
    (∀ attempt : WordAttempt Unit Unit Unit Unit 2#usize 1#usize 1#usize,
      select_word divergentWordModel unitEq edgeView 0#usize 0#usize 1#usize oneWord ≠ ok (.Ok attempt)) := by
  have failedRoot := root_success_at failedWordModel edgeView 0#usize (by simp) rfl rfl rfl rfl
  have divergentRoot := root_success_at divergentWordModel edgeView 0#usize (by simp) rfl rfl rfl rfl
  refine ⟨failedRoot, divergentRoot, ?_⟩
  simp [select_word, MinervaExtract.ResultModel.Dependent.chain,
    failedRoot, divergentRoot, failed_word failedWordModel rfl, divergent_word, rootAt]

/-- Equal labels select the requested numeric source in each returned root and
empty path. Actual constructor evidence covers both rows without identifying them. -/
theorem equal_label_root_indices :
    kripke_quiver.ClosedView.new admittedModel unitEq () labels noArrows noSlots 1#usize =
      ok (.Ok emptyView) ∧
    select_word admittedModel unitEq emptyView 0#usize 0#usize 1#usize emptyWord =
      ok (.Ok (emptyAttempt 0#usize)) ∧
    select_word admittedModel unitEq emptyView 1#usize 0#usize 1#usize emptyWord =
      ok (.Ok (emptyAttempt 1#usize)) ∧
    potentia.quiver.Vertex.label (emptyAttempt 0#usize).root = ok () ∧
    potentia.quiver.Vertex.label (emptyAttempt 1#usize).root = ok () ∧
    (emptyAttempt 0#usize).root.index = 0#usize ∧
    (emptyAttempt 1#usize).root.index = 1#usize ∧
    (emptyExecution 0#usize).path.source = 0#usize ∧
    (emptyExecution 1#usize).path.source = 1#usize ∧
    (emptyAttempt 0#usize).root ≠ (emptyAttempt 1#usize).root := by
  refine ⟨empty_constructor, empty_selection 0#usize (by simp), empty_selection 1#usize (by simp),
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro same
  have indices := congrArg potentia.quiver.Vertex.index same
  have values := congrArg UScalar.val indices
  simp at values

end Minerva.Verification.KripkeQuiver.SelectionExamples

/--
info: 'Minerva.Verification.KripkeQuiver.SelectionExamples.root_refusal_skips_poisoned_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SelectionExamples.root_refusal_skips_poisoned_word

/--
info: 'Minerva.Verification.KripkeQuiver.SelectionExamples.admitted_word_refusal_retains_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SelectionExamples.admitted_word_refusal_retains_initial

/--
info: 'Minerva.Verification.KripkeQuiver.SelectionExamples.admitted_empty_word_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SelectionExamples.admitted_empty_word_success

/--
info: 'Minerva.Verification.KripkeQuiver.SelectionExamples.outer_root_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SelectionExamples.outer_root_channels

/--
info: 'Minerva.Verification.KripkeQuiver.SelectionExamples.outer_word_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SelectionExamples.outer_word_channels

/--
info: 'Minerva.Verification.KripkeQuiver.SelectionExamples.equal_label_root_indices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.SelectionExamples.equal_label_root_indices
