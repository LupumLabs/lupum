import Minerva.Verification.KripkeQuiver.AdmittedSelection

/-! Finite controls for constructor admission followed by selected-root execution.
Every retained receiver below has an actual generated constructor equation.
The callback fixtures are supplied models, without native realization claims. -/

namespace Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva

private abbrev Model := kripke.Model Unit Unit Unit Unit

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private def terminalModel (answer : Result (core.result.Result (Option Unit) Unit)) : Model where
  corecmpEqInst := unitEq
  initial _ _ := answer
  successor _ _ slot := if slot = 0#usize then ok (.Ok .End) else fail .panic

private abbrev admittedModel := terminalModel (ok (.Ok (some ())))
private abbrev missingInitialModel := terminalModel (ok (.Ok none))
private abbrev failedSelectionModel := terminalModel (fail .panic)
private abbrev divergentSelectionModel := terminalModel div

private def failedConstructionModel : Model :=
  { terminalModel div with successor := fun _ _ _ => fail .panic }

private def divergentConstructionModel : Model :=
  { terminalModel (fail .panic) with successor := fun _ _ _ => div }

private abbrev labels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev noArrows : Array potentia.quiver.Incidence 0#usize := Array.make 0#usize []
private abbrev noSlots : Array Std.Usize 0#usize := Array.make 0#usize []
private abbrev emptyObserved : Array (Option Unit) 0#usize := Array.repeat 0#usize none
private abbrev carrier : potentia.quiver.Quiv Unit 2#usize 0#usize :=
  ⟨labels, noArrows, 0#u8⟩
private abbrev view : View Unit Unit Unit Unit 2#usize 0#usize :=
  ⟨(), carrier, noSlots, alloc.vec.Vec.new Unit⟩
private abbrev rootAt (source : Std.Usize) : potentia.quiver.Vertex Unit 2#usize 0#usize :=
  ⟨carrier, source⟩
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

private theorem quiver_new : potentia.quiver.Quiv.new labels noArrows = ok (.Ok carrier) := by
  unfold potentia.quiver.Quiv.new potentia.quiver.Quiv.new_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [loop.eq_1]
  simp [potentia.quiver.Quiv.new_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, Array.to_slice, noArrows, Array.make, carrier]

private theorem terminal_row (answer : Result (core.result.Result (Option Unit) Unit))
    (source : Std.Usize) (within : source.val < (2#usize).val) :
    kripke_quiver.ClosedView.admit_row (terminalModel answer) unitEq () carrier noSlots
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
    potentia.quiver.Quiv.labels, carrier, indexed, terminalModel]

private theorem terminal_rows (answer : Result (core.result.Result (Option Unit) Unit)) :
    kripke_quiver.ClosedView.admit_rows (terminalModel answer) unitEq () carrier noSlots 1#usize =
      ok (.Ok emptyObserved) := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
  let body := fun state : core.ops.range.Range Std.Usize × Array (Option Unit) 0#usize =>
    kripke_quiver.ClosedView.admit_rows_loop.body (terminalModel answer) unitEq () carrier
      noSlots 1#usize state.1 state.2
  change loop body (range 0#usize 2#usize, emptyObserved) = _
  have first : body (range 0#usize 2#usize, emptyObserved) =
      ok (.cont (range 1#usize 2#usize, emptyObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl,
      terminal_row answer 0#usize (by simp), core.result.Result.Insts.CoreOpsTry.branch]
  have second : body (range 1#usize 2#usize, emptyObserved) =
      ok (.cont (range 2#usize 2#usize, emptyObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 1#usize 2#usize 2#usize (by simp) rfl,
      terminal_row answer 1#usize (by simp), core.result.Result.Insts.CoreOpsTry.branch]
  have finish : body (range 2#usize 2#usize, emptyObserved) =
      ok (.done (.Ok emptyObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_done 2#usize 2#usize (by simp)]
  calc
    loop body (range 0#usize 2#usize, emptyObserved) =
        loop body (range 1#usize 2#usize, emptyObserved) := by rw [loop.eq_1, first]
    _ = loop body (range 2#usize 2#usize, emptyObserved) := by rw [loop.eq_1, second]
    _ = ok (.Ok emptyObserved) := by rw [loop.eq_1, finish]

private theorem collection_empty (MI : Model) :
    kripke_quiver.ClosedView.collect_actions 2#usize MI unitEq emptyObserved noSlots =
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

private theorem constructor (answer : Result (core.result.Result (Option Unit) Unit)) :
    kripke_quiver.ClosedView.new (terminalModel answer) unitEq () labels noArrows noSlots 1#usize =
      ok (.Ok view) := by
  simp [kripke_quiver.ClosedView.new, quiver_new, terminal_rows answer, collection_empty,
    core.result.Result.Insts.CoreOpsTry.branch, view]

private theorem state_sound (MI : Model) : Kripke.EqSound MI := by
  intro x y _
  cases x
  cases y
  rfl

private theorem action_sound (x y : Unit) (_ : unitEq.partialEqInst.eq x y = ok true) : x = y := by
  cases x
  cases y
  rfl

private theorem ne_sound (MI : Model) : NeAcceptSound MI := by
  intro x y _
  cases x
  cases y
  rfl

private theorem root_success_at (source : Std.Usize) (within : source.val < (2#usize).val) :
    kripke_quiver.ClosedView.root admittedModel unitEq view source 0#usize 1#usize =
      ok (.Ok (rootAt source)) := by
  have read : Array.index_usize labels source = ok () := by
    have cases : source.val = 0 ∨ source.val = 1 := by scalar_tac
    rcases cases with zero | one <;> simp_all [Array.index_usize, labels, Array.make]
  have initial : kripke_quiver.ClosedView.admit_initial 2#usize 0#usize admittedModel unitEq
      () () source 0#usize 1#usize = ok (.Ok ()) := by
    unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, terminalModel, unitEq]
  simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex, core.bool.Bool.then_some,
    show source < 2#usize from by scalar_tac, potentia.quiver.Vertex.label, read,
    initial, rootAt]

private theorem missing_root :
    kripke_quiver.ClosedView.root missingInitialModel unitEq view 1#usize 0#usize 1#usize =
      ok (.Err (.MissingInitial 0#usize)) := by
  have initial : kripke_quiver.ClosedView.admit_initial 2#usize 0#usize missingInitialModel unitEq
      () () 1#usize 0#usize 1#usize = ok (.Err (.MissingInitial 0#usize)) := by
    unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, terminalModel]
  simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex, core.bool.Bool.then_some,
    potentia.quiver.Vertex.label, Array.index_usize, initial]

private abbrev zeroPath (source : Std.Usize) : potentia.path.Path Unit 2#usize 0#usize 0#usize :=
  ⟨carrier, source, source, Array.repeat 0#usize 0#usize, 0#usize⟩
private abbrev emptyExecution (source : Std.Usize) : Execution Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨zeroPath source, alloc.vec.Vec.new Unit⟩

private theorem empty_path (source : Std.Usize) (within : source.val < (2#usize).val) :
    potentia.path.Path.new 0#usize carrier source emptyWord = ok (.Ok (zeroPath source)) := by
  have run : potentia.path.Path.admit_word Unit 2#usize 0#usize noArrows source emptyWord =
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
    potentia.quiver.Quiv.incidences, run, core.result.Result.Insts.CoreOpsTry.branch, zeroPath]
  scalar_tac

private theorem empty_interpretation (source : Std.Usize) (within : source.val < (2#usize).val) :
    kripke_quiver.ClosedView.interpret_word 0#usize admittedModel unitEq view source emptyWord =
      ok (.Ok (emptyExecution source)) := by
  have checked : kripke_quiver.ClosedView.recheck_actions admittedModel unitEq () carrier noSlots
      (alloc.vec.Vec.deref (alloc.vec.Vec.new Unit)) emptyWord =
      ok (.Ok (alloc.vec.Vec.new Unit)) := by
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
      core.slice.iter.IteratorSliceIter.next, emptyWord, alloc.vec.Vec.with_capacity]
  have indices : potentia.path.Path.arrow_indices (zeroPath source) = ok emptyWord := by
    simp [potentia.path.Path.arrow_indices, Array.to_slice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, emptyWord, Array.repeat]
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, empty_path source within, indices, checked, emptyExecution]

private theorem capacity_refusal :
    kripke_quiver.ClosedView.interpret_word 0#usize admittedModel unitEq view 1#usize oneWord =
      ok (.Err (.Path (.Capacity 1#usize 0#usize))) := by
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    oneWord, Slice.len, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  scalar_tac

private theorem zero_budget_constructor :
    kripke_quiver.ClosedView.new divergentConstructionModel unitEq () labels noArrows noSlots
      0#usize = ok (.Err (.RowBudget 0#usize 0#usize)) := by
  have row : kripke_quiver.ClosedView.admit_row divergentConstructionModel unitEq () carrier noSlots
      emptyObserved 0#usize 0#usize = ok (.Err (.RowBudget 0#usize 0#usize)) := by
    unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_row_loop.body,
      range_done 0#usize 0#usize (by simp)]
  have rows : kripke_quiver.ClosedView.admit_rows divergentConstructionModel unitEq () carrier noSlots
      0#usize = ok (.Err (.RowBudget 0#usize 0#usize)) := by
    unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl, row,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
  simp [kripke_quiver.ClosedView.new, quiver_new, rows,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

private theorem failed_constructor :
    kripke_quiver.ClosedView.new failedConstructionModel unitEq () labels noArrows noSlots
      1#usize = fail .panic := by
  have row : kripke_quiver.ClosedView.admit_row failedConstructionModel unitEq () carrier noSlots
      emptyObserved 0#usize 1#usize = fail .panic := by
    unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, potentia.quiver.Quiv.labels,
      Array.index_usize, failedConstructionModel]
  have rows : kripke_quiver.ClosedView.admit_rows failedConstructionModel unitEq () carrier noSlots
      1#usize = fail .panic := by
    unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl, row]
  simp [kripke_quiver.ClosedView.new, quiver_new, rows]

private theorem divergent_constructor :
    kripke_quiver.ClosedView.new divergentConstructionModel unitEq () labels noArrows noSlots
      1#usize = div := by
  have row : kripke_quiver.ClosedView.admit_row divergentConstructionModel unitEq () carrier noSlots
      emptyObserved 0#usize 1#usize = div := by
    unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, potentia.quiver.Quiv.labels,
      Array.index_usize, divergentConstructionModel]
  have rows : kripke_quiver.ClosedView.admit_rows divergentConstructionModel unitEq () carrier noSlots
      1#usize = div := by
    unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl, row]
  simp [kripke_quiver.ClosedView.new, quiver_new, rows]

private theorem selection_failed (MI : Model) (failed : MI.initial () 0#usize = fail .panic) :
    select_word (CAP := 0#usize) MI unitEq view 0#usize 0#usize 1#usize emptyWord = fail .panic := by
  have initial : kripke_quiver.ClosedView.admit_initial 2#usize 0#usize MI unitEq
      () () 0#usize 0#usize 1#usize = fail .panic := by
    unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, failed]
  have root : kripke_quiver.ClosedView.root MI unitEq view 0#usize 0#usize 1#usize = fail .panic := by
    simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex, core.bool.Bool.then_some,
      potentia.quiver.Vertex.label, Array.index_usize, initial]
  simp [select_word, MinervaExtract.ResultModel.Dependent.chain, root]

private theorem selection_diverged (MI : Model) (divergent : MI.initial () 0#usize = div) :
    select_word (CAP := 0#usize) MI unitEq view 0#usize 0#usize 1#usize emptyWord = div := by
  have initial : kripke_quiver.ClosedView.admit_initial 2#usize 0#usize MI unitEq
      () () 0#usize 0#usize 1#usize = div := by
    unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_initial_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, divergent]
  have root : kripke_quiver.ClosedView.root MI unitEq view 0#usize 0#usize 1#usize = div := by
    simp [kripke_quiver.ClosedView.root, potentia.quiver.Quiv.vertex, core.bool.Bool.then_some,
      potentia.quiver.Vertex.label, Array.index_usize, initial]
  simp [select_word, MinervaExtract.ResultModel.Dependent.chain, root]

private abbrev rootRefusal : AdmittedWordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨view, .Err (.MissingInitial 0#usize)⟩
private abbrev wordRefusal : WordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨rootAt 1#usize, .Err (.Path (.Capacity 1#usize 0#usize))⟩
private abbrev wordRefusalPacket : AdmittedWordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨view, .Ok wordRefusal⟩
private abbrev emptyAttempt (source : Std.Usize) : WordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨rootAt source, .Ok (emptyExecution source)⟩
private abbrev emptyPacket (source : Std.Usize) : AdmittedWordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize :=
  ⟨view, .Ok (emptyAttempt source)⟩

private theorem root_refusal_returned :
    admit_and_select_word missingInitialModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize emptyWord = ok (.Ok rootRefusal) := by
  apply (admit_and_select_word_returned_iff missingInitialModel unitEq () labels noArrows noSlots
    1#usize 1#usize 0#usize 1#usize emptyWord rootRefusal).mpr
  refine ⟨constructor _, ?_⟩
  exact (select_word_refusal_iff missingInitialModel unitEq view 1#usize 0#usize 1#usize
    emptyWord (.MissingInitial 0#usize)).mpr missing_root

private theorem word_refusal_returned :
    admit_and_select_word admittedModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize oneWord = ok (.Ok wordRefusalPacket) := by
  apply (admit_and_select_word_returned_iff admittedModel unitEq () labels noArrows noSlots
    1#usize 1#usize 0#usize 1#usize oneWord wordRefusalPacket).mpr
  refine ⟨constructor _, ?_⟩
  apply (select_word_returned_iff admittedModel unitEq view 1#usize 0#usize 1#usize
    oneWord wordRefusal).mpr
  exact ⟨root_success_at 1#usize (by simp), capacity_refusal⟩

private theorem empty_returned (source : Std.Usize) (within : source.val < (2#usize).val) :
    admit_and_select_word admittedModel unitEq () labels noArrows noSlots 1#usize
      source 0#usize 1#usize emptyWord = ok (.Ok (emptyPacket source)) := by
  apply (admit_and_select_word_returned_iff admittedModel unitEq () labels noArrows noSlots
    1#usize source 0#usize 1#usize emptyWord (emptyPacket source)).mpr
  refine ⟨constructor _, ?_⟩
  apply (select_word_returned_iff admittedModel unitEq view source 0#usize 1#usize
    emptyWord (emptyAttempt source)).mpr
  exact ⟨root_success_at source within, empty_interpretation source within⟩

/-- A zero row budget refuses before poisoned successor and initial callbacks.
The counterfactual selection equation uses a supplied view, with no admission claim. -/
theorem constructor_refusal_skips_poisoned_selection :
    admit_and_select_word (CAP := 0#usize) divergentConstructionModel unitEq () labels noArrows
      noSlots 0#usize 0#usize 0#usize 1#usize emptyWord =
      ok (.Err (.RowBudget 0#usize 0#usize)) ∧
    kripke_quiver.ClosedView.new divergentConstructionModel unitEq () labels noArrows noSlots
      0#usize = ok (.Err (.RowBudget 0#usize 0#usize)) ∧
    divergentConstructionModel.successor () () 0#usize = div ∧
    select_word (CAP := 0#usize) divergentConstructionModel unitEq view 0#usize 0#usize
      1#usize emptyWord = fail .panic := by
  refine ⟨?_, zero_budget_constructor, rfl, selection_failed divergentConstructionModel rfl⟩
  exact (admit_and_select_word_refusal_iff divergentConstructionModel unitEq () labels noArrows
    noSlots 0#usize 0#usize 0#usize 1#usize emptyWord (.RowBudget 0#usize 0#usize)).mpr
      zero_budget_constructor

/-- A normal root refusal retains the actually constructed view and admission
evidence. Certificate erasure retains that receiver and the exact nested diagnostic. -/
theorem constructed_view_retained_on_root_refusal :
    admit_and_select_word missingInitialModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize emptyWord = ok (.Ok rootRefusal) ∧
    AdmittedWordAttemptWitness missingInitialModel unitEq () labels noArrows noSlots
      1#usize 1#usize 0#usize 1#usize emptyWord rootRefusal ∧
    rootRefusal.view.quiver.vertices = labels ∧ rootRefusal.view.slots = noSlots ∧
    AdmissionWitness missingInitialModel rootRefusal.view 1#usize ∧
    RootAdmissionResult missingInitialModel rootRefusal.view 1#usize 0#usize 1#usize
      (.Err (.MissingInitial 0#usize)) ∧
    MinervaExtract.ResultModel.Dependent.chain
      (certify_admitted_word missingInitialModel unitEq () labels noArrows noSlots 1#usize
        (ne_sound _) 1#usize 0#usize 1#usize emptyWord (state_sound _) action_sound)
      (fun certified => ok (.Ok certified.val)) = ok (.Ok rootRefusal) := by
  have witness := admit_and_select_word_witness missingInitialModel unitEq () labels noArrows
    noSlots 1#usize (ne_sound _) 1#usize 0#usize 1#usize emptyWord (state_sound _)
    action_sound rootRefusal root_refusal_returned
  refine ⟨root_refusal_returned, witness, witness.states_retained, witness.slots_retained,
    witness.admitted, witness.selection, ?_⟩
  rw [certify_admitted_word_erases, root_refusal_returned]

/-- A normal word refusal retains the constructed receiver, returned root and
literal initial evidence. Erasure preserves the complete nested Capacity packet. -/
theorem word_refusal_retains_view_root_and_initial :
    admit_and_select_word admittedModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize oneWord = ok (.Ok wordRefusalPacket) ∧
    AdmittedWordAttemptWitness admittedModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize oneWord wordRefusalPacket ∧
    WordAttemptWitness admittedModel unitEq wordRefusalPacket.view 1#usize 0#usize 1#usize
      oneWord wordRefusal ∧
    wordRefusal.root.index = 1#usize ∧
    wordRefusal.result = .Err (.Path (.Capacity 1#usize 0#usize)) ∧
    admittedModel.initial wordRefusalPacket.view.model 0#usize = ok (.Ok (some ())) ∧
    InitialPrefix admittedModel wordRefusalPacket.view.model (0#usize).val ∧
    Kripke.Root admittedModel wordRefusalPacket.view.model () ∧
    MinervaExtract.ResultModel.Dependent.chain
      (certify_admitted_word admittedModel unitEq () labels noArrows noSlots 1#usize
        (ne_sound _) 1#usize 0#usize 1#usize oneWord (state_sound _) action_sound)
      (fun certified => ok (.Ok certified.val)) = ok (.Ok wordRefusalPacket) := by
  have witness := admit_and_select_word_witness admittedModel unitEq () labels noArrows noSlots
    1#usize (ne_sound _) 1#usize 0#usize 1#usize oneWord (state_sound _)
    action_sound wordRefusalPacket word_refusal_returned
  have selected : WordAttemptWitness admittedModel unitEq view 1#usize 0#usize 1#usize
      oneWord wordRefusal := witness.selection
  obtain ⟨start, _, _, queried, earlier, rooted⟩ := selected.initial
  cases start
  refine ⟨word_refusal_returned, witness, selected, rfl, rfl, queried, earlier, rooted, ?_⟩
  rw [certify_admitted_word_erases, word_refusal_returned]

/-- Actual construction, initial admission and empty-word interpretation yield
the rooted identity path at the selected numeric source and an empty action list. -/
theorem rooted_empty_word_execution :
    admit_and_select_word admittedModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize emptyWord = ok (.Ok (emptyPacket 1#usize)) ∧
    AdmittedWordAttemptWitness admittedModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize emptyWord (emptyPacket 1#usize) ∧
    RootedWordWitness admittedModel view 1#usize 0#usize 1#usize emptyWord
      (rootAt 1#usize) (emptyExecution 1#usize) ∧
    (emptyExecution 1#usize).path.source = 1#usize ∧
    (emptyExecution 1#usize).path.target = 1#usize ∧
    (emptyExecution 1#usize).path.length = 0#usize ∧
    (emptyExecution 1#usize).path.word.val = [] ∧
    (emptyExecution 1#usize).actions.val = [] := by
  have returned := empty_returned 1#usize (by simp)
  have witness := admit_and_select_word_witness admittedModel unitEq () labels noArrows noSlots
    1#usize (ne_sound _) 1#usize 0#usize 1#usize emptyWord (state_sound _)
    action_sound (emptyPacket 1#usize) returned
  have selected : WordAttemptWitness admittedModel unitEq view 1#usize 0#usize 1#usize
      emptyWord (emptyAttempt 1#usize) := witness.selection
  exact ⟨returned, witness, selected.word, rfl, rfl, rfl, rfl, rfl⟩

/-- Outer effects at either actual stage return no admitted packet. The later
effects occur after successful construction of both terminal numeric rows. -/
theorem outer_effects_produce_no_admitted_packet :
    kripke_quiver.ClosedView.new failedConstructionModel unitEq () labels noArrows noSlots
      1#usize = fail .panic ∧
    kripke_quiver.ClosedView.new divergentConstructionModel unitEq () labels noArrows noSlots
      1#usize = div ∧
    kripke_quiver.ClosedView.new failedSelectionModel unitEq () labels noArrows noSlots
      1#usize = ok (.Ok view) ∧
    kripke_quiver.ClosedView.new divergentSelectionModel unitEq () labels noArrows noSlots
      1#usize = ok (.Ok view) ∧
    admit_and_select_word (CAP := 0#usize) failedConstructionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord = fail .panic ∧
    admit_and_select_word (CAP := 0#usize) divergentConstructionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord = div ∧
    admit_and_select_word (CAP := 0#usize) failedSelectionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord = fail .panic ∧
    admit_and_select_word (CAP := 0#usize) divergentSelectionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord = div ∧
    (∀ packet : AdmittedWordAttempt Unit Unit Unit Unit 2#usize 0#usize 0#usize,
      admit_and_select_word failedConstructionModel unitEq () labels noArrows noSlots
        1#usize 0#usize 0#usize 1#usize emptyWord ≠ ok (.Ok packet) ∧
      admit_and_select_word divergentConstructionModel unitEq () labels noArrows noSlots
        1#usize 0#usize 0#usize 1#usize emptyWord ≠ ok (.Ok packet) ∧
      admit_and_select_word failedSelectionModel unitEq () labels noArrows noSlots
        1#usize 0#usize 0#usize 1#usize emptyWord ≠ ok (.Ok packet) ∧
      admit_and_select_word divergentSelectionModel unitEq () labels noArrows noSlots
        1#usize 0#usize 0#usize 1#usize emptyWord ≠ ok (.Ok packet)) := by
  have constructionFailed : admit_and_select_word (CAP := 0#usize) failedConstructionModel unitEq ()
      labels noArrows noSlots 1#usize 0#usize 0#usize 1#usize emptyWord = fail .panic :=
    (admit_and_select_word_failed_iff failedConstructionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord .panic).mpr (Or.inl failed_constructor)
  have constructionDiverged : admit_and_select_word (CAP := 0#usize) divergentConstructionModel unitEq ()
      labels noArrows noSlots 1#usize 0#usize 0#usize 1#usize emptyWord = div :=
    (admit_and_select_word_diverged_iff divergentConstructionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord).mpr (Or.inl divergent_constructor)
  have selectionFailed : admit_and_select_word (CAP := 0#usize) failedSelectionModel unitEq ()
      labels noArrows noSlots 1#usize 0#usize 0#usize 1#usize emptyWord = fail .panic :=
    (admit_and_select_word_failed_iff failedSelectionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord .panic).mpr
        (Or.inr ⟨view, constructor _, selection_failed failedSelectionModel rfl⟩)
  have selectionDiverged : admit_and_select_word (CAP := 0#usize) divergentSelectionModel unitEq ()
      labels noArrows noSlots 1#usize 0#usize 0#usize 1#usize emptyWord = div :=
    (admit_and_select_word_diverged_iff divergentSelectionModel unitEq () labels noArrows noSlots
      1#usize 0#usize 0#usize 1#usize emptyWord).mpr
        (Or.inr ⟨view, constructor _, selection_diverged divergentSelectionModel rfl⟩)
  refine ⟨failed_constructor, divergent_constructor, constructor _, constructor _,
    constructionFailed, constructionDiverged, selectionFailed, selectionDiverged, ?_⟩
  intro packet
  simp [constructionFailed, constructionDiverged, selectionFailed, selectionDiverged]

/-- Equal-label rows select distinct numeric roots and identity paths through
the same actually constructed receiver, without replacing indices by label equality. -/
theorem equal_label_selected_roots :
    admit_and_select_word admittedModel unitEq () labels noArrows noSlots 1#usize
      0#usize 0#usize 1#usize emptyWord = ok (.Ok (emptyPacket 0#usize)) ∧
    admit_and_select_word admittedModel unitEq () labels noArrows noSlots 1#usize
      1#usize 0#usize 1#usize emptyWord = ok (.Ok (emptyPacket 1#usize)) ∧
    (emptyPacket 0#usize).view = (emptyPacket 1#usize).view ∧
    potentia.quiver.Vertex.label (emptyAttempt 0#usize).root = ok () ∧
    potentia.quiver.Vertex.label (emptyAttempt 1#usize).root = ok () ∧
    (emptyAttempt 0#usize).root.index = 0#usize ∧
    (emptyAttempt 1#usize).root.index = 1#usize ∧
    (emptyExecution 0#usize).path.source = 0#usize ∧
    (emptyExecution 1#usize).path.source = 1#usize ∧
    (emptyAttempt 0#usize).root ≠ (emptyAttempt 1#usize).root := by
  refine ⟨empty_returned 0#usize (by simp), empty_returned 1#usize (by simp),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro same
  have indices := congrArg potentia.quiver.Vertex.index same
  have values := congrArg UScalar.val indices
  simp at values

end Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples

/--
info: 'Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.constructor_refusal_skips_poisoned_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.constructor_refusal_skips_poisoned_selection

/--
info: 'Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.constructed_view_retained_on_root_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.constructed_view_retained_on_root_refusal

/--
info: 'Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.word_refusal_retains_view_root_and_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.word_refusal_retains_view_root_and_initial

/--
info: 'Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.rooted_empty_word_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.rooted_empty_word_execution

/--
info: 'Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.outer_effects_produce_no_admitted_packet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.outer_effects_produce_no_admitted_packet

/--
info: 'Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.equal_label_selected_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmittedSelectionExamples.equal_label_selected_roots
