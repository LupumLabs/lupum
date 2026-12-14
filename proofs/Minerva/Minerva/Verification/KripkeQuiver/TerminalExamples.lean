import Minerva.Verification.KripkeQuiver.RootedTerminal

/-! Actual generated terminal controls. Raw receivers isolate branch behavior and
carry no constructor or native realization claim. The final control derives its
admission and rooted endpoint evidence from actual generated successes. -/

namespace Minerva.Verification.KripkeQuiver.TerminalExamples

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

private def poisonedModel : Model where
  corecmpEqInst := unitEq
  initial _ _ := div
  successor _ _ _ := div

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

private abbrev Finality := kripke.Final Std.Usize Unit Std.Usize

private def policy : Finality where
  accepts refusal _ := if refusal = 0#usize then ok (.Ok ()) else ok (.Err refusal)

private def failedPolicy : Finality where
  accepts _ _ := fail .panic

private def divergentPolicy : Finality where
  accepts _ _ := div

/-- These raw receivers deliberately contain inadmissible incidence data.
Only the numeric terminal scan is under test. -/
private abbrev rawArrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, core.num.Usize.MAX⟩, ⟨core.num.Usize.MAX, 0#usize⟩]
private abbrev rawCarrier : potentia.quiver.Quiv Unit 2#usize 2#usize :=
  ⟨labels, rawArrows, 0#u8⟩
private abbrev rawView : View Unit Unit Unit Unit 2#usize 2#usize :=
  ⟨(), rawCarrier, Array.repeat 2#usize core.num.Usize.MAX, alloc.vec.Vec.new Unit⟩
private abbrev emptyCarrier : potentia.quiver.Quiv Unit 0#usize 0#usize :=
  ⟨Array.make 0#usize [], noArrows, 0#u8⟩
private abbrev emptyView : View Unit Unit Unit Unit 0#usize 0#usize :=
  ⟨(), emptyCarrier, noSlots, alloc.vec.Vec.new Unit⟩

private theorem unknown_terminal {V A : Std.Usize} (receiver : View Unit Unit Unit Unit V A)
    (FI : Finality) (index finality : Std.Usize) (outside : ¬ index < V) :
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq FI receiver index finality =
      ok none := by
  simp [kripke_quiver.ClosedView.terminal_at, potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, outside, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]

private theorem raw_first_body :
    kripke_quiver.ClosedView.has_outgoing_loop.body rawArrows 0#usize (range 0#usize 2#usize) =
      ok (.done true) := by
  simp [kripke_quiver.ClosedView.has_outgoing_loop.body,
    range_step 0#usize 2#usize 1#usize (by simp) rfl,
    Array.index_usize, rawArrows, Array.make, potentia.quiver.Incidence.impl.source]

private theorem raw_outgoing_zero :
    kripke_quiver.ClosedView.has_outgoing 2#usize poisonedModel unitEq rawArrows 0#usize =
      ok true := by
  unfold kripke_quiver.ClosedView.has_outgoing kripke_quiver.ClosedView.has_outgoing_loop
  rw [loop.eq_1, raw_first_body]

private theorem raw_outgoing_one :
    kripke_quiver.ClosedView.has_outgoing 2#usize poisonedModel unitEq rawArrows 1#usize =
      ok false := by
  unfold kripke_quiver.ClosedView.has_outgoing kripke_quiver.ClosedView.has_outgoing_loop
  let body := kripke_quiver.ClosedView.has_outgoing_loop.body rawArrows 1#usize
  change loop body (range 0#usize 2#usize) = _
  have first : body (range 0#usize 2#usize) = ok (.cont (range 1#usize 2#usize)) := by
    simp [body, kripke_quiver.ClosedView.has_outgoing_loop.body,
      range_step 0#usize 2#usize 1#usize (by simp) rfl,
      Array.index_usize, rawArrows, Array.make, potentia.quiver.Incidence.impl.source]
  have second : body (range 1#usize 2#usize) = ok (.cont (range 2#usize 2#usize)) := by
    simp [body, kripke_quiver.ClosedView.has_outgoing_loop.body,
      range_step 1#usize 2#usize 2#usize (by simp) rfl,
      Array.index_usize, rawArrows, Array.make, potentia.quiver.Incidence.impl.source]
    scalar_tac
  have finish : body (range 2#usize 2#usize) = ok (.done false) := by
    simp [body, kripke_quiver.ClosedView.has_outgoing_loop.body,
      range_done 2#usize 2#usize (by simp)]
  calc
    loop body (range 0#usize 2#usize) = loop body (range 1#usize 2#usize) := by
      rw [loop.eq_1, first]
    _ = loop body (range 2#usize 2#usize) := by rw [loop.eq_1, second]
    _ = ok false := by rw [loop.eq_1, finish]

private theorem raw_live (FI : Finality) (finality : Std.Usize) :
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq FI rawView 0#usize finality =
      ok (some .Live) := by
  simp [kripke_quiver.ClosedView.terminal_at, potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    kripke_quiver.ClosedView.classify_vertex,
    potentia.quiver.Quiv.incidences, potentia.quiver.Vertex.impl.index, rawCarrier,
    raw_outgoing_zero]

private theorem raw_settled (FI : Finality) (finality : Std.Usize) :
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq FI rawView 1#usize finality =
      (do
        let result ← FI.accepts finality ()
        match result with
        | .Ok _ => ok (some .Final)
        | .Err refusal => ok (some (.NonFinal refusal))) := by
  unfold kripke_quiver.ClosedView.terminal_at
  simp only [potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    show (1#usize : Std.Usize) < 2#usize from by simp,
    decide_true, ↓reduceIte, bind_tc_ok]
  unfold kripke_quiver.ClosedView.classify_vertex
  simp only [potentia.quiver.Quiv.incidences, potentia.quiver.Vertex.impl.index, bind_tc_ok]
  rw [raw_outgoing_one]
  simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  simp only [potentia.quiver.Vertex.label, Array.index_usize, labels, Array.make]
  cases answer : FI.accepts finality () with
  | fail error => simp [answer]
  | div => simp [answer]
  | ok result => cases result <;> simp [answer]

private theorem empty_outgoing (MI : Model) (index : Std.Usize) :
    kripke_quiver.ClosedView.has_outgoing 2#usize MI unitEq noArrows index = ok false := by
  unfold kripke_quiver.ClosedView.has_outgoing kripke_quiver.ClosedView.has_outgoing_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.has_outgoing_loop.body,
    range_done 0#usize 0#usize (by simp)]

private theorem admitted_settled (finality : Std.Usize) :
    kripke_quiver.ClosedView.terminal_at admittedModel unitEq policy view 1#usize finality =
      ok (some (if finality = 0#usize then .Final else .NonFinal finality)) := by
  unfold kripke_quiver.ClosedView.terminal_at
  simp only [potentia.quiver.Quiv.vertex,
    core.bool.Bool.then_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    show (1#usize : Std.Usize) < 2#usize from by simp,
    decide_true, ↓reduceIte, bind_tc_ok]
  unfold kripke_quiver.ClosedView.classify_vertex
  simp only [potentia.quiver.Quiv.incidences, potentia.quiver.Vertex.impl.index, bind_tc_ok]
  rw [empty_outgoing admittedModel 1#usize]
  simp [potentia.quiver.Vertex.label, Array.index_usize, labels, Array.make, policy]
  split <;> simp_all

/-- Unknown numeric indices return no verdict before either poisoned finality channel.
The empty receiver is supplied, with no admission assertion. -/
theorem unknown_empty_and_max_indices_skip_finality :
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq failedPolicy rawView
      2#usize 7#usize = ok none ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq divergentPolicy rawView
      core.num.Usize.MAX 7#usize = ok none ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq divergentPolicy emptyView
      0#usize 7#usize = ok none ∧
    failedPolicy.accepts 7#usize () = fail .panic ∧
    divergentPolicy.accepts 7#usize () = div := by
  exact ⟨unknown_terminal rawView failedPolicy 2#usize 7#usize (by simp),
    unknown_terminal rawView divergentPolicy core.num.Usize.MAX 7#usize (by scalar_tac),
    unknown_terminal emptyView divergentPolicy 0#usize 7#usize (by simp), rfl, rfl⟩

/-- The first outgoing incidence ends the actual scan. Its target, later incidence,
slots and action cache are irrelevant to this raw structural branch. -/
theorem first_outgoing_skips_poisoned_finality :
    kripke_quiver.ClosedView.has_outgoing_loop.body rawArrows 0#usize (range 0#usize 2#usize) =
      ok (.done true) ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq failedPolicy rawView
      0#usize 7#usize = ok (some .Live) ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq divergentPolicy rawView
      0#usize 7#usize = ok (some .Live) ∧
    poisonedModel.successor () () 0#usize = div ∧
    divergentPolicy.accepts 7#usize () = div := by
  exact ⟨raw_first_body, raw_live failedPolicy 7#usize, raw_live divergentPolicy 7#usize, rfl, rfl⟩

/-- Normal classification preserves the exact finality-policy refusal field. -/
theorem normal_final_and_nonfinal_policy_fields :
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq policy rawView
      1#usize 0#usize = ok (some .Final) ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq policy rawView
      1#usize 7#usize = ok (some (.NonFinal 7#usize)) ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq policy rawView
      1#usize core.num.Usize.MAX = ok (some (.NonFinal core.num.Usize.MAX)) := by
  have maxNonzero : core.num.Usize.MAX ≠ 0#usize := by scalar_tac
  simp [raw_settled, policy, maxNonzero]

/-- Finality failure and divergence are outer channels, with no normal verdict. -/
theorem finality_outer_channels_return_no_verdict :
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq failedPolicy rawView
      1#usize 7#usize = fail .panic ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq divergentPolicy rawView
      1#usize 7#usize = div ∧
    ∀ verdict,
      kripke_quiver.ClosedView.terminal_at poisonedModel unitEq failedPolicy rawView
        1#usize 7#usize ≠ ok (some verdict) ∧
      kripke_quiver.ClosedView.terminal_at poisonedModel unitEq divergentPolicy rawView
        1#usize 7#usize ≠ ok (some verdict) := by
  simp [raw_settled, failedPolicy, divergentPolicy]

/-- Equal labels do not merge numeric rows of a supplied raw receiver.
This asymmetric receiver has no admission or semantic terminality claim. -/
theorem equal_labels_keep_numeric_rows_distinct :
    rawView.quiver.vertices.val[(0#usize).val]? = some () ∧
    rawView.quiver.vertices.val[(1#usize).val]? = some () ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq policy rawView
      0#usize 7#usize = ok (some .Live) ∧
    kripke_quiver.ClosedView.terminal_at poisonedModel unitEq policy rawView
      1#usize 7#usize = ok (some (.NonFinal 7#usize)) ∧
    (0#usize : Std.Usize) ≠ 1#usize := by
  refine ⟨rfl, rfl, raw_live policy 7#usize, ?_, by simp⟩
  simp [raw_settled, policy]

/-- Actual constructor, root and empty-word successes establish the exact endpoint.
Both policy outcomes retain rooted evidence; nonfinality is modeled, not native deadlock. -/
theorem admitted_empty_word_has_rooted_terminal_evidence :
    kripke_quiver.ClosedView.new admittedModel unitEq () labels noArrows noSlots 1#usize =
      ok (.Ok view) ∧
    AdmissionWitness admittedModel view 1#usize ∧
    kripke_quiver.ClosedView.root admittedModel unitEq view 1#usize 0#usize 1#usize =
      ok (.Ok (rootAt 1#usize)) ∧
    kripke_quiver.ClosedView.interpret_word 0#usize admittedModel unitEq view 1#usize emptyWord =
      ok (.Ok (emptyExecution 1#usize)) ∧
    (emptyExecution 1#usize).path.target = 1#usize ∧
    RootedTerminalWitness admittedModel unitEq policy view 7#usize 1#usize 0#usize 1#usize
      emptyWord (rootAt 1#usize) (emptyExecution 1#usize) (.NonFinal 7#usize) ∧
    RootedTerminalWitness admittedModel unitEq policy view 0#usize 1#usize 0#usize 1#usize
      emptyWord (rootAt 1#usize) (emptyExecution 1#usize) .Final := by
  have constructed := constructor (ok (.Ok (some ())))
  have admitted := (view_new_success admittedModel unitEq () labels noArrows noSlots 1#usize
    (ne_sound admittedModel) view constructed).2.2.2.2
  have rootReturned := root_success_at 1#usize (by simp)
  have wordReturned := empty_interpretation 1#usize (by simp)
  have rooted := rooted_word_success admittedModel unitEq view 1#usize admitted 1#usize 0#usize
    1#usize emptyWord (state_sound admittedModel) action_sound (rootAt 1#usize)
    (emptyExecution 1#usize) rootReturned wordReturned
  have refused : kripke_quiver.ClosedView.terminal_at admittedModel unitEq policy view
      (emptyExecution 1#usize).path.target 7#usize = ok (some (.NonFinal 7#usize)) := by
    simpa using admitted_settled 7#usize
  have accepted : kripke_quiver.ClosedView.terminal_at admittedModel unitEq policy view
      (emptyExecution 1#usize).path.target 0#usize = ok (some .Final) := by
    simpa using admitted_settled 0#usize
  exact ⟨constructed, admitted, rootReturned, wordReturned, rfl,
    rooted_terminal_witness admittedModel unitEq policy view 7#usize 1#usize admitted 1#usize
      0#usize 1#usize emptyWord (rootAt 1#usize) (emptyExecution 1#usize) rooted
      (.NonFinal 7#usize) refused,
    rooted_terminal_witness admittedModel unitEq policy view 0#usize 1#usize admitted 1#usize
      0#usize 1#usize emptyWord (rootAt 1#usize) (emptyExecution 1#usize) rooted .Final accepted⟩

end Minerva.Verification.KripkeQuiver.TerminalExamples

/--
info: 'Minerva.Verification.KripkeQuiver.TerminalExamples.unknown_empty_and_max_indices_skip_finality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.TerminalExamples.unknown_empty_and_max_indices_skip_finality

/--
info: 'Minerva.Verification.KripkeQuiver.TerminalExamples.first_outgoing_skips_poisoned_finality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.TerminalExamples.first_outgoing_skips_poisoned_finality

/--
info: 'Minerva.Verification.KripkeQuiver.TerminalExamples.normal_final_and_nonfinal_policy_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.TerminalExamples.normal_final_and_nonfinal_policy_fields

/--
info: 'Minerva.Verification.KripkeQuiver.TerminalExamples.finality_outer_channels_return_no_verdict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.TerminalExamples.finality_outer_channels_return_no_verdict

/--
info: 'Minerva.Verification.KripkeQuiver.TerminalExamples.equal_labels_keep_numeric_rows_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.TerminalExamples.equal_labels_keep_numeric_rows_distinct

/--
info: 'Minerva.Verification.KripkeQuiver.TerminalExamples.admitted_empty_word_has_rooted_terminal_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.TerminalExamples.admitted_empty_word_has_rooted_terminal_evidence
