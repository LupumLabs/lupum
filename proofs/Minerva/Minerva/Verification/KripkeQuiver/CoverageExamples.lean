import Minerva.Verification.KripkeQuiver.RootedCoverage
import Minerva.Verification.KripkeQuiver.AdmissionExamples

/-! Finite controls for converse path representation from actual admission and
    selected-root success. Path coverage does not promise bounded interpreter
    success or complete representation of every enumerated root. -/

namespace Minerva.Verification.KripkeQuiver.CoverageExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine

private def poisonedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def unitEq : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => ok false }

private abbrev cycleModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := unitEq
  initial _ _ := ok (.Ok (some ()))
  successor _ _ slot :=
    if slot = 0#usize then ok (.Ok (.Step 7#usize ()))
    else if slot = 1#usize then ok (.Ok .End)
    else fail .panic

private abbrev cycleLabels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev cycleArrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev cycleSlots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev cycleQuiver : potentia.quiver.Quiv Unit 2#usize 2#usize :=
  ⟨cycleLabels, cycleArrows, 0#u8⟩
private abbrev cycleActions : alloc.vec.Vec Std.Usize :=
  ⟨[7#usize, 7#usize], by simp; scalar_tac⟩
private abbrev cycleView : View Unit Unit Std.Usize Unit 2#usize 2#usize :=
  ⟨(), cycleQuiver, cycleSlots, cycleActions⟩
private abbrev cycleRoot : potentia.quiver.Vertex Unit 2#usize 2#usize :=
  ⟨cycleQuiver, 0#usize⟩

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

private theorem cycle_constructor :
    kripke_quiver.ClosedView.new cycleModel (poisonedEq Std.Usize) () cycleLabels
      cycleArrows cycleSlots 2#usize = ok (.Ok cycleView) := by
  exact AdmissionExamples.equal_labels_constructor.1

private theorem cycle_ne_sound : NeAcceptSound cycleModel := by
  intro x y _
  cases x
  cases y
  rfl

private theorem cycle_state_sound : Kripke.EqSound cycleModel := by
  intro x y _
  cases x
  cases y
  rfl

private theorem cycle_initial :
    kripke_quiver.ClosedView.admit_initial 2#usize 2#usize cycleModel
      (poisonedEq Std.Usize) () () 0#usize 0#usize 1#usize = ok (.Ok ()) := by
  unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_initial_loop.body,
    range_step 0#usize 1#usize 1#usize (by simp) rfl, unitEq]

private theorem cycle_root_returned :
    kripke_quiver.ClosedView.root cycleModel (poisonedEq Std.Usize) cycleView
      0#usize 0#usize 1#usize = ok (.Ok cycleRoot) := by
  unfold kripke_quiver.ClosedView.root
  have labelRead : Array.index_usize cycleLabels 0#usize = ok () := by
    simp [Array.index_usize, cycleLabels, Array.make]
  simp [potentia.quiver.Quiv.vertex, potentia.quiver.Vertex.label,
    core.bool.Bool.then_some, show 0#usize < 2#usize from by scalar_tac,
    labelRead, cycle_initial, cycleRoot]

private theorem cycle_open : Kripke.Open cycleModel () () 0#usize := by
  intro earlier before
  simp at before

private theorem repeated_semantic_cycle :
    (Kripke.enumerated cycleModel ()).Path
      [7#usize, 7#usize, 7#usize, 7#usize] () () := by
  have edge : (Kripke.enumerated cycleModel ()).step () 7#usize () :=
    ⟨0#usize, rfl, cycle_open⟩
  exact LTS.Path.cons edge (LTS.Path.cons edge (LTS.Path.cons edge
    (LTS.Path.cons edge (LTS.Path.nil ()))))

/-- Actual construction and selected-root calls lift a four-step repeated cycle.
The two distinct numeric rows retain the same state label and the same action. -/
theorem constructor_root_repeated_cycle_lifts :
    kripke_quiver.ClosedView.new cycleModel (poisonedEq Std.Usize) () cycleLabels
      cycleArrows cycleSlots 2#usize = ok (.Ok cycleView) ∧
    kripke_quiver.ClosedView.root cycleModel (poisonedEq Std.Usize) cycleView
      0#usize 0#usize 1#usize = ok (.Ok cycleRoot) ∧
    cycleLabels.val = [(), ()] ∧ cycleArrows.val =
      [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩] ∧ cycleSlots.val =
      [0#usize, 0#usize] ∧ cycleActions.val = [7#usize, 7#usize] ∧
    ∃ (target : Std.Usize) (word : List Std.Usize),
      cycleView.quiver.vertices.val[target.val]? = some () ∧
      (incidenceSystem cycleView.quiver.arrows.val).Path word 0#usize target ∧
      List.Forall₂ (Rechecked cycleModel cycleView.model cycleView.quiver cycleView.slots
        (alloc.vec.Vec.deref cycleView.actions)) word [7#usize, 7#usize, 7#usize, 7#usize] ∧
      word.length = 4 ∧ WordOpen cycleModel cycleView word := by
  have rooted := view_new_rooted_paths_covered cycleModel (poisonedEq Std.Usize) ()
    cycleLabels cycleArrows cycleSlots 2#usize cycle_ne_sound cycleView cycle_constructor
    0#usize 0#usize 1#usize cycle_state_sound cycleRoot cycle_root_returned
  obtain ⟨_, _, _, _, _, _, start, sourceRead, _, _, _, lift⟩ := rooted
  obtain ⟨target, word, targetRead, path, actions, length, opened⟩ :=
    lift [7#usize, 7#usize, 7#usize, 7#usize] () repeated_semantic_cycle
  refine ⟨cycle_constructor, cycle_root_returned, rfl, rfl, rfl, rfl,
    target, word, targetRead, path, actions, ?_, opened⟩
  simpa using length

private theorem capacity_refusal_of_length_one (word : List Std.Usize)
    (length : word.length = 1) :
    kripke_quiver.ClosedView.interpret_word 0#usize cycleModel
      (poisonedEq Std.Usize) cycleView 0#usize ⟨word, by rw [length]; scalar_tac⟩ =
      ok (.Err (.Path (.Capacity 1#usize 0#usize))) := by
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    Slice.len, length, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  scalar_tac

/-- A one-step enumerated path has a lifted occurrence word even when the
same view's bounded interpreter refuses that nonempty word for capacity zero. -/
theorem lifted_step_can_exceed_interpreter_capacity :
    (Kripke.enumerated cycleModel ()).Path [7#usize] () () ∧
    (∃ target word, cycleView.quiver.vertices.val[target.val]? = some () ∧
      (incidenceSystem cycleView.quiver.arrows.val).Path word 0#usize target ∧
      List.Forall₂ (Rechecked cycleModel cycleView.model cycleView.quiver cycleView.slots
        (alloc.vec.Vec.deref cycleView.actions)) word [7#usize] ∧ word.length = 1 ∧
      WordOpen cycleModel cycleView word ∧
      ∀ (length : word.length = 1),
        kripke_quiver.ClosedView.interpret_word 0#usize cycleModel
          (poisonedEq Std.Usize) cycleView 0#usize ⟨word, by rw [length]; scalar_tac⟩ =
            ok (.Err (.Path (.Capacity 1#usize 0#usize)))) := by
  have rooted := view_new_rooted_paths_covered cycleModel (poisonedEq Std.Usize) ()
    cycleLabels cycleArrows cycleSlots 2#usize cycle_ne_sound cycleView cycle_constructor
    0#usize 0#usize 1#usize cycle_state_sound cycleRoot cycle_root_returned
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, lift⟩ := rooted
  obtain ⟨target, word, targetRead, path, actions, length, opened⟩ :=
    lift [7#usize] () (LTS.Path.cons ⟨0#usize, rfl, cycle_open⟩ (LTS.Path.nil ()))
  refine ⟨LTS.Path.cons ⟨0#usize, rfl, cycle_open⟩ (LTS.Path.nil ()),
    ⟨target, word, targetRead, path, actions, ?_, opened, ?_⟩⟩
  · simpa using length
  · intro liftedLength
    exact capacity_refusal_of_length_one word liftedLength

/-! A second finite control has two distinct initial values but only one supplied
    numeric vertex. Constructor and selected-root success do not establish that
    every enumerated root was supplied. -/

private def boolEq : core.cmp.Eq Bool where
  partialEqInst := { eq := fun x y => ok (x == y), ne := fun x y => ok (x != y) }

private abbrev rootGapModel : kripke.Model Unit Bool Unit Unit where
  corecmpEqInst := boolEq
  initial _ slot :=
    if slot = 0#usize then ok (.Ok (some false))
    else if slot = 1#usize then ok (.Ok (some true))
    else ok (.Ok none)
  successor _ _ _ := ok (.Ok .End)

private abbrev rootGapLabels : Array Bool 1#usize := Array.make 1#usize [false]
private abbrev rootGapArrows : Array potentia.quiver.Incidence 0#usize := Array.make 0#usize []
private abbrev rootGapSlots : Array Std.Usize 0#usize := Array.make 0#usize []
private abbrev rootGapQuiver : potentia.quiver.Quiv Bool 1#usize 0#usize :=
  ⟨rootGapLabels, rootGapArrows, 0#u8⟩
private abbrev rootGapObserved : Array (Option Unit) 0#usize := Array.repeat 0#usize none
private abbrev rootGapActions : alloc.vec.Vec Unit := alloc.vec.Vec.new Unit
private abbrev rootGapView : View Unit Bool Unit Unit 1#usize 0#usize :=
  ⟨(), rootGapQuiver, rootGapSlots, rootGapActions⟩
private abbrev rootGapRoot : potentia.quiver.Vertex Bool 1#usize 0#usize :=
  ⟨rootGapQuiver, 0#usize⟩

private theorem root_gap_quiver_new :
    potentia.quiver.Quiv.new rootGapLabels rootGapArrows = ok (.Ok rootGapQuiver) := by
  unfold potentia.quiver.Quiv.new potentia.quiver.Quiv.new_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [loop.eq_1]
  simp [potentia.quiver.Quiv.new_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, Array.to_slice, rootGapArrows,
    Array.make, rootGapQuiver]

private theorem root_gap_range_done (start finish : Std.Usize)
    (after : finish.val ≤ start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize (range start finish) =
      ok (none, range start finish) := by
  obtain ⟨⟨selected, next⟩, returned, selectedValue, nextValue⟩ := spec_imp_exists
    (core.iter.range.IteratorRange.next_Usize_none_spec (range start finish) after)
  simpa only [selectedValue, nextValue] using returned

private theorem root_gap_row :
    kripke_quiver.ClosedView.admit_row rootGapModel unitEq () rootGapQuiver rootGapSlots
      rootGapObserved 0#usize 1#usize = ok (.Ok rootGapObserved) := by
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_row_loop.body,
    range_step 0#usize 1#usize 1#usize (by simp) rfl,
    potentia.quiver.Quiv.labels, rootGapQuiver, rootGapLabels, Array.make,
    Array.index_usize, rootGapModel]

private theorem root_gap_rows :
    kripke_quiver.ClosedView.admit_rows rootGapModel unitEq () rootGapQuiver rootGapSlots
      1#usize = ok (.Ok rootGapObserved) := by
  unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
  let body := fun state : core.ops.range.Range Std.Usize × Array (Option Unit) 0#usize =>
    kripke_quiver.ClosedView.admit_rows_loop.body rootGapModel unitEq () rootGapQuiver
      rootGapSlots 1#usize state.1 state.2
  change loop body (range 0#usize 1#usize, rootGapObserved) = _
  have first : body (range 0#usize 1#usize, rootGapObserved) =
      ok (.cont (range 1#usize 1#usize, rootGapObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 1#usize 1#usize (by simp) rfl, root_gap_row,
      core.result.Result.Insts.CoreOpsTry.branch]
  have finish : body (range 1#usize 1#usize, rootGapObserved) =
      ok (.done (.Ok rootGapObserved)) := by
    simp [body, kripke_quiver.ClosedView.admit_rows_loop.body,
      root_gap_range_done 1#usize 1#usize (by simp)]
  calc
    loop body (range 0#usize 1#usize, rootGapObserved) =
        loop body (range 1#usize 1#usize, rootGapObserved) := by rw [loop.eq_1, first]
    _ = ok (.Ok rootGapObserved) := by rw [loop.eq_1, finish]

private theorem root_gap_collection :
    kripke_quiver.ClosedView.collect_actions 1#usize rootGapModel unitEq rootGapObserved
      rootGapSlots = ok (.Ok rootGapActions) := by
  unfold kripke_quiver.ClosedView.collect_actions kripke_quiver.ClosedView.collect_actions_loop
  simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    bind_tc_ok, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.collect_actions_loop.body,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
    rootGapObserved, Array.repeat, rootGapActions, alloc.vec.Vec.with_capacity]

private theorem root_gap_constructor :
    kripke_quiver.ClosedView.new rootGapModel unitEq () rootGapLabels rootGapArrows
      rootGapSlots 1#usize = ok (.Ok rootGapView) := by
  unfold kripke_quiver.ClosedView.new
  rw [root_gap_quiver_new]
  simp only [bind_tc_ok]
  rw [root_gap_rows]
  simp only [bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  rw [root_gap_collection]
  rfl

private theorem root_gap_ne_sound : NeAcceptSound rootGapModel := by
  intro x y accepted
  cases x <;> cases y <;> simp [boolEq] at accepted ⊢

private theorem root_gap_state_sound : Kripke.EqSound rootGapModel := by
  intro x y accepted
  cases x <;> cases y <;> simp [boolEq] at accepted ⊢

private theorem root_gap_initial :
    kripke_quiver.ClosedView.admit_initial 1#usize 0#usize rootGapModel unitEq () false
      0#usize 0#usize 1#usize = ok (.Ok ()) := by
  unfold kripke_quiver.ClosedView.admit_initial kripke_quiver.ClosedView.admit_initial_loop
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.admit_initial_loop.body,
    range_step 0#usize 1#usize 1#usize (by simp) rfl, boolEq]

private theorem root_gap_root_returned :
    kripke_quiver.ClosedView.root rootGapModel unitEq rootGapView
      0#usize 0#usize 1#usize = ok (.Ok rootGapRoot) := by
  unfold kripke_quiver.ClosedView.root
  have labelRead : Array.index_usize rootGapLabels 0#usize = ok false := by
    simp [Array.index_usize, rootGapLabels, Array.make]
  simp [potentia.quiver.Quiv.vertex, potentia.quiver.Vertex.label,
    core.bool.Bool.then_some, show 0#usize < 1#usize from by scalar_tac,
    labelRead, root_gap_initial, rootGapRoot]

private theorem true_is_initial_root : Kripke.Root rootGapModel () true := by
  refine ⟨1#usize, ?_, ?_⟩
  · rfl
  · intro earlier before
    have same : earlier = 0#usize := by scalar_tac
    subst earlier
    exact ⟨false, rfl⟩

/-- Constructor and selected-root success do not imply complete representation
of all enumerated roots: the second initial value has no supplied vertex. -/
theorem additional_initial_root_is_not_represented :
    kripke_quiver.ClosedView.new rootGapModel unitEq () rootGapLabels rootGapArrows
      rootGapSlots 1#usize = ok (.Ok rootGapView) ∧
    kripke_quiver.ClosedView.root rootGapModel unitEq rootGapView
      0#usize 0#usize 1#usize = ok (.Ok rootGapRoot) ∧
    Kripke.Root rootGapModel () true ∧ ¬ RootsRepresented rootGapModel rootGapView := by
  refine ⟨root_gap_constructor, root_gap_root_returned, true_is_initial_root, ?_⟩
  intro roots
  obtain ⟨source, read⟩ := roots true true_is_initial_root
  have bound : source.val < (1#usize).val := by
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp read
    simpa only [rootGapView, rootGapQuiver, rootGapLabels.property] using bound
  have same : source = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  subst source
  simp [rootGapLabels, Array.make] at read

end Minerva.Verification.KripkeQuiver.CoverageExamples

/-- info: 'Minerva.Verification.KripkeQuiver.CoverageExamples.constructor_root_repeated_cycle_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CoverageExamples.constructor_root_repeated_cycle_lifts

/-- info: 'Minerva.Verification.KripkeQuiver.CoverageExamples.lifted_step_can_exceed_interpreter_capacity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CoverageExamples.lifted_step_can_exceed_interpreter_capacity

/-- info: 'Minerva.Verification.KripkeQuiver.CoverageExamples.additional_initial_root_is_not_represented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CoverageExamples.additional_initial_root_is_not_represented
