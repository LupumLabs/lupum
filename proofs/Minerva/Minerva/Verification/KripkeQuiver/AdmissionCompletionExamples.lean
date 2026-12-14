import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Direct semantic witnesses exercise constructor completion and bounded
execution. Unlawful comparison controls concern supplied generated models;
they establish no native allocation, callback stability or conformance law. -/

namespace Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine

private def poisonedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def poisonedModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := poisonedEq Unit
  initial _ _ := fail .panic
  successor _ _ _ := div

private def emptyView (identity : Std.U8) : View Unit Unit Std.Usize Unit 0#usize 0#usize :=
  ⟨(), ⟨Array.make 0#usize [], Array.make 0#usize [], identity⟩,
    Array.make 0#usize [], ⟨[], by scalar_tac⟩⟩

private theorem empty_admitted (identity : Std.U8) :
    AdmissionWitness poisonedModel (emptyView identity) 0#usize := by
  constructor
  · rfl
  · intro arrow action read
    simp [emptyView] at read
  · intro vertex source within _
    simp at within
  · intro vertex source within _
    simp at within

private theorem empty_comparisons (identity : Std.U8) :
    AdmissionComparisons poisonedModel (emptyView identity) := by
  intro arrow incidence target read _
  simp [emptyView, Array.make] at read

/-- Empty presentation admission does not inspect any poisoned callback or comparator. -/
theorem empty_zero_budget_constructs :
    AdmissionWitness poisonedModel (emptyView 9#u8) 0#usize ∧
    kripke_quiver.ClosedView.new poisonedModel (poisonedEq Std.Usize) ()
      (emptyView 9#u8).quiver.vertices (emptyView 9#u8).quiver.arrows
      (emptyView 9#u8).slots 0#usize = ok (.Ok (emptyView 0#u8)) := by
  refine ⟨empty_admitted _, ?_⟩
  exact view_new_complete poisonedModel (poisonedEq Std.Usize) (emptyView 9#u8) 0#usize
    (empty_admitted _) (empty_comparisons _)

private def cycleEq (neAnswer : Result Bool) : core.cmp.Eq Unit where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => neAnswer }

private def cycleSuccessor (slot : Std.Usize) :
    Result (core.result.Result (kripke.Successor Unit Std.Usize) Unit) :=
  if slot = 0#usize then ok (.Ok .Disabled)
  else if slot = 1#usize then ok (.Ok (.Step 7#usize ()))
  else if slot = 2#usize then ok (.Ok .End)
  else fail .panic

private def cycleModel (neAnswer : Result Bool) : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := cycleEq neAnswer
  initial _ _ := div
  successor _ _ slot := cycleSuccessor slot

private def actionEq : core.cmp.Eq Std.Usize where
  partialEqInst := { eq := fun _ _ => ok true, ne := fun _ _ => div }

private abbrev labels : Array Unit 2#usize := Array.make 2#usize [(), ()]
private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [1#usize, 1#usize]
private abbrev cache : alloc.vec.Vec Std.Usize := ⟨[7#usize, 7#usize], by scalar_tac⟩
private def cycleView (identity : Std.U8) : View Unit Unit Std.Usize Unit 2#usize 2#usize :=
  ⟨(), ⟨labels, arrows, identity⟩, slots, cache⟩

private theorem two_indices (index : Std.Usize) (bound : index.val < 2) :
    index = 0#usize ∨ index = 1#usize := by
  by_cases zero : index.val = 0
  · exact Or.inl (UScalar.eq_of_val_eq zero)
  · have one : index.val = 1 := by omega
    exact Or.inr (UScalar.eq_of_val_eq (by simpa using one))

private theorem cycle_open (neAnswer : Result Bool) (stop : Std.Usize) (bound : stop.val ≤ 2) :
    Kripke.Open (cycleModel neAnswer) () () stop := by
  intro earlier before
  rcases two_indices earlier (by omega) with rfl | rfl
  · exact ⟨.Disabled, rfl, by intro impossible; cases impossible⟩
  · exact ⟨.Step 7#usize (), rfl, by intro impossible; cases impossible⟩

private theorem cycle_matching (vertex : Std.Usize) (bound : vertex.val < 2) :
    MatchesOccurrence arrows slots vertex 1#usize vertex ∧
      ∀ other, MatchesOccurrence arrows slots vertex 1#usize other → other = vertex := by
  constructor
  · rcases two_indices vertex bound with rfl | rfl
    · exact ⟨⟨0#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩
    · exact ⟨⟨1#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩
  · intro other matched
    obtain ⟨incidence, within, read, source, _⟩ := matched
    rcases two_indices other within with rfl | rfl
    · have same : incidence = ⟨0#usize, 1#usize⟩ := by
        simpa [arrows, Array.make] using read.symm
      subst incidence
      exact source
    · have same : incidence = ⟨1#usize, 0#usize⟩ := by
        simpa [arrows, Array.make] using read.symm
      subst incidence
      exact source

private theorem cycle_admitted (neAnswer : Result Bool) (identity : Std.U8) :
    AdmissionWitness (cycleModel neAnswer) (cycleView identity) 3#usize := by
  constructor
  · rfl
  · intro arrow action read
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp read
    have bound : arrow.val < 2 := by simpa [cycleView, cache] using within
    rcases two_indices arrow bound with rfl | rfl
    · have sameAction : action = 7#usize := by simpa [cycleView, cache] using read.symm
      subst action
      exact ⟨⟨0#usize, 1#usize⟩, (), (), 1#usize, by decide, by decide, by decide,
        rfl, rfl, rfl, rfl, rfl, cycle_open neAnswer 1#usize (by decide),
        (cycle_matching 0#usize (by decide)).2⟩
    · have sameAction : action = 7#usize := by simpa [cycleView, cache] using read.symm
      subst action
      exact ⟨⟨1#usize, 0#usize⟩, (), (), 1#usize, by decide, by decide, by decide,
        rfl, rfl, rfl, rfl, rfl, cycle_open neAnswer 1#usize (by decide),
        (cycle_matching 1#usize (by decide)).2⟩
  · intro vertex source _ _
    cases source
    exact ⟨2#usize, by decide, rfl, cycle_open neAnswer 2#usize (by decide)⟩
  · intro vertex source bound _
    cases source
    intro slot action target queried _
    have chosen : slot = 1#usize := by
      by_cases zero : slot = 0#usize
      · simp [Kripke.Slot, cycleModel, cycleSuccessor, zero] at queried
      · by_cases one : slot = 1#usize
        · exact one
        · by_cases two : slot = 2#usize <;>
            simp [Kripke.Slot, cycleModel, cycleSuccessor, zero, one, two] at queried
    subst slot
    exact ⟨vertex, (cycle_matching vertex bound).1, (cycle_matching vertex bound).2⟩

private theorem cycle_admission_comparisons :
    AdmissionComparisons (cycleModel (ok false)) (cycleView 9#u8) := by
  intro arrow incidence target _ _
  rfl

/-- The witness is proved from callbacks, prefix openness and exact numeric reads. -/
theorem disabled_gap_direct_evidence :
    AdmissionWitness (cycleModel (ok false)) (cycleView 9#u8) 3#usize ∧
      Kripke.Slot (cycleModel (ok false)) () () 0#usize .Disabled ∧
      Kripke.Slot (cycleModel (ok false)) () () 1#usize (.Step 7#usize ()) ∧
      Kripke.Slot (cycleModel (ok false)) () () 2#usize .End ∧
      Kripke.Open (cycleModel (ok false)) () () 2#usize :=
  ⟨cycle_admitted _ _, rfl, rfl, rfl, cycle_open _ _ (by decide)⟩

/-- Budget three reaches the first end, retains both equal-labelled rows and
repeated actions, and normalizes the supplied quiver byte. -/
theorem equal_label_cycle_constructs :
    kripke_quiver.ClosedView.new (cycleModel (ok false)) (poisonedEq Std.Usize) ()
      labels arrows slots 3#usize = ok (.Ok (cycleView 0#u8)) ∧
      (cycleView 0#u8).quiver.vertices.val[0]? = some () ∧
      (cycleView 0#u8).quiver.vertices.val[1]? = some () ∧
      (cycleView 0#u8).actions.val = [7#usize, 7#usize] ∧
      (0#usize : Std.Usize) ≠ 1#usize := by
  exact ⟨view_new_complete (cycleModel (ok false)) (poisonedEq Std.Usize)
    (cycleView 9#u8) 3#usize (cycle_admitted _ _) cycle_admission_comparisons,
    rfl, rfl, rfl, by decide⟩

private theorem cycle_execution_comparisons :
    ViewComparisons (cycleModel (ok false)) actionEq (cycleView 9#u8) := by
  constructor
  · intro arrow incidence target _ _
    rfl
  · intro arrow action _
    rfl

private theorem repeated_path :
    (Kripke.enumerated (cycleModel (ok false)) ()).Path
      [7#usize, 7#usize, 7#usize, 7#usize] () () := by
  have step : (Kripke.enumerated (cycleModel (ok false)) ()).step () 7#usize () :=
    ⟨1#usize, rfl, cycle_open _ _ (by decide)⟩
  exact .cons step (.cons step (.cons step (.cons step (.nil ()))))

/-- Direct finite semantic evidence constructs a view and executes the bounded
model path; neither successful generated call is supplied as a premise. -/
theorem constructor_bounded_model_path_executes :
    ∃ (returned : View Unit Unit Std.Usize Unit 2#usize 2#usize)
      (word : Slice Std.Usize) (execution : Execution Unit Unit Std.Usize Unit
        2#usize 2#usize 4#usize),
      kripke_quiver.ClosedView.new (cycleModel (ok false)) actionEq () labels arrows slots
        3#usize = ok (.Ok returned) ∧ returned = cycleView 0#u8 ∧
      kripke_quiver.ClosedView.interpret_word 4#usize (cycleModel (ok false)) actionEq
        returned 0#usize word = ok (.Ok execution) ∧
      WordWitness (cycleModel (ok false)) returned 0#usize word execution ∧
      execution.actions.val = [7#usize, 7#usize, 7#usize, 7#usize] ∧
      returned.quiver.vertices.val[execution.path.target.val]? = some () ∧
      word.val.length = 4 ∧ WordOpen (cycleModel (ok false)) returned word.val := by
  exact view_new_bounded_path_executes (CAP := 4#usize) (cycleModel (ok false)) actionEq
    (cycleView 9#u8) 3#usize (cycle_admitted _ _) cycle_admission_comparisons
    cycle_execution_comparisons 0#usize () () [7#usize, 7#usize, 7#usize, 7#usize]
    rfl repeated_path (by decide)

private def endModel : kripke.Model Unit Unit Std.Usize Unit where
  corecmpEqInst := poisonedEq Unit
  initial _ _ := div
  successor _ _ slot := if slot = 0#usize then ok (.Ok .End) else fail .panic

private def endView (identity : Std.U8) : View Unit Unit Std.Usize Unit 2#usize 0#usize :=
  ⟨(), ⟨labels, Array.make 0#usize [], identity⟩, Array.make 0#usize [],
    ⟨[], by scalar_tac⟩⟩

private theorem end_admitted (identity : Std.U8) :
    AdmissionWitness endModel (endView identity) 1#usize := by
  constructor
  · rfl
  · intro arrow action read
    simp [endView] at read
  · intro vertex source _ _
    exact ⟨0#usize, by decide, rfl, by intro earlier before; simp at before⟩
  · intro vertex source _ _ slot action target queried _
    by_cases zero : slot = 0#usize <;> simp [Kripke.Slot, endModel, zero] at queried

private theorem end_comparisons (identity : Std.U8) :
    AdmissionComparisons endModel (endView identity) := by
  intro arrow incidence target read _
  simp [endView, Array.make] at read

/-- Nonempty rows with immediate ends complete the sweep with no cache entries
and without calling the poisoned unused comparisons. -/
theorem nonempty_zero_arrow_rows_construct :
    AdmissionWitness endModel (endView 9#u8) 1#usize ∧
      kripke_quiver.ClosedView.new endModel (poisonedEq Std.Usize) ()
        (endView 9#u8).quiver.vertices (endView 9#u8).quiver.arrows
        (endView 9#u8).slots 1#usize = ok (.Ok (endView 0#u8)) := by
  exact ⟨end_admitted _, view_new_complete endModel (poisonedEq Std.Usize)
    (endView 9#u8) 1#usize (end_admitted _) (end_comparisons _)⟩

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

private abbrev initialObserved : Array (Option Std.Usize) 2#usize := Array.repeat 2#usize none
private abbrev firstObserved : Array (Option Std.Usize) 2#usize :=
  Array.make 2#usize [some 7#usize, none]

private def rowBody (neAnswer : Result Bool) (budget : Std.Usize)
    (state : core.ops.range.Range Std.Usize × Array (Option Std.Usize) 2#usize) :=
  kripke_quiver.ClosedView.admit_row_loop.body (cycleModel neAnswer) (poisonedEq Std.Usize)
    () (cycleView 0#u8).quiver slots 0#usize budget state.1 state.2

private theorem disabled_body (neAnswer : Result Bool) (budget : Std.Usize) (enough : 0 < budget.val) :
    rowBody neAnswer budget (range 0#usize budget, initialObserved) =
      ok (.cont (range 1#usize budget, initialObserved)) := by
  simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
    range_step 0#usize budget 1#usize enough rfl, potentia.quiver.Quiv.labels,
    cycleView, labels, Array.make, Array.index_usize, cycleModel, cycleSuccessor]

private theorem stepped_body (neAnswer : Result Bool) (budget : Std.Usize) (enough : 1 < budget.val) :
    rowBody neAnswer budget (range 1#usize budget, initialObserved) =
      (do
        let different ← neAnswer
        if different then ok (.done (.Err (.WrongTarget 0#usize)))
        else ok (.cont (range 2#usize budget, firstObserved))) := by
  have matched := matching_arrow_complete (V := 2#usize) (cycleModel neAnswer)
    (poisonedEq Std.Usize) arrows slots 0#usize 1#usize 0#usize
    (cycle_matching 0#usize (by decide)).1 (cycle_matching 0#usize (by decide)).2
  simp only [arrows, slots, Array.make, cycleModel, cycleEq, cycleSuccessor] at matched
  cases neAnswer <;>
    simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
      range_step 1#usize budget 2#usize enough rfl, potentia.quiver.Quiv.labels,
      potentia.quiver.Quiv.incidences, cycleView, labels, arrows, Array.make, Array.index_usize,
      cycleModel, cycleSuccessor, matched, potentia.quiver.Incidence.impl.target,
      core.result.Result.Insts.CoreOpsTry.branch, cycleEq, Array.index_mut_usize,
      Array.update, initialObserved, firstObserved, Array.repeat]

private theorem row_after_disabled (neAnswer : Result Bool) (budget : Std.Usize)
    (enough : 0 < budget.val) :
    kripke_quiver.ClosedView.admit_row (cycleModel neAnswer) (poisonedEq Std.Usize) ()
      (cycleView 0#u8).quiver slots initialObserved 0#usize budget =
        loop (rowBody neAnswer budget) (range 1#usize budget, initialObserved) := by
  unfold kripke_quiver.ClosedView.admit_row kripke_quiver.ClosedView.admit_row_loop
  change loop (rowBody neAnswer budget) (range 0#usize budget, initialObserved) = _
  rw [loop.eq_1, disabled_body neAnswer budget enough]

private theorem cycle_quiver_new :
    potentia.quiver.Quiv.new labels arrows = ok (.Ok (cycleView 0#u8).quiver) := by
  apply quiver_new_complete
  intro index before
  have bound : index < 2 := by simpa [arrows, Array.make] using before
  have cases : index = 0 ∨ index = 1 := by omega
  rcases cases with rfl | rfl <;> simp [arrows, Array.make]

private theorem constructor_error (neAnswer : Result Bool) (budget : Std.Usize)
    (error : kripke_quiver.AdmissionError Unit)
    (refused : kripke_quiver.ClosedView.admit_row (cycleModel neAnswer) (poisonedEq Std.Usize)
      () (cycleView 0#u8).quiver slots initialObserved 0#usize budget = ok (.Err error)) :
    kripke_quiver.ClosedView.new (cycleModel neAnswer) (poisonedEq Std.Usize) ()
      labels arrows slots budget = ok (.Err error) := by
  have rows : kripke_quiver.ClosedView.admit_rows (cycleModel neAnswer) (poisonedEq Std.Usize)
      () (cycleView 0#u8).quiver slots budget = ok (.Err error) := by
    unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by decide) rfl, refused,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  simp [kripke_quiver.ClosedView.new, cycle_quiver_new, rows,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- Budget two cannot inspect the genuine first end at slot two. -/
theorem too_small_budget_refuses :
    AdmissionWitness (cycleModel (ok false)) (cycleView 9#u8) 3#usize ∧
      kripke_quiver.ClosedView.new (cycleModel (ok false)) (poisonedEq Std.Usize) ()
        labels arrows slots 2#usize = ok (.Err (.RowBudget 0#usize 2#usize)) := by
  refine ⟨cycle_admitted _ _, constructor_error _ _ _ ?_⟩
  rw [row_after_disabled _ _ (by decide), loop.eq_1, stepped_body _ _ (by decide)]
  simp only [bind_tc_ok, Bool.false_eq_true, ↓reduceIte]
  rw [loop.eq_1]
  simp [rowBody, kripke_quiver.ClosedView.admit_row_loop.body,
    range_done 2#usize 2#usize (by decide)]

/-- Semantic row evidence alone does not make an unlawful true self-inequality accept. -/
theorem true_self_inequality_refuses :
    AdmissionWitness (cycleModel (ok true)) (cycleView 9#u8) 3#usize ∧
      kripke_quiver.ClosedView.new (cycleModel (ok true)) (poisonedEq Std.Usize) ()
        labels arrows slots 3#usize = ok (.Err (.WrongTarget 0#usize)) := by
  refine ⟨cycle_admitted _ _, constructor_error _ _ _ ?_⟩
  rw [row_after_disabled _ _ (by decide), loop.eq_1, stepped_body _ _ (by decide)]
  rfl

private theorem constructor_outer_failure (neAnswer : Result Bool) (budget : Std.Usize)
    (error : Error)
    (failed : kripke_quiver.ClosedView.admit_row (cycleModel neAnswer) (poisonedEq Std.Usize)
      () (cycleView 0#u8).quiver slots initialObserved 0#usize budget = fail error) :
    kripke_quiver.ClosedView.new (cycleModel neAnswer) (poisonedEq Std.Usize) ()
      labels arrows slots budget = fail error := by
  have rows : kripke_quiver.ClosedView.admit_rows (cycleModel neAnswer) (poisonedEq Std.Usize)
      () (cycleView 0#u8).quiver slots budget = fail error := by
    unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by decide) rfl, failed]
  simp [kripke_quiver.ClosedView.new, cycle_quiver_new, rows]

/-- A poisoned required target comparison propagates its actual outer failure. -/
theorem poisoned_self_inequality_fails :
    AdmissionWitness (cycleModel (fail .panic)) (cycleView 9#u8) 3#usize ∧
      kripke_quiver.ClosedView.new (cycleModel (fail .panic)) (poisonedEq Std.Usize) ()
        labels arrows slots 3#usize = fail .panic := by
  refine ⟨cycle_admitted _ _, constructor_outer_failure _ _ _ ?_⟩
  rw [row_after_disabled _ _ (by decide), loop.eq_1, stepped_body _ _ (by decide)]
  rfl

/-- Divergence of a required self-inequality comparison remains the outer channel. -/
theorem poisoned_self_inequality_diverges :
    AdmissionWitness (cycleModel div) (cycleView 9#u8) 3#usize ∧
      kripke_quiver.ClosedView.new (cycleModel div) (poisonedEq Std.Usize) ()
        labels arrows slots 3#usize = div := by
  have row : kripke_quiver.ClosedView.admit_row (cycleModel div) (poisonedEq Std.Usize) ()
      (cycleView 0#u8).quiver slots initialObserved 0#usize 3#usize = div := by
    rw [row_after_disabled _ _ (by decide), loop.eq_1, stepped_body _ _ (by decide)]
    rfl
  have rows : kripke_quiver.ClosedView.admit_rows (cycleModel div) (poisonedEq Std.Usize) ()
      (cycleView 0#u8).quiver slots 3#usize = div := by
    unfold kripke_quiver.ClosedView.admit_rows kripke_quiver.ClosedView.admit_rows_loop
    rw [loop.eq_1]
    simp [kripke_quiver.ClosedView.admit_rows_loop.body,
      range_step 0#usize 2#usize 1#usize (by decide) rfl, row]
  refine ⟨cycle_admitted _ _, ?_⟩
  simp [kripke_quiver.ClosedView.new, cycle_quiver_new, rows]

end Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples

/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.empty_zero_budget_constructs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.empty_zero_budget_constructs
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.disabled_gap_direct_evidence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.disabled_gap_direct_evidence
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.equal_label_cycle_constructs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.equal_label_cycle_constructs
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.constructor_bounded_model_path_executes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.constructor_bounded_model_path_executes
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.nonempty_zero_arrow_rows_construct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.nonempty_zero_arrow_rows_construct
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.too_small_budget_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.too_small_budget_refuses
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.true_self_inequality_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.true_self_inequality_refuses
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.poisoned_self_inequality_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.poisoned_self_inequality_fails
/-- info: 'Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.poisoned_self_inequality_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.AdmissionCompletionExamples.poisoned_self_inequality_diverges
