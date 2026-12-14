import Minerva.Verification.KripkeQuiver.RequiredInputSelection
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Constructed current rows return the computed singleton occurrence word.
Malformed and duplicate receiver controls make no admission claim. -/

namespace Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Evidence)
open RequiredInputSelection (select singletonWord)

private def literalEq (T : Type) [DecidableEq T] : core.cmp.Eq T where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def falseEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => ok false, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def failedEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => fail .panic, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def divergentEq (T : Type) : core.cmp.Eq T where
  partialEqInst := { eq := fun _ _ => div, ne := fun _ _ => div }
  assert_fields_are_eq _ := div

private def model : kripke.Model Unit Bool (Bool × Nat) Unit where
  corecmpEqInst := literalEq Bool
  initial _ _ := div
  successor _ source slot :=
    if source then ok (.Ok .End)
    else if slot = 0#usize then ok (.Ok (.Step (false, 11) false))
    else if slot = 1#usize then ok (.Ok (.Step (true, 22) false))
    else if slot = 2#usize then ok (.Ok .End)
    else fail .panic

private def input (event : Bool × Nat) : Bool := event.1
private def observed (event : Bool × Nat) : Nat := event.2
private def demand (source : Bool) : List Bool := if source then [] else [false, true]
private def both (_ : Unit) : List Bool := [false, true]
private def project (_ : Bool) : Unit := ()

private abbrev states : Array Bool 2#usize := Array.make 2#usize [false, true]
private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 1#usize]
private abbrev cache : alloc.vec.Vec (Bool × Nat) := ⟨[(false, 11), (true, 22)], by scalar_tac⟩
private abbrev view : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  ⟨(), ⟨states, arrows, 0#u8⟩, slots, cache⟩

private theorem two_indices (index : Std.Usize) (bound : index.val < 2) :
    index = 0#usize ∨ index = 1#usize := by
  have eq_iff (other : Std.Usize) : index = other ↔ index.val = other.val :=
    ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
  simp only [eq_iff]
  change index.val = 0 ∨ index.val = 1
  omega

private theorem false_open (stop : Std.Usize) (bound : stop.val ≤ 2) :
    Kripke.Open model () false stop := by
  intro earlier before
  rcases two_indices earlier (by omega) with rfl | rfl
  · exact ⟨.Step (false, 11) false, rfl, by intro impossible; cases impossible⟩
  · exact ⟨.Step (true, 22) false, rfl, by intro impossible; cases impossible⟩

private theorem true_open : Kripke.Open model () true 0#usize := by
  intro earlier before
  change earlier.val < 0 at before
  omega

private theorem enabled_slot {slot : Std.Usize} {action : Bool × Nat} {target : Bool}
    (queried : Kripke.Slot model () false slot (.Step action target)) :
    slot = 0#usize ∨ slot = 1#usize := by
  by_cases zero : slot = 0#usize
  · exact Or.inl zero
  · by_cases one : slot = 1#usize
    · exact Or.inr one
    · by_cases two : slot = 2#usize <;> simp [Kripke.Slot, model, zero, one, two] at queried

private theorem matching (slot : Std.Usize) (enabled : slot = 0#usize ∨ slot = 1#usize) :
    MatchesOccurrence arrows slots 0#usize slot slot ∧
      ∀ other, MatchesOccurrence arrows slots 0#usize slot other → other = slot := by
  rcases enabled with rfl | rfl
  · refine ⟨⟨⟨0#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩, ?_⟩
    intro other matched
    obtain ⟨_, within, _, _, read⟩ := matched
    rcases two_indices other within with rfl | rfl
    · rfl
    · have impossible := congrArg UScalar.val (Option.some.inj read)
      change (1 : Nat) = 0 at impossible
      omega
  · refine ⟨⟨⟨0#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩, ?_⟩
    intro other matched
    obtain ⟨_, within, _, _, read⟩ := matched
    rcases two_indices other within with rfl | rfl
    · have impossible := congrArg UScalar.val (Option.some.inj read)
      change (0 : Nat) = 1 at impossible
      omega
    · rfl

private theorem only_false (vertex : Std.Usize) (bound : vertex.val < 2)
    (read : states.val[vertex.val]? = some false) : vertex = 0#usize := by
  rcases two_indices vertex bound with rfl | rfl
  · rfl
  · cases Option.some.inj read

private theorem admitted : AdmissionWitness model view 3#usize := by
  constructor
  · rfl
  · intro arrow action read
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp read
    have bound : arrow.val < 2 := by simpa [view, cache] using within
    rcases two_indices arrow bound with rfl | rfl
    · have same : (false, 11) = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 0#usize⟩, false, false, 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
        false_open _ (by decide), (matching _ (Or.inl rfl)).2⟩
    · have same : (true, 22) = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 0#usize⟩, false, false, 1#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
        false_open _ (by decide), (matching _ (Or.inr rfl)).2⟩
  · intro vertex source _ _
    cases source
    · exact ⟨2#usize, by decide, rfl, false_open _ (by decide)⟩
    · exact ⟨0#usize, by decide, rfl, true_open⟩
  · intro vertex source bound sourceRead slot action target queried _
    cases source
    · have zero := only_false vertex bound sourceRead
      subst vertex
      exact ⟨slot, (matching slot (enabled_slot queried)).1, (matching slot (enabled_slot queried)).2⟩
    · simp [Kripke.Slot, model] at queried

private theorem admission_comparisons : AdmissionComparisons model view := by
  intro arrow incidence target _ _
  simp [model, literalEq]

private theorem constructed :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () states arrows slots 3#usize =
      ok (.Ok view) :=
  view_new_complete_of_identity model (literalEq (Bool × Nat)) view 3#usize
    admitted admission_comparisons rfl

private theorem ne_sound : NeAcceptSound model := by
  intro x y accepted
  simpa [model, literalEq] using accepted

private theorem execution_comparisons : ViewComparisons model (literalEq (Bool × Nat)) view := by
  constructor
  · intro arrow incidence target _ _
    simp [model, literalEq]
  · intro arrow action _
    simp [literalEq]

private theorem blocked_no_step (action : Bool × Nat) (target : Bool) :
    ¬ (Kripke.enumerated model ()).step true action target := by
  rintro ⟨slot, queried, _⟩
  simp [Kripke.Slot, model] at queried

private theorem legal_shape {source target : Bool} {action : Bool × Nat}
    (legal : (Kripke.enumerated model ()).step source action target) :
    action = (false, 11) ∨ action = (true, 22) := by
  obtain ⟨slot, queried, _⟩ := legal
  cases source
  · rcases enabled_slot queried with zero | one
    · have same : (false, 11) = action ∧ false = target := by
        simpa [Kripke.Slot, model, zero] using queried
      exact Or.inl same.1.symm
    · have same : (true, 22) = action ∧ false = target := by
        simpa [Kripke.Slot, model, one] using queried
      exact Or.inr same.1.symm
  · simp [Kripke.Slot, model] at queried

private def reference : LTS Unit Nat := ⟨fun _ label _ => label = 11 ∨ label = 22⟩

private theorem calibrated : Evidence (Kripke.enumerated model ()) reference
    (fun _ => True) project input observed := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ legal₁ legal₂ sameKey
    rcases legal_shape legal₁ with rfl | rfl <;> rcases legal_shape legal₂ with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · cases sameKey
    · cases sameKey
    · exact ⟨rfl, rfl⟩
  · intro state key _
    cases state
    cases key
    · exact ⟨false, (false, 11), false, trivial, rfl, rfl,
        ⟨0#usize, rfl, false_open _ (by decide)⟩, Or.inl rfl⟩
    · exact ⟨false, (true, 22), false, trivial, rfl, rfl,
        ⟨1#usize, rfl, false_open _ (by decide)⟩, Or.inr rfl⟩

/-- Required keys at the admitted current row are distinct from their observed tags. -/
theorem actual_constructor_and_required_check :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () states arrows slots 3#usize =
      ok (.Ok view) ∧
      RequiredInputs.check view (fun _ => True) id input demand = true ∧
      select view 0#usize input true = some 1#usize ∧
      input (true, 22) = true ∧ observed (true, 22) = 22 :=
  ⟨constructed, rfl, rfl, rfl, rfl⟩

/-- Every listed input at a supplied current source executes its computed singleton
and transports its actual observed action to the calibrated reference. -/
theorem checked_sources_execute_required_inputs (source : Std.Usize) (start : Bool)
    (sourceRead : view.quiver.vertices.val[source.val]? = some start)
    (key : Bool) (needed : key ∈ demand start) :
    ∃ (selected : Std.Usize) (incidence : potentia.quiver.Incidence)
      (action : Bool × Nat) (target : Bool)
      (execution : Execution Unit Bool (Bool × Nat) Unit 2#usize 2#usize 1#usize),
      select view source input key = some selected ∧
      kripke_quiver.ClosedView.interpret_word 1#usize model (literalEq (Bool × Nat))
        view source (singletonWord selected) = ok (.Ok execution) ∧
      WordWitness model view source (singletonWord selected) execution ∧
      execution.actions.val = [action] ∧
      view.quiver.arrows.val[selected.val]? = some incidence ∧ incidence.source = source ∧
      execution.path.target = incidence.target ∧
      view.quiver.vertices.val[execution.path.target.val]? = some target ∧
      CacheUniformity.cachedOccurrence view selected.val = some (start, action, target) ∧
      input action = key ∧
      reference.Path (execution.actions.val.map observed) (project start) (project target) := by
  obtain ⟨selected, incidence, action, target, execution, selectedEq, returned, witness,
    actionsEqual, incidenceRead, sameSource, endpoint, targetRead, occurrenceRead, sameKey, legal⟩ :=
    RequiredInputSelection.required_interpret_word_of_new_checked (CAP := 1#usize)
      model (literalEq (Bool × Nat)) () states arrows slots 3#usize ne_sound view constructed
      source start sourceRead (fun _ => True) id input demand rfl trivial key needed
      (by decide) execution_comparisons
  have transported := calibrated.path (LTS.Path.cons legal (.nil _)) trivial
  exact ⟨selected, incidence, action, target, execution, selectedEq, returned, witness,
    actionsEqual, incidenceRead, sameSource, endpoint, targetRead, occurrenceRead, sameKey,
    by simpa only [actionsEqual] using transported.1⟩

/-- Selecting Boolean input true returns numeric occurrence one, whose generated
singleton execution observes tag 22 on the same constructed carrier. -/
theorem computed_singleton_returns_calibrated_observation :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () states arrows slots 3#usize =
      ok (.Ok view) ∧
      RequiredInputs.check view (fun _ => True) id input demand = true ∧
      select view 0#usize input true = some 1#usize ∧
      ∃ execution : Execution Unit Bool (Bool × Nat) Unit 2#usize 2#usize 1#usize,
        kripke_quiver.ClosedView.interpret_word 1#usize model (literalEq (Bool × Nat))
          view 0#usize (singletonWord 1#usize) = ok (.Ok execution) ∧
        WordWitness model view 0#usize (singletonWord 1#usize) execution ∧
        execution.actions.val = [(true, 22)] ∧ execution.path.source = 0#usize ∧
        execution.path.quiv = view.quiver ∧ execution.path.target = 0#usize ∧
        view.quiver.vertices.val[execution.path.target.val]? = some false ∧
        input (true, 22) = true ∧ observed (true, 22) = 22 ∧
        reference.Path [22] (project false) (project false) := by
  have comparisons : WordComparisons model (literalEq (Bool × Nat)) view.quiver
      (alloc.vec.Vec.deref view.actions) (singletonWord 1#usize).val := by
    intro arrow _
    exact ⟨execution_comparisons.1 arrow, execution_comparisons.2 arrow⟩
  obtain ⟨incidence, action, target, execution, returned, witness, actionsEqual,
    incidenceRead, _, endpoint, targetRead, occurrenceRead, _, transported, _⟩ :=
    RequiredInputSelection.selected_calibration (CAP := 1#usize)
      model (literalEq (Bool × Nat)) view 3#usize admitted 0#usize false rfl
      input true 1#usize rfl (by decide) comparisons
      reference (fun _ => True) project observed calibrated trivial
  have shape : (false, (true, 22), false) = (false, action, target) :=
    Option.some.inj occurrenceRead
  have sameAction : action = (true, 22) :=
    (congrArg (fun row : Bool × (Bool × Nat) × Bool => row.2.1) shape).symm
  have sameTarget : target = false :=
    (congrArg (fun row : Bool × (Bool × Nat) × Bool => row.2.2) shape).symm
  have sameIncidence : (⟨0#usize, 0#usize⟩ : potentia.quiver.Incidence) = incidence :=
    Option.some.inj incidenceRead
  subst action target incidence
  exact ⟨constructed, rfl, rfl, execution, returned, witness, actionsEqual, witness.start,
    witness.carrier, endpoint, targetRead, rfl, rfl,
    by simpa only [actionsEqual, List.map_cons, List.map_nil, observed] using transported⟩

/-- Calibration at an equal-projection representative does not populate a blocked current row. -/
theorem blocked_alias_has_no_candidate_despite_calibration :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () states arrows slots 3#usize =
      ok (.Ok view) ∧
      Evidence (Kripke.enumerated model ()) reference (fun _ => True) project input observed ∧
      project false = project true ∧
      select view 0#usize input true = some 1#usize ∧
      select view 1#usize input true = none ∧
      (Kripke.enumerated model ()).Terminal true ∧
      RequiredInputs.check view (fun _ => True) project input both = false :=
  ⟨constructed, calibrated, rfl, rfl, rfl, blocked_no_step, rfl⟩

private abbrev aliasView : View Unit Bool (Bool × Nat) Unit 2#usize 1#usize :=
  ⟨(), ⟨Array.make 2#usize [false, false],
    Array.make 1#usize [⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 1#usize [0#usize], ⟨[(true, 22)], by scalar_tac⟩⟩

/-- Equal stored labels cannot let another numeric row provide the selected input. -/
theorem current_numeric_row_only :
    aliasView.quiver.vertices.val = [false, false] ∧
      CacheUniformity.cachedOccurrence aliasView 0 = some (false, (true, 22), false) ∧
      select aliasView 0#usize input true = some 0#usize ∧
      select aliasView 1#usize input true = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private abbrev shortView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { view with actions := ⟨[(false, 11)], by scalar_tac⟩ }
private abbrev badSourceView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { view with quiver := { view.quiver with
    arrows := Array.make 2#usize [⟨0#usize, 0#usize⟩, ⟨3#usize, 0#usize⟩] } }
private abbrev badTargetView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { view with quiver := { view.quiver with
    arrows := Array.make 2#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 3#usize⟩] } }
private abbrev skippingView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { view with
    quiver := { view.quiver with
      arrows := Array.make 2#usize [⟨0#usize, 3#usize⟩, ⟨0#usize, 0#usize⟩] }
    actions := ⟨[(true, 22), (true, 22)], by scalar_tac⟩ }

/-- Missing reads cannot be selected. A later readable match remains selectable
even when an earlier malformed occurrence prevents whole-cache acceptance. -/
theorem unreadable_and_malformed_candidates_not_selected :
    select shortView 0#usize input true = none ∧
      select badSourceView 3#usize input true = none ∧
      select badTargetView 0#usize input true = none ∧
      select view 3#usize input true = none ∧
      select skippingView 0#usize input true = some 1#usize ∧
      RequiredInputs.check skippingView (fun _ => True) id input demand = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private abbrev duplicateView : View Unit Bool (Bool × Nat) Unit 1#usize 3#usize :=
  ⟨(), ⟨Array.make 1#usize [false],
    Array.make 3#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 3#usize [0#usize, 1#usize, 2#usize],
    ⟨[(false, 11), (true, 22), (true, 22)], by scalar_tac⟩⟩

/-- The ascending scan selects the first match without changing repeated stored occurrences. -/
theorem first_numeric_match_preserves_duplicates :
    select duplicateView 0#usize input true = some 1#usize ∧
      duplicateView.actions.val = [(false, 11), (true, 22), (true, 22)] ∧
      duplicateView.slots.val = [0#usize, 1#usize, 2#usize] ∧
      CacheUniformity.cachedOccurrence duplicateView 1 = some (false, (true, 22), false) ∧
      CacheUniformity.cachedOccurrence duplicateView 2 = some (false, (true, 22), false) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Empty demands can pass while the exact represented source still has no candidate. -/
theorem empty_demand_creates_no_availability :
    RequiredInputs.check view (fun _ => True) id input (fun _ => []) = true ∧
      select view 1#usize input true = none ∧
      (Kripke.enumerated model ()).Terminal true :=
  ⟨rfl, rfl, blocked_no_step⟩

/-- A selected cached candidate does not remove the generated interpreter's capacity bound. -/
theorem zero_capacity_refuses_selected_singleton :
    select view 0#usize input true = some 1#usize ∧
      kripke_quiver.ClosedView.interpret_word 0#usize model (literalEq (Bool × Nat))
        view 0#usize (singletonWord 1#usize) =
        ok (.Err (.Path (.Capacity 1#usize 0#usize))) := by
  refine ⟨rfl, ?_⟩
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    Slice.len, singletonWord, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  scalar_tac

private theorem selected_incidence_path :
    (incidenceSystem view.quiver.arrows.val).Path [1#usize] 0#usize 0#usize :=
  .cons ⟨by decide, rfl, rfl⟩ (.nil _)

private theorem false_singleton_recheck :
    kripke_quiver.ClosedView.recheck_actions model (falseEq (Bool × Nat)) () view.quiver
      slots (alloc.vec.Vec.deref view.actions) (singletonWord 1#usize) =
      ok (.Err (.ChangedOccurrence 1#usize)) := by
  unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, singletonWord,
    potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
    states, arrows, slots, alloc.vec.Vec.deref,
    Array.make, Array.index_usize, Slice.index_usize, model, literalEq, falseEq]

private theorem failed_singleton_recheck :
    kripke_quiver.ClosedView.recheck_actions model (failedEq (Bool × Nat)) () view.quiver
      slots (alloc.vec.Vec.deref view.actions) (singletonWord 1#usize) = fail .panic := by
  unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, singletonWord,
    potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
    states, arrows, slots, alloc.vec.Vec.deref,
    Array.make, Array.index_usize, Slice.index_usize, model, literalEq, failedEq]

private theorem divergent_singleton_recheck :
    kripke_quiver.ClosedView.recheck_actions model (divergentEq (Bool × Nat)) () view.quiver
      slots (alloc.vec.Vec.deref view.actions) (singletonWord 1#usize) = div := by
  unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  rw [loop.eq_1]
  simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, singletonWord,
    potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
    states, arrows, slots, alloc.vec.Vec.deref,
    Array.make, Array.index_usize, Slice.index_usize, model, literalEq, divergentEq]

/-- False, failed, and divergent comparisons prevent execution of the same selected word. -/
theorem unavailable_comparisons_refuse_selected_singleton :
    select view 0#usize input true = some 1#usize ∧
      kripke_quiver.ClosedView.interpret_word 1#usize model (falseEq (Bool × Nat))
        view 0#usize (singletonWord 1#usize) =
        ok (.Err (.Recheck (.ChangedOccurrence 1#usize))) ∧
      kripke_quiver.ClosedView.interpret_word 1#usize model (failedEq (Bool × Nat))
        view 0#usize (singletonWord 1#usize) = fail .panic ∧
      kripke_quiver.ClosedView.interpret_word 1#usize model (divergentEq (Bool × Nat))
        view 0#usize (singletonWord 1#usize) = div := by
  obtain ⟨path, pathReturned, _, _, _, _, _, _, indices⟩ := path_new_complete
    1#usize view.quiver 0#usize 0#usize (singletonWord 1#usize) (by decide)
    (by decide) selected_incidence_path
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
      potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
    rw [false_singleton_recheck]
    rfl
  · simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
      potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
    rw [failed_singleton_recheck]
    rfl
  · simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
      potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
    rw [divergent_singleton_recheck]
    rfl

end Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.actual_constructor_and_required_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.actual_constructor_and_required_check

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.checked_sources_execute_required_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.checked_sources_execute_required_inputs

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.computed_singleton_returns_calibrated_observation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.computed_singleton_returns_calibrated_observation

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.blocked_alias_has_no_candidate_despite_calibration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.blocked_alias_has_no_candidate_despite_calibration

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.current_numeric_row_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.current_numeric_row_only

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.unreadable_and_malformed_candidates_not_selected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.unreadable_and_malformed_candidates_not_selected

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.first_numeric_match_preserves_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.first_numeric_match_preserves_duplicates

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.empty_demand_creates_no_availability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.empty_demand_creates_no_availability

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.zero_capacity_refuses_selected_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.zero_capacity_refuses_selected_singleton

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.unavailable_comparisons_refuse_selected_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputSelectionExamples.unavailable_comparisons_refuse_selected_singleton
