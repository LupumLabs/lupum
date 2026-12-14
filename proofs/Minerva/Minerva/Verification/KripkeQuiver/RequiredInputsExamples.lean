import Minerva.Verification.KripkeQuiver.RequiredInputs
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Actual admitted rows distinguish current offers from passing calibration.
Supplied malformed and duplicate receivers carry no automatic admission claim. -/

namespace Minerva.Verification.KripkeQuiver.RequiredInputsExamples

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Evidence Uniform Samples)

private def literalEq (T : Type) [DecidableEq T] : core.cmp.Eq T where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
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

private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 1#usize]
private abbrev cache : alloc.vec.Vec (Bool × Nat) := ⟨[(false, 11), (true, 22)], by scalar_tac⟩
private abbrev storedView {V : Std.Usize} (states : Array Bool V) :
    View Unit Bool (Bool × Nat) Unit V 2#usize :=
  ⟨(), ⟨states, arrows, 0#u8⟩, slots, cache⟩
private abbrev fullStates : Array Bool 2#usize := Array.make 2#usize [false, true]
private abbrev partialStates : Array Bool 1#usize := Array.make 1#usize [false]
private abbrev fullView := storedView fullStates
private abbrev partialView := storedView partialStates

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

private theorem admitted {V : Std.Usize} (states : Array Bool V)
    (atZero : states.val[0]? = some false)
    (onlyFalse : ∀ vertex : Std.Usize, vertex.val < V.val →
      states.val[vertex.val]? = some false → vertex = 0#usize) :
    AdmissionWitness model (storedView states) 3#usize := by
  have zeroBound : (0 : Nat) < V.val := by
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp atZero
    simpa only [states.property] using within
  constructor
  · rfl
  · intro arrow action read
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp read
    have bound : arrow.val < 2 := by simpa [storedView, cache] using within
    rcases two_indices arrow bound with rfl | rfl
    · have same : (false, 11) = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 0#usize⟩, false, false, 0#usize,
        by decide, zeroBound, zeroBound, rfl, atZero, atZero, rfl, rfl,
        false_open _ (by decide), (matching _ (Or.inl rfl)).2⟩
    · have same : (true, 22) = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 0#usize⟩, false, false, 1#usize,
        by decide, zeroBound, zeroBound, rfl, atZero, atZero, rfl, rfl,
        false_open _ (by decide), (matching _ (Or.inr rfl)).2⟩
  · intro vertex source _ _
    cases source
    · exact ⟨2#usize, by decide, rfl, false_open _ (by decide)⟩
    · exact ⟨0#usize, by decide, rfl, true_open⟩
  · intro vertex source bound sourceRead slot action target queried _
    cases source
    · have zero := onlyFalse vertex bound sourceRead
      subst vertex
      exact ⟨slot, (matching slot (enabled_slot queried)).1, (matching slot (enabled_slot queried)).2⟩
    · simp [Kripke.Slot, model] at queried

private theorem full_only_false (vertex : Std.Usize) (bound : vertex.val < 2)
    (read : fullStates.val[vertex.val]? = some false) : vertex = 0#usize := by
  rcases two_indices vertex bound with rfl | rfl
  · rfl
  · cases Option.some.inj read

private theorem partial_only_false (vertex : Std.Usize) (bound : vertex.val < 1)
    (_read : partialStates.val[vertex.val]? = some false) : vertex = 0#usize :=
  UScalar.eq_of_val_eq (by change vertex.val = 0; omega)

private theorem admission_comparisons {V : Std.Usize} (states : Array Bool V) :
    AdmissionComparisons model (storedView states) := by
  intro arrow incidence target _ _
  simp [model, literalEq]

private theorem constructed {V : Std.Usize} (states : Array Bool V)
    (atZero : states.val[0]? = some false)
    (onlyFalse : ∀ vertex : Std.Usize, vertex.val < V.val →
      states.val[vertex.val]? = some false → vertex = 0#usize) :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () states arrows slots 3#usize =
      ok (.Ok (storedView states)) :=
  view_new_complete_of_identity model (literalEq (Bool × Nat)) (storedView states) 3#usize
    (admitted states atZero onlyFalse) (admission_comparisons states) rfl

private theorem ne_sound : NeAcceptSound model := by
  intro x y accepted
  simpa [model, literalEq] using accepted

private theorem full_represented : CacheUniformity.RepresentedSources fullView (fun _ => True) := by
  intro state _
  cases state
  · exact ⟨0#usize, by decide, rfl⟩
  · exact ⟨1#usize, by decide, rfl⟩

private theorem execution_comparisons : ViewComparisons model (literalEq (Bool × Nat)) fullView := by
  constructor
  · intro arrow incidence target _ _
    simp [model, literalEq]
  · intro arrow action _
    simp [literalEq]

private theorem singleton_returned :
    ∃ (word : Slice Std.Usize)
      (execution : Execution Unit Bool (Bool × Nat) Unit 2#usize 2#usize 1#usize),
      kripke_quiver.ClosedView.interpret_word 1#usize model (literalEq (Bool × Nat))
        fullView 0#usize word = ok (.Ok execution) ∧
      execution.actions.val = [(true, 22)] ∧ word.val.length = 1 := by
  have walk : (Kripke.enumerated model ()).Path [(true, 22)] false false :=
    .cons ⟨1#usize, rfl, false_open _ (by decide)⟩ (.nil _)
  obtain ⟨returned, word, execution, _, sameView, interpreted, _, exactActions, _, length, _⟩ :=
    view_new_bounded_path_executes (CAP := 1#usize) model (literalEq (Bool × Nat)) fullView 3#usize
      (admitted fullStates rfl full_only_false) (admission_comparisons fullStates)
      execution_comparisons 0#usize false false [(true, 22)] rfl walk (by decide)
  have retained : returned = fullView := sameView
  subst returned
  exact ⟨word, execution, interpreted, exactActions, length⟩

/-- Two input keys and distinct outcome tags are certified by actual generated calls. -/
theorem actual_rows_offer_required_keys :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () fullStates arrows slots 3#usize =
      ok (.Ok fullView) ∧
      RequiredInputs.check fullView (fun _ => True) id input demand = true ∧
      Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated model ())
        (fun _ => True) id input (fun source key => key ∈ demand source) ∧
      ∃ (word : Slice Std.Usize)
        (execution : Execution Unit Bool (Bool × Nat) Unit 2#usize 2#usize 1#usize),
        kripke_quiver.ClosedView.interpret_word 1#usize model (literalEq (Bool × Nat))
          fullView 0#usize word = ok (.Ok execution) ∧
        execution.actions.val = [(true, 22)] ∧ word.val.length = 1 := by
  have returned := constructed fullStates rfl full_only_false
  exact ⟨returned, rfl, RequiredInputs.reflects_of_new_checked model (literalEq (Bool × Nat)) ()
    fullStates arrows slots 3#usize ne_sound fullView returned (fun _ => True) id input demand
    full_represented rfl, singleton_returned⟩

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
    (fun _ => True) (fun _ => ()) input observed := by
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

private theorem not_global :
    ¬ Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated model ())
      (fun _ => True) (fun _ => ()) input (fun state key => key ∈ both state) := by
  intro reflects
  obtain ⟨target, event, legal, _⟩ := reflects true false trivial (by simp [both])
  exact blocked_no_step event target legal

/-- A hidden alias is genuinely blocked even though all admitted keys have passing samples. -/
theorem calibration_does_not_supply_blocked_alias :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () fullStates arrows slots 3#usize =
      ok (.Ok fullView) ∧
      Evidence (Kripke.enumerated model ()) reference (fun _ => True) (fun _ => ()) input observed ∧
      (Kripke.enumerated model ()).Terminal true ∧
      RequiredInputs.check fullView (fun _ => True) (fun _ => ()) input both = false ∧
      ¬ Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated model ())
        (fun _ => True) (fun _ => ()) input (fun state key => key ∈ both state) :=
  ⟨constructed fullStates rfl full_only_false, calibrated, blocked_no_step, rfl, not_global⟩

private abbrev aliasView : View Unit Bool (Bool × Nat) Unit 2#usize 1#usize :=
  ⟨(), ⟨Array.make 2#usize [false, false],
    Array.make 1#usize [⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 1#usize [0#usize], ⟨[(true, 22)], by scalar_tac⟩⟩

/-- Equal stored labels do not let the first numeric row supply the second row's key. -/
theorem numeric_rows_are_not_merged :
    CacheUniformity.cachedOccurrence aliasView 0 = some (false, (true, 22), false) ∧
      RequiredInputs.check aliasView (fun _ => True) (fun _ => ()) input (fun _ => [true]) = false :=
  ⟨rfl, rfl⟩

/-- A passing partial presentation cannot establish requirements at an unrepresented source. -/
theorem unrepresented_source_prevents_global_reflection :
    kripke_quiver.ClosedView.new model (literalEq (Bool × Nat)) () partialStates arrows slots 3#usize =
      ok (.Ok partialView) ∧
      RequiredInputs.check partialView (fun _ => True) (fun _ => ()) input both = true ∧
      ¬ CacheUniformity.RepresentedSources partialView (fun _ => True) ∧
      ¬ Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated model ())
        (fun _ => True) (fun _ => ()) input (fun state key => key ∈ both state) := by
  refine ⟨constructed partialStates rfl partial_only_false, rfl, ?_, not_global⟩
  intro represented
  obtain ⟨vertex, bound, read⟩ := represented true trivial
  change vertex.val < 1 at bound
  have zero : vertex = 0#usize := UScalar.eq_of_val_eq (by change vertex.val = 0; omega)
  subst vertex
  cases Option.some.inj read

private abbrev shortView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { fullView with actions := ⟨[(false, 11)], by scalar_tac⟩ }
private abbrev badSourceView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { fullView with quiver := { fullView.quiver with
    arrows := Array.make 2#usize [⟨3#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩] } }
private abbrev badTargetView : View Unit Bool (Bool × Nat) Unit 2#usize 2#usize :=
  { fullView with quiver := { fullView.quiver with
    arrows := Array.make 2#usize [⟨0#usize, 3#usize⟩, ⟨0#usize, 0#usize⟩] } }

/-- Empty requirements do not excuse misalignment or unreadable cached endpoints. -/
theorem malformed_caches_reject_empty_requirements :
    RequiredInputs.check shortView (fun _ => True) id input (fun _ => []) = false ∧
      RequiredInputs.check badSourceView (fun _ => True) id input (fun _ => []) = false ∧
      RequiredInputs.check badTargetView (fun _ => True) id input (fun _ => []) = false :=
  ⟨rfl, rfl, rfl⟩

private abbrev duplicateView : View Unit Bool (Bool × Nat) Unit 1#usize 2#usize :=
  ⟨(), ⟨partialStates, arrows, 0#u8⟩, slots, ⟨[(false, 11), (false, 11)], by scalar_tac⟩⟩

/-- Empty demands are vacuous, while duplicate numeric occurrences remain stored. -/
theorem empty_requirements_and_duplicates_are_explicit :
    RequiredInputs.check fullView (fun _ => True) id input (fun _ => []) = true ∧
      Minerva.Transition.RequiredInputs.Reflects (Kripke.enumerated model ())
        (fun _ => True) id input (fun (_ : Bool) (_ : Bool) => False) ∧
      duplicateView.actions.val.length = 2 ∧
      CacheUniformity.cachedOccurrence duplicateView 0 = some (false, (false, 11), false) ∧
      CacheUniformity.cachedOccurrence duplicateView 1 = some (false, (false, 11), false) ∧
      RequiredInputs.check duplicateView (fun _ => True) id input (fun _ => [false]) = true := by
  exact ⟨rfl, fun _ _ _ impossible => False.elim impossible, rfl, rfl, rfl, rfl⟩

end Minerva.Verification.KripkeQuiver.RequiredInputsExamples

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputsExamples.actual_rows_offer_required_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputsExamples.actual_rows_offer_required_keys

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputsExamples.calibration_does_not_supply_blocked_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputsExamples.calibration_does_not_supply_blocked_alias

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputsExamples.numeric_rows_are_not_merged' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputsExamples.numeric_rows_are_not_merged

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputsExamples.unrepresented_source_prevents_global_reflection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputsExamples.unrepresented_source_prevents_global_reflection

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputsExamples.malformed_caches_reject_empty_requirements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputsExamples.malformed_caches_reject_empty_requirements

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredInputsExamples.empty_requirements_and_duplicates_are_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredInputsExamples.empty_requirements_and_duplicates_are_explicit
