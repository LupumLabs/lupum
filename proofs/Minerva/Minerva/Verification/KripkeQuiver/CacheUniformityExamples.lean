import Minerva.Verification.KripkeQuiver.CacheUniformity
import Minerva.Verification.KripkeQuiver.AdmissionCompletion
import Minerva.Verification.KripkeQuiver.Calibration

/-! Actual admission retains branching occurrences; their projected agreement
is separate. Coverage of invariant sources is required beyond a checked cache. -/

namespace Minerva.Verification.KripkeQuiver.CacheUniformityExamples

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open CacheUniformity
open Minerva.Transition.Calibration (Uniform Samples selector Related)

private abbrev PhaseState := Bool × Bool

private def literalEq (T : Type) [DecidableEq T] : core.cmp.Eq T where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def phaseModel (labelFlag : Bool) : kripke.Model Unit PhaseState Bool Unit where
  corecmpEqInst := literalEq PhaseState
  initial _ _ := div
  successor _ source slot :=
    if slot = 0#usize then ok (.Ok (.Step false (!source.1, false)))
    else if slot = 1#usize then ok (.Ok (.Step labelFlag (!source.1, true)))
    else if slot = 2#usize then ok (.Ok .End)
    else fail .panic

private abbrev labels : Array PhaseState 4#usize :=
  Array.make 4#usize [(false, false), (false, true), (true, false), (true, true)]
private abbrev arrows : Array potentia.quiver.Incidence 8#usize :=
  Array.make 8#usize [⟨0#usize, 2#usize⟩, ⟨0#usize, 3#usize⟩,
    ⟨1#usize, 2#usize⟩, ⟨1#usize, 3#usize⟩, ⟨2#usize, 0#usize⟩,
    ⟨2#usize, 1#usize⟩, ⟨3#usize, 0#usize⟩, ⟨3#usize, 1#usize⟩]
private abbrev slots : Array Std.Usize 8#usize :=
  Array.make 8#usize [0#usize, 1#usize, 0#usize, 1#usize, 0#usize, 1#usize, 0#usize, 1#usize]
private abbrev cache (flag : Bool) : alloc.vec.Vec Bool :=
  ⟨[false, flag, false, flag, false, flag, false, flag], by scalar_tac⟩
private abbrev phaseView (flag : Bool) : View Unit PhaseState Bool Unit 4#usize 8#usize :=
  ⟨(), ⟨labels, arrows, 0#u8⟩, slots, cache flag⟩

private def project (state : PhaseState) : Bool := state.1
private def observed (action : Bool) : Nat := if action then 9 else 7
private def reference : LTS Bool Nat := ⟨fun first action last => action = 7 ∧ last = !first⟩

private theorem four_indices (index : Std.Usize) (bound : index.val < 4) :
    index = 0#usize ∨ index = 1#usize ∨ index = 2#usize ∨ index = 3#usize := by
  have eq_iff (other : Std.Usize) : index = other ↔ index.val = other.val :=
    ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
  simp only [eq_iff]
  change index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3
  omega

private theorem eight_indices (index : Std.Usize) (bound : index.val < 8) :
    index = 0#usize ∨ index = 1#usize ∨ index = 2#usize ∨ index = 3#usize ∨
      index = 4#usize ∨ index = 5#usize ∨ index = 6#usize ∨ index = 7#usize := by
  have eq_iff (other : Std.Usize) : index = other ↔ index.val = other.val :=
    ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
  simp only [eq_iff]
  change index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 ∨
    index.val = 4 ∨ index.val = 5 ∨ index.val = 6 ∨ index.val = 7
  omega

private theorem phase_open (flag : Bool) (source : PhaseState) (stop : Std.Usize)
    (bound : stop.val ≤ 2) : Kripke.Open (phaseModel flag) () source stop := by
  intro earlier before
  have selected : earlier = 0#usize ∨ earlier = 1#usize := by
    have eq_iff (other : Std.Usize) : earlier = other ↔ earlier.val = other.val :=
      ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
    simp only [eq_iff]
    change earlier.val = 0 ∨ earlier.val = 1
    omega
  rcases selected with rfl | rfl
  · exact ⟨.Step false (!source.1, false), rfl, by intro impossible; cases impossible⟩
  · exact ⟨.Step flag (!source.1, true), rfl, by intro impossible; cases impossible⟩

private theorem phase_unique (arrow vertex slot : Std.Usize) (bound : arrow.val < 8)
    (matched : MatchesOccurrence arrows slots vertex slot arrow) :
    ∀ other, MatchesOccurrence arrows slots vertex slot other → other = arrow := by
  obtain ⟨incidence, _, read, source, slotRead⟩ := matched
  rcases eight_indices arrow bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have found := Option.some.inj read
  all_goals subst incidence
  all_goals intro other otherMatched
  all_goals obtain ⟨otherIncidence, otherBound, otherRead, otherSource, otherSlot⟩ := otherMatched
  all_goals rcases eight_indices other otherBound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals have foundOther := Option.some.inj otherRead
  all_goals subst otherIncidence
  all_goals have sameSources := source.trans otherSource.symm
  all_goals have sameSlots := slotRead.trans otherSlot.symm
  all_goals
    first
    | rfl
    | solve
      | simp at sameSources
      | simp [slots, Array.make] at sameSlots

private theorem phase_matching (vertex slot : Std.Usize) (bound : vertex.val < 4)
    (selected : slot = 0#usize ∨ slot = 1#usize) :
    ∃ arrow, MatchesOccurrence arrows slots vertex slot arrow ∧
      ∀ other, MatchesOccurrence arrows slots vertex slot other → other = arrow := by
  rcases four_indices vertex bound with rfl | rfl | rfl | rfl <;>
    rcases selected with rfl | rfl
  · have matched : MatchesOccurrence arrows slots 0#usize 0#usize 0#usize :=
      ⟨⟨0#usize, 2#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨0#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 0#usize 1#usize 1#usize :=
      ⟨⟨0#usize, 3#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨1#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 1#usize 0#usize 2#usize :=
      ⟨⟨1#usize, 2#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨2#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 1#usize 1#usize 3#usize :=
      ⟨⟨1#usize, 3#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨3#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 2#usize 0#usize 4#usize :=
      ⟨⟨2#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨4#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 2#usize 1#usize 5#usize :=
      ⟨⟨2#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨5#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 3#usize 0#usize 6#usize :=
      ⟨⟨3#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨6#usize, matched, phase_unique _ _ _ (by decide) matched⟩
  · have matched : MatchesOccurrence arrows slots 3#usize 1#usize 7#usize :=
      ⟨⟨3#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩
    exact ⟨7#usize, matched, phase_unique _ _ _ (by decide) matched⟩

private theorem phase_admitted (flag : Bool) : AdmissionWitness (phaseModel flag) (phaseView flag) 3#usize := by
  constructor
  · rfl
  · intro arrow action read
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp read
    have bound : arrow.val < 8 := by simpa [phaseView, cache] using within
    rcases eight_indices arrow bound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals have sameAction := Option.some.inj read
    all_goals subst action
    · exact ⟨⟨0#usize, 2#usize⟩, (false, false), (true, false), 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨0#usize, 2#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨0#usize, 3#usize⟩, (false, false), (true, true), 1#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨0#usize, 3#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨1#usize, 2#usize⟩, (false, true), (true, false), 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨1#usize, 2#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨1#usize, 3#usize⟩, (false, true), (true, true), 1#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨1#usize, 3#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨2#usize, 0#usize⟩, (true, false), (false, false), 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨2#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨2#usize, 1#usize⟩, (true, false), (false, true), 1#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨2#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨3#usize, 0#usize⟩, (true, true), (false, false), 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨3#usize, 0#usize⟩, by decide, rfl, rfl, rfl⟩⟩
    · exact ⟨⟨3#usize, 1#usize⟩, (true, true), (false, true), 1#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl, phase_open flag _ _ (by decide),
        phase_unique _ _ _ (by decide) ⟨⟨3#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩⟩
  · intro vertex source _ _
    exact ⟨2#usize, by decide, rfl, phase_open flag source _ (by decide)⟩
  · intro vertex source bound _ slot action target queried _
    have selected : slot = 0#usize ∨ slot = 1#usize := by
      by_cases zero : slot = 0#usize
      · exact Or.inl zero
      · by_cases one : slot = 1#usize
        · exact Or.inr one
        · by_cases two : slot = 2#usize <;>
            simp [Kripke.Slot, phaseModel, zero, one, two] at queried
    exact phase_matching vertex slot bound selected

private theorem admission_comparisons (flag : Bool) : AdmissionComparisons (phaseModel flag) (phaseView flag) := by
  intro arrow incidence target _ _
  simp [phaseModel, literalEq]

private theorem constructed (flag : Bool) :
    kripke_quiver.ClosedView.new (phaseModel flag) (literalEq Bool) () labels arrows slots 3#usize =
      ok (.Ok (phaseView flag)) :=
  view_new_complete_of_identity (phaseModel flag) (literalEq Bool) (phaseView flag) 3#usize
    (phase_admitted flag) (admission_comparisons flag) rfl

private theorem ne_sound (flag : Bool) : NeAcceptSound (phaseModel flag) := by
  intro x y accepted
  simpa [phaseModel, literalEq] using accepted

private theorem state_sound (flag : Bool) : Kripke.EqSound (phaseModel flag) := by
  intro x y accepted
  simpa [phaseModel, literalEq] using accepted

private theorem action_sound : ∀ x y, (literalEq Bool).partialEqInst.eq x y = ok true → x = y := by
  intro x y accepted
  simpa [literalEq] using accepted

private theorem represented (flag : Bool) : RepresentedSources (phaseView flag) (fun _ => True) := by
  rintro ⟨first, second⟩ _
  cases first <;> cases second
  · exact ⟨0#usize, by decide, rfl⟩
  · exact ⟨1#usize, by decide, rfl⟩
  · exact ⟨2#usize, by decide, rfl⟩
  · exact ⟨3#usize, by decide, rfl⟩

private theorem coarse_checked : check (phaseView false) (fun _ => True) project id observed = true := rfl

private theorem coarse_uniform : Uniform (Kripke.enumerated (phaseModel false) (phaseView false).model)
    (fun _ => True) project id observed :=
  uniform_of_new_checked (phaseModel false) (literalEq Bool) () labels arrows slots 3#usize
    (ne_sound false) (phaseView false) (constructed false) (fun _ => True) project id observed
    (represented false) coarse_checked

private theorem execution_comparisons : ViewComparisons (phaseModel false) (literalEq Bool) (phaseView false) := by
  constructor
  · intro arrow incidence target _ _
    simp [phaseModel, literalEq]
  · intro arrow action _
    simp [literalEq]

private theorem singleton_returned (first : Bool) :
    ∃ (source : Std.Usize) (word : Slice Std.Usize)
      (execution : Execution Unit PhaseState Bool Unit 4#usize 8#usize 1#usize),
      (phaseView false).quiver.vertices.val[source.val]? = some (first, false) ∧
      kripke_quiver.ClosedView.interpret_word 1#usize (phaseModel false) (literalEq Bool)
        (phaseView false) source word = ok (.Ok execution) ∧
      execution.actions.val = [false] ∧
      (phaseView false).quiver.vertices.val[execution.path.target.val]? = some (!first, false) := by
  let source : Std.Usize := if first then 2#usize else 0#usize
  have sourceRead : (phaseView false).quiver.vertices.val[source.val]? = some (first, false) := by
    cases first <;> rfl
  have walk : (Kripke.enumerated (phaseModel false) ()).Path [false] (first, false) (!first, false) :=
    .cons ⟨0#usize, rfl, phase_open false _ _ (by decide)⟩ (.nil _)
  obtain ⟨returned, word, execution, _, sameView, interpreted, _, exactActions, targetRead, _, _⟩ :=
    view_new_bounded_path_executes (CAP := 1#usize) (phaseModel false) (literalEq Bool)
      (phaseView false) 3#usize (phase_admitted false) (admission_comparisons false)
      execution_comparisons source (first, false) (!first, false) [false] sourceRead walk (by decide)
  have retained : returned = phaseView false := sameView
  subst returned
  exact ⟨source, word, execution, sourceRead, interpreted, exactActions, targetRead⟩

private theorem false_action {first last : PhaseState} {action : Bool}
    (legal : (Kripke.enumerated (phaseModel false) ()).step first action last) : action = false := by
  obtain ⟨slot, queried, _⟩ := legal
  by_cases zero : slot = 0#usize
  · simp [Kripke.Slot, phaseModel, zero] at queried
    exact queried.1
  · by_cases one : slot = 1#usize
    · simp [Kripke.Slot, phaseModel, one] at queried
      exact queried.1
    · by_cases two : slot = 2#usize <;>
        simp [Kripke.Slot, phaseModel, zero, one, two] at queried

private theorem returned_samples : Calibration.ReturnedSamples (CAP := 1#usize)
    (phaseModel false) (literalEq Bool) (phaseView false) reference
      (fun _ => True) project id observed := by
  intro state key admitted
  obtain ⟨_, action, _, _, _, sameKey, legal⟩ := admitted
  have actionFalse := false_action legal
  subst action
  have same : key = false := sameKey.symm
  subst key
  obtain ⟨source, word, execution, sourceRead, returned, actionsRead, targetRead⟩ := singleton_returned state
  exact ⟨source, word, execution, (state, false), (!state, false), false,
    returned, actionsRead, sourceRead, targetRead, trivial, rfl, rfl, rfl, rfl⟩

private theorem closed : ∀ {first last action}, True →
    (Kripke.enumerated (phaseModel false) ()).step first action last → True := by
  intro first last action _ _
  trivial

/-- Admission permits two raw targets with one source and input; identity projection rejects them. -/
theorem identity_projection_rejects_admitted_branching :
    kripke_quiver.ClosedView.new (phaseModel false) (literalEq Bool) () labels arrows slots 3#usize =
      ok (.Ok (phaseView false)) ∧
    check (phaseView false) (fun _ => True) id id observed = false ∧
    ¬ Uniform (Kripke.enumerated (phaseModel false) ()) (fun _ => True) id id observed := by
  refine ⟨constructed false, rfl, ?_⟩
  intro uniform
  have disagreement := uniform (first₁ := (false, false)) (last₁ := (true, false))
    (first₂ := (false, false)) (last₂ := (true, true)) (event₁ := false) (event₂ := false)
    trivial trivial rfl ⟨0#usize, rfl, phase_open false _ _ (by decide)⟩
      ⟨1#usize, rfl, phase_open false _ _ (by decide)⟩ rfl
  have impossible : false = true := congrArg Prod.snd disagreement.1
  cases impossible

/-- Erasing only the second bit retains the first-bit transition and all eight occurrences. -/
theorem coarse_projection_calibrates_actual_samples :
    kripke_quiver.ClosedView.new (phaseModel false) (literalEq Bool) () labels arrows slots 3#usize =
      ok (.Ok (phaseView false)) ∧
    check (phaseView false) (fun _ => True) project id observed = true ∧
    (phaseView false).actions.val.length = 8 ∧
    cachedOccurrence (phaseView false) 0 = some ((false, false), false, (true, false)) ∧
    cachedOccurrence (phaseView false) 1 = some ((false, false), false, (true, true)) ∧
    (true, false) ≠ (true, true) ∧
    Uniform (Kripke.enumerated (phaseModel false) ()) (fun _ => True) project id observed ∧
    Calibration.ReturnedSamples (CAP := 1#usize) (phaseModel false) (literalEq Bool)
      (phaseView false) reference (fun _ => True) project id observed ∧
    (selector project observed).Correct (Kripke.enumerated (phaseModel false) ()) reference
      (Related (fun _ => True) project) (fun action => [observed action]) (fun label => [label]) := by
  exact ⟨constructed false, coarse_checked, rfl, rfl, rfl, by decide,
    coarse_uniform, returned_samples,
    Calibration.correct (phaseModel false) (literalEq Bool) () labels arrows slots 3#usize
      (ne_sound false) (phaseView false) (constructed false) (state_sound false) action_sound
      reference (fun _ => True) project id observed coarse_uniform returned_samples closed⟩

/-- Equal coarse input keys must agree on observations even when projected targets agree. -/
theorem coarse_input_key_rejects_observations :
    kripke_quiver.ClosedView.new (phaseModel true) (literalEq Bool) () labels arrows slots 3#usize =
      ok (.Ok (phaseView true)) ∧
    cachedOccurrence (phaseView true) 0 = some ((false, false), false, (true, false)) ∧
    cachedOccurrence (phaseView true) 1 = some ((false, false), true, (true, true)) ∧
    check (phaseView true) (fun _ => True) project (fun _ => ()) observed = false :=
  ⟨constructed true, rfl, rfl, rfl⟩

private def outsideModel : kripke.Model Unit Bool Bool Unit where
  corecmpEqInst := literalEq Bool
  initial _ _ := div
  successor _ source slot :=
    if source = false then
      if slot = 0#usize then ok (.Ok .End) else fail .panic
    else if slot = 0#usize then ok (.Ok (.Step false false))
    else if slot = 1#usize then ok (.Ok (.Step false true))
    else if slot = 2#usize then ok (.Ok .End)
    else fail .panic

private abbrev outsideView : View Unit Bool Bool Unit 1#usize 0#usize :=
  ⟨(), ⟨Array.make 1#usize [false], Array.make 0#usize [], 0#u8⟩,
    Array.make 0#usize [], ⟨[], by scalar_tac⟩⟩

private theorem outside_admitted : AdmissionWitness outsideModel outsideView 1#usize := by
  constructor
  · rfl
  · intro arrow action read
    simp at read
  · intro vertex source bound read
    change vertex.val < 1 at bound
    have zero : vertex = 0#usize := UScalar.eq_of_val_eq (by change vertex.val = 0; omega)
    subst vertex
    have same : source = false := by simpa [outsideView, Array.make] using read.symm
    subst source
    exact ⟨0#usize, by decide, rfl, by intro earlier before; simp at before⟩
  · intro vertex source bound read slot action target queried _
    change vertex.val < 1 at bound
    have zero : vertex = 0#usize := UScalar.eq_of_val_eq (by change vertex.val = 0; omega)
    subst vertex
    have same : source = false := by simpa [outsideView, Array.make] using read.symm
    subst source
    by_cases zero : slot = 0#usize <;> simp [Kripke.Slot, outsideModel, zero] at queried

private theorem outside_constructed :
    kripke_quiver.ClosedView.new outsideModel (literalEq Bool) () outsideView.quiver.vertices
      outsideView.quiver.arrows outsideView.slots 1#usize = ok (.Ok outsideView) :=
  view_new_complete_of_identity outsideModel (literalEq Bool) outsideView 1#usize outside_admitted
    (by intro arrow incidence target read _; simp [Array.make] at read) rfl

private theorem outside_open (stop : Std.Usize) (bound : stop.val ≤ 2) :
    Kripke.Open outsideModel () true stop := by
  intro earlier before
  have selected : earlier = 0#usize ∨ earlier = 1#usize := by
    have eq_iff (other : Std.Usize) : earlier = other ↔ earlier.val = other.val :=
      ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
    simp only [eq_iff]
    change earlier.val = 0 ∨ earlier.val = 1
    omega
  rcases selected with rfl | rfl
  · exact ⟨.Step false false, rfl, by intro impossible; cases impossible⟩
  · exact ⟨.Step false true, rfl, by intro impossible; cases impossible⟩

/-- A checked admitted cache says nothing about an unrepresented invariant source. -/
theorem unrepresented_sources_not_certified :
    kripke_quiver.ClosedView.new outsideModel (literalEq Bool) () outsideView.quiver.vertices
      outsideView.quiver.arrows outsideView.slots 1#usize = ok (.Ok outsideView) ∧
    check outsideView (fun _ => True) id id observed = true ∧
    ¬ RepresentedSources outsideView (fun _ => True) ∧
    ¬ Uniform (Kripke.enumerated outsideModel ()) (fun _ => True) id id observed := by
  refine ⟨outside_constructed, rfl, ?_, ?_⟩
  · intro represented
    obtain ⟨vertex, bound, read⟩ := represented true trivial
    change vertex.val < 1 at bound
    have zero : vertex = 0#usize := UScalar.eq_of_val_eq (by change vertex.val = 0; omega)
    subst vertex
    simp [Array.make] at read
  · intro uniform
    have disagreement := uniform (first₁ := true) (last₁ := false) (first₂ := true) (last₂ := true)
      (event₁ := false) (event₂ := false) trivial trivial rfl
      ⟨0#usize, rfl, outside_open _ (by decide)⟩ ⟨1#usize, rfl, outside_open _ (by decide)⟩ rfl
    cases disagreement.1

private abbrev duplicateView : View Unit Bool Bool Unit 2#usize 2#usize :=
  ⟨(), ⟨Array.make 2#usize [false, true],
    Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨0#usize, 1#usize⟩], 0#u8⟩,
    Array.make 2#usize [0#usize, 0#usize], ⟨[false, false], by scalar_tac⟩⟩

/-- A supplied cache retains equal triples at distinct numeric occurrences, without admission. -/
theorem duplicate_occurrences_are_retained :
    duplicateView.quiver.arrows.val.length = 2 ∧ duplicateView.actions.val.length = 2 ∧
    cachedOccurrence duplicateView 0 = some (false, false, true) ∧
    cachedOccurrence duplicateView 1 = some (false, false, true) ∧
    check duplicateView (fun _ => True) id id observed = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private abbrev emptyView : View Unit PhaseState Bool Unit 0#usize 0#usize :=
  ⟨(), ⟨Array.make 0#usize [], Array.make 0#usize [], 0#u8⟩,
    Array.make 0#usize [], ⟨[], by scalar_tac⟩⟩

private theorem empty_admitted : AdmissionWitness (phaseModel false) emptyView 0#usize := by
  constructor
  · rfl
  · intro arrow action read
    simp at read
  · intro vertex source bound _
    simp at bound
  · intro vertex source bound _
    simp at bound

/-- The empty carrier constructs at zero budget and its empty cache accepts. -/
theorem empty_carrier_accepts :
    kripke_quiver.ClosedView.new (phaseModel false) (literalEq Bool) () emptyView.quiver.vertices
      emptyView.quiver.arrows emptyView.slots 0#usize = ok (.Ok emptyView) ∧
    check emptyView (fun _ => True) project id observed = true :=
  ⟨view_new_complete_of_identity (phaseModel false) (literalEq Bool) emptyView 0#usize empty_admitted
    (by intro arrow incidence target read _; simp [Array.make] at read) rfl, rfl⟩

private abbrev shortCache : View Unit PhaseState Bool Unit 4#usize 8#usize :=
  { phaseView false with actions := ⟨[false], by scalar_tac⟩ }

/-- Alignment rejection precedes any pair comparison on a supplied malformed cache. -/
theorem malformed_cache_length_rejected :
    shortCache.actions.val.length = 1 ∧ shortCache.quiver.arrows.val.length = 8 ∧
    check shortCache (fun _ => True) project id observed = false :=
  ⟨rfl, rfl, rfl⟩

private abbrev missingTarget : View Unit PhaseState Bool Unit 4#usize 1#usize :=
  ⟨(), ⟨labels, Array.make 1#usize [⟨0#usize, 4#usize⟩], 0#u8⟩,
    Array.make 1#usize [0#usize], ⟨[false], by scalar_tac⟩⟩

/-- A missing endpoint read cannot be replaced by a default occurrence. -/
theorem missing_endpoint_read_rejected :
    missingTarget.actions.val.length = missingTarget.quiver.arrows.val.length ∧
    cachedOccurrence missingTarget 0 = none ∧
    check missingTarget (fun _ => True) project id observed = false :=
  ⟨rfl, rfl, rfl⟩

end Minerva.Verification.KripkeQuiver.CacheUniformityExamples

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.identity_projection_rejects_admitted_branching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.identity_projection_rejects_admitted_branching

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.coarse_projection_calibrates_actual_samples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.coarse_projection_calibrates_actual_samples

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.coarse_input_key_rejects_observations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.coarse_input_key_rejects_observations

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.unrepresented_sources_not_certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.unrepresented_sources_not_certified

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.duplicate_occurrences_are_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.duplicate_occurrences_are_retained

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.empty_carrier_accepts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.empty_carrier_accepts

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.malformed_cache_length_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.malformed_cache_length_rejected

/-- info: 'Minerva.Verification.KripkeQuiver.CacheUniformityExamples.missing_endpoint_read_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.CacheUniformityExamples.missing_endpoint_read_rejected
