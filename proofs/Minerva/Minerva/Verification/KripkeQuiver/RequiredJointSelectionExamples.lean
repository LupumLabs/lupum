import Minerva.Verification.KripkeQuiver.RequiredJointSelection
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Local first matches can be incompatible while a later readable pair communicates.
The actual returns are separate generated singleton executions on admitted components;
raw malformed and duplicate receivers carry no admission claim. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Evidence)
open Minerva.Transition.Synchronization (pairedInvariant pairedProject CommunicationCompatible)
open RequiredInputSelection (singletonWord)

private inductive Event where
  | left : Nat → Event
  | right : Nat → Event
  | joint : Nat → Event
  deriving DecidableEq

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

private def localEvent (leftSide : Bool) (token : Nat) : Event :=
  if leftSide then .left token else .right token

private def model (leftSide : Bool) : kripke.Model Unit Bool Event Unit where
  corecmpEqInst := literalEq Bool
  initial _ _ := div
  successor _ source slot :=
    if source then ok (.Ok .End)
    else if slot = 0#usize then ok (.Ok (.Step (localEvent leftSide 0) false))
    else if slot = 1#usize then ok (.Ok (.Step (localEvent leftSide 1) false))
    else if slot = 2#usize then ok (.Ok .End)
    else fail .panic

private def input (_event : Event) : Unit := ()
private def jointInput : Event → Nat
  | .joint token => token
  | _ => 0
private def observed : Event → Nat
  | .left _ => 0
  | .right _ => 1
  | .joint _ => 2
private def invariant (_source : Bool) : Prop := True
private instance invariantDecidable : DecidablePred invariant := fun _ => isTrue trivial
private def project (_source : Bool) : Unit := ()
private def demand (source : Bool) : List Unit := if source then [] else [()]

private def communicate : Event → Event → Option Event
  | .left leftToken, .right rightToken =>
      if leftToken = 1 ∧ rightToken = 0 then some (.joint 7) else none
  | _, _ => none
private def referenceCommunication (left right : Nat) : Option Nat :=
  if left = 0 ∧ right = 1 then some 2 else none
private def reference (leftSide : Bool) : LTS Unit Nat :=
  ⟨fun _ label _ => label = if leftSide then 0 else 1⟩

private abbrev states : Array Bool 2#usize := Array.make 2#usize [false, true]
private abbrev arrows : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 1#usize]
private abbrev cache (leftSide : Bool) : alloc.vec.Vec Event :=
  ⟨[localEvent leftSide 0, localEvent leftSide 1], by scalar_tac⟩
private abbrev view (leftSide : Bool) : View Unit Bool Event Unit 2#usize 2#usize :=
  ⟨(), ⟨states, arrows, 0#u8⟩, slots, cache leftSide⟩

private abbrev pairAt {VL AL VR AR : Std.Usize}
    (left : View Unit Bool Event Unit VL AL) (right : View Unit Bool Event Unit VR AR)
    (leftSource rightSource : Std.Usize) (comm : Event → Event → Option Event) (key : Nat) :=
  RequiredJointSelection.select left right leftSource rightSource input input () () comm jointInput key

private abbrev product :=
  sync (Kripke.enumerated (model true) ()) (Kripke.enumerated (model false) ()) communicate
private abbrev referenceProduct := sync (reference true) (reference false) referenceCommunication

private theorem two_indices (index : Std.Usize) (bound : index.val < 2) :
    index = 0#usize ∨ index = 1#usize := by
  have eq_iff (other : Std.Usize) : index = other ↔ index.val = other.val :=
    ⟨fun same => congrArg UScalar.val same, UScalar.eq_of_val_eq⟩
  simp only [eq_iff]
  change index.val = 0 ∨ index.val = 1
  omega

private theorem false_open (leftSide : Bool) (stop : Std.Usize) (bound : stop.val ≤ 2) :
    Kripke.Open (model leftSide) () false stop := by
  intro earlier before
  rcases two_indices earlier (by omega) with rfl | rfl
  · exact ⟨.Step (localEvent leftSide 0) false, rfl, by intro impossible; cases impossible⟩
  · exact ⟨.Step (localEvent leftSide 1) false, rfl, by intro impossible; cases impossible⟩

private theorem true_open (leftSide : Bool) : Kripke.Open (model leftSide) () true 0#usize := by
  intro earlier before
  change earlier.val < 0 at before
  omega

private theorem enabled_slot (leftSide : Bool) {slot : Std.Usize} {action : Event} {target : Bool}
    (queried : Kripke.Slot (model leftSide) () false slot (.Step action target)) :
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

private theorem admitted (leftSide : Bool) : AdmissionWitness (model leftSide) (view leftSide) 3#usize := by
  constructor
  · rfl
  · intro arrow action read
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp read
    have bound : arrow.val < 2 := by simpa [view, cache] using within
    rcases two_indices arrow bound with rfl | rfl
    · have same : localEvent leftSide 0 = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 0#usize⟩, false, false, 0#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
        false_open leftSide _ (by decide), (matching _ (Or.inl rfl)).2⟩
    · have same : localEvent leftSide 1 = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 0#usize⟩, false, false, 1#usize,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
        false_open leftSide _ (by decide), (matching _ (Or.inr rfl)).2⟩
  · intro vertex source _ _
    cases source
    · exact ⟨2#usize, by decide, rfl, false_open leftSide _ (by decide)⟩
    · exact ⟨0#usize, by decide, rfl, true_open leftSide⟩
  · intro vertex source bound sourceRead slot action target queried _
    cases source
    · have zero := only_false vertex bound sourceRead
      subst vertex
      exact ⟨slot, (matching slot (enabled_slot leftSide queried)).1,
        (matching slot (enabled_slot leftSide queried)).2⟩
    · simp [Kripke.Slot, model] at queried

private theorem admission_comparisons (leftSide : Bool) :
    AdmissionComparisons (model leftSide) (view leftSide) := by
  intro arrow incidence target _ _
  simp [model, literalEq]

private theorem constructed (leftSide : Bool) :
    kripke_quiver.ClosedView.new (model leftSide) (literalEq Event) () states arrows slots 3#usize =
      ok (.Ok (view leftSide)) :=
  view_new_complete_of_identity (model leftSide) (literalEq Event) (view leftSide) 3#usize
    (admitted leftSide) (admission_comparisons leftSide) rfl

private theorem execution_comparisons (leftSide : Bool) :
    ViewComparisons (model leftSide) (literalEq Event) (view leftSide) := by
  constructor
  · intro arrow incidence target _ _
    simp [model, literalEq]
  · intro arrow action _
    simp [literalEq]

private theorem legal_shape (leftSide : Bool) {source target : Bool} {action : Event}
    (legal : (Kripke.enumerated (model leftSide) ()).step source action target) :
    action = localEvent leftSide 0 ∨ action = localEvent leftSide 1 := by
  obtain ⟨slot, queried, _⟩ := legal
  cases source
  · rcases enabled_slot leftSide queried with zero | one
    · have same : localEvent leftSide 0 = action ∧ false = target := by
        simpa [Kripke.Slot, model, zero] using queried
      exact Or.inl same.1.symm
    · have same : localEvent leftSide 1 = action ∧ false = target := by
        simpa [Kripke.Slot, model, one] using queried
      exact Or.inr same.1.symm
  · simp [Kripke.Slot, model] at queried

private theorem local_observation (leftSide : Bool) (token : Nat) :
    observed (localEvent leftSide token) = if leftSide then 0 else 1 := by
  cases leftSide <;> rfl

private theorem blocked_no_step (leftSide : Bool) (action : Event) (target : Bool) :
    ¬ (Kripke.enumerated (model leftSide) ()).step true action target := by
  rintro ⟨slot, queried, _⟩
  simp [Kripke.Slot, model] at queried

private theorem calibrated (leftSide : Bool) :
    Evidence (Kripke.enumerated (model leftSide) ()) (reference leftSide)
      invariant project input observed := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ legal₁ legal₂ _
    have same₁ : observed event₁ = if leftSide then 0 else 1 := by
      rcases legal_shape leftSide legal₁ with rfl | rfl <;> exact local_observation leftSide _
    have same₂ : observed event₂ = if leftSide then 0 else 1 := by
      rcases legal_shape leftSide legal₂ with rfl | rfl <;> exact local_observation leftSide _
    exact ⟨rfl, same₁.trans same₂.symm⟩
  · intro state key _
    cases state
    cases key
    exact ⟨false, localEvent leftSide 0, false, trivial, rfl, rfl,
      ⟨0#usize, rfl, false_open leftSide _ (by decide)⟩, local_observation leftSide 0⟩

private theorem compatible : CommunicationCompatible observed communicate referenceCommunication := by
  intro first second joint accepted
  cases first with
  | left leftToken =>
      cases second with
      | left _ => simp [communicate] at accepted
      | right rightToken =>
          by_cases joined : leftToken = 1 ∧ rightToken = 0
          · have same : Event.joint 7 = joint := by simpa [communicate, joined] using accepted
            subst joint
            rfl
          · simp [communicate, joined] at accepted
      | joint _ => simp [communicate] at accepted
  | right _ => cases second <;> simp [communicate] at accepted
  | joint _ => cases second <;> simp [communicate] at accepted

/-- Each exact constructed component passes its state-dependent local key check. -/
theorem actual_components_check_required_keys :
    kripke_quiver.ClosedView.new (model true) (literalEq Event) () states arrows slots 3#usize =
      ok (.Ok (view true)) ∧
      kripke_quiver.ClosedView.new (model false) (literalEq Event) () states arrows slots 3#usize =
        ok (.Ok (view false)) ∧
      RequiredInputs.check (view true) invariant id input demand = true ∧
      RequiredInputs.check (view false) invariant id input demand = true ∧
      RequiredInputSelection.select (view true) 0#usize input () = some 0#usize ∧
      RequiredInputSelection.select (view false) 0#usize input () = some 0#usize :=
  ⟨constructed true, constructed false, rfl, rfl, rfl, rfl⟩

/-- The independently selected first operands do not communicate. The computed
later pair returns both actual singleton words and the calibrated joint step. -/
theorem later_compatible_pair_executes_and_calibrates :
    kripke_quiver.ClosedView.new (model true) (literalEq Event) () states arrows slots 3#usize =
      ok (.Ok (view true)) ∧
      kripke_quiver.ClosedView.new (model false) (literalEq Event) () states arrows slots 3#usize =
        ok (.Ok (view false)) ∧
      RequiredInputs.check (view true) invariant id input demand = true ∧
      RequiredInputs.check (view false) invariant id input demand = true ∧
      RequiredInputSelection.select (view true) 0#usize input () = some 0#usize ∧
      RequiredInputSelection.select (view false) 0#usize input () = some 0#usize ∧
      communicate (.left 0) (.right 0) = none ∧
      pairAt (view true) (view false) 0#usize 0#usize communicate 7 =
        some (1#usize, 0#usize, .joint 7) ∧
      ∃ leftExecution rightExecution : Execution Unit Bool Event Unit 2#usize 2#usize 1#usize,
        kripke_quiver.ClosedView.interpret_word 1#usize (model true) (literalEq Event)
          (view true) 0#usize (singletonWord 1#usize) = ok (.Ok leftExecution) ∧
        kripke_quiver.ClosedView.interpret_word 1#usize (model false) (literalEq Event)
          (view false) 0#usize (singletonWord 0#usize) = ok (.Ok rightExecution) ∧
        WordWitness (model true) (view true) 0#usize (singletonWord 1#usize) leftExecution ∧
        WordWitness (model false) (view false) 0#usize (singletonWord 0#usize) rightExecution ∧
        leftExecution.actions.val = [.left 1] ∧ rightExecution.actions.val = [.right 0] ∧
        leftExecution.path.target = 0#usize ∧ rightExecution.path.target = 0#usize ∧
        (view true).quiver.vertices.val[leftExecution.path.target.val]? = some false ∧
        (view false).quiver.vertices.val[rightExecution.path.target.val]? = some false ∧
        communicate (.left 1) (.right 0) = some (.joint 7) ∧
        jointInput (.joint 7) = 7 ∧ observed (.joint 7) = 2 ∧
        product.step (false, false) (.joint 7) (false, false) ∧
        referenceProduct.step ((), ()) 2 ((), ()) ∧
        pairedInvariant invariant invariant (false, false) := by
  have leftComparisons : WordComparisons (model true) (literalEq Event) (view true).quiver
      (alloc.vec.Vec.deref (view true).actions) (singletonWord 1#usize).val := by
    intro arrow _
    exact ⟨(execution_comparisons true).1 arrow, (execution_comparisons true).2 arrow⟩
  have rightComparisons : WordComparisons (model false) (literalEq Event) (view false).quiver
      (alloc.vec.Vec.deref (view false).actions) (singletonWord 0#usize).val := by
    intro arrow _
    exact ⟨(execution_comparisons false).1 arrow, (execution_comparisons false).2 arrow⟩
  obtain ⟨leftIncidence, leftAction, leftTarget, leftExecution,
    rightIncidence, rightAction, rightTarget, rightExecution,
    leftReturned, leftWitness, leftActions, leftIncidenceRead, _, leftEndpoint,
    leftTargetRead, leftCacheRead, _, _, rightReturned, rightWitness, rightActions,
    rightIncidenceRead, _, rightEndpoint, rightTargetRead, rightCacheRead, _, _,
    communicates, jointKeyEq, jointLegal, referenceStep, closed⟩ :=
    RequiredJointSelection.selected_calibration (CAPL := 1#usize) (CAPR := 1#usize)
      (model true) (model false) (literalEq Event) (literalEq Event)
      (view true) (view false) 3#usize 3#usize (admitted true) (admitted false)
      0#usize 0#usize false false rfl rfl input input () () communicate jointInput 7
      1#usize 0#usize (.joint 7) rfl (by decide) (by decide) leftComparisons rightComparisons
      (reference true) (reference false) invariant invariant project project observed
      (calibrated true) (calibrated false) referenceCommunication compatible trivial trivial
  have leftShape : (false, Event.left 1, false) = (false, leftAction, leftTarget) :=
    Option.some.inj leftCacheRead
  have rightShape : (false, Event.right 0, false) = (false, rightAction, rightTarget) :=
    Option.some.inj rightCacheRead
  have sameLeftAction : leftAction = Event.left 1 :=
    (congrArg (fun row : Bool × Event × Bool => row.2.1) leftShape).symm
  have sameRightAction : rightAction = Event.right 0 :=
    (congrArg (fun row : Bool × Event × Bool => row.2.1) rightShape).symm
  have sameLeftTarget : leftTarget = false :=
    (congrArg (fun row : Bool × Event × Bool => row.2.2) leftShape).symm
  have sameRightTarget : rightTarget = false :=
    (congrArg (fun row : Bool × Event × Bool => row.2.2) rightShape).symm
  have sameLeftIncidence : (⟨0#usize, 0#usize⟩ : potentia.quiver.Incidence) = leftIncidence :=
    Option.some.inj leftIncidenceRead
  have sameRightIncidence : (⟨0#usize, 0#usize⟩ : potentia.quiver.Incidence) = rightIncidence :=
    Option.some.inj rightIncidenceRead
  subst leftAction rightAction leftTarget rightTarget leftIncidence rightIncidence
  exact ⟨constructed true, constructed false, rfl, rfl, rfl, rfl, rfl, rfl,
    leftExecution, rightExecution, leftReturned, rightReturned, leftWitness, rightWitness,
    leftActions, rightActions, leftEndpoint, rightEndpoint, leftTargetRead, rightTargetRead,
    communicates, jointKeyEq, rfl, jointLegal, referenceStep, closed⟩

/-- Independently available local operands need not provide a compatible joint key. -/
theorem no_communication_and_wrong_joint_key :
    RequiredInputSelection.select (view true) 0#usize input () = some 0#usize ∧
      RequiredInputSelection.select (view false) 0#usize input () = some 0#usize ∧
      pairAt (view true) (view false) 0#usize 0#usize (fun _ _ => none) 7 = none ∧
      pairAt (view true) (view false) 0#usize 0#usize communicate 8 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private abbrev aliasLeft : View Unit Bool Event Unit 2#usize 1#usize :=
  ⟨(), ⟨Array.make 2#usize [false, false],
    Array.make 1#usize [⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 1#usize [0#usize], ⟨[.left 1], by scalar_tac⟩⟩

/-- Neither a blocked same-projection source nor an equal-labelled other numeric
row borrows the compatible operand stored at numeric row zero. -/
theorem blocked_numeric_alias_has_no_joint_pair :
    project false = project true ∧
      Evidence (Kripke.enumerated (model true) ()) (reference true) invariant project input observed ∧
      Evidence (Kripke.enumerated (model false) ()) (reference false) invariant project input observed ∧
      (Kripke.enumerated (model true) ()).Terminal true ∧
      (Kripke.enumerated (model false) ()).Terminal true ∧
      pairAt (view true) (view false) 1#usize 0#usize communicate 7 = none ∧
      pairAt (view true) (view false) 0#usize 1#usize communicate 7 = none ∧
      aliasLeft.quiver.vertices.val = [false, false] ∧
      pairAt aliasLeft (view false) 0#usize 0#usize communicate 7 =
        some (0#usize, 0#usize, .joint 7) ∧
      pairAt aliasLeft (view false) 1#usize 0#usize communicate 7 = none :=
  ⟨rfl, calibrated true, calibrated false, blocked_no_step true, blocked_no_step false,
    rfl, rfl, rfl, rfl, rfl⟩

private abbrev shortLeft : View Unit Bool Event Unit 2#usize 2#usize :=
  { view true with actions := ⟨[.left 0], by scalar_tac⟩ }
private abbrev missingRight : View Unit Bool Event Unit 2#usize 2#usize :=
  { view false with actions := ⟨[], by scalar_tac⟩ }
private abbrev skippingLeft : View Unit Bool Event Unit 2#usize 2#usize :=
  { view true with
    quiver := { (view true).quiver with
      arrows := Array.make 2#usize [⟨0#usize, 3#usize⟩, ⟨0#usize, 0#usize⟩] }
    actions := ⟨[.left 1, .left 1], by scalar_tac⟩ }
private abbrev skippingRight : View Unit Bool Event Unit 2#usize 2#usize :=
  { view false with
    quiver := { (view false).quiver with
      arrows := Array.make 2#usize [⟨0#usize, 3#usize⟩, ⟨0#usize, 0#usize⟩] }
    actions := ⟨[.right 0, .right 0], by scalar_tac⟩ }

/-- Unreadable operands are skipped locally, while either whole malformed
component still fails its required-input certificate. -/
theorem malformed_pairs_skip_unreadable_candidates :
    pairAt shortLeft (view false) 0#usize 0#usize communicate 7 = none ∧
      pairAt (view true) missingRight 0#usize 0#usize communicate 7 = none ∧
      pairAt skippingLeft (view false) 0#usize 0#usize communicate 7 =
        some (1#usize, 0#usize, .joint 7) ∧
      RequiredInputs.check skippingLeft invariant id input demand = false ∧
      pairAt (view true) skippingRight 0#usize 0#usize communicate 7 =
        some (1#usize, 1#usize, .joint 7) ∧
      RequiredInputs.check skippingRight invariant id input demand = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private abbrev duplicateView (leftSide : Bool) : View Unit Bool Event Unit 1#usize 3#usize :=
  ⟨(), ⟨Array.make 1#usize [false],
    Array.make 3#usize [⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩, ⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 3#usize [0#usize, 1#usize, 2#usize],
    ⟨if leftSide then [.left 0, .left 1, .left 1] else [.right 1, .right 0, .right 0],
      by cases leftSide <;> scalar_tac⟩⟩

/-- The first compatible left occurrence and its first matching right occurrence
retain their lexicographic indices and the stored duplicate order. -/
theorem first_lexicographic_pair_retains_duplicates :
    pairAt (duplicateView true) (duplicateView false) 0#usize 0#usize communicate 7 =
      some (1#usize, 1#usize, .joint 7) ∧
      (duplicateView true).actions.val = [.left 0, .left 1, .left 1] ∧
      (duplicateView false).actions.val = [.right 1, .right 0, .right 0] ∧
      (duplicateView true).slots.val = [0#usize, 1#usize, 2#usize] ∧
      (duplicateView false).slots.val = [0#usize, 1#usize, 2#usize] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def selectedOperand (leftSide : Bool) : Std.Usize := if leftSide then 1#usize else 0#usize

/-- A readable joint pair cannot remove the capacity obligation on either component. -/
theorem either_zero_capacity_refuses_selected_singleton :
    pairAt (view true) (view false) 0#usize 0#usize communicate 7 =
      some (1#usize, 0#usize, .joint 7) ∧
      ∀ leftSide : Bool,
        kripke_quiver.ClosedView.interpret_word 0#usize (model leftSide) (literalEq Event)
          (view leftSide) 0#usize (singletonWord (selectedOperand leftSide)) =
          ok (.Err (.Path (.Capacity 1#usize 0#usize))) := by
  refine ⟨rfl, ?_⟩
  intro leftSide
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    Slice.len, singletonWord, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]
  scalar_tac

private theorem selected_incidence_path (leftSide : Bool) :
    (incidenceSystem (view leftSide).quiver.arrows.val).Path
      [selectedOperand leftSide] 0#usize 0#usize := by
  cases leftSide <;> exact .cons ⟨by decide, rfl, rfl⟩ (.nil _)

private theorem false_singleton_recheck (leftSide : Bool) :
    kripke_quiver.ClosedView.recheck_actions (model leftSide) (falseEq Event) () (view leftSide).quiver
      slots (alloc.vec.Vec.deref (view leftSide).actions) (singletonWord (selectedOperand leftSide)) =
      ok (.Err (.ChangedOccurrence (selectedOperand leftSide))) := by
  cases leftSide <;>
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  all_goals simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  all_goals rw [loop.eq_1]
  all_goals simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, singletonWord, selectedOperand,
    potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
    states, arrows, slots, alloc.vec.Vec.deref,
    Array.make, Array.index_usize, Slice.index_usize, model, localEvent, literalEq, falseEq]

private theorem failed_singleton_recheck (leftSide : Bool) :
    kripke_quiver.ClosedView.recheck_actions (model leftSide) (failedEq Event) () (view leftSide).quiver
      slots (alloc.vec.Vec.deref (view leftSide).actions) (singletonWord (selectedOperand leftSide)) =
      fail .panic := by
  cases leftSide <;>
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  all_goals simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  all_goals rw [loop.eq_1]
  all_goals simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, singletonWord, selectedOperand,
    potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
    states, arrows, slots, alloc.vec.Vec.deref,
    Array.make, Array.index_usize, Slice.index_usize, model, localEvent, literalEq, failedEq]

private theorem divergent_singleton_recheck (leftSide : Bool) :
    kripke_quiver.ClosedView.recheck_actions (model leftSide) (divergentEq Event) () (view leftSide).quiver
      slots (alloc.vec.Vec.deref (view leftSide).actions) (singletonWord (selectedOperand leftSide)) = div := by
  cases leftSide <;>
    unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  all_goals simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  all_goals rw [loop.eq_1]
  all_goals simp [kripke_quiver.ClosedView.recheck_actions_loop.body,
    core.slice.iter.IteratorSliceIter.next, singletonWord, selectedOperand,
    potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
    potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
    states, arrows, slots, alloc.vec.Vec.deref,
    Array.make, Array.index_usize, Slice.index_usize, model, localEvent, literalEq, divergentEq]

/-- Either selected operand retains normal comparison refusal, outer failure,
or divergence despite the same readable compatible cache pair. -/
theorem selected_comparison_effects_are_retained :
    pairAt (view true) (view false) 0#usize 0#usize communicate 7 =
      some (1#usize, 0#usize, .joint 7) ∧
      ∀ leftSide : Bool,
        kripke_quiver.ClosedView.interpret_word 1#usize (model leftSide) (falseEq Event)
          (view leftSide) 0#usize (singletonWord (selectedOperand leftSide)) =
          ok (.Err (.Recheck (.ChangedOccurrence (selectedOperand leftSide)))) ∧
        kripke_quiver.ClosedView.interpret_word 1#usize (model leftSide) (failedEq Event)
          (view leftSide) 0#usize (singletonWord (selectedOperand leftSide)) = fail .panic ∧
        kripke_quiver.ClosedView.interpret_word 1#usize (model leftSide) (divergentEq Event)
          (view leftSide) 0#usize (singletonWord (selectedOperand leftSide)) = div := by
  refine ⟨rfl, ?_⟩
  intro leftSide
  obtain ⟨path, pathReturned, _, _, _, _, _, _, indices⟩ := path_new_complete
    1#usize (view leftSide).quiver 0#usize 0#usize (singletonWord (selectedOperand leftSide))
    (by decide) (by change (1 : Nat) ≤ 1; omega) (selected_incidence_path leftSide)
  constructor
  · simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
      potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
    rw [false_singleton_recheck]
    rfl
  · constructor
    · simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
        potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
      rw [failed_singleton_recheck]
      rfl
    · simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
        potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
      rw [divergent_singleton_recheck]
      rfl

end Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.actual_components_check_required_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.actual_components_check_required_keys

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.later_compatible_pair_executes_and_calibrates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.later_compatible_pair_executes_and_calibrates

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.no_communication_and_wrong_joint_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.no_communication_and_wrong_joint_key

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.blocked_numeric_alias_has_no_joint_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.blocked_numeric_alias_has_no_joint_pair

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.malformed_pairs_skip_unreadable_candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.malformed_pairs_skip_unreadable_candidates

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.first_lexicographic_pair_retains_duplicates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.first_lexicographic_pair_retains_duplicates

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.either_zero_capacity_refuses_selected_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.either_zero_capacity_refuses_selected_singleton

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.selected_comparison_effects_are_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointSelectionExamples.selected_comparison_effects_are_retained
