import Minerva.Verification.KripkeQuiver.RequiredJointInputs
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Finite product demands select actual generated component executions.
Raw receiver controls carry no automatic admission; a
readable demanded pair certifies availability separately from global admission. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples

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

private def input (_event : Event) : Nat := 0
private def jointInput : Event → Nat
  | .joint token => token
  | _ => 0
private def observed : Event → Nat
  | .left _ => 0
  | .right _ => 1
  | .joint _ => 2
private def invariant (_source : Bool) : Prop := True
private instance invariantDecidable : DecidablePred invariant := fun _ => isTrue trivial
private def project : Bool → Bool := id
private def demand (source : Bool) : List Nat := if source then [] else [0]
private def required (source : Bool × Bool) : List (Nat × Nat × Nat) :=
  if source = (false, false) then [(0, 0, 7)] else []

private def communicate : Event → Event → Option Event
  | .left leftToken, .right rightToken =>
      if leftToken = 1 ∧ rightToken = 0 then some (.joint 7) else none
  | _, _ => none
private def referenceCommunication (left right : Nat) : Option Nat :=
  if left = 0 ∧ right = 1 then some 2 else none
private def reference (leftSide : Bool) : LTS Bool Nat :=
  ⟨fun source label target =>
    source = false ∧ label = (if leftSide then 0 else 1) ∧ target = false⟩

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
  RequiredJointSelection.select left right leftSource rightSource input input 0 0 comm jointInput key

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

private theorem legal_endpoints (leftSide : Bool) {source target : Bool} {action : Event}
    (legal : (Kripke.enumerated (model leftSide) ()).step source action target) :
    source = false ∧ target = false := by
  obtain ⟨slot, queried, _⟩ := legal
  cases source
  · rcases enabled_slot leftSide queried with zero | one
    · have same : localEvent leftSide 0 = action ∧ false = target := by
        simpa [Kripke.Slot, model, zero] using queried
      exact ⟨rfl, same.2.symm⟩
    · have same : localEvent leftSide 1 = action ∧ false = target := by
        simpa [Kripke.Slot, model, one] using queried
      exact ⟨rfl, same.2.symm⟩
  · simp [Kripke.Slot, model] at queried

private theorem calibrated (leftSide : Bool) :
    Evidence (Kripke.enumerated (model leftSide) ()) (reference leftSide)
      invariant project input observed := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ legal₁ legal₂ _
    have same₁ : observed event₁ = if leftSide then 0 else 1 := by
      rcases legal_shape leftSide legal₁ with rfl | rfl <;> exact local_observation leftSide _
    have same₂ : observed event₂ = if leftSide then 0 else 1 := by
      rcases legal_shape leftSide legal₂ with rfl | rfl <;> exact local_observation leftSide _
    exact ⟨(legal_endpoints leftSide legal₁).2.trans (legal_endpoints leftSide legal₂).2.symm,
      same₁.trans same₂.symm⟩
  · intro state key admittedPair
    obtain ⟨source, event, target, initial, sameState, sameKey, legal⟩ := admittedPair
    have endpoints := legal_endpoints leftSide legal
    have sameObserved : observed event = if leftSide then 0 else 1 := by
      rcases legal_shape leftSide legal with rfl | rfl <;> exact local_observation leftSide _
    exact ⟨source, event, target, initial, sameState, sameKey, legal,
      sameState.symm.trans endpoints.1, sameObserved, endpoints.2⟩

private theorem ne_sound (leftSide : Bool) : NeAcceptSound (model leftSide) := by
  intro x y accepted
  simpa [model, literalEq] using accepted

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

private abbrev demanded {VL AL VR AR : Std.Usize}
    (left : View Unit Bool Event Unit VL AL) (right : View Unit Bool Event Unit VR AR)
    (comm : Event → Event → Option Event) (policy : (Bool × Bool) → List (Nat × Nat × Nat)) :=
  RequiredJointInputs.check left right invariant invariant project project input input comm jointInput policy

/-- The checked product policy computes the later compatible pair on the two
actual constructors. Its bridge retains both singleton returns and their joint calibration. -/
theorem actual_checked_pair_executes_and_calibrates :
    kripke_quiver.ClosedView.new (model true) (literalEq Event) () states arrows slots 3#usize =
      ok (.Ok (view true)) ∧
      kripke_quiver.ClosedView.new (model false) (literalEq Event) () states arrows slots 3#usize =
        ok (.Ok (view false)) ∧
      demanded (view true) (view false) communicate required = true ∧
      RequiredJointInputs.CacheOffers (view true) (view false) invariant invariant project project
        input input communicate jointInput required ∧
      RequiredInputSelection.select (view true) 0#usize input 0 = some 0#usize ∧
      RequiredInputSelection.select (view false) 0#usize input 0 = some 0#usize ∧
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
        CacheUniformity.cachedOccurrence (view true) 1 = some (false, .left 1, false) ∧
        CacheUniformity.cachedOccurrence (view false) 0 = some (false, .right 0, false) ∧
        input (.left 1) = 0 ∧ input (.right 0) = 0 ∧
        (Kripke.enumerated (model true) ()).step false (.left 1) false ∧
        (Kripke.enumerated (model false) ()).step false (.right 0) false ∧
        communicate (.left 1) (.right 0) = some (.joint 7) ∧
        jointInput (.joint 7) = 7 ∧ observed (.joint 7) = 2 ∧
        product.step (false, false) (.joint 7) (false, false) ∧
        referenceProduct.step (false, false) 2 (false, false) ∧
        pairedInvariant invariant invariant (false, false) := by
  obtain ⟨selectedLeft, selectedRight, joint, leftIncidence, leftAction, leftTarget, leftExecution,
    rightIncidence, rightAction, rightTarget, rightExecution,
    selectedEq, leftReturned, leftWitness, leftActions, leftIncidenceRead, _, leftEndpoint,
    leftTargetRead, leftCacheRead, leftKeyEq, leftLegal, rightReturned, rightWitness, rightActions,
    rightIncidenceRead, _, rightEndpoint, rightTargetRead, rightCacheRead, rightKeyEq, rightLegal,
    communicates, jointKeyEq, jointLegal, referenceStep, closed⟩ :=
    RequiredJointInputs.required_calibration_of_new_checked (CAPL := 1#usize) (CAPR := 1#usize)
      (model true) (model false) (literalEq Event) (literalEq Event) () ()
      states states arrows arrows slots slots 3#usize 3#usize (ne_sound true) (ne_sound false)
      (view true) (view false) (constructed true) (constructed false)
      0#usize 0#usize false false rfl rfl invariant invariant project project
      input input communicate jointInput required rfl trivial trivial 0 0 7
      (by simp [required, project]) (by decide) (by decide)
      (execution_comparisons true) (execution_comparisons false)
      (reference true) (reference false) observed (calibrated true) (calibrated false)
      referenceCommunication compatible
  have computed : pairAt (view true) (view false) 0#usize 0#usize communicate 7 =
      some (1#usize, 0#usize, .joint 7) := rfl
  have selectedShape : (1#usize, 0#usize, Event.joint 7) = (selectedLeft, selectedRight, joint) :=
    Option.some.inj (computed.symm.trans selectedEq)
  simp only [Prod.mk.injEq] at selectedShape
  rcases selectedShape with ⟨rfl, rfl, rfl⟩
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
  exact ⟨constructed true, constructed false, rfl,
    (RequiredJointInputs.check_iff (view true) (view false) invariant invariant project project
      input input communicate jointInput required).mp rfl,
    rfl, rfl, rfl, selectedEq, leftExecution, rightExecution,
    leftReturned, rightReturned, leftWitness, rightWitness, leftActions, rightActions,
    leftEndpoint, rightEndpoint, leftTargetRead, rightTargetRead, leftCacheRead, rightCacheRead,
    leftKeyEq, rightKeyEq, leftLegal, rightLegal, communicates, jointKeyEq, rfl,
    jointLegal, referenceStep, closed⟩

/-- Passing component checks cannot replace exact original keys and communication. -/
theorem local_keys_do_not_supply_every_joint_demand :
    RequiredInputs.check (view true) invariant id input demand = true ∧
      RequiredInputs.check (view false) invariant id input demand = true ∧
      demanded (view true) (view false) communicate required = true ∧
      demanded (view true) (view false) (fun _ _ => none) required = false ∧
      demanded (view true) (view false) communicate
        (fun source => if source = (false, false) then [(0, 0, 8)] else []) = false ∧
      demanded (view true) (view false) communicate
        (fun source => if source = (false, false) then [(1, 0, 7)] else []) = false ∧
      demanded (view true) (view false) communicate
        (fun source => if source = (false, false) then [(0, 1, 7)] else []) = false ∧
      communicate (.left 1) (.right 0) = some (.joint 7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private abbrev aliasLeft : View Unit Bool Event Unit 2#usize 1#usize :=
  ⟨(), ⟨Array.make 2#usize [false, false],
    Array.make 1#usize [⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 1#usize [0#usize], ⟨[.left 1], by scalar_tac⟩⟩

/-- This raw equal-label receiver lacks admission. Its row-zero pair cannot
certify the identical demand at the separate numeric row one. -/
theorem equal_labels_do_not_merge_numeric_demands :
    aliasLeft.quiver.vertices.val = [false, false] ∧
      CacheUniformity.cachedOccurrence aliasLeft 0 = some (false, .left 1, false) ∧
      pairAt aliasLeft (view false) 0#usize 0#usize communicate 7 =
        some (0#usize, 0#usize, .joint 7) ∧
      pairAt aliasLeft (view false) 1#usize 0#usize communicate 7 = none ∧
      demanded aliasLeft (view false) communicate required = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private abbrev malformedLeft : View Unit Bool Event Unit 2#usize 2#usize :=
  { view true with
    quiver := { (view true).quiver with
      arrows := Array.make 2#usize [⟨0#usize, 3#usize⟩, ⟨0#usize, 0#usize⟩] } }

private theorem malformed_constructor_refuses :
    kripke_quiver.ClosedView.new (model true) (literalEq Event) () states
      malformedLeft.quiver.arrows slots 3#usize =
      ok (.Err (.Incidence ⟨0#usize, .Target, 3#usize, 2#usize⟩)) := by
  have addZero : 0#usize + 1#usize = ok 1#usize := by
    obtain ⟨result, returned, resultValue⟩ := spec_imp_exists
      (Std.Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have same : result = 1#usize := by scalar_tac
    simpa only [same] using returned
  unfold kripke_quiver.ClosedView.new potentia.quiver.Quiv.new potentia.quiver.Quiv.new_loop
  simp only [lift, core.slice.Slice.iter, bind_tc_ok,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default]
  rw [loop.eq_1]
  simp [potentia.quiver.Quiv.new_loop.body, potentia.quiver.Quiv.validate_endpoint,
    core.iter.adapters.enumerate.IteratorEnumerate.next,
    core.slice.iter.IteratorSliceIter.next, Array.to_slice, Array.make,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from, addZero]

/-- This raw malformed receiver has no admission: the unrelated unreadable
occurrence is ignored by demanded availability, but rejected by actual construction. -/
theorem demanded_availability_is_separate_from_admission :
    CacheUniformity.cachedOccurrence malformedLeft 0 = none ∧
      CacheUniformity.cachedOccurrence malformedLeft 1 = some (false, .left 1, false) ∧
      demanded malformedLeft (view false) communicate required = true ∧
      RequiredInputs.check malformedLeft invariant id input demand = false ∧
      pairAt malformedLeft (view false) 0#usize 0#usize communicate 7 =
        some (1#usize, 0#usize, .joint 7) ∧
      kripke_quiver.ClosedView.new (model true) (literalEq Event) () states
        malformedLeft.quiver.arrows slots 3#usize =
        ok (.Err (.Incidence ⟨0#usize, .Target, 3#usize, 2#usize⟩)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, malformed_constructor_refuses⟩

private abbrev onePairView (leftSide : Bool) : View Unit Bool Event Unit 1#usize 1#usize :=
  ⟨(), ⟨Array.make 1#usize [false], Array.make 1#usize [⟨0#usize, 0#usize⟩], 0#u8⟩,
    Array.make 1#usize [0#usize],
    ⟨[if leftSide then .left 1 else .right 0], by scalar_tac⟩⟩

/-- Empty demands are vacuous even for raw malformed receivers. Repeating a
listed demand preserves acceptance and reuses a single stored pair. The supplied
single-pair receivers carry no admission claim. -/
theorem empty_and_duplicate_demands_are_explicit :
    demanded malformedLeft (view false) (fun _ _ => none) (fun _ => []) = true ∧
      demanded (view true) (view false) communicate
        (fun source => if source = (false, false) then [(0, 0, 7), (0, 0, 7)] else []) = true ∧
      demanded (view true) (view false) (fun _ _ => none)
        (fun source => if source = (false, false) then [(0, 0, 7), (0, 0, 7)] else []) = false ∧
      (onePairView true).actions.val.length = 1 ∧
      (onePairView false).actions.val.length = 1 ∧
      demanded (onePairView true) (onePairView false) communicate
        (fun _ => [(0, 0, 7), (0, 0, 7)]) = true ∧
      pairAt (onePairView true) (onePairView false) 0#usize 0#usize communicate 7 =
        some (0#usize, 0#usize, .joint 7) ∧
      pairAt (view true) (view false) 0#usize 0#usize communicate 7 =
        some (1#usize, 0#usize, .joint 7) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def active (source : Bool) : Prop := source = false
private instance activeDecidable : DecidablePred active := fun _ => by unfold active; infer_instance
private def alwaysRequired (_source : Bool × Bool) : List (Nat × Nat × Nat) := [(0, 0, 7)]

/-- An included blocked row rejects its demand; excluding it on both sides
restricts the certificate to the active current row pair. -/
theorem invariant_exclusions_restrict_product_demands :
    (Kripke.enumerated (model true) ()).Terminal true ∧
      (Kripke.enumerated (model false) ()).Terminal true ∧
      demanded (view true) (view false) communicate alwaysRequired = false ∧
      RequiredJointInputs.check (view true) (view false) active invariant project project
        input input communicate jointInput alwaysRequired = false ∧
      RequiredJointInputs.check (view true) (view false) invariant active project project
        input input communicate jointInput alwaysRequired = false ∧
      RequiredJointInputs.check (view true) (view false) active active project project
        input input communicate jointInput alwaysRequired = true :=
  ⟨blocked_no_step true, blocked_no_step false, rfl, rfl, rfl, rfl⟩

private def selectedOperand (leftSide : Bool) : Std.Usize := if leftSide then 1#usize else 0#usize

/-- A readable joint pair cannot remove the capacity obligation on either component. -/
theorem passing_check_retains_either_zero_capacity_refusal :
    demanded (view true) (view false) communicate required = true ∧
      pairAt (view true) (view false) 0#usize 0#usize communicate 7 =
        some (1#usize, 0#usize, .joint 7) ∧
      ∀ leftSide : Bool,
        kripke_quiver.ClosedView.interpret_word 0#usize (model leftSide) (literalEq Event)
          (view leftSide) 0#usize (singletonWord (selectedOperand leftSide)) =
          ok (.Err (.Path (.Capacity 1#usize 0#usize))) := by
  refine ⟨rfl, rfl, ?_⟩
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
theorem passing_check_retains_selected_comparison_effects :
    demanded (view true) (view false) communicate required = true ∧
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
  refine ⟨rfl, rfl, ?_⟩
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


end Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.actual_checked_pair_executes_and_calibrates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.actual_checked_pair_executes_and_calibrates

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.local_keys_do_not_supply_every_joint_demand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.local_keys_do_not_supply_every_joint_demand

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.equal_labels_do_not_merge_numeric_demands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.equal_labels_do_not_merge_numeric_demands

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.demanded_availability_is_separate_from_admission' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.demanded_availability_is_separate_from_admission

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.empty_and_duplicate_demands_are_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.empty_and_duplicate_demands_are_explicit

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.invariant_exclusions_restrict_product_demands' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.invariant_exclusions_restrict_product_demands

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.passing_check_retains_either_zero_capacity_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.passing_check_retains_either_zero_capacity_refusal

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.passing_check_retains_selected_comparison_effects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointInputsExamples.passing_check_retains_selected_comparison_effects
