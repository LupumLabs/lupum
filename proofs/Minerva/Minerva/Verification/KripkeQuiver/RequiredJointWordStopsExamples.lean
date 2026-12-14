import Minerva.Verification.KripkeQuiver.RequiredJointWordStops
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Generated action stops retain the exact computed occurrence and standalone
calibrated common prefix on the admitted snapshots. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva MinervaOrder.Spine
open Minerva.Transition.Calibration (Evidence)
open Minerva.Transition.Synchronization (pairedInvariant CommunicationCompatible)

private inductive Stage where
  | start | middle | done
  deriving DecidableEq

private inductive Event where
  | left : Nat → Event
  | right : Nat → Event
  | joint : Nat → Event
  deriving DecidableEq

private def literalEq (T : Type) [DecidableEq T] : core.cmp.Eq T where
  partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private def localEvent (leftSide : Bool) (token : Nat) : Event :=
  if leftSide then .left token else .right token

private def nextMiddle (cycle : Bool) : Stage := if cycle then .start else .done

private def model (cycle leftSide : Bool) : kripke.Model Unit Stage Event Unit where
  corecmpEqInst := literalEq Stage
  initial _ _ := div
  successor _ source slot :=
    match source with
    | .start => if slot = 0#usize then ok (.Ok (.Step (localEvent leftSide 0) .middle))
        else ok (.Ok .End)
    | .middle => if slot = 0#usize then ok (.Ok (.Step (localEvent leftSide 1) (nextMiddle cycle)))
        else ok (.Ok .End)
    | .done => ok (.Ok .End)

private def input : Event → Nat
  | .left token | .right token | .joint token => token
private def jointInput : Event → Nat
  | .joint token => token
  | _ => 0
private def observed : Event → Nat
  | .left token => 10 + token
  | .right token => 20 + token
  | .joint token => 10 * token
private def invariant (_source : Stage) : Prop := True
private instance invariantDecidable : DecidablePred invariant := fun _ => isTrue trivial
private def required : (Stage × Stage) → List (Nat × Nat × Nat)
  | (.start, .start) => [(0, 0, 7)]
  | (.middle, .middle) => [(1, 1, 8)]
  | _ => []
private def communicate : Event → Event → Option Event
  | .left 0, .right 0 => some (.joint 7)
  | .left 1, .right 1 => some (.joint 8)
  | _, _ => none
private def referenceCommunication : Nat → Nat → Option Nat
  | 10, 20 => some 70
  | 11, 21 => some 80
  | _, _ => none
private def reference (cycle leftSide : Bool) : LTS Stage Nat :=
  ⟨fun source label target =>
    (source = .start ∧ label = (if leftSide then 10 else 20) ∧ target = .middle) ∨
    (source = .middle ∧ label = (if leftSide then 11 else 21) ∧ target = nextMiddle cycle)⟩

private abbrev states : Array Stage 3#usize := Array.make 3#usize [.start, .middle, .done]
private abbrev arrows (cycle : Bool) : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, if cycle then 0#usize else 2#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev cache (leftSide : Bool) : alloc.vec.Vec Event :=
  ⟨[localEvent leftSide 0, localEvent leftSide 1], by scalar_tac⟩
private abbrev storedView {V : Std.Usize} (labels : Array Stage V) (cycle leftSide : Bool) :
    View Unit Stage Event Unit V 2#usize :=
  ⟨(), ⟨labels, arrows cycle, 0#u8⟩, slots, cache leftSide⟩
private abbrev view (leftSide : Bool) := storedView states false leftSide
private theorem two_indices (index : Std.Usize) (bound : index.val < 2) :
    index = 0#usize ∨ index = 1#usize := by
  have values : index.val = 0 ∨ index.val = 1 := by omega
  exact values.imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq

private theorem three_indices (index : Std.Usize) (bound : index.val < 3) :
    index = 0#usize ∨ index = 1#usize ∨ index = 2#usize := by
  have values : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases values with zero | one | two
  · exact Or.inl (UScalar.eq_of_val_eq zero)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq one))
  · exact Or.inr (Or.inr (UScalar.eq_of_val_eq two))

private theorem four_indices (index : Std.Usize) (bound : index.val < 4) :
    index = 0#usize ∨ index = 1#usize ∨ index = 2#usize ∨ index = 3#usize := by
  have values : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 ∨ index.val = 3 := by omega
  rcases values with zero | one | two | three
  · exact Or.inl (UScalar.eq_of_val_eq zero)
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq one))
  · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq two)))
  · exact Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq three)))

private theorem open_zero (cycle leftSide : Bool) (source : Stage) :
    Kripke.Open (model cycle leftSide) () source 0#usize := by
  intro earlier before
  change earlier.val < 0 at before
  omega

private theorem row_ended (cycle leftSide : Bool) (source : Stage) :
    RowEnded (model cycle leftSide) () source 2#usize := by
  cases source
  · exact ⟨1#usize, by decide, rfl, fun earlier before => by
      change earlier.val < 1 at before
      have zero : earlier = 0#usize := UScalar.eq_of_val_eq (by change earlier.val = 0; omega)
      subst earlier
      exact ⟨.Step (localEvent leftSide 0) .middle, rfl, by intro impossible; cases impossible⟩⟩
  · exact ⟨1#usize, by decide, rfl, fun earlier before => by
      change earlier.val < 1 at before
      have zero : earlier = 0#usize := UScalar.eq_of_val_eq (by change earlier.val = 0; omega)
      subst earlier
      exact ⟨.Step (localEvent leftSide 1) (nextMiddle cycle), rfl,
        by intro impossible; cases impossible⟩⟩
  · exact ⟨0#usize, by decide, rfl, open_zero cycle leftSide .done⟩

private theorem enabled_zero (cycle leftSide : Bool) {source target : Stage}
    {slot : Std.Usize} {action : Event}
    (queried : Kripke.Slot (model cycle leftSide) () source slot (.Step action target)) :
    source ≠ .done ∧ slot = 0#usize := by
  cases source
  · by_cases zero : slot = 0#usize
    · exact ⟨by decide, zero⟩
    · simp [Kripke.Slot, model, zero] at queried
  · by_cases zero : slot = 0#usize
    · exact ⟨by decide, zero⟩
    · simp [Kripke.Slot, model, zero] at queried
  · simp [Kripke.Slot, model] at queried

private theorem unique_of_source_indices {A : Std.Usize}
    (incidences : Array potentia.quiver.Incidence A) (occurrenceSlots : Array Std.Usize A)
    (sourceIndices : ∀ (index : Std.Usize) (incidence : potentia.quiver.Incidence),
      incidences.val[index.val]? = some incidence →
      incidence.source = index) (vertex slot other : Std.Usize)
    (matched : MatchesOccurrence incidences occurrenceSlots vertex slot other) : other = vertex := by
  obtain ⟨incidence, _, read, source, _⟩ := matched
  exact (sourceIndices other incidence read).symm.trans source

private theorem admitted_from_reads {V A : Std.Usize} (cycle leftSide : Bool)
    (stored : View Unit Stage Event Unit V A)
    (length : stored.actions.val.length = A.val)
    (sourceIndices : ∀ (index : Std.Usize) (incidence : potentia.quiver.Incidence),
      stored.quiver.arrows.val[index.val]? = some incidence →
      incidence.source = index)
    (reads : ∀ (index : Std.Usize) (action : Event), stored.actions.val[index.val]? = some action →
      ∃ (incidence : potentia.quiver.Incidence) (source target : Stage),
        index.val < A.val ∧ incidence.source.val < V.val ∧ incidence.target.val < V.val ∧
        stored.quiver.arrows.val[index.val]? = some incidence ∧
        stored.quiver.vertices.val[incidence.source.val]? = some source ∧
        stored.quiver.vertices.val[incidence.target.val]? = some target ∧
        stored.slots.val[index.val]? = some 0#usize ∧
        (model cycle leftSide).successor () source 0#usize = ok (.Ok (.Step action target)))
    (rows : ∀ (vertex : Std.Usize) (source : Stage), vertex.val < V.val →
      stored.quiver.vertices.val[vertex.val]? = some source → source ≠ .done →
      MatchesOccurrence stored.quiver.arrows stored.slots vertex 0#usize vertex) :
    AdmissionWitness (model cycle leftSide) stored 2#usize := by
  constructor
  · exact length
  · intro index action actionRead
    obtain ⟨incidence, source, target, within, sourceBound, targetBound, incidenceRead,
      sourceRead, targetRead, slotRead, queried⟩ := reads index action actionRead
    refine ⟨incidence, source, target, 0#usize, within, sourceBound, targetBound,
      incidenceRead, sourceRead, targetRead, slotRead, queried, open_zero cycle leftSide source, ?_⟩
    intro other matched
    exact (unique_of_source_indices _ _ sourceIndices _ _ other matched).trans
      (sourceIndices index incidence incidenceRead)
  · intro _ source _ _
    exact row_ended cycle leftSide source
  · intro vertex source within sourceRead slot action target queried _
    obtain ⟨live, zero⟩ := enabled_zero cycle leftSide queried
    subst slot
    exact ⟨vertex, rows vertex source within sourceRead live,
      unique_of_source_indices _ _ sourceIndices _ _⟩

private theorem base_source_indices (cycle : Bool) (index : Std.Usize)
    (incidence : potentia.quiver.Incidence) (read : (arrows cycle).val[index.val]? = some incidence) :
    incidence.source = index := by
  have within : index.val < 2 := by
    simpa using (List.getElem?_eq_some_iff.mp read).1
  rcases two_indices index within with rfl | rfl
  · have same : (⟨0#usize, 1#usize⟩ : potentia.quiver.Incidence) = incidence := Option.some.inj read
    subst incidence
    rfl
  · have same : (⟨1#usize, if cycle then 0#usize else 2#usize⟩ : potentia.quiver.Incidence) = incidence :=
      Option.some.inj read
    subst incidence
    rfl

private theorem base_matching (cycle : Bool) (vertex : Std.Usize)
    (live : vertex = 0#usize ∨ vertex = 1#usize) :
    MatchesOccurrence (arrows cycle) slots vertex 0#usize vertex := by
  rcases live with rfl | rfl
  · exact ⟨⟨0#usize, 1#usize⟩, by decide, rfl, rfl, rfl⟩
  · exact ⟨⟨1#usize, if cycle then 0#usize else 2#usize⟩, by decide, rfl, rfl, rfl⟩

private theorem base_admitted (leftSide : Bool) : AdmissionWitness (model false leftSide) (view leftSide) 2#usize := by
  apply admitted_from_reads false leftSide (view leftSide) rfl (base_source_indices false)
  · intro index action read
    have within : index.val < 2 := by simpa using (List.getElem?_eq_some_iff.mp read).1
    rcases two_indices index within with rfl | rfl
    · have same : localEvent leftSide 0 = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 1#usize⟩, .start, .middle,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
    · have same : localEvent leftSide 1 = action := Option.some.inj read
      subst action
      exact ⟨⟨1#usize, 2#usize⟩, .middle, .done,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
  · intro vertex source bound read live
    rcases three_indices vertex bound with rfl | rfl | rfl
    · exact base_matching false _ (Or.inl rfl)
    · exact base_matching false _ (Or.inr rfl)
    · have same : Stage.done = source := Option.some.inj read
      exact False.elim (live same.symm)

private theorem admission_comparisons {V A : Std.Usize} (cycle leftSide : Bool)
    (stored : View Unit Stage Event Unit V A) : AdmissionComparisons (model cycle leftSide) stored := by
  intro arrow incidence target _ _
  simp [model, literalEq]

private theorem execution_comparisons {V A : Std.Usize} (cycle leftSide : Bool)
    (stored : View Unit Stage Event Unit V A) :
    ViewComparisons (model cycle leftSide) (literalEq Event) stored := by
  constructor
  · intro arrow incidence target _ _
    simp [model, literalEq]
  · intro arrow action _
    simp [literalEq]

private theorem constructed (leftSide : Bool) (AE : core.cmp.Eq Event) :
    kripke_quiver.ClosedView.new (model false leftSide) AE () states
      (arrows false) slots 2#usize = ok (.Ok (view leftSide)) :=
  view_new_complete_of_identity (model false leftSide) AE (view leftSide) 2#usize
    (base_admitted leftSide) (admission_comparisons false leftSide _) rfl

private theorem ne_sound (cycle leftSide : Bool) : NeAcceptSound (model cycle leftSide) := by
  intro x y accepted
  simpa [model, literalEq] using accepted

private theorem closed (cycle leftSide : Bool) :
    ∀ {first last event}, invariant first → (Kripke.enumerated (model cycle leftSide) ()).step first event last →
      invariant last := fun _ _ => trivial

private theorem legal_cases (cycle leftSide : Bool) {source target : Stage} {action : Event}
    (legal : (Kripke.enumerated (model cycle leftSide) ()).step source action target) :
    (source = .start ∧ action = localEvent leftSide 0 ∧ target = .middle) ∨
      (source = .middle ∧ action = localEvent leftSide 1 ∧ target = nextMiddle cycle) := by
  obtain ⟨slot, queried, _⟩ := legal
  have zero := (enabled_zero cycle leftSide queried).2
  subst slot
  cases source
  · have shape : localEvent leftSide 0 = action ∧ Stage.middle = target := by
      simpa [Kripke.Slot, model] using queried
    exact Or.inl ⟨rfl, shape.1.symm, shape.2.symm⟩
  · have shape : localEvent leftSide 1 = action ∧ nextMiddle cycle = target := by
      simpa [Kripke.Slot, model] using queried
    exact Or.inr ⟨rfl, shape.1.symm, shape.2.symm⟩
  · simp [Kripke.Slot, model] at queried

private theorem local_input (leftSide : Bool) (token : Nat) : input (localEvent leftSide token) = token := by
  cases leftSide <;> rfl

private theorem calibrated (cycle leftSide : Bool) :
    Evidence (Kripke.enumerated (model cycle leftSide) ()) (reference cycle leftSide)
      invariant id input observed := by
  refine ⟨?_, ?_, closed cycle leftSide⟩
  · intro first₁ last₁ first₂ last₂ event₁ event₂ _ _ _ legal₁ legal₂ sameKey
    rcases legal_cases cycle leftSide legal₁ with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases legal_cases cycle leftSide legal₂ with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · simp only [local_input] at sameKey
      cases sameKey
    · simp only [local_input] at sameKey
      cases sameKey
    · exact ⟨rfl, rfl⟩
  · intro state key admittedPair
    obtain ⟨source, event, target, initial, sameState, sameKey, legal⟩ := admittedPair
    refine ⟨source, event, target, initial, sameState, sameKey, legal, ?_⟩
    rw [← sameState]
    rcases legal_cases cycle leftSide legal with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, by cases leftSide <;> rfl, rfl⟩
    · exact Or.inr ⟨rfl, by cases leftSide <;> rfl, rfl⟩

private theorem compatible : CommunicationCompatible observed communicate referenceCommunication := by
  intro first second joint accepted
  cases first with
  | left leftToken =>
      cases second with
      | right rightToken =>
          cases leftToken with
          | zero =>
              cases rightToken with
              | zero =>
                  have same : Event.joint 7 = joint := Option.some.inj accepted
                  subst joint
                  rfl
              | succ _ => simp [communicate] at accepted
          | succ leftToken =>
              cases leftToken with
              | zero =>
                  cases rightToken with
                  | zero => simp [communicate] at accepted
                  | succ rightToken =>
                      cases rightToken with
                      | zero =>
                          have same : Event.joint 8 = joint := Option.some.inj accepted
                          subst joint
                          rfl
                      | succ _ => simp [communicate] at accepted
              | succ _ => simp [communicate] at accepted
      | left _ => simp [communicate] at accepted
      | joint _ => simp [communicate] at accepted
  | right _ => cases second <;> simp [communicate] at accepted
  | joint _ => cases second <;> simp [communicate] at accepted

private abbrev aliasStates : Array Stage 4#usize := Array.make 4#usize [.start, .middle, .middle, .done]
private abbrev aliasArrows : Array potentia.quiver.Incidence 3#usize :=
  Array.make 3#usize [⟨0#usize, 2#usize⟩, ⟨1#usize, 3#usize⟩, ⟨2#usize, 3#usize⟩]
private abbrev aliasSlots : Array Std.Usize 3#usize := Array.make 3#usize [0#usize, 0#usize, 0#usize]
private abbrev aliasView : View Unit Stage Event Unit 4#usize 3#usize :=
  ⟨(), ⟨aliasStates, aliasArrows, 0#u8⟩, aliasSlots, ⟨[.left 0, .left 1, .left 1], by scalar_tac⟩⟩

private theorem alias_source_indices (index : Std.Usize) (incidence : potentia.quiver.Incidence)
    (read : aliasArrows.val[index.val]? = some incidence) : incidence.source = index := by
  have within : index.val < 3 := by simpa using (List.getElem?_eq_some_iff.mp read).1
  rcases three_indices index within with rfl | rfl | rfl
  · have same : (⟨0#usize, 2#usize⟩ : potentia.quiver.Incidence) = incidence := Option.some.inj read
    subst incidence
    rfl
  · have same : (⟨1#usize, 3#usize⟩ : potentia.quiver.Incidence) = incidence := Option.some.inj read
    subst incidence
    rfl
  · have same : (⟨2#usize, 3#usize⟩ : potentia.quiver.Incidence) = incidence := Option.some.inj read
    subst incidence
    rfl

private theorem alias_matching (vertex : Std.Usize)
    (live : vertex = 0#usize ∨ vertex = 1#usize ∨ vertex = 2#usize) :
    MatchesOccurrence aliasArrows aliasSlots vertex 0#usize vertex := by
  rcases live with rfl | rfl | rfl
  · exact ⟨⟨0#usize, 2#usize⟩, by decide, rfl, rfl, rfl⟩
  · exact ⟨⟨1#usize, 3#usize⟩, by decide, rfl, rfl, rfl⟩
  · exact ⟨⟨2#usize, 3#usize⟩, by decide, rfl, rfl, rfl⟩

private theorem alias_admitted : AdmissionWitness (model false true) aliasView 2#usize := by
  apply admitted_from_reads false true aliasView rfl alias_source_indices
  · intro index action read
    have within : index.val < 3 := by simpa using (List.getElem?_eq_some_iff.mp read).1
    rcases three_indices index within with rfl | rfl | rfl
    · have same : Event.left 0 = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 2#usize⟩, .start, .middle,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
    · have same : Event.left 1 = action := Option.some.inj read
      subst action
      exact ⟨⟨1#usize, 3#usize⟩, .middle, .done,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
    · have same : Event.left 1 = action := Option.some.inj read
      subst action
      exact ⟨⟨2#usize, 3#usize⟩, .middle, .done,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
  · intro vertex source bound read live
    rcases four_indices vertex bound with rfl | rfl | rfl | rfl
    · exact alias_matching _ (Or.inl rfl)
    · exact alias_matching _ (Or.inr (Or.inl rfl))
    · exact alias_matching _ (Or.inr (Or.inr rfl))
    · have same : Stage.done = source := Option.some.inj read
      exact False.elim (live same.symm)

private theorem alias_constructed (AE : core.cmp.Eq Event) :
    kripke_quiver.ClosedView.new (model false true) AE () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) :=
  view_new_complete_of_identity (model false true) AE aliasView 2#usize
    alias_admitted (admission_comparisons false true _) rfl

private abbrev emptyWord : Slice Std.Usize := ⟨[], by simp⟩
private abbrev word0 : Slice Std.Usize := ⟨[0#usize], by scalar_tac⟩
private abbrev word01 : Slice Std.Usize := ⟨[0#usize, 1#usize], by scalar_tac⟩
private abbrev word02 : Slice Std.Usize := ⟨[0#usize, 2#usize], by scalar_tac⟩

private abbrev planned {VL AL VR AR : Std.Usize}
    (leftView : View Unit Stage Event Unit VL AL) (rightView : View Unit Stage Event Unit VR AR)
    (fuel leftSource rightSource : Std.Usize) :=
  RequiredJointWords.build leftView rightView id id input input communicate jointInput required
    fuel leftSource rightSource

private theorem alias_plan : planned aliasView (view false) 2#usize 0#usize 0#usize =
    some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) := rfl

private def stoppingEq (leftSide : Bool) (token : Nat) (answer : Result Bool) : core.cmp.Eq Event where
  partialEqInst := {
    eq := fun x y => if x = localEvent leftSide token ∧ y = localEvent leftSide token then answer
      else ok (decide (x = y)),
    ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private abbrev lateEq (leftSide : Bool) (answer : Result Bool) := stoppingEq leftSide 1 answer

private theorem prefix_comparisons {V A : Std.Usize} (leftSide : Bool) (answer : Result Bool)
    (stored : View Unit Stage Event Unit V A)
    (firstRead : stored.actions.val[0]? = some (localEvent leftSide 0)) :
    WordComparisons (model false leftSide) (lateEq leftSide answer) stored.quiver
      (alloc.vec.Vec.deref stored.actions) word0.val := by
  intro arrow member
  have zero : arrow = 0#usize := by simpa [word0] using member
  subst arrow
  constructor
  · intro incidence target _ _
    simp [model, literalEq]
  · intro action read
    have same : localEvent leftSide 0 = action := Option.some.inj (firstRead.symm.trans read)
    subst action
    cases leftSide <;> simp [lateEq, stoppingEq, localEvent]

private theorem base_rechecked (leftSide : Bool) (arrow : Std.Usize)
    (selected : arrow = 0#usize ∨ arrow = 1#usize) :
    Rechecked (model false leftSide) () (view leftSide).quiver slots
      (alloc.vec.Vec.deref (view leftSide).actions) arrow
      (localEvent leftSide arrow.val) := by
  rcases selected with rfl | rfl
  · exact ⟨⟨0#usize, 1#usize⟩, .start, .middle, 0#usize, localEvent leftSide 0,
      by decide, by decide, by decide, by change (0 : Nat) < 2; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨1#usize, 2#usize⟩, .middle, .done, 0#usize, localEvent leftSide 1,
      by decide, by decide, by decide, by change (1 : Nat) < 2; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem alias_rechecked_zero :
    Rechecked (model false true) () aliasView.quiver aliasSlots
      (alloc.vec.Vec.deref aliasView.actions) 0#usize (.left 0) := by
  exact ⟨⟨0#usize, 2#usize⟩, .start, .middle, 0#usize, .left 0,
    by decide, by decide, by decide, by change (0 : Nat) < 3; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem alias_rechecked_two :
    Rechecked (model false true) () aliasView.quiver aliasSlots
      (alloc.vec.Vec.deref aliasView.actions) 2#usize (.left 1) := by
  exact ⟨⟨2#usize, 3#usize⟩, .middle, .done, 0#usize, .left 1,
    by decide, by decide, by decide, by change (2 : Nat) < 3; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem two_word_capacity_refusal {V A : Std.Usize}
    (MI : kripke.Model Unit Stage Event Unit) (AE : core.cmp.Eq Event)
    (stored : View Unit Stage Event Unit V A) (word : Slice Std.Usize)
    (sourceWithin : ¬ (0#usize) ≥ V) (length : Slice.len word = 2#usize) :
    kripke_quiver.ClosedView.interpret_word 1#usize MI AE stored 0#usize word =
      ok (.Err (.Path (.Capacity 2#usize 1#usize))) := by
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    sourceWithin, length, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

private theorem right_full_returned :
    ∃ execution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize,
      kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (literalEq Event)
        (view false) 0#usize word01 = ok (.Ok execution) ∧
      WordWitness (model false false) (view false) 0#usize word01 execution ∧
      execution.path.target = 2#usize ∧ execution.actions.val = [.right 0, .right 1] := by
  have pairs : List.Forall₂ (Rechecked (model false false) () (view false).quiver slots
      (alloc.vec.Vec.deref (view false).actions)) word01.val [.right 0, .right 1] :=
    .cons (base_rechecked false 0#usize (Or.inl rfl))
      (.cons (base_rechecked false 1#usize (Or.inr rfl)) .nil)
  have comparisons : WordComparisons (model false false) (literalEq Event)
      (view false).quiver (alloc.vec.Vec.deref (view false).actions) word01.val := by
    intro arrow _
    exact ⟨(execution_comparisons false false (view false)).1 arrow,
      (execution_comparisons false false (view false)).2 arrow⟩
  exact interpret_word_complete (model false false) (literalEq Event) (view false)
    0#usize 2#usize word01 [.right 0, .right 1] (by decide) (by decide)
    (.cons ⟨by change (0 : Nat) < 2; omega, rfl, rfl⟩
      (.cons ⟨by change (1 : Nat) < 2; omega, rfl, rfl⟩ (.nil _))) pairs comparisons

/-- Full-word capacity checking refuses before either poisoned late action
comparison, retaining the complete planned word length. -/
theorem capacity_refusal_precedes_poisoned_recheck :
    kripke_quiver.ClosedView.new (model false true) (lateEq true (fail .panic)) () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) ∧
      kripke_quiver.ClosedView.new (model false false) (lateEq false div) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      RequiredJointInputs.check aliasView (view false) invariant invariant id id input input
        communicate jointInput required = true ∧
      planned aliasView (view false) 2#usize 0#usize 0#usize =
        some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      (lateEq true (fail .panic)).partialEqInst.eq (.left 1) (.left 1) = fail .panic ∧
      (lateEq false div).partialEqInst.eq (.right 1) (.right 1) = div ∧
      kripke_quiver.ClosedView.interpret_word 1#usize (model false true) (lateEq true (fail .panic))
        aliasView 0#usize word02 = ok (.Err (.Path (.Capacity 2#usize 1#usize))) ∧
      kripke_quiver.ClosedView.interpret_word 1#usize (model false false) (lateEq false div)
        (view false) 0#usize word01 = ok (.Err (.Path (.Capacity 2#usize 1#usize))) := by
  exact ⟨alias_constructed _, constructed false _, rfl, alias_plan, rfl, rfl,
    two_word_capacity_refusal _ _ aliasView word02 (by scalar_tac) rfl,
    two_word_capacity_refusal _ _ (view false) word01 (by scalar_tac) rfl⟩

private theorem first_word_actions {V A CAP : Std.Usize} (leftSide : Bool)
    (stored : View Unit Stage Event Unit V A)
    (firstRead : stored.actions.val[0]? = some (localEvent leftSide 0))
    (execution : Execution Unit Stage Event Unit V A CAP)
    (witness : WordWitness (model false leftSide) stored 0#usize word0 execution) :
    execution.actions.val = [localEvent leftSide 0] := by
  obtain ⟨action, tail, occurrence, rest, actionsShape⟩ :=
    List.forall₂_cons_left_iff.mp witness.actions
  have nil : tail = [] := List.forall₂_nil_left_iff.mp rest
  obtain ⟨_, _, _, _, cached, _, _, _, _, _, _, _, _, cacheRead, _, sameAction⟩ := occurrence
  subst cached
  have same : localEvent leftSide 0 = action := Option.some.inj (firstRead.symm.trans cacheRead)
  rw [nil, ← same] at actionsShape
  exact actionsShape

private abbrev referenceProduct :=
  sync (reference false true) (reference false false) referenceCommunication

private def LatePrefixReturns (AELeft AERight : core.cmp.Eq Event) : Prop :=
  ∃ (leftExecution : Execution Unit Stage Event Unit 4#usize 3#usize 2#usize)
    (rightExecution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize),
    planned aliasView (view false) 1#usize 0#usize 0#usize =
      some ((word0, 2#usize), (word0, 1#usize), [.joint 7]) ∧
    word0.val = word02.val.take 1 ∧ word0.val = word01.val.take 1 ∧
    kripke_quiver.ClosedView.interpret_word 2#usize (model false true) AELeft
      aliasView 0#usize word0 = ok (.Ok leftExecution) ∧
    WordWitness (model false true) aliasView 0#usize word0 leftExecution ∧
    leftExecution.actions.val = [.left 0] ∧ leftExecution.path.target = 2#usize ∧
    aliasView.quiver.vertices.val[leftExecution.path.target.val]? = some .middle ∧
    kripke_quiver.ClosedView.interpret_word 2#usize (model false false) AERight
      (view false) 0#usize word0 = ok (.Ok rightExecution) ∧
    WordWitness (model false false) (view false) 0#usize word0 rightExecution ∧
    rightExecution.actions.val = [.right 0] ∧ rightExecution.path.target = 1#usize ∧
    (view false).quiver.vertices.val[rightExecution.path.target.val]? = some .middle ∧
    RequiredJointWords.Trace aliasView (view false) id id input input communicate jointInput required
      1 0#usize 0#usize word0.val 2#usize word0.val 1#usize [.joint 7] ∧
    referenceProduct.Path [70] (.start, .start) (.middle, .middle) ∧
    pairedInvariant invariant invariant (.middle, .middle)

private abbrev calibratedAt (CAPL CAPR : Std.Usize) (AELeft AERight : core.cmp.Eq Event)
    (count : Std.Usize) :=
  RequiredJointWordStops.CalibratedPrefix (CAPL := CAPL) (CAPR := CAPR)
    aliasView (view false) id id input input communicate jointInput required
    (model false true) (model false false) AELeft AERight invariant invariant
    (reference false true) (reference false false) observed referenceCommunication
    count 0#usize 0#usize Stage.start Stage.start word02 word01 [.joint 7, .joint 8]

private theorem exact_late_prefix (AELeft AERight : core.cmp.Eq Event)
    (certified : calibratedAt 2#usize 2#usize AELeft AERight 1#usize) :
    LatePrefixReturns AELeft AERight := by
  obtain ⟨leftPrefix, leftMid, rightPrefix, rightMid, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, prefixBuilt,
    leftPrefixEq, rightPrefixEq, prefixTrace, leftReturned, leftWitness, _, leftEndpoint, leftFinalRead,
    rightReturned, rightWitness, _, rightEndpoint, rightFinalRead, _, _, _, referencePath, finalInvariant, _, _⟩ := certified
  have expected : planned aliasView (view false) 1#usize 0#usize 0#usize =
      some ((word0, 2#usize), (word0, 1#usize), [.joint 7]) := rfl
  have shape := Option.some.inj (expected.symm.trans prefixBuilt)
  simp only [Prod.mk.injEq] at shape
  rcases shape with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, _⟩
  have leftFinalEq : Stage.middle = leftFinal := Option.some.inj leftFinalRead
  have rightFinalEq : Stage.middle = rightFinal := Option.some.inj rightFinalRead
  subst leftFinal rightFinal
  have leftTargetRead : aliasView.quiver.vertices.val[leftExecution.path.target.val]? = some .middle := by
    rw [leftEndpoint]
    exact leftFinalRead
  have rightTargetRead : (view false).quiver.vertices.val[rightExecution.path.target.val]? = some .middle := by
    rw [rightEndpoint]
    exact rightFinalRead
  exact ⟨leftExecution, rightExecution, prefixBuilt, leftPrefixEq, rightPrefixEq,
    leftReturned, leftWitness, first_word_actions true aliasView rfl leftExecution leftWitness,
    leftEndpoint, leftTargetRead, rightReturned, rightWitness,
    first_word_actions false (view false) rfl rightExecution rightWitness,
    rightEndpoint, rightTargetRead, prefixTrace, by simpa [observed] using referencePath, finalInvariant⟩

private theorem left_late_stop (answer : Result Bool) (denied : answer ≠ ok true)
    (AERight : core.cmp.Eq Event)
    (rightComparisons : WordComparisons (model false false) AERight (view false).quiver
      (alloc.vec.Vec.deref (view false).actions) word0.val) :
    kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true answer)
      aliasView 0#usize word02 = actionComparisonStop (.Recheck (.ChangedOccurrence 2#usize)) answer denied ∧
      LatePrefixReturns (lateEq true answer) AERight := by
  have leftAdmitted := (view_new_success (model false true) (lateEq true answer) () aliasStates
    aliasArrows aliasSlots 2#usize (ne_sound false true) aliasView (alias_constructed _)).2.2.2.2
  have rightAdmitted := (view_new_success (model false false) AERight () states
    (arrows false) slots 2#usize (ne_sound false false) (view false) (constructed false _)).2.2.2.2
  have stopping : ActionComparisonAt (model false true) (lateEq true answer) () aliasView.quiver
      aliasSlots (alloc.vec.Vec.deref aliasView.actions) 2#usize answer :=
    ActionComparisonAt.of_rechecked (model false true) (lateEq true answer) () aliasView.quiver
      aliasSlots (alloc.vec.Vec.deref aliasView.actions) 2#usize (.left 1) answer alias_rechecked_two
      (by intro incidence target _ _; simp [model, literalEq]) rfl
  obtain ⟨stopped, certified⟩ := RequiredJointWordStops.built_left_action_stop_calibrates_prefix
    (CAPL := 2#usize) (CAPR := 2#usize)
    aliasView (view false) id id input input communicate jointInput required
    (model false true) (model false false) (lateEq true answer) AERight 2#usize 2#usize
    leftAdmitted rightAdmitted 2#usize 0#usize 0#usize Stage.start Stage.start rfl rfl
    word02 3#usize word01 2#usize [.joint 7, .joint 8] alias_plan 1#usize (by decide)
    (by decide) (by decide) (prefix_comparisons true answer aliasView rfl) rightComparisons
    2#usize rfl answer stopping denied invariant invariant trivial trivial
    (reference false true) (reference false false) observed (calibrated false true) (calibrated false false)
    referenceCommunication compatible
  exact ⟨stopped, exact_late_prefix _ _ certified⟩

private theorem right_late_stop (answer : Result Bool) (denied : answer ≠ ok true)
    (AELeft : core.cmp.Eq Event)
    (leftComparisons : WordComparisons (model false true) AELeft aliasView.quiver
      (alloc.vec.Vec.deref aliasView.actions) word0.val) :
    kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (lateEq false answer)
      (view false) 0#usize word01 = actionComparisonStop (.Recheck (.ChangedOccurrence 1#usize)) answer denied ∧
      LatePrefixReturns AELeft (lateEq false answer) := by
  have leftAdmitted := (view_new_success (model false true) AELeft () aliasStates
    aliasArrows aliasSlots 2#usize (ne_sound false true) aliasView (alias_constructed _)).2.2.2.2
  have rightAdmitted := (view_new_success (model false false) (lateEq false answer) () states
    (arrows false) slots 2#usize (ne_sound false false) (view false) (constructed false _)).2.2.2.2
  have stopping : ActionComparisonAt (model false false) (lateEq false answer) () (view false).quiver
      slots (alloc.vec.Vec.deref (view false).actions) 1#usize answer :=
    ActionComparisonAt.of_rechecked (model false false) (lateEq false answer) () (view false).quiver
      slots (alloc.vec.Vec.deref (view false).actions) 1#usize (.right 1) answer
      (base_rechecked false 1#usize (Or.inr rfl))
      (by intro incidence target _ _; simp [model, literalEq]) rfl
  obtain ⟨stopped, certified⟩ := RequiredJointWordStops.built_right_action_stop_calibrates_prefix
    (CAPL := 2#usize) (CAPR := 2#usize)
    aliasView (view false) id id input input communicate jointInput required
    (model false true) (model false false) AELeft (lateEq false answer) 2#usize 2#usize
    leftAdmitted rightAdmitted 2#usize 0#usize 0#usize Stage.start Stage.start rfl rfl
    word02 3#usize word01 2#usize [.joint 7, .joint 8] alias_plan 1#usize (by decide)
    (by decide) (by decide) leftComparisons (prefix_comparisons false answer (view false) rfl)
    1#usize rfl answer stopping denied invariant invariant trivial trivial
    (reference false true) (reference false false) observed (calibrated false true) (calibrated false false)
    referenceCommunication compatible
  exact ⟨stopped, exact_late_prefix _ _ certified⟩

private theorem literal_comparisons {V A : Std.Usize} (leftSide : Bool)
    (stored : View Unit Stage Event Unit V A) (word : List Std.Usize) :
    WordComparisons (model false leftSide) (literalEq Event) stored.quiver
      (alloc.vec.Vec.deref stored.actions) word := by
  intro arrow _
  exact ⟨(execution_comparisons false leftSide stored).1 arrow,
    (execution_comparisons false leftSide stored).2 arrow⟩

/-- Position one of the computed alias word stops at occurrence two. Both
standalone prefix returns retain their distinct numeric midpoint rows. -/
theorem late_alias_stop_reports_arrow_not_position :
    kripke_quiver.ClosedView.new (model false true) (lateEq true (ok false)) () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) ∧
      kripke_quiver.ClosedView.new (model false false) (literalEq Event) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      RequiredJointInputs.check aliasView (view false) invariant invariant id id input input
        communicate jointInput required = true ∧
      planned aliasView (view false) 2#usize 0#usize 0#usize =
        some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      word02.val[1]? = some 2#usize ∧ (2#usize) ≠ (1#usize) ∧
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
        aliasView 0#usize word02 = ok (.Err (.Recheck (.ChangedOccurrence 2#usize))) ∧
      LatePrefixReturns (lateEq true (ok false)) (literalEq Event) := by
  obtain ⟨stopped, prefixReturns⟩ := left_late_stop (ok false) (by intro impossible; cases impossible)
    (literalEq Event) (literal_comparisons false (view false) word0.val)
  exact ⟨alias_constructed _, constructed false _, rfl, alias_plan, rfl, by decide,
    by simpa only [actionComparisonStop] using stopped, prefixReturns⟩

/-- Normal false, outer failure and divergence stay distinct on either stopped
side, while both actual prefix calls and their calibrated joint prefix agree. -/
theorem late_false_fail_div_preserve_calibrated_common_prefix :
    (∀ answer : Result Bool,
      kripke_quiver.ClosedView.new (model false true) (lateEq true answer) () aliasStates
        aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) ∧
      kripke_quiver.ClosedView.new (model false false) (lateEq false answer) () states
        (arrows false) slots 2#usize = ok (.Ok (view false))) ∧
      RequiredJointInputs.check aliasView (view false) invariant invariant id id input input
        communicate jointInput required = true ∧
      planned aliasView (view false) 2#usize 0#usize 0#usize =
        some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      (kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
        aliasView 0#usize word02 = ok (.Err (.Recheck (.ChangedOccurrence 2#usize))) ∧
       kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (lateEq false (ok false))
        (view false) 0#usize word01 = ok (.Err (.Recheck (.ChangedOccurrence 1#usize))) ∧
       LatePrefixReturns (lateEq true (ok false)) (lateEq false (ok false))) ∧
      (kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (fail .panic))
        aliasView 0#usize word02 = fail .panic ∧
       kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (lateEq false (fail .panic))
        (view false) 0#usize word01 = fail .panic ∧
       LatePrefixReturns (lateEq true (fail .panic)) (lateEq false (fail .panic))) ∧
      (kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true div)
        aliasView 0#usize word02 = div ∧
       kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (lateEq false div)
        (view false) 0#usize word01 = div ∧
       LatePrefixReturns (lateEq true div) (lateEq false div)) := by
  have channels (answer : Result Bool) (denied : answer ≠ ok true) :
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true answer)
        aliasView 0#usize word02 = actionComparisonStop (.Recheck (.ChangedOccurrence 2#usize)) answer denied ∧
      kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (lateEq false answer)
        (view false) 0#usize word01 = actionComparisonStop (.Recheck (.ChangedOccurrence 1#usize)) answer denied ∧
      LatePrefixReturns (lateEq true answer) (lateEq false answer) := by
    obtain ⟨leftStopped, prefixReturns⟩ := left_late_stop answer denied (lateEq false answer)
      (prefix_comparisons false answer (view false) rfl)
    obtain ⟨rightStopped, _⟩ := right_late_stop answer denied (lateEq true answer)
      (prefix_comparisons true answer aliasView rfl)
    exact ⟨leftStopped, rightStopped, prefixReturns⟩
  refine ⟨fun answer => ⟨alias_constructed _, constructed false _⟩, rfl, alias_plan, ?_, ?_, ?_⟩
  · simpa only [actionComparisonStop] using
      channels (ok false) (by intro impossible; cases impossible)
  · simpa only [actionComparisonStop] using
      channels (fail .panic) (by intro impossible; cases impossible)
  · simpa only [actionComparisonStop] using
      channels div (by intro impossible; cases impossible)

private abbrev concreteProduct :=
  sync (Kripke.enumerated (model false true) ()) (Kripke.enumerated (model false false) ()) communicate

private theorem planned_full_paths :
    concreteProduct.Path [.joint 7, .joint 8] (.start, .start) (.done, .done) ∧
      referenceProduct.Path [70, 80] (.start, .start) (.done, .done) := by
  have leftAdmitted := (view_new_success (model false true) (literalEq Event) () aliasStates
    aliasArrows aliasSlots 2#usize (ne_sound false true) aliasView (alias_constructed _)).2.2.2.2
  have rightAdmitted := (view_new_success (model false false) (literalEq Event) () states
    (arrows false) slots 2#usize (ne_sound false false) (view false) (constructed false _)).2.2.2.2
  have certified := RequiredJointWordStops.built_prefix_calibrates
    (CAPL := 2#usize) (CAPR := 2#usize)
    aliasView (view false) id id input input communicate jointInput required
    (model false true) (model false false) (literalEq Event) (literalEq Event) 2#usize 2#usize
    leftAdmitted rightAdmitted 2#usize 0#usize 0#usize Stage.start Stage.start rfl rfl
    word02 3#usize word01 2#usize [.joint 7, .joint 8] alias_plan 2#usize (by decide)
    (by decide) (by decide) (literal_comparisons true aliasView word02.val)
    (literal_comparisons false (view false) word01.val) invariant invariant trivial trivial
    (reference false true) (reference false false) observed (calibrated false true) (calibrated false false)
    referenceCommunication compatible
  obtain ⟨leftPrefix, leftMid, rightPrefix, rightMid, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, prefixBuilt, _, _, _, _, _, _, _, leftFinalRead,
    _, _, _, _, rightFinalRead, _, _, concretePath, referencePath, _, _, _⟩ := certified
  have shape := Option.some.inj (alias_plan.symm.trans prefixBuilt)
  simp only [Prod.mk.injEq] at shape
  rcases shape with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, _⟩
  have leftFinalEq : Stage.done = leftFinal := Option.some.inj leftFinalRead
  have rightFinalEq : Stage.done = rightFinal := Option.some.inj rightFinalRead
  subst leftFinal rightFinal
  exact ⟨concretePath, by simpa [observed] using referencePath⟩

/-- A full return on one component coexists with the other's exact stop. There
is no pair of successful full returns; the planned domain and reference paths
remain legal. These equations supply no native commit, rollback or refusal event. -/
theorem asymmetric_full_returns_do_not_establish_joint_commit :
    kripke_quiver.ClosedView.new (model false true) (lateEq true (ok false)) () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) ∧
      kripke_quiver.ClosedView.new (model false false) (literalEq Event) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      RequiredJointInputs.check aliasView (view false) invariant invariant id id input input
        communicate jointInput required = true ∧
      planned aliasView (view false) 2#usize 0#usize 0#usize =
        some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
        aliasView 0#usize word02 = ok (.Err (.Recheck (.ChangedOccurrence 2#usize))) ∧
      (∃ execution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize,
        kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (literalEq Event)
          (view false) 0#usize word01 = ok (.Ok execution) ∧
        WordWitness (model false false) (view false) 0#usize word01 execution ∧
        execution.actions.val = [.right 0, .right 1] ∧ execution.path.target = 2#usize ∧
        (view false).quiver.vertices.val[execution.path.target.val]? = some .done) ∧
      (¬ ∃ execution : Execution Unit Stage Event Unit 4#usize 3#usize 2#usize,
        kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
          aliasView 0#usize word02 = ok (.Ok execution)) ∧
      (¬ ∃ (leftExecution : Execution Unit Stage Event Unit 4#usize 3#usize 2#usize)
        (rightExecution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize),
        kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
          aliasView 0#usize word02 = ok (.Ok leftExecution) ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (literalEq Event)
          (view false) 0#usize word01 = ok (.Ok rightExecution)) ∧
      LatePrefixReturns (lateEq true (ok false)) (literalEq Event) ∧
      concreteProduct.Path [.joint 7, .joint 8] (.start, .start) (.done, .done) ∧
      referenceProduct.Path [70, 80] (.start, .start) (.done, .done) := by
  obtain ⟨stopped, prefixReturns⟩ := left_late_stop (ok false) (by intro impossible; cases impossible)
    (literalEq Event) (literal_comparisons false (view false) word0.val)
  have stoppedEq : kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
      aliasView 0#usize word02 = ok (.Err (.Recheck (.ChangedOccurrence 2#usize))) := by
    simpa only [actionComparisonStop] using stopped
  have noLeft : ¬ ∃ execution : Execution Unit Stage Event Unit 4#usize 3#usize 2#usize,
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (lateEq true (ok false))
        aliasView 0#usize word02 = ok (.Ok execution) := by
    rintro ⟨execution, returned⟩
    rw [stoppedEq] at returned
    cases returned
  obtain ⟨rightExecution, rightReturned, rightWitness, rightTarget, rightActions⟩ := right_full_returned
  have rightTargetRead : (view false).quiver.vertices.val[rightExecution.path.target.val]? = some .done := by
    rw [rightTarget]
    rfl
  exact ⟨alias_constructed _, constructed false _, rfl, alias_plan, stoppedEq,
    ⟨rightExecution, rightReturned, rightWitness, rightActions, rightTarget, rightTargetRead⟩, noLeft,
    fun ⟨leftExecution, _, leftReturned, _⟩ => noLeft ⟨leftExecution, leftReturned⟩,
    prefixReturns, planned_full_paths⟩

/-- A stop at the first occurrence has empty standalone prefix returns. The
other side executes that empty word at capacity zero despite a poisoned comparator. -/
theorem zero_prefix_stop_retains_empty_calibrated_returns :
    kripke_quiver.ClosedView.new (model false true) (stoppingEq true 0 (ok false)) () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) ∧
      kripke_quiver.ClosedView.new (model false false) (stoppingEq false 0 div) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      RequiredJointInputs.check aliasView (view false) invariant invariant id id input input
        communicate jointInput required = true ∧
      planned aliasView (view false) 2#usize 0#usize 0#usize =
        some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      (stoppingEq false 0 div).partialEqInst.eq (.right 0) (.right 0) = div ∧
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (stoppingEq true 0 (ok false))
        aliasView 0#usize word02 = ok (.Err (.Recheck (.ChangedOccurrence 0#usize))) ∧
      ∃ (leftExecution : Execution Unit Stage Event Unit 4#usize 3#usize 2#usize)
        (rightExecution : Execution Unit Stage Event Unit 3#usize 2#usize 0#usize),
        planned aliasView (view false) 0#usize 0#usize 0#usize =
          some ((emptyWord, 0#usize), (emptyWord, 0#usize), []) ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (stoppingEq true 0 (ok false))
          aliasView 0#usize emptyWord = ok (.Ok leftExecution) ∧
        WordWitness (model false true) aliasView 0#usize emptyWord leftExecution ∧
        leftExecution.path.target = 0#usize ∧ leftExecution.actions.val = [] ∧
        kripke_quiver.ClosedView.interpret_word 0#usize (model false false) (stoppingEq false 0 div)
          (view false) 0#usize emptyWord = ok (.Ok rightExecution) ∧
        WordWitness (model false false) (view false) 0#usize emptyWord rightExecution ∧
        rightExecution.path.target = 0#usize ∧ rightExecution.actions.val = [] ∧
        referenceProduct.Path [] (.start, .start) (.start, .start) ∧
        pairedInvariant invariant invariant (.start, .start) := by
  have leftAdmitted := (view_new_success (model false true) (stoppingEq true 0 (ok false)) () aliasStates
    aliasArrows aliasSlots 2#usize (ne_sound false true) aliasView (alias_constructed _)).2.2.2.2
  have rightAdmitted := (view_new_success (model false false) (stoppingEq false 0 div) () states
    (arrows false) slots 2#usize (ne_sound false false) (view false) (constructed false _)).2.2.2.2
  have stopping : ActionComparisonAt (model false true) (stoppingEq true 0 (ok false)) () aliasView.quiver
      aliasSlots (alloc.vec.Vec.deref aliasView.actions) 0#usize (ok false) :=
    ActionComparisonAt.of_rechecked (model false true) (stoppingEq true 0 (ok false)) () aliasView.quiver
      aliasSlots (alloc.vec.Vec.deref aliasView.actions) 0#usize (.left 0) (ok false) alias_rechecked_zero
      (by intro incidence target _ _; simp [model, literalEq]) rfl
  obtain ⟨stopped, certified⟩ := RequiredJointWordStops.built_left_action_stop_calibrates_prefix
    (CAPL := 2#usize) (CAPR := 0#usize)
    aliasView (view false) id id input input communicate jointInput required
    (model false true) (model false false) (stoppingEq true 0 (ok false)) (stoppingEq false 0 div)
    2#usize 2#usize leftAdmitted rightAdmitted 2#usize 0#usize 0#usize Stage.start Stage.start rfl rfl
    word02 3#usize word01 2#usize [.joint 7, .joint 8] alias_plan 0#usize (by decide)
    (by decide) (by decide) (by intro arrow member; simp at member) (by intro arrow member; simp at member)
    0#usize rfl (ok false) stopping (by intro impossible; cases impossible)
    invariant invariant trivial trivial (reference false true) (reference false false) observed
    (calibrated false true) (calibrated false false) referenceCommunication compatible
  obtain ⟨leftPrefix, leftMid, rightPrefix, rightMid, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, prefixBuilt, _, _, _, leftReturned, leftWitness, _,
    leftEndpoint, leftFinalRead, rightReturned, rightWitness, _, rightEndpoint, rightFinalRead,
    _, _, _, referencePath, finalInvariant, _, _⟩ := certified
  have expected : planned aliasView (view false) 0#usize 0#usize 0#usize =
      some ((emptyWord, 0#usize), (emptyWord, 0#usize), []) := rfl
  have shape := Option.some.inj (expected.symm.trans prefixBuilt)
  simp only [Prod.mk.injEq] at shape
  rcases shape with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, _⟩
  have leftFinalEq : Stage.start = leftFinal := Option.some.inj leftFinalRead
  have rightFinalEq : Stage.start = rightFinal := Option.some.inj rightFinalRead
  subst leftFinal rightFinal
  exact ⟨alias_constructed _, constructed false _, rfl, alias_plan, rfl,
    by simpa only [actionComparisonStop] using stopped,
    ⟨leftExecution, rightExecution, prefixBuilt, leftReturned, leftWitness, leftEndpoint,
      List.forall₂_nil_left_iff.mp leftWitness.actions, rightReturned, rightWitness, rightEndpoint,
      List.forall₂_nil_left_iff.mp rightWitness.actions, referencePath, finalInvariant⟩⟩

end Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.late_alias_stop_reports_arrow_not_position' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.late_alias_stop_reports_arrow_not_position

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.late_false_fail_div_preserve_calibrated_common_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.late_false_fail_div_preserve_calibrated_common_prefix

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.capacity_refusal_precedes_poisoned_recheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.capacity_refusal_precedes_poisoned_recheck

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.asymmetric_full_returns_do_not_establish_joint_commit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.asymmetric_full_returns_do_not_establish_joint_commit

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.zero_prefix_stop_retains_empty_calibrated_returns' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordStopsExamples.zero_prefix_stop_retains_empty_calibrated_returns
