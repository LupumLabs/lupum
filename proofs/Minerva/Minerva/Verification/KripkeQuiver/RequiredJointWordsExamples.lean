import Minerva.Verification.KripkeQuiver.RequiredJointWords
import Minerva.Verification.KripkeQuiver.AdmissionCompletion

/-! Changing-state policies compute paired occurrence words on actual admitted
snapshots. Fuel and policy stops remain separate from terminality; planned words
retain generated capacity and comparison refusals. -/

namespace Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples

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
private def earlyStop : (Stage × Stage) → List (Nat × Nat × Nat)
  | (.start, .start) => [(0, 0, 7)]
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
private abbrev cycleStates : Array Stage 2#usize := Array.make 2#usize [.start, .middle]
private abbrev arrows (cycle : Bool) : Array potentia.quiver.Incidence 2#usize :=
  Array.make 2#usize [⟨0#usize, 1#usize⟩, ⟨1#usize, if cycle then 0#usize else 2#usize⟩]
private abbrev slots : Array Std.Usize 2#usize := Array.make 2#usize [0#usize, 0#usize]
private abbrev cache (leftSide : Bool) : alloc.vec.Vec Event :=
  ⟨[localEvent leftSide 0, localEvent leftSide 1], by scalar_tac⟩
private abbrev storedView {V : Std.Usize} (labels : Array Stage V) (cycle leftSide : Bool) :
    View Unit Stage Event Unit V 2#usize :=
  ⟨(), ⟨labels, arrows cycle, 0#u8⟩, slots, cache leftSide⟩
private abbrev view (leftSide : Bool) := storedView states false leftSide
private abbrev cycleView (leftSide : Bool) := storedView cycleStates true leftSide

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

private theorem cycle_admitted (leftSide : Bool) : AdmissionWitness (model true leftSide) (cycleView leftSide) 2#usize := by
  apply admitted_from_reads true leftSide (cycleView leftSide) rfl (base_source_indices true)
  · intro index action read
    have within : index.val < 2 := by simpa using (List.getElem?_eq_some_iff.mp read).1
    rcases two_indices index within with rfl | rfl
    · have same : localEvent leftSide 0 = action := Option.some.inj read
      subst action
      exact ⟨⟨0#usize, 1#usize⟩, .start, .middle,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
    · have same : localEvent leftSide 1 = action := Option.some.inj read
      subst action
      exact ⟨⟨1#usize, 0#usize⟩, .middle, .start,
        by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩
  · intro vertex source bound _ _
    exact base_matching true vertex (two_indices vertex bound)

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

private theorem constructed (leftSide : Bool) :
    kripke_quiver.ClosedView.new (model false leftSide) (literalEq Event) () states
      (arrows false) slots 2#usize = ok (.Ok (view leftSide)) :=
  view_new_complete_of_identity (model false leftSide) (literalEq Event) (view leftSide) 2#usize
    (base_admitted leftSide) (admission_comparisons false leftSide _) rfl

private theorem cycle_constructed (leftSide : Bool) :
    kripke_quiver.ClosedView.new (model true leftSide) (literalEq Event) () cycleStates
      (arrows true) slots 2#usize = ok (.Ok (cycleView leftSide)) :=
  view_new_complete_of_identity (model true leftSide) (literalEq Event) (cycleView leftSide) 2#usize
    (cycle_admitted leftSide) (admission_comparisons true leftSide _) rfl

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

private theorem alias_constructed :
    kripke_quiver.ClosedView.new (model false true) (literalEq Event) () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) :=
  view_new_complete_of_identity (model false true) (literalEq Event) aliasView 2#usize
    alias_admitted (admission_comparisons false true _) rfl

private abbrev emptyWord : Slice Std.Usize := ⟨[], by simp⟩
private abbrev word0 : Slice Std.Usize := ⟨[0#usize], by scalar_tac⟩
private abbrev word01 : Slice Std.Usize := ⟨[0#usize, 1#usize], by scalar_tac⟩
private abbrev word02 : Slice Std.Usize := ⟨[0#usize, 2#usize], by scalar_tac⟩
private abbrev word010 : Slice Std.Usize := ⟨[0#usize, 1#usize, 0#usize], by scalar_tac⟩

private theorem count_step (count nextCount : Std.Usize)
    (value : nextCount.val = count.val + 1) : count + 1#usize = ok nextCount := by
  obtain ⟨result, returned, resultValue⟩ := spec_imp_exists
    (Std.Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
  have same : result = nextCount := by scalar_tac
  simpa only [same] using returned

private theorem word01_next_zero :
    core.slice.iter.IteratorSliceIter.next (⟨word01, 0⟩ : core.slice.iter.Iter Std.Usize) =
      ok (some 0#usize, ⟨word01, 1⟩) := rfl

private theorem word01_next_one :
    core.slice.iter.IteratorSliceIter.next (⟨word01, 1⟩ : core.slice.iter.Iter Std.Usize) =
      ok (some 1#usize, ⟨word01, 2⟩) := rfl

private theorem substituted_alias_word_refuses :
    kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (literalEq Event)
      aliasView 0#usize word01 = ok (.Err (.Path (.Disconnected 1#usize 2#usize 1#usize))) := by
  let initial : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize) :=
    ⟨⟨word01, 0⟩, 0#usize⟩
  let advanced : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize) :=
    ⟨⟨word01, 1⟩, 1#usize⟩
  let indices := Array.repeat 2#usize 0#usize
  have firstNext : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) initial =
      ok (some (0#usize, 0#usize), advanced) := by
    simp [initial, advanced, core.iter.adapters.enumerate.IteratorEnumerate.next,
      word01_next_zero, count_step 0#usize 1#usize rfl]
  have secondNext : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter Std.Usize) advanced =
      ok (some (1#usize, 1#usize), ⟨⟨word01, 2⟩, 2#usize⟩) := by
    simp [advanced, core.iter.adapters.enumerate.IteratorEnumerate.next,
      word01_next_one, count_step 1#usize 2#usize rfl]
  let body := fun state :
      core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize) × Array Std.Usize 2#usize × Std.Usize =>
    potentia.path.Path.admit_word_loop.body aliasArrows state.1 state.2.1 state.2.2
  have first : body (initial, indices, 0#usize) = ok (.cont (advanced, indices, 2#usize)) := by
    dsimp only [body]
    unfold potentia.path.Path.admit_word_loop.body
    rw [firstNext]
    simp [lift, bind_tc_ok, Array.to_slice, aliasArrows, Array.make,
      core.slice.Slice.get, core.slice.index.Usize.get, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, potentia.quiver.Incidence.impl.source,
      potentia.quiver.Incidence.impl.target, indices, Array.repeat, Array.update]
  have second : body (advanced, indices, 2#usize) =
      ok (.done (.Err (.Disconnected 1#usize 2#usize 1#usize))) := by
    dsimp only [body]
    unfold potentia.path.Path.admit_word_loop.body
    rw [secondNext]
    simp [lift, bind_tc_ok, Array.to_slice, aliasArrows, Array.make,
      core.slice.Slice.get, core.slice.index.Usize.get, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, potentia.quiver.Incidence.impl.source]
  have rejected : potentia.path.Path.admit_word Stage 4#usize 2#usize aliasArrows 0#usize word01 =
      ok (.Err (.Disconnected 1#usize 2#usize 1#usize)) := by
    unfold potentia.path.Path.admit_word potentia.path.Path.admit_word_loop
    simp only [core.slice.Slice.iter, bind_tc_ok,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    change loop body (initial, indices, 0#usize) = _
    rw [loop.eq_1, first]
    change loop body (advanced, indices, 2#usize) = _
    rw [loop.eq_1, second]
  have sourceWithin : ¬ (0#usize) ≥ (4#usize) := by scalar_tac
  have capacityWithin : ¬ Slice.len word01 > (2#usize) := by scalar_tac
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, sourceWithin,
    potentia.path.Path.check_capacity, capacityWithin, potentia.quiver.Quiv.incidences, rejected,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

private def lateEq (leftSide : Bool) (answer : Result Bool) : core.cmp.Eq Event where
  partialEqInst := {
    eq := fun x y => if x = localEvent leftSide 1 ∧ y = localEvent leftSide 1 then answer
      else ok (decide (x = y)),
    ne := fun x y => ok (decide (x ≠ y)) }
  assert_fields_are_eq _ := div

private theorem prefix_returned (leftSide : Bool) (answer : Result Bool) :
    ∃ execution : Execution Unit Stage Event Unit 3#usize 2#usize 1#usize,
      kripke_quiver.ClosedView.interpret_word 1#usize (model false leftSide) (lateEq leftSide answer)
        (view leftSide) 0#usize word0 = ok (.Ok execution) ∧
      WordWitness (model false leftSide) (view leftSide) 0#usize word0 execution ∧
      execution.path.target = 1#usize ∧ execution.actions.val = [localEvent leftSide 0] := by
  have pairs : List.Forall₂ (Rechecked (model false leftSide) () (view leftSide).quiver slots
      (alloc.vec.Vec.deref (view leftSide).actions)) word0.val [localEvent leftSide 0] := by
    refine .cons ?_ .nil
    exact ⟨⟨0#usize, 1#usize⟩, .start, .middle, 0#usize, localEvent leftSide 0,
      by decide, by decide, by decide, by change (0 : Nat) < 2; omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have comparisons : WordComparisons (model false leftSide) (lateEq leftSide answer)
      (view leftSide).quiver (alloc.vec.Vec.deref (view leftSide).actions) word0.val := by
    intro arrow member
    have zero : arrow = 0#usize := by simpa [word0] using member
    subst arrow
    constructor
    · intro incidence target _ _
      simp [model, literalEq]
    · intro action read
      have same : localEvent leftSide 0 = action := Option.some.inj read
      subst action
      cases leftSide <;> simp [lateEq, localEvent]
  exact interpret_word_complete (model false leftSide) (lateEq leftSide answer) (view leftSide)
    0#usize 1#usize word0 [localEvent leftSide 0] (by decide) (by decide)
    (.cons ⟨by change (0 : Nat) < 2; omega, rfl, rfl⟩ (.nil _)) pairs comparisons

private theorem late_recheck (leftSide : Bool) (answer : Result Bool) (denied : answer ≠ ok true) :
    kripke_quiver.ClosedView.recheck_actions (model false leftSide) (lateEq leftSide answer) ()
      (view leftSide).quiver slots (alloc.vec.Vec.deref (view leftSide).actions) word01 =
      match answer with
      | ok _ => ok (.Err (.ChangedOccurrence 1#usize))
      | fail error => fail error
      | div => div := by
  let initial := alloc.vec.Vec.with_capacity Event 2#usize
  have pushBound : initial.val.length < Usize.max := by simp [initial, alloc.vec.Vec.with_capacity]; scalar_tac
  obtain ⟨nextActions, pushed, _⟩ := spec_imp_exists
    (alloc.vec.Vec.push_spec initial (localEvent leftSide 0) pushBound)
  let body := fun state : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Event =>
    kripke_quiver.ClosedView.recheck_actions_loop.body (model false leftSide) (lateEq leftSide answer) ()
      (view leftSide).quiver slots (alloc.vec.Vec.deref (view leftSide).actions) state.1 state.2
  have first : body (⟨word01, 0⟩, initial) = ok (.cont (⟨word01, 1⟩, nextActions)) := by
    dsimp only [body]
    unfold kripke_quiver.ClosedView.recheck_actions_loop.body
    rw [word01_next_zero]
    cases leftSide <;> simp [localEvent] at pushed <;>
      simp [potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
        potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
        Array.index_usize, Slice.index_usize, Array.make, alloc.vec.Vec.deref,
        model, literalEq, lateEq, localEvent, pushed]
  have second : body (⟨word01, 1⟩, nextActions) =
      match answer with
      | ok _ => ok (.done (.Err (.ChangedOccurrence 1#usize)))
      | fail error => fail error
      | div => div := by
    dsimp only [body]
    unfold kripke_quiver.ClosedView.recheck_actions_loop.body
    rw [word01_next_one]
    cases answer with
    | ok accepted =>
        cases accepted with
        | true => exact False.elim (denied rfl)
        | false =>
            cases leftSide <;>
              simp [potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
                potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
                Array.index_usize, Slice.index_usize, Array.make, alloc.vec.Vec.deref,
                model, literalEq, lateEq, localEvent, nextMiddle]
    | fail error =>
        cases leftSide <;>
          simp [potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
            potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
            Array.index_usize, Slice.index_usize, Array.make, alloc.vec.Vec.deref,
            model, literalEq, lateEq, localEvent, nextMiddle]
    | div =>
        cases leftSide <;>
          simp [potentia.quiver.Quiv.incidences, potentia.quiver.Quiv.labels,
            potentia.quiver.Incidence.impl.source, potentia.quiver.Incidence.impl.target,
            Array.index_usize, Slice.index_usize, Array.make, alloc.vec.Vec.deref,
            model, literalEq, lateEq, localEvent, nextMiddle]
  unfold kripke_quiver.ClosedView.recheck_actions kripke_quiver.ClosedView.recheck_actions_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_tc_ok]
  change loop body (⟨word01, 0⟩, initial) = _
  rw [loop.eq_1, first]
  change loop body (⟨word01, 1⟩, nextActions) = _
  rw [loop.eq_1, second]
  cases answer with
  | ok accepted => cases accepted <;> simp_all
  | fail _ => rfl
  | div => rfl

private theorem late_interpreter (leftSide : Bool) (answer : Result Bool) (denied : answer ≠ ok true) :
    kripke_quiver.ClosedView.interpret_word 2#usize (model false leftSide) (lateEq leftSide answer)
      (view leftSide) 0#usize word01 =
      match answer with
      | ok _ => ok (.Err (.Recheck (.ChangedOccurrence 1#usize)))
      | fail error => fail error
      | div => div := by
  have path : (incidenceSystem (view leftSide).quiver.arrows.val).Path word01.val 0#usize 2#usize :=
    .cons ⟨by change (0 : Nat) < 2; omega, rfl, rfl⟩
      (.cons ⟨by change (1 : Nat) < 2; omega, rfl, rfl⟩ (.nil _))
  obtain ⟨returned, pathReturned, _, _, _, _, _, _, indices⟩ := path_new_complete
    2#usize (view leftSide).quiver 0#usize 2#usize word01 (by decide) (by decide) path
  simp only [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, pathReturned, indices, bind_tc_ok]
  rw [late_recheck leftSide answer denied]
  cases answer with
  | ok accepted => cases accepted <;> simp_all
  | fail _ => rfl
  | div => rfl

private abbrev planned {VL AL VR AR : Std.Usize}
    (left : View Unit Stage Event Unit VL AL) (right : View Unit Stage Event Unit VR AR)
    (policy : (Stage × Stage) → List (Nat × Nat × Nat)) (fuel leftSource rightSource : Std.Usize) :=
  RequiredJointWords.build left right id id input input communicate jointInput policy fuel leftSource rightSource

private abbrev demanded {VL AL VR AR : Std.Usize}
    (left : View Unit Stage Event Unit VL AL) (right : View Unit Stage Event Unit VR AR)
    (policy : (Stage × Stage) → List (Nat × Nat × Nat)) :=
  RequiredJointInputs.check left right invariant invariant id id input input communicate jointInput policy

private theorem base_plan :
    planned (view true) (view false) required 2#usize 0#usize 0#usize =
      some ((word01, 2#usize), (word01, 2#usize), [.joint 7, .joint 8]) := rfl

private theorem empty_returned (leftSide : Bool) :
    ∃ execution : Execution Unit Stage Event Unit 3#usize 2#usize 0#usize,
      kripke_quiver.ClosedView.interpret_word 0#usize (model false leftSide) (lateEq leftSide (fail .panic))
        (view leftSide) 0#usize emptyWord = ok (.Ok execution) ∧
      WordWitness (model false leftSide) (view leftSide) 0#usize emptyWord execution ∧
      execution.path.target = 0#usize ∧ execution.actions.val = [] := by
  exact interpret_word_complete (model false leftSide) (lateEq leftSide (fail .panic)) (view leftSide)
    0#usize 0#usize emptyWord [] (by decide) (by decide) (.nil _) .nil
    (by intro _ impossible; cases impossible)

/-- Both intermediate aliases are actually admitted. The producer advances to
numeric row two and retains its own occurrence; substituting row one disconnects. -/
theorem admitted_intermediate_alias_keeps_exact_numeric_chain :
    kripke_quiver.ClosedView.new (model false true) (literalEq Event) () aliasStates
      aliasArrows aliasSlots 2#usize = ok (.Ok aliasView) ∧
      kripke_quiver.ClosedView.new (model false false) (literalEq Event) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      demanded aliasView (view false) required = true ∧
      aliasView.quiver.vertices.val[1]? = some .middle ∧
      aliasView.quiver.vertices.val[2]? = some .middle ∧
      planned aliasView (view false) required 2#usize 0#usize 0#usize =
        some ((word02, 3#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (literalEq Event)
        aliasView 0#usize word01 = ok (.Err (.Path (.Disconnected 1#usize 2#usize 1#usize))) :=
  ⟨alias_constructed, constructed false, rfl, rfl, rfl, rfl, substituted_alias_word_refuses⟩

/-- Valid zero-fuel plans retain their current rows and execute empty words at
capacity zero. Either invalid source is still refused before the fuel stop. -/
theorem zero_fuel_reads_sources_and_zero_capacity_executes :
    kripke_quiver.ClosedView.new (model false true) (literalEq Event) () states
      (arrows false) slots 2#usize = ok (.Ok (view true)) ∧
      kripke_quiver.ClosedView.new (model false false) (literalEq Event) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      planned (view true) (view false) required 0#usize 0#usize 0#usize =
        some ((emptyWord, 0#usize), (emptyWord, 0#usize), []) ∧
      planned (view true) (view false) required 0#usize 3#usize 0#usize = none ∧
      planned (view true) (view false) required 0#usize 0#usize 3#usize = none ∧
      ∀ leftSide : Bool, ∃ execution : Execution Unit Stage Event Unit 3#usize 2#usize 0#usize,
        kripke_quiver.ClosedView.interpret_word 0#usize (model false leftSide) (lateEq leftSide (fail .panic))
          (view leftSide) 0#usize emptyWord = ok (.Ok execution) ∧
        WordWitness (model false leftSide) (view leftSide) 0#usize emptyWord execution ∧
        execution.path.target = 0#usize ∧ execution.actions.val = [] :=
  ⟨constructed true, constructed false, rfl, rfl, rfl, empty_returned⟩

/-- Empty policy stops at the changing intermediate state, which still admits
another concrete joint step and is nonterminal on both components. -/
theorem empty_policy_stops_without_terminal_completion :
    demanded (view true) (view false) earlyStop = true ∧
      planned (view true) (view false) earlyStop 3#usize 0#usize 0#usize =
        some ((word0, 1#usize), (word0, 1#usize), [.joint 7]) ∧
      (view true).quiver.vertices.val[1]? = some .middle ∧
      (view false).quiver.vertices.val[1]? = some .middle ∧
      (Kripke.enumerated (model false true) ()).step .middle (.left 1) .done ∧
      (Kripke.enumerated (model false false) ()).step .middle (.right 1) .done ∧
      ¬ (Kripke.enumerated (model false true) ()).Terminal .middle ∧
      ¬ (Kripke.enumerated (model false false) ()).Terminal .middle := by
  have leftStep : (Kripke.enumerated (model false true) ()).step .middle (.left 1) .done :=
    ⟨0#usize, rfl, open_zero false true .middle⟩
  have rightStep : (Kripke.enumerated (model false false) ()).step .middle (.right 1) .done :=
    ⟨0#usize, rfl, open_zero false false .middle⟩
  exact ⟨rfl, rfl, rfl, rfl, leftStep, rightStep,
    fun terminal => terminal _ _ leftStep, fun terminal => terminal _ _ rightStep⟩

/-- A changing-state cycle consumes exactly its fuel and leaves a nonempty
next demand. Its computed joint observations retain the bounded prefix order. -/
theorem cycle_fuel_exhaustion_returns_only_bounded_prefix :
    kripke_quiver.ClosedView.new (model true true) (literalEq Event) () cycleStates
      (arrows true) slots 2#usize = ok (.Ok (cycleView true)) ∧
      kripke_quiver.ClosedView.new (model true false) (literalEq Event) () cycleStates
        (arrows true) slots 2#usize = ok (.Ok (cycleView false)) ∧
      demanded (cycleView true) (cycleView false) required = true ∧
      planned (cycleView true) (cycleView false) required 3#usize 0#usize 0#usize =
        some ((word010, 1#usize), (word010, 1#usize), [.joint 7, .joint 8, .joint 7]) ∧
      word010.val.length = 3 ∧
      (cycleView true).quiver.vertices.val[1]? = some .middle ∧
      (cycleView false).quiver.vertices.val[1]? = some .middle ∧
      required (.middle, .middle) = [(1, 1, 8)] ∧
      [.joint 7, .joint 8, .joint 7].map observed = [70, 80, 70] ∧
      RequiredJointWords.Trace (cycleView true) (cycleView false) id id input input communicate jointInput required
        3 0#usize 0#usize word010.val 1#usize word010.val 1#usize [.joint 7, .joint 8, .joint 7] := by
  exact ⟨cycle_constructed true, cycle_constructed false, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    RequiredJointWords.build_sound (cycleView true) (cycleView false) id id input input communicate jointInput required
      3#usize 0#usize 0#usize word010 1#usize word010 1#usize [.joint 7, .joint 8, .joint 7] rfl⟩

/-- A passing two-step plan cannot fit either whole occurrence word in capacity
one. The generated capacity error retains the complete requested length. -/
theorem passing_plan_retains_whole_word_capacity_refusal :
    demanded (view true) (view false) required = true ∧
      planned (view true) (view false) required 2#usize 0#usize 0#usize =
        some ((word01, 2#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      ∀ leftSide : Bool,
        kripke_quiver.ClosedView.interpret_word 1#usize (model false leftSide) (literalEq Event)
          (view leftSide) 0#usize word01 = ok (.Err (.Path (.Capacity 2#usize 1#usize))) := by
  refine ⟨rfl, base_plan, ?_⟩
  intro leftSide
  have sourceWithin : ¬ (0#usize) ≥ (3#usize) := by scalar_tac
  have length : Slice.len word01 = 2#usize := rfl
  simp [kripke_quiver.ClosedView.interpret_word, kripke_quiver.ClosedView.path,
    potentia.quiver.Quiv.path, potentia.path.Path.new, potentia.path.Path.check_capacity,
    sourceWithin, length, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    core.convert.FromSame.from]

/-- The accepted prefix returns separately. At the second occurrence the whole
planned word preserves normal refusal, outer failure or divergence on either side. -/
theorem passing_plan_retains_late_comparison_channels :
    demanded (view true) (view false) required = true ∧
      planned (view true) (view false) required 2#usize 0#usize 0#usize =
        some ((word01, 2#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      ∀ leftSide : Bool,
        (∀ answer : Result Bool, ∃ execution : Execution Unit Stage Event Unit 3#usize 2#usize 1#usize,
          kripke_quiver.ClosedView.interpret_word 1#usize (model false leftSide) (lateEq leftSide answer)
            (view leftSide) 0#usize word0 = ok (.Ok execution) ∧
          WordWitness (model false leftSide) (view leftSide) 0#usize word0 execution ∧
          execution.path.target = 1#usize ∧ execution.actions.val = [localEvent leftSide 0]) ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false leftSide) (lateEq leftSide (ok false))
          (view leftSide) 0#usize word01 = ok (.Err (.Recheck (.ChangedOccurrence 1#usize))) ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false leftSide) (lateEq leftSide (fail .panic))
          (view leftSide) 0#usize word01 = fail .panic ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false leftSide) (lateEq leftSide div)
          (view leftSide) 0#usize word01 = div := by
  refine ⟨rfl, base_plan, ?_⟩
  intro leftSide
  exact ⟨prefix_returned leftSide, late_interpreter leftSide (ok false) (by intro impossible; cases impossible),
    late_interpreter leftSide (fail .panic) (by intro impossible; cases impossible),
    late_interpreter leftSide div (by intro impossible; cases impossible)⟩

private theorem rechecked_action_read {V A : Std.Usize} (cycle leftSide : Bool)
    (stored : View Unit Stage Event Unit V A) (index : Std.Usize) (action : Event)
    (evidence : Rechecked (model cycle leftSide) stored.model stored.quiver stored.slots
      (alloc.vec.Vec.deref stored.actions) index action) : stored.actions.val[index.val]? = some action := by
  obtain ⟨_, _, _, _, cached, _, _, _, _, _, _, _, _, cacheRead, _, sameAction⟩ := evidence
  simpa only [alloc.vec.Vec.deref, sameAction] using cacheRead

private theorem word01_actions {CAP : Std.Usize} (leftSide : Bool)
    (execution : Execution Unit Stage Event Unit 3#usize 2#usize CAP)
    (witness : WordWitness (model false leftSide) (view leftSide) 0#usize word01 execution) :
    execution.actions.val = [localEvent leftSide 0, localEvent leftSide 1] := by
  have pairs := witness.actions
  obtain ⟨firstAction, tail, firstEvidence, rest, actionsShape⟩ := List.forall₂_cons_left_iff.mp pairs
  obtain ⟨secondAction, finalTail, secondEvidence, finalEvidence, tailShape⟩ :=
    List.forall₂_cons_left_iff.mp rest
  have nil : finalTail = [] := List.forall₂_nil_left_iff.mp finalEvidence
  have firstEq : localEvent leftSide 0 = firstAction :=
    Option.some.inj (rechecked_action_read false leftSide (view leftSide) 0#usize firstAction firstEvidence)
  have secondEq : localEvent leftSide 1 = secondAction :=
    Option.some.inj (rechecked_action_read false leftSide (view leftSide) 1#usize secondAction secondEvidence)
  rw [tailShape, nil, ← firstEq, ← secondEq] at actionsShape
  exact actionsShape

private abbrev product := sync (Kripke.enumerated (model false true) ())
  (Kripke.enumerated (model false false) ()) communicate
private abbrev referenceProduct := sync (reference false true) (reference false false) referenceCommunication
private abbrev wrongReferenceProduct := sync (reference false true) (reference false false)
  (fun _ _ => (none : Option Nat))

private theorem calibrated_returns :
    ∃ leftExecution rightExecution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize,
      kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (literalEq Event)
        (view true) 0#usize word01 = ok (.Ok leftExecution) ∧
      kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (literalEq Event)
        (view false) 0#usize word01 = ok (.Ok rightExecution) ∧
      WordWitness (model false true) (view true) 0#usize word01 leftExecution ∧
      WordWitness (model false false) (view false) 0#usize word01 rightExecution ∧
      leftExecution.actions.val = [.left 0, .left 1] ∧ rightExecution.actions.val = [.right 0, .right 1] ∧
      leftExecution.path.target = 2#usize ∧ rightExecution.path.target = 2#usize ∧
      (view true).quiver.vertices.val[leftExecution.path.target.val]? = some .done ∧
      (view false).quiver.vertices.val[rightExecution.path.target.val]? = some .done ∧
      RequiredJointWords.Trace (view true) (view false) id id input input communicate jointInput required
        2 0#usize 0#usize word01.val 2#usize word01.val 2#usize [.joint 7, .joint 8] ∧
      product.Path [.joint 7, .joint 8] (.start, .start) (.done, .done) ∧
      referenceProduct.Path [70, 80] (.start, .start) (.done, .done) ∧
      pairedInvariant invariant invariant (.done, .done) := by
  obtain ⟨leftWord, leftLast, rightWord, rightLast, joints, leftActions, rightActions,
    leftFinal, rightFinal, leftExecution, rightExecution, built, trace,
    leftInterpreted, leftWitness, _, leftEndpoint, leftFinalRead,
    rightInterpreted, rightWitness, _, rightEndpoint, rightFinalRead,
    _, _, _, _, jointPath, referencePath, finalInvariant⟩ :=
    RequiredJointWords.required_calibration_of_new_checked (CAPL := 2#usize) (CAPR := 2#usize)
      (model false true) (model false false) (literalEq Event) (literalEq Event) () ()
      states states (arrows false) (arrows false) slots slots 2#usize 2#usize
      (ne_sound false true) (ne_sound false false) (view true) (view false) (constructed true) (constructed false)
      0#usize 0#usize Stage.start Stage.start rfl rfl invariant invariant id id
      input input communicate jointInput required rfl trivial trivial 2#usize (by decide) (by decide)
      (execution_comparisons false true _) (execution_comparisons false false _)
      (reference false true) (reference false false) observed (calibrated false true) (calibrated false false)
      referenceCommunication compatible
  have shape : ((word01, 2#usize), (word01, 2#usize), [Event.joint 7, .joint 8]) =
      ((leftWord, leftLast), (rightWord, rightLast), joints) := Option.some.inj (base_plan.symm.trans built)
  simp only [Prod.mk.injEq] at shape
  rcases shape with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  have leftFinalEq : Stage.done = leftFinal := Option.some.inj leftFinalRead
  have rightFinalEq : Stage.done = rightFinal := Option.some.inj rightFinalRead
  subst leftFinal rightFinal
  have leftTargetRead : (view true).quiver.vertices.val[leftExecution.path.target.val]? = some .done := by
    rw [leftEndpoint]
    exact leftFinalRead
  have rightTargetRead : (view false).quiver.vertices.val[rightExecution.path.target.val]? = some .done := by
    rw [rightEndpoint]
    exact rightFinalRead
  exact ⟨leftExecution, rightExecution, leftInterpreted, rightInterpreted, leftWitness, rightWitness,
    word01_actions true leftExecution leftWitness, word01_actions false rightExecution rightWitness,
    leftEndpoint, rightEndpoint, leftTargetRead, rightTargetRead, trace, jointPath,
    by simpa [observed] using referencePath, finalInvariant⟩

/-- Actual constructor equations and the checked policy produce the exact two
changing-state words through the new full-word calibration bridge. -/
theorem actual_two_step_words_execute_and_calibrate :
    kripke_quiver.ClosedView.new (model false true) (literalEq Event) () states
      (arrows false) slots 2#usize = ok (.Ok (view true)) ∧
      kripke_quiver.ClosedView.new (model false false) (literalEq Event) () states
        (arrows false) slots 2#usize = ok (.Ok (view false)) ∧
      demanded (view true) (view false) required = true ∧
      planned (view true) (view false) required 2#usize 0#usize 0#usize =
        some ((word01, 2#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      ∃ leftExecution rightExecution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize,
        kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (literalEq Event)
          (view true) 0#usize word01 = ok (.Ok leftExecution) ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (literalEq Event)
          (view false) 0#usize word01 = ok (.Ok rightExecution) ∧
        WordWitness (model false true) (view true) 0#usize word01 leftExecution ∧
        WordWitness (model false false) (view false) 0#usize word01 rightExecution ∧
        leftExecution.actions.val = [.left 0, .left 1] ∧ rightExecution.actions.val = [.right 0, .right 1] ∧
        leftExecution.path.target = 2#usize ∧ rightExecution.path.target = 2#usize ∧
        (view true).quiver.vertices.val[leftExecution.path.target.val]? = some .done ∧
        (view false).quiver.vertices.val[rightExecution.path.target.val]? = some .done ∧
        RequiredJointWords.Trace (view true) (view false) id id input input communicate jointInput required
          2 0#usize 0#usize word01.val 2#usize word01.val 2#usize [.joint 7, .joint 8] ∧
        product.Path [.joint 7, .joint 8] (.start, .start) (.done, .done) ∧
        referenceProduct.Path [70, 80] (.start, .start) (.done, .done) ∧
        pairedInvariant invariant invariant (.done, .done) :=
  ⟨constructed true, constructed false, rfl, base_plan, calibrated_returns⟩

private theorem wrong_reference_path :
    ¬ wrongReferenceProduct.Path [70, 80] (.start, .start) (.done, .done) := by
  intro path
  cases path with
  | cons first rest =>
      rcases first with ⟨left, _⟩ | ⟨right, _⟩ | ⟨_, _, communicates, _, _⟩
      · simp [reference] at left
      · simp [reference] at right
      · cases communicates

/-- Successful component full-word calls coexist with incompatible supplied
reference communication. That reference cannot carry the observed joint word. -/
theorem component_returns_do_not_repair_reference_communication :
    demanded (view true) (view false) required = true ∧
      planned (view true) (view false) required 2#usize 0#usize 0#usize =
        some ((word01, 2#usize), (word01, 2#usize), [.joint 7, .joint 8]) ∧
      (∃ leftExecution rightExecution : Execution Unit Stage Event Unit 3#usize 2#usize 2#usize,
        kripke_quiver.ClosedView.interpret_word 2#usize (model false true) (literalEq Event)
          (view true) 0#usize word01 = ok (.Ok leftExecution) ∧
        kripke_quiver.ClosedView.interpret_word 2#usize (model false false) (literalEq Event)
          (view false) 0#usize word01 = ok (.Ok rightExecution) ∧
        leftExecution.actions.val = [.left 0, .left 1] ∧ rightExecution.actions.val = [.right 0, .right 1]) ∧
      ¬ CommunicationCompatible observed communicate (fun _ _ => (none : Option Nat)) ∧
      ¬ wrongReferenceProduct.Path [70, 80] (.start, .start) (.done, .done) := by
  obtain ⟨leftExecution, rightExecution, leftReturned, rightReturned, _, _, leftActions, rightActions, _⟩ :=
    calibrated_returns
  refine ⟨rfl, base_plan, ⟨leftExecution, rightExecution, leftReturned, rightReturned, leftActions, rightActions⟩,
    ?_, wrong_reference_path⟩
  intro accepted
  have impossible : (none : Option Nat) = some 70 :=
    accepted (left := .left 0) (right := .right 0) (joint := .joint 7) rfl
  cases impossible

end Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples


/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.admitted_intermediate_alias_keeps_exact_numeric_chain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.admitted_intermediate_alias_keeps_exact_numeric_chain

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.zero_fuel_reads_sources_and_zero_capacity_executes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.zero_fuel_reads_sources_and_zero_capacity_executes

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.empty_policy_stops_without_terminal_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.empty_policy_stops_without_terminal_completion

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.cycle_fuel_exhaustion_returns_only_bounded_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.cycle_fuel_exhaustion_returns_only_bounded_prefix

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.passing_plan_retains_whole_word_capacity_refusal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.passing_plan_retains_whole_word_capacity_refusal

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.passing_plan_retains_late_comparison_channels' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.passing_plan_retains_late_comparison_channels

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.actual_two_step_words_execute_and_calibrate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.actual_two_step_words_execute_and_calibrate

/-- info: 'Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.component_returns_do_not_repair_reference_communication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeQuiver.RequiredJointWordsExamples.component_returns_do_not_repair_reference_communication
