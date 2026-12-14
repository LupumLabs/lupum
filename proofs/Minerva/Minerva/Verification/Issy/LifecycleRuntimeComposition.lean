import Minerva.Transition.Composition
import Minerva.Verification.Issy.LifecycleRuntimeMatching

/-! Constructive fragment composition records completed lifecycle calls and indexes
their occurrences. The whole event, including its final restoration callback, is
retained. Failure and divergence supply no fabricated returning event. -/

namespace Minerva.Verification.Issy.LifecycleRuntimeComposition

open Aeneas Aeneas.Std issy_lifecycle release.borrowed
open Minerva.Transition MinervaOrder.Spine
open LifecycleRuntimePath LifecycleRuntimeMatching

abbrev IndexedEndpoint (S X : Type) := Endpoint S X × Nat
abbrev IndexedEvent (S X : Type) := Nat × Event S X

/-- A completed event uses the reached occurrence index and increments it once. -/
def indexedSystem {S X : Type} (operation : ReleaseResource X U32) (replacements : Slice U32) :
    LTS (IndexedEndpoint S X) (IndexedEvent S X) where
  step before occurrence after :=
    (abstractSystem operation replacements).step before.1 occurrence.2 after.1 ∧
      occurrence.1 = before.2 ∧ after.2 = before.2 + 1

/-- Retained memory ends at the reached endpoint; empty memory is admitted only at index zero. -/
def indexRelated {S X : Type} (endpoint : Endpoint S X)
    (indexed : IndexedEndpoint S X) (memory : Option (Event S X)) : Prop :=
  endpoint = indexed.1 ∧ match memory with
    | none => indexed.2 = 0
    | some event => event.after = indexed.1 ∧ 0 < indexed.2

/-- The original matcher now supplies the actual singleton reached-state fragment. -/
def completedFragments {S X : Type} :
    FragmentSelector (Endpoint S X) (Input S X) (Endpoint S X) (Event S X) Unit where
  reply _ _ _ input after := ⟨[(Event.record input after, after)], ()⟩

/-- Erasing the stored target recovers the existing fixed lifecycle selector. -/
theorem completed_projection {S X : Type} :
    (completedFragments (S := S) (X := X)).toSelector = LifecycleRuntimeMatching.selector := rfl

theorem completed_lawful {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) :
    (completedFragments (S := S) (X := X)).Lawful
      (AeneasLoop.callSystem (body operation replacements))
      (abstractSystem operation replacements) (related replacements)
      (fun input => [input]) (fun event => [event.before]) := by
  constructor
  · rintro first last state memory input ⟨same, admitted⟩ ⟨source, returned⟩
    subst state
    subst first
    have normal := (normalBody_iff operation replacements input last admitted).mpr returned
    change (abstractSystem operation replacements).step (.cont input) (Event.record input last) last ∧ True
    exact ⟨⟨congrArg ControlFlow.cont (Event.before_record input last).symm,
      (Event.after_record input last).symm,
      by simpa only [Event.before_record, Event.after_record] using normal⟩, trivial⟩
  · simpa only [completed_projection] using LifecycleRuntimeMatching.selector_correct operation replacements

/-- The next index comes from the reached state, and memory retains this whole event. -/
def occurrenceFragments {S X : Type} :
    FragmentSelector (Endpoint S X) (Event S X) (IndexedEndpoint S X) (IndexedEvent S X)
      (Option (Event S X)) where
  reply _ state _ event after := ⟨[((state.2, event), (after, state.2 + 1))], some event⟩

theorem occurrence_lawful {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) :
    (occurrenceFragments (S := S) (X := X)).Lawful
      (abstractSystem operation replacements) (indexedSystem operation replacements) indexRelated
      (fun event => [event.before]) (fun occurrence => [occurrence.2.before]) := by
  constructor
  · rintro first last state memory event initial legal
    change (indexedSystem operation replacements).step state (state.2, event) (last, state.2 + 1) ∧ True
    exact ⟨⟨by rw [← initial.1]; exact legal, rfl, rfl⟩, trivial⟩
  · constructor
    rintro first last state memory initial event legal
    have selected : (indexedSystem operation replacements).step state
        (state.2, event) (last, state.2 + 1) :=
      ⟨by rw [← initial.1]; exact legal, rfl, rfl⟩
    refine ⟨LTS.Path.cons selected (.nil _), ?_, ?_⟩
    · change indexRelated last (last, state.2 + 1) (some event)
      exact ⟨rfl, legal.2.1.symm, Nat.zero_lt_succ _⟩
    · rfl

abbrev Memory (S X : Type) := CompositionMemory (Endpoint S X) Unit (Option (Event S X))

/-- Both matching memories and the intermediate lifecycle endpoint remain explicit. -/
def compositionRelated {S X : Type} (replacements : Slice U32) :
    Endpoint S X → IndexedEndpoint S X → Memory S X → Prop :=
  CompositionMemory.Related (related replacements) indexRelated

def initialMemory {S X : Type} (endpoint : Endpoint S X) : Memory S X :=
  ⟨endpoint, (), none⟩

theorem initial_related {S X : Type} {replacements : Slice U32} {endpoint : Endpoint S X}
    (admitted : endpointAdmitted replacements endpoint) :
    compositionRelated replacements endpoint (endpoint, 0) (initialMemory endpoint) :=
  ⟨⟨rfl, admitted⟩, rfl, rfl⟩

/-- Composition folds the recorded singleton fragments through the occurrence matcher. -/
def composed {S X : Type} :
    FragmentSelector (Endpoint S X) (Input S X) (IndexedEndpoint S X) (IndexedEvent S X) (Memory S X) :=
  completedFragments.compose occurrenceFragments

theorem composed_lawful {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) :
    (composed (S := S) (X := X)).Lawful (AeneasLoop.callSystem (body operation replacements))
      (indexedSystem operation replacements) (compositionRelated replacements)
      (fun input => [input]) (fun occurrence => [occurrence.2.before]) :=
  (completed_lawful operation replacements).compose (occurrence_lawful operation replacements)

/-- Raw fragments certify the actual selected states and preserve ordered input occurrences. -/
theorem composition_fragments {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) {first last : Endpoint S X}
    (execution : Execution (AeneasLoop.callSystem (body operation replacements)) first last)
    {state : IndexedEndpoint S X} {memory : Memory S X}
    (initial : compositionRelated replacements first state memory) :
    let reply := composed.run execution state memory
    RecordedEdges.Valid (indexedSystem operation replacements) state reply.edges ∧
      compositionRelated replacements last (RecordedEdges.finish state reply.edges) reply.memory ∧
      execution.word = (RecordedEdges.word reply.edges).map (fun occurrence => occurrence.2.before) := by
  have checked := (composed_lawful operation replacements).run execution initial
  simpa only [List.flatMap_singleton', ← List.map_eq_flatMap] using checked

/-- The fragment projection is the same fixed fold, rather than another chosen path. -/
theorem composition_projection {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {first last : Endpoint S X}
    (execution : Execution (AeneasLoop.callSystem (body operation replacements)) first last)
    (state : IndexedEndpoint S X) (memory : Memory S X) :
    (composed.run execution state memory).toReply state = composed.toSelector.run execution state memory :=
  composed.run_toSelector execution state memory

/-- Every legal indexed event contributes exactly one occurrence. -/
theorem indexed_path_advance {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {word : List (IndexedEvent S X)}
    {first last : IndexedEndpoint S X}
    (path : (indexedSystem operation replacements).Path word first last) :
    last.2 = first.2 + word.length := by
  induction path with
  | nil => simp
  | cons step _ ih =>
    have advanced := step.2.2
    simp only [List.length_cons]
    omega

/-- One composed fold reaches the actual endpoint and counts exactly its completed calls. -/
theorem composition_run {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) {first last : Endpoint S X}
    (execution : Execution (AeneasLoop.callSystem (body operation replacements)) first last)
    {state : IndexedEndpoint S X} {memory : Memory S X}
    (initial : compositionRelated replacements first state memory) :
    let reply := composed.toSelector.run execution state memory
    (indexedSystem operation replacements).Path reply.word state reply.state ∧
      compositionRelated replacements last reply.state reply.memory ∧
      execution.word = reply.word.map (fun occurrence => occurrence.2.before) ∧
      last = reply.state.1 ∧ reply.state.2 = state.2 + execution.word.length := by
  have checked := (composed_lawful operation replacements).correct.run execution initial
  have checked' :
      (indexedSystem operation replacements).Path
          (composed.toSelector.run execution state memory).word state
          (composed.toSelector.run execution state memory).state ∧
        compositionRelated replacements last
          (composed.toSelector.run execution state memory).state
          (composed.toSelector.run execution state memory).memory ∧
        execution.word = (composed.toSelector.run execution state memory).word.map
          (fun occurrence => occurrence.2.before) := by
    simpa only [List.flatMap_singleton', ← List.map_eq_flatMap] using checked
  obtain ⟨path, finalRelated, observed⟩ := checked'
  have same := finalRelated.1.1.trans finalRelated.2.1
  have advanced := indexed_path_advance path
  have lengthSame := congrArg List.length observed
  simp only [List.length_map] at lengthSame
  exact ⟨path, finalRelated, observed, same, by omega⟩

/-- An actual suffix resumes the same reached index, intermediate endpoint and both memories. -/
theorem composition_append {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {first middle last : Endpoint S X}
    (earlier : Execution (AeneasLoop.callSystem (body operation replacements)) first middle)
    (suffix : Execution (AeneasLoop.callSystem (body operation replacements)) middle last)
    (state : IndexedEndpoint S X) (memory : Memory S X) :
    composed.toSelector.run (earlier.append suffix) state memory =
      (composed.toSelector.run earlier state memory).append
        (composed.toSelector.run suffix (composed.toSelector.run earlier state memory).state
          (composed.toSelector.run earlier state memory).memory) :=
  composed.toSelector.run_append earlier suffix state memory

theorem indexed_returned_terminal {S X : Type} (operation : ReleaseResource X U32)
    (replacements : Slice U32) (output : Output S X) (index : Nat) :
    (indexedSystem operation replacements).Terminal (.done output, index) := by
  rintro occurrence after ⟨legal, _, _⟩
  exact LifecycleRuntimeMatching.returned_terminal operation replacements output occurrence.2 after.1 legal

theorem indexed_failure_terminal {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X} {error : Error}
    (failed : body operation replacements input = .fail error) (index : Nat) :
    (indexedSystem operation replacements).Terminal (.cont input, index) := by
  rintro occurrence after ⟨legal, _, _⟩
  exact LifecycleRuntimeMatching.failure_terminal failed occurrence.2 after.1 legal

theorem indexed_divergence_terminal {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X}
    (diverged : body operation replacements input = .div) (index : Nat) :
    (indexedSystem operation replacements).Terminal (.cont input, index) := by
  rintro occurrence after ⟨legal, _, _⟩
  exact LifecycleRuntimeMatching.divergence_terminal diverged occurrence.2 after.1 legal

/-- No indexed fragment can manufacture a returned owner after a failed body. -/
theorem no_return_after_failure {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X} {error : Error}
    (failed : body operation replacements input = .fail error)
    (output : Output S X) (firstIndex lastIndex : Nat) :
    ¬Nonempty (Execution (indexedSystem operation replacements)
      (.cont input, firstIndex) (.done output, lastIndex)) := by
  rintro ⟨execution⟩
  cases execution with
  | cons occurrence legal _ => exact indexed_failure_terminal failed firstIndex occurrence _ legal

/-- Model divergence likewise adds no completed returning occurrence. -/
theorem no_return_after_divergence {S X : Type} {operation : ReleaseResource X U32}
    {replacements : Slice U32} {input : Input S X}
    (diverged : body operation replacements input = .div)
    (output : Output S X) (firstIndex lastIndex : Nat) :
    ¬Nonempty (Execution (indexedSystem operation replacements)
      (.cont input, firstIndex) (.done output, lastIndex)) := by
  rintro ⟨execution⟩
  cases execution with
  | cons occurrence legal _ => exact indexed_divergence_terminal diverged firstIndex occurrence _ legal

end Minerva.Verification.Issy.LifecycleRuntimeComposition

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.IndexedEndpoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.IndexedEndpoint

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.IndexedEvent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.IndexedEvent

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.indexedSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.indexedSystem

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.indexRelated' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.indexRelated

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.completedFragments' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.completedFragments

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.completed_projection' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.completed_projection

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.completed_lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.completed_lawful

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.occurrenceFragments' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.occurrenceFragments

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.occurrence_lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.occurrence_lawful

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.Memory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.Memory

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.compositionRelated' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.compositionRelated

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.initialMemory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.initialMemory

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.initial_related' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.initial_related

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.composed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.composed

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.composed_lawful' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.composed_lawful

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_fragments' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_fragments

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_projection

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_path_advance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_path_advance

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_run' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_run

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_append' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.composition_append

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_returned_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_returned_terminal

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_failure_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_failure_terminal

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_divergence_terminal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.indexed_divergence_terminal

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.no_return_after_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.no_return_after_failure

/-- info: 'Minerva.Verification.Issy.LifecycleRuntimeComposition.no_return_after_divergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.LifecycleRuntimeComposition.no_return_after_divergence
