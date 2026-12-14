import Minerva.Transition.RankedProjection

set_option autoImplicit false

/-!
# Exact lifting of outcome-bearing continuations

A caller may admit several outcomes or successors for a request. A local back condition
specifies a lift for each requested label and successor from the supplied actual state.
Lifting a recorded execution preserves every visible reached state as well as the final
image. Administrative normalization reduces the back condition to direct coverage at
normal forms. The two-layer result retains the intermediate and actual recordings.

The models below test the condition for finite transition systems. Their labels are
shaped like calls and returns. Source erasure and caller projection must supply their
own simulation and coverage proofs.
-/

namespace Minerva.Experiments.OutcomeLifting

open Minerva.Transition
open Minerva.Transition.RankedProjection (visible)
open MinervaOrder.Spine

universe u v w x

section Generic

variable {S : Type u} {T : Type w} {A : Type v}

/-- Keep the label and projected reached state of every visible edge, in order. -/
def projectEdges (project : S → T) : RecordedEdges S (Option A) → RecordedEdges T A
  | [] => []
  | (none, _) :: rest => projectEdges project rest
  | (some event, reached) :: rest => (event, project reached) :: projectEdges project rest

theorem projectEdges_append (project : S → T) (earlier suffix : RecordedEdges S (Option A)) :
    projectEdges project (earlier ++ suffix) =
      projectEdges project earlier ++ projectEdges project suffix := by
  induction earlier with
  | nil => rfl
  | cons edge rest ih =>
      obtain ⟨label, reached⟩ := edge
      cases label with
      | none => exact ih
      | some event => exact congrArg ((event, project reached) :: ·) ih

theorem projectEdges_word (project : S → T) (edges : RecordedEdges S (Option A)) :
    RecordedEdges.word (projectEdges project edges) = visible (RecordedEdges.word edges) := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      obtain ⟨label, reached⟩ := edge
      cases label with
      | none =>
          change RecordedEdges.word (projectEdges project rest) =
            visible (none :: RecordedEdges.word rest)
          rw [RankedProjection.visible_cons_none, ih]
      | some event =>
          change event :: RecordedEdges.word (projectEdges project rest) =
            visible (some event :: RecordedEdges.word rest)
          rw [RankedProjection.visible_cons_some, ih]

/-- Forward simulation keeps the image on administrative steps and the full edge on visible steps. -/
structure Forward (actual : LTS S (Option A)) (caller : LTS T A) (project : S → T) : Prop where
  admin : ∀ {start target}, actual.step start none target → project target = project start
  observed : ∀ {start target event}, actual.step start (some event) target →
    caller.step (project start) event (project target)

/-- The requested edge can be realized from each supplied actual state in its source fiber. -/
def StepBack (actual : LTS S (Option A)) (caller : LTS T A) (project : S → T) : Prop :=
  ∀ ⦃start event target⦄, caller.step (project start) event target →
    ∃ fragment : RecordedEdges S (Option A),
      RecordedEdges.Valid actual start fragment ∧
      projectEdges project fragment = [(event, target)] ∧
      project (RecordedEdges.finish start fragment) = target

variable {actual : LTS S (Option A)} {caller : LTS T A} {project : S → T}

theorem recorded_projects (forward : Forward actual caller project) {start : S}
    {edges : RecordedEdges S (Option A)} (valid : RecordedEdges.Valid actual start edges) :
    RecordedEdges.Valid caller (project start) (projectEdges project edges) ∧
      RecordedEdges.finish (project start) (projectEdges project edges) =
        project (RecordedEdges.finish start edges) := by
  induction edges generalizing start with
  | nil => exact ⟨True.intro, rfl⟩
  | cons edge rest ih =>
      obtain ⟨label, reached⟩ := edge
      have tail := ih valid.2
      cases label with
      | none => exact forward.admin valid.1 ▸ tail
      | some event => exact ⟨⟨forward.observed valid.1, tail.1⟩, tail.2⟩

/-- Each tail lifts from the actual endpoint supplied by the preceding fragment. -/
theorem recorded_lifts (back : StepBack actual caller project) {start : S}
    {edges : RecordedEdges T A} (valid : RecordedEdges.Valid caller (project start) edges) :
    ∃ lifted : RecordedEdges S (Option A),
      RecordedEdges.Valid actual start lifted ∧
      projectEdges project lifted = edges ∧
      project (RecordedEdges.finish start lifted) = RecordedEdges.finish (project start) edges := by
  induction edges generalizing start with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | cons edge rest ih =>
      obtain ⟨event, reached⟩ := edge
      obtain ⟨fragment, headValid, headEdges, headEnd⟩ := back valid.1
      obtain ⟨tail, tailValid, tailEdges, tailEnd⟩ := ih (headEnd.symm ▸ valid.2)
      refine ⟨fragment ++ tail, RecordedEdges.valid_append headValid tailValid, ?_, ?_⟩
      · rw [projectEdges_append, headEdges, tailEdges]
        rfl
      · rw [RecordedEdges.finish_append, tailEnd, headEnd]
        rfl

/-- Singleton records recover the local condition from the finite recorded lifting property. -/
theorem stepBack_iff_recorded_lifts :
    StepBack actual caller project ↔
      ∀ start (edges : RecordedEdges T A), RecordedEdges.Valid caller (project start) edges →
        ∃ lifted : RecordedEdges S (Option A),
          RecordedEdges.Valid actual start lifted ∧
          projectEdges project lifted = edges ∧
          project (RecordedEdges.finish start lifted) = RecordedEdges.finish (project start) edges := by
  constructor
  · intro back start edges valid
    exact recorded_lifts back valid
  · intro lift start event target step
    exact lift start [(event, target)] ⟨step, True.intro⟩

private theorem record_path {word : List A} {start target : T}
    (path : caller.Path word start target) :
    ∃ edges : RecordedEdges T A, RecordedEdges.Valid caller start edges ∧
      RecordedEdges.word edges = word ∧ RecordedEdges.finish start edges = target := by
  induction path with
  | nil => exact ⟨[], True.intro, rfl, rfl⟩
  | @cons event _ reached _ _ step _ ih =>
      obtain ⟨rest, valid, sameWord, sameEnd⟩ := ih
      exact ⟨(event, reached) :: rest, ⟨step, valid⟩, congrArg (event :: ·) sameWord, sameEnd⟩

theorem path_lifts (back : StepBack actual caller project) {start : S} {target : T} {word : List A}
    (path : caller.Path word (project start) target) :
    ∃ (lifted : List (Option A)) (reached : S),
      actual.Path lifted start reached ∧ visible lifted = word ∧ project reached = target := by
  obtain ⟨edges, valid, sameWord, sameEnd⟩ := record_path path
  obtain ⟨lifted, liftedValid, exactEdges, exactEnd⟩ := recorded_lifts back valid
  refine ⟨RecordedEdges.word lifted, RecordedEdges.finish start lifted,
    RecordedEdges.path liftedValid, ?_, exactEnd.trans sameEnd⟩
  rw [← projectEdges_word project lifted, exactEdges, sameWord]

/-- No administrative transition leaves this state. -/
def AdminNormal (actual : LTS S (Option A)) (state : S) : Prop :=
  ∀ reached, ¬ actual.step state none reached

/-- At every administrative normal form, each requested edge has a direct realization. -/
def NormalBack (actual : LTS S (Option A)) (caller : LTS T A) (project : S → T) : Prop :=
  ∀ ⦃start event target⦄, AdminNormal actual start → caller.step (project start) event target →
    ∃ reached, actual.step start (some event) reached ∧ project reached = target

theorem admin_normalizes
    (preserves : ∀ ⦃start target⦄, actual.step start none target → project target = project start)
    (descent : WellFounded fun later earlier => actual.step earlier none later) (start : S) :
    ∃ edges : RecordedEdges S (Option A),
      RecordedEdges.Valid actual start edges ∧ projectEdges project edges = [] ∧
      project (RecordedEdges.finish start edges) = project start ∧
      AdminNormal actual (RecordedEdges.finish start edges) := by
  induction start using descent.induction with
  | h start ih =>
      by_cases outgoing : ∃ reached, actual.step start none reached
      · obtain ⟨reached, step⟩ := outgoing
        obtain ⟨rest, valid, silent, same, normal⟩ := ih reached step
        exact ⟨(none, reached) :: rest, ⟨step, valid⟩, silent,
          same.trans (preserves step), normal⟩
      · exact ⟨[], True.intro, rfl, rfl, fun reached step => outgoing ⟨reached, step⟩⟩

theorem stepBack_of_normalBack
    (preserves : ∀ ⦃start target⦄, actual.step start none target → project target = project start)
    (descent : WellFounded fun later earlier => actual.step earlier none later)
    (coverage : NormalBack actual caller project) : StepBack actual caller project := by
  intro start event target step
  obtain ⟨adminEdges, valid, silent, same, normal⟩ := admin_normalizes preserves descent start
  obtain ⟨returned, observed, projected⟩ := coverage normal (same.symm ▸ step)
  refine ⟨adminEdges ++ [(some event, returned)],
    RecordedEdges.valid_append valid ⟨observed, True.intro⟩, ?_, ?_⟩
  · rw [projectEdges_append, silent]
    exact congrArg (fun state => [(event, state)]) projected
  · rw [RecordedEdges.finish_append]
    exact projected

theorem normalBack_of_stepBack (back : StepBack actual caller project) :
    NormalBack actual caller project := by
  intro start event target normal step
  obtain ⟨fragment, valid, exactEdges, _⟩ := back step
  cases fragment with
  | nil => cases exactEdges
  | cons edge rest =>
      obtain ⟨label, reached⟩ := edge
      cases label with
      | none => exact False.elim (normal reached valid.1)
      | some actualLabel =>
          change (actualLabel, project reached) :: projectEdges project rest = [(event, target)]
            at exactEdges
          have head := (List.cons.inj exactEdges).1
          have sameLabel : actualLabel = event := congrArg Prod.fst head
          have sameTarget := congrArg Prod.snd head
          exact ⟨reached, sameLabel ▸ valid.1, sameTarget⟩

theorem stepBack_iff_normalBack
    (preserves : ∀ ⦃start target⦄, actual.step start none target → project target = project start)
    (descent : WellFounded fun later earlier => actual.step earlier none later) :
    StepBack actual caller project ↔ NormalBack actual caller project :=
  ⟨normalBack_of_stepBack, stepBack_of_normalBack preserves descent⟩

/-- Reverse composition retains both recordings and the exact images at both layers. -/
theorem recorded_lifts_compose {M : Type x} {middle : LTS M (Option A)}
    {source : LTS S (Option (Option A))} {erase : S → M} {contract : M → T}
    (inner : StepBack source middle erase) (outer : StepBack middle caller contract)
    {start : S} {edges : RecordedEdges T A}
    (valid : RecordedEdges.Valid caller (contract (erase start)) edges) :
    ∃ (middleEdges : RecordedEdges M (Option A)) (sourceEdges : RecordedEdges S (Option (Option A))),
      RecordedEdges.Valid middle (erase start) middleEdges ∧
      RecordedEdges.Valid source start sourceEdges ∧
      projectEdges erase sourceEdges = middleEdges ∧
      projectEdges contract middleEdges = edges ∧
      erase (RecordedEdges.finish start sourceEdges) = RecordedEdges.finish (erase start) middleEdges ∧
      contract (erase (RecordedEdges.finish start sourceEdges)) =
        RecordedEdges.finish (contract (erase start)) edges := by
  obtain ⟨middleEdges, middleValid, middleProjection, middleEnd⟩ := recorded_lifts outer valid
  obtain ⟨sourceEdges, sourceValid, sourceProjection, sourceEnd⟩ := recorded_lifts inner middleValid
  exact ⟨middleEdges, sourceEdges, middleValid, sourceValid, sourceProjection, middleProjection,
    sourceEnd, (congrArg contract sourceEnd).trans middleEnd⟩

end Generic

/-! ## Finite controls -/

namespace Examples

inductive Request
  | update | retry

inductive Refusal
  | busy

inductive Checkpoint
  | before | after

/-- A Rust domain result carries the returned checkpoint in either arm.
An outer failure has no returned checkpoint, and divergence supplies no finite return edge. -/
inductive Event
  | returned (request : Request) (result : Except Refusal Unit) (checkpoint : Checkpoint)
  | outerFailure (request : Request)

def updateRefusal : Event := .returned .update (.error .busy) .before
def updateSuccess : Event := .returned .update (.ok ()) .after
def retrySuccess : Event := .returned .retry (.ok ()) .after

namespace SwappedContinuations

inductive Phase
  | entry | retry | done

inductive Owner
  | original | replacement

abbrev State := Owner × Phase

inductive ActualStep : State → Option Event → State → Prop
  | originalRefuses : ActualStep (.original, .entry) (some updateRefusal) (.original, .retry)
  | originalSucceeds : ActualStep (.original, .entry) (some updateSuccess) (.original, .done)
  | replacementRefuses : ActualStep (.replacement, .entry) (some updateRefusal) (.replacement, .done)
  | replacementSucceeds : ActualStep (.replacement, .entry) (some updateSuccess) (.replacement, .retry)
  | retrySucceeds (owner : Owner) : ActualStep (owner, .retry) (some retrySuccess) (owner, .done)

def actual : LTS State (Option Event) := ⟨ActualStep⟩

/-- The caller relation is exactly the image of the labelled concrete edges. -/
def caller : LTS Phase Event :=
  ⟨fun state event target =>
    ∃ owner nextOwner, actual.step (owner, state) (some event) (nextOwner, target)⟩

theorem forward : Forward actual caller (Prod.snd : State → Phase) where
  admin := by
    intro _ _ step
    cases step
  observed := by
    intro start reached _ step
    exact ⟨start.1, reached.1, step⟩

theorem immediate_labels_exact (state : State) (event : Event) :
    (∃ reached, actual.step state (some event) reached) ↔
      ∃ target, caller.step state.2 event target := by
  constructor
  · rintro ⟨reached, step⟩
    exact ⟨reached.2, forward.observed step⟩
  · rcases state with ⟨owner, phase⟩
    rintro ⟨_, _, _, step⟩
    cases step <;> cases owner <;> first
      | exact ⟨_, ActualStep.originalRefuses⟩
      | exact ⟨_, ActualStep.originalSucceeds⟩
      | exact ⟨_, ActualStep.replacementRefuses⟩
      | exact ⟨_, ActualStep.replacementSucceeds⟩
      | exact ⟨_, ActualStep.retrySucceeds _⟩

theorem immediate_destinations_exact (state : State) (target : Phase) :
    (∃ reached, actual.Move state reached ∧ reached.2 = target) ↔ caller.Move state.2 target := by
  constructor
  · rintro ⟨reached, ⟨label, step⟩, same⟩
    cases label with
    | none => cases step
    | some event =>
        exact ⟨event, same ▸ (forward.observed step : caller.step state.2 event reached.2)⟩
  · rcases state with ⟨owner, phase⟩
    rintro ⟨_, _, _, step⟩
    cases step <;> cases owner <;> first
      | exact ⟨_, ⟨_, ActualStep.originalRefuses⟩, rfl⟩
      | exact ⟨_, ⟨_, ActualStep.originalSucceeds⟩, rfl⟩
      | exact ⟨_, ⟨_, ActualStep.replacementRefuses⟩, rfl⟩
      | exact ⟨_, ⟨_, ActualStep.replacementSucceeds⟩, rfl⟩
      | exact ⟨_, ⟨_, ActualStep.retrySucceeds _⟩, rfl⟩

theorem unlabelled_futures_exact (state : State) (target : Phase) :
    (∃ reached, actual.Reach state reached ∧ reached.2 = target) ↔
      caller.Reach state.2 target := by
  constructor
  · rintro ⟨reached, run, rfl⟩
    induction run with
    | refl => exact LTS.Reach.refl caller _
    | tail _ step ih =>
        exact Relation.ReflTransGen.tail ih ((immediate_destinations_exact _ _).mp ⟨_, step, rfl⟩)
  · intro run
    induction run with
    | refl => exact ⟨state, LTS.Reach.refl actual state, rfl⟩
    | tail _ step ih =>
        obtain ⟨before, beforeRun, same⟩ := ih
        obtain ⟨reached, actualStep, image⟩ :=
          (immediate_destinations_exact before _).mpr (same.symm ▸ step)
        exact ⟨reached, Relation.ReflTransGen.tail beforeRun actualStep, image⟩

/-- Equal immediate label sets and exact unlabelled futures allow an impossible two-call word. -/
theorem refusal_retry_missing :
    caller.Path [updateRefusal, retrySuccess] .entry .done ∧
      ¬ ∃ word reached, actual.Path word (.replacement, .entry) reached ∧
        visible word = [updateRefusal, retrySuccess] := by
  refine ⟨.cons ⟨.original, .original, ActualStep.originalRefuses⟩
    (.cons ⟨.original, .original, ActualStep.retrySucceeds .original⟩ (.nil _)), ?_⟩
  rintro ⟨word, reached, run, same⟩
  cases run with
  | nil => cases same
  | cons first rest =>
      cases first with
      | replacementRefuses =>
          cases rest with
          | nil => cases same
          | cons impossible _ => cases impossible
      | replacementSucceeds =>
          rw [RankedProjection.visible_cons_some] at same
          cases (List.cons.inj same).1

theorem stepBack_fails : ¬ StepBack actual caller (Prod.snd : State → Phase) := by
  intro back
  have ⟨path, excluded⟩ := refusal_retry_missing
  obtain ⟨word, reached, lifted, observed, _⟩ :=
    path_lifts back (start := (.replacement, .entry)) path
  exact excluded ⟨word, reached, lifted, observed⟩

end SwappedContinuations

namespace RankedRetry

inductive Phase
  | entry | retry | done | faulted

inductive State
  | entry | pending | unavailable | ready | done | faulted

def project : State → Phase
  | .entry => .entry
  | .pending | .unavailable | .ready => .retry
  | .done => .done
  | .faulted => .faulted

inductive ActualStep : State → Option Event → State → Prop
  | updateRefuses : ActualStep .entry (some updateRefusal) .pending
  | updateSucceeds : ActualStep .entry (some updateSuccess) .ready
  | normalize : ActualStep .pending none .unavailable
  | unavailableFaults : ActualStep .unavailable (some (.outerFailure .retry)) .faulted
  | readySucceeds : ActualStep .ready (some retrySuccess) .done
  | readyFaults : ActualStep .ready (some (.outerFailure .retry)) .faulted

def actual : LTS State (Option Event) := ⟨ActualStep⟩

def caller : LTS Phase Event :=
  ⟨fun state event target => ∃ start reached,
    project start = state ∧ project reached = target ∧ actual.step start (some event) reached⟩

theorem forward : Forward actual caller project where
  admin := by
    intro _ _ step
    cases step
    rfl
  observed := by
    intro start reached _ step
    exact ⟨start, reached, rfl, rfl, step⟩

def rank : State → Nat
  | .pending => 1
  | _ => 0

theorem admin_rank {state reached : State} (step : actual.step state none reached) :
    rank reached < rank state := by
  cases step
  exact Nat.zero_lt_succ 0

theorem admin_wellFounded :
    WellFounded fun later earlier => actual.step earlier none later :=
  ⟨fun state => Subrelation.accessible (fun step => admin_rank step) ((measure rank).wf.apply state)⟩

def representative : Phase → State
  | .entry => .entry
  | .retry => .ready
  | .done => .done
  | .faulted => .faulted

/-- A single selected representative per fiber realizes every outgoing labelled edge directly. -/
theorem representatives_cover (phase : Phase) :
    project (representative phase) = phase ∧
      ∀ ⦃event target⦄, caller.step phase event target →
        ∃ reached, actual.step (representative phase) (some event) reached ∧
          project reached = target := by
  refine ⟨by cases phase <;> rfl, ?_⟩
  rintro event target ⟨start, reached, initial, final, step⟩
  subst phase
  subst target
  cases step with
  | updateRefuses => exact ⟨.pending, .updateRefuses, rfl⟩
  | updateSucceeds => exact ⟨.ready, .updateSucceeds, rfl⟩
  | unavailableFaults => exact ⟨.faulted, .readyFaults, rfl⟩
  | readySucceeds => exact ⟨.done, .readySucceeds, rfl⟩
  | readyFaults => exact ⟨.faulted, .readyFaults, rfl⟩

/-- Even the selected representatives are reachable from the same initial state. -/
theorem representatives_reachable (phase : Phase) : actual.Reach .entry (representative phase) := by
  cases phase with
  | entry => exact LTS.Reach.refl actual _
  | retry => exact LTS.Reach.single ActualStep.updateSucceeds
  | done => exact LTS.Reach.head ActualStep.updateSucceeds (LTS.Reach.single ActualStep.readySucceeds)
  | faulted => exact LTS.Reach.head ActualStep.updateSucceeds (LTS.Reach.single ActualStep.readyFaults)

theorem reachable_wrong_normal :
    actual.Path [some updateRefusal, none] .entry .unavailable ∧
      AdminNormal actual .unavailable ∧
      actual.step .unavailable (some (.outerFailure .retry)) .faulted ∧
      ∀ ⦃label reached⦄, actual.step .unavailable label reached →
        label = some (.outerFailure .retry) ∧ reached = .faulted := by
  refine ⟨.cons .updateRefuses (.cons .normalize (.nil _)),
    fun _ step => ?_, .unavailableFaults, ?_⟩
  · cases step
  · intro _ _ step
    cases step
    exact ⟨rfl, rfl⟩

/-- The actual refusal reaches the wrong normal form for the requested retry. -/
theorem refusal_retry_missing :
    caller.Path [updateRefusal, retrySuccess] .entry .done ∧
      ¬ ∃ word reached, actual.Path word .entry reached ∧
        visible word = [updateRefusal, retrySuccess] := by
  have retry : caller.step .retry retrySuccess .done := forward.observed ActualStep.readySucceeds
  refine ⟨.cons (forward.observed ActualStep.updateRefuses) (.cons retry (.nil _)), ?_⟩
  rintro ⟨word, reached, run, same⟩
  cases run with
  | nil => cases same
  | cons first rest =>
      cases first with
      | updateSucceeds =>
          rw [RankedProjection.visible_cons_some] at same
          cases (List.cons.inj same).1
      | updateRefuses =>
          cases rest with
          | nil => cases same
          | cons admin rest =>
              cases admin
              cases rest with
              | nil => cases same
              | cons fault _ =>
                  cases fault
                  rw [RankedProjection.visible_cons_some, RankedProjection.visible_cons_none,
                    RankedProjection.visible_cons_some] at same
                  cases (List.cons.inj (List.cons.inj same).2).1

theorem normalBack_fails : ¬ NormalBack actual caller project := by
  intro coverage
  have retry : caller.step (project State.unavailable) retrySuccess .done :=
    forward.observed ActualStep.readySucceeds
  obtain ⟨_, impossible, _⟩ := coverage reachable_wrong_normal.2.1 retry
  cases impossible

end RankedRetry
end Examples

end Minerva.Experiments.OutcomeLifting

/-- info: 'Minerva.Experiments.OutcomeLifting.projectEdges_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.projectEdges_append

/-- info: 'Minerva.Experiments.OutcomeLifting.projectEdges_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.projectEdges_word

/-- info: 'Minerva.Experiments.OutcomeLifting.recorded_projects' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.recorded_projects

/-- info: 'Minerva.Experiments.OutcomeLifting.recorded_lifts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.recorded_lifts

/-- info: 'Minerva.Experiments.OutcomeLifting.stepBack_iff_recorded_lifts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.stepBack_iff_recorded_lifts

/-- info: 'Minerva.Experiments.OutcomeLifting.path_lifts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.path_lifts

/-- info: 'Minerva.Experiments.OutcomeLifting.admin_normalizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.admin_normalizes

/-- info: 'Minerva.Experiments.OutcomeLifting.stepBack_of_normalBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.stepBack_of_normalBack

/-- info: 'Minerva.Experiments.OutcomeLifting.normalBack_of_stepBack' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.normalBack_of_stepBack

/-- info: 'Minerva.Experiments.OutcomeLifting.stepBack_iff_normalBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.stepBack_iff_normalBack

/-- info: 'Minerva.Experiments.OutcomeLifting.recorded_lifts_compose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.recorded_lifts_compose

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.forward' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.forward

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.immediate_labels_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.immediate_labels_exact

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.immediate_destinations_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.immediate_destinations_exact

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.unlabelled_futures_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.unlabelled_futures_exact

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.refusal_retry_missing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.refusal_retry_missing

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.stepBack_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.SwappedContinuations.stepBack_fails

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.forward' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.forward

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.admin_rank' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.admin_rank

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.admin_wellFounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.admin_wellFounded

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.representatives_cover' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.representatives_cover

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.representatives_reachable' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.representatives_reachable

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.reachable_wrong_normal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.reachable_wrong_normal

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.refusal_retry_missing' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.refusal_retry_missing

/-- info: 'Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.normalBack_fails' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.OutcomeLifting.Examples.RankedRetry.normalBack_fails
