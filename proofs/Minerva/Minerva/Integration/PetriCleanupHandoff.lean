import Minerva.Integration.PetriCleanupCustody
import Minerva.Process.Scoped.HandoffIsolation

/-!
# Cleanup custody through a finite scoped relay

Every reduction of the closed relay projects to one custody event. The complete
marking is framed throughout. The final carrying output retains the obligation;
its blocked readiness is not evidence of cleanup completion. Native owner
association and interleaved provider execution remain separate obligations.
Private frames are projected using component tags; their labels alone carry no
custody authority.
-/

namespace Minerva.Integration.PetriCleanupHandoff

open Minerva.Integration.PetriCleanup Minerva.Integration.PetriCleanupCustody
open Minerva.Process.Scoped.Handoff

def custody : Stage → Custody
  | .invocation | .collected => .invocation
  | .residual => .residual

def snapshot {R : Type*} (marking : Place R → ℕ) (stage : Stage) : State R :=
  ⟨marking, custody stage⟩

def decode {R : Type*} (action : Minerva.Process.Scoped.Action) : Option (Event R) :=
  if action = retain then some .retain
  else if action = collect then some .collect
  else none

def decodeRelay {R : Type*} : Minerva.Process.Scoped.Interleaving.Event → Option (Event R)
  | .inl action => decode action
  | .inr _ => none

variable {R : Type*} [DecidableEq R]

theorem advance_projects (marking : Place R → ℕ) {before after : Stage}
    {action : Minerva.Process.Scoped.Action} (advance : Advance before action after) :
    ∃ event, decode action = some event ∧
      Step (snapshot marking before) event (snapshot marking after) := by
  cases advance with
  | retain => exact ⟨.retain, by simp [decode], .retain marking⟩
  | collect => exact ⟨.collect, by simp [decode, retain, collect], .collect marking⟩

theorem step_projects (names : Names) (marking : Place R → ℕ) {stage : Stage}
    {action : Minerva.Process.Scoped.Action} {next : Minerva.Process.Scoped.State}
    (step : Minerva.Process.Scoped.Step (state names stage) action next) :
    ∃ after event, next = state names after ∧ decode action = some event ∧
      Step (snapshot marking stage) event (snapshot marking after) := by
  obtain ⟨after, advance, equation⟩ := (step_iff names stage action next).mp step
  obtain ⟨event, decoded, projected⟩ := advance_projects marking advance
  exact ⟨after, event, equation, decoded, projected⟩

theorem path_projects (names : Names) (marking : Place R → ℕ) {stage : Stage}
    {word : List Minerva.Process.Scoped.Action} {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path word (state names stage) next) :
    ∃ after, next = state names after ∧
      (word.filterMap (decode (R := R))).length = word.length ∧
      Trace (snapshot marking stage) (word.filterMap decode) (snapshot marking after) := by
  generalize equation : state names stage = before at path
  induction path generalizing stage with
  | nil => exact ⟨stage, equation.symm, rfl, .nil _⟩
  | cons first tail ih =>
      rw [← equation] at first
      obtain ⟨middle, event, represented, decoded, projected⟩ := step_projects names marking first
      obtain ⟨after, final, length, rest⟩ := ih represented.symm
      refine ⟨after, final, ?_, ?_⟩
      · simp [decoded, length]
      · simpa only [List.filterMap_cons, decoded] using Trace.cons projected rest

omit [DecidableEq R] in
theorem observations_decode (word : List Minerva.Process.Scoped.Action) :
    observations (word.filterMap (decode (R := R))) = [] := by
  induction word with
  | nil => rfl
  | cons action word ih =>
      by_cases first : action = retain
      · have decoded : decode (R := R) action = some .retain := by simp [decode, first]
        simpa only [List.filterMap_cons, decoded, observations] using ih
      · by_cases second : action = collect
        · have decoded : decode (R := R) action = some .collect := by
            simp only [decode, if_neg first, if_pos second]
          simpa only [List.filterMap_cons, decoded, observations] using ih
        · have decoded : decode (R := R) action = none := by simp [decode, first, second]
          simpa only [List.filterMap_cons, decoded] using ih

theorem path_projects_run (names : Names) (marking : Place R → ℕ) {stage : Stage}
    {word : List Minerva.Process.Scoped.Action} {next : Minerva.Process.Scoped.State}
    (path : Minerva.Process.Scoped.system.Path word (state names stage) next) :
    ∃ after, next = state names after ∧
      MinervaOrder.PetriNet.Runs net (snapshot marking stage).marking
        (observations (word.filterMap decode)) (snapshot marking after).marking := by
  obtain ⟨after, equation, _, trace⟩ := path_projects names marking path
  exact ⟨after, equation, trace.project⟩

omit [DecidableEq R] in
theorem interleaving_decodes (events : List Minerva.Process.Scoped.Interleaving.Event) :
    events.filterMap (decodeRelay (R := R)) =
      (events.filterMap Minerva.Process.Scoped.Interleaving.left).filterMap decode := by
  induction events with
  | nil => rfl
  | cons event events ih =>
      cases event <;> simp only [List.filterMap_cons, decodeRelay,
        Minerva.Process.Scoped.Interleaving.left] at * <;> rw [ih]

theorem interleaving_projects (names : Names) (marking : Place R → ℕ) {before after : Stage}
    {frame afterFrame : Minerva.Process.Scoped.State}
    {events : List Minerva.Process.Scoped.Interleaving.Event}
    (path : Minerva.Process.Scoped.Interleaving.system.Path events
      (state names before, frame) (state names after, afterFrame)) :
    (events.filterMap (decodeRelay (R := R))).length +
        (events.filterMap Minerva.Process.Scoped.Interleaving.right).length = events.length ∧
      Trace (snapshot marking before) (events.filterMap decodeRelay) (snapshot marking after) := by
  obtain ⟨decodedAfter, same, count, projected⟩ :=
    path_projects names marking (Minerva.Process.Scoped.Interleaving.path_components path).1
  have sameStage := state_injective names same
  subst decodedAfter
  constructor
  · rw [interleaving_decodes, count]
    exact Minerva.Process.Scoped.Interleaving.partition_length events
  · rwa [interleaving_decodes]

structure Projection (names : Names) (marking : Place R → ℕ) (stage : Stage)
    (frame : Minerva.Process.Scoped.State) (word : List Minerva.Process.Scoped.Action)
    (next : Minerva.Process.Scoped.State) where
  after : Stage
  afterFrame : Minerva.Process.Scoped.State
  events : List Minerva.Process.Scoped.Interleaving.Event
  erased : events.map Minerva.Process.Scoped.Interleaving.action = word
  execution : Minerva.Process.Scoped.Interleaving.system.Path events
    (state names stage, frame) (state names after, afterFrame)
  isolated : Minerva.Process.Scoped.Isolated (state names after) afterFrame
  represented : next = (state names after).merge afterFrame
  accounted : (events.filterMap (decodeRelay (R := R))).length +
    (events.filterMap Minerva.Process.Scoped.Interleaving.right).length = word.length
  trace : Trace (snapshot marking stage) (events.filterMap decodeRelay) (snapshot marking after)

theorem isolated_path_projects (names : Names) (marking : Place R → ℕ) {stage : Stage}
    {frame next : Minerva.Process.Scoped.State} {word : List Minerva.Process.Scoped.Action}
    (isolated : Minerva.Process.Scoped.Isolated (state names stage) frame)
    (path : Minerva.Process.Scoped.system.Path word ((state names stage).merge frame) next) :
    Nonempty (Projection names marking stage frame word next) := by
  obtain ⟨after, afterFrame, events, erased, tagged, separate, represented, _⟩ :=
    isolated_path_partition names isolated path
  obtain ⟨count, projected⟩ := interleaving_projects names marking tagged
  refine ⟨⟨after, afterFrame, events, erased, tagged, separate, represented, ?_, projected⟩⟩
  simpa only [← erased, List.length_map] using count

theorem Projection.project {names : Names} {marking : Place R → ℕ} {stage : Stage}
    {frame next : Minerva.Process.Scoped.State} {word : List Minerva.Process.Scoped.Action}
    (projection : Projection names marking stage frame word next) :
    MinervaOrder.PetriNet.Runs net (snapshot marking stage).marking
      (observations (projection.events.filterMap decodeRelay))
      (snapshot marking projection.after).marking :=
  projection.trace.project

end Minerva.Integration.PetriCleanupHandoff

/-- info: 'Minerva.Integration.PetriCleanupHandoff.advance_projects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.advance_projects

/-- info: 'Minerva.Integration.PetriCleanupHandoff.step_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.step_projects

/-- info: 'Minerva.Integration.PetriCleanupHandoff.path_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.path_projects

/-- info: 'Minerva.Integration.PetriCleanupHandoff.observations_decode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.observations_decode

/-- info: 'Minerva.Integration.PetriCleanupHandoff.path_projects_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.path_projects_run

/-- info: 'Minerva.Integration.PetriCleanupHandoff.interleaving_decodes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.interleaving_decodes

/-- info: 'Minerva.Integration.PetriCleanupHandoff.interleaving_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.interleaving_projects

/-- info: 'Minerva.Integration.PetriCleanupHandoff.isolated_path_projects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.isolated_path_projects

/-- info: 'Minerva.Integration.PetriCleanupHandoff.Projection.project' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriCleanupHandoff.Projection.project
