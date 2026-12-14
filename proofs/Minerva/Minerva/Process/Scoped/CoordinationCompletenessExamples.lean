import Minerva.Process.Scoped.CoordinationCompleteness
import Minerva.Process.Scoped.Concurrency
import Minerva.Process.Scoped.Isolation
import Minerva.Process.Scoped.Offers
import Mathlib.Data.Fin.VecNotation

/-!
# Completeness controls over actual scoped reductions

The truncated interpretation is sound but omits a real successor. The complete
diamond comes from separately consumed silent closures. Its two ordered words
remain distinct even though their endpoint is the same. A blocked input survives
every finite execution with an isolated peer, which can still make progress.
-/

namespace Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples

open MinervaOrder.Spine

private def empty : State := ⟨0, 0⟩

private def single (id : SilentId) : State :=
  State.pending (.silent id .zero (Fin.elim0 : Environment 0))

private theorem no_inputs : InputsOnly (0 : Multiset Closure) := by
  simp [InputsOnly]

private theorem empty_terminal : Scoped.system.Terminal empty :=
  no_inputs.terminal 0

private theorem single_step_iff (id : SilentId) (action : Action) (next : State) :
    Step (single id) action next ↔ action = .silent id ∧ next = empty := by
  simpa [single, empty, State.pending, State.merge, expose] using
    no_inputs.silent_step_iff id .zero (Fin.elim0 : Environment 0) 0 action next

private theorem single_step (id : SilentId) : Step (single id) (.silent id) empty :=
  (single_step_iff id _ _).mpr ⟨rfl, rfl⟩

private theorem single_known (id : SilentId) : (single id).Known := by
  intro closure member
  have same : closure = .silent id .zero (Fin.elim0 : Environment 0) := by
    simpa [single, State.pending] using member
  subst closure
  exact fun i => Fin.elim0 i

private theorem singles_isolated (left right : SilentId) : Isolated (single left) (single right) :=
  ⟨single_known left, single_known right, by
    simp [single, State.pending, State.originInventory, Closure.origins, Process.origins]⟩

def truncated : Graph 1 0 where
  initial := 0
  source := Fin.elim0
  target := Fin.elim0
  rank _ := 0
  decreases := Fin.elim0

def truncatedMeaning : Interpretation truncated Scoped.system where
  endpoint _ := single ⟨0⟩
  event := Fin.elim0
  steps edge := Fin.elim0 edge

theorem truncated_terminal_is_semantically_live :
    truncated.system.Terminal 0 ∧
      (∃ action next, Scoped.system.step (truncatedMeaning.endpoint 0) action next) ∧
      ¬truncatedMeaning.OutgoingComplete := by
  refine ⟨?_, ⟨.silent ⟨0⟩, empty, single_step ⟨0⟩⟩, ?_⟩
  · intro edge
    exact Fin.elim0 edge
  · intro complete
    obtain ⟨edge, _⟩ := complete 0 (.silent ⟨0⟩) empty (single_step ⟨0⟩)
    exact Fin.elim0 edge

def diamond : Graph 4 4 where
  initial := 0
  source := ![0, 0, 1, 2]
  target := ![1, 2, 3, 3]
  rank := ![2, 1, 1, 0]
  decreases edge := by fin_cases edge <;> decide

def diamondMeaning : Interpretation diamond Scoped.system where
  endpoint := ![(single ⟨0⟩).merge (single ⟨1⟩), single ⟨1⟩, single ⟨0⟩, empty]
  event := ![.silent ⟨0⟩, .silent ⟨1⟩, .silent ⟨1⟩, .silent ⟨0⟩]
  steps edge := by
    have square := separated_square (single_step ⟨0⟩) (single_step ⟨1⟩) empty
    fin_cases edge
    · simpa [Scoped.system, diamond, single, empty, State.merge, State.pending] using square.1
    · simpa [Scoped.system, diamond, single, empty, State.merge, State.pending] using square.2.2.1
    · simpa [Scoped.system, diamond, single, empty, State.merge, State.pending] using square.2.1
    · simpa [Scoped.system, diamond, single, empty, State.merge, State.pending] using square.2.2.2

theorem diamond_complete : diamondMeaning.OutgoingComplete := by
  intro vertex action next step
  fin_cases vertex
  · change Step ((single ⟨0⟩).merge (single ⟨1⟩)) action next at step
    rcases ((singles_isolated ⟨0⟩ ⟨1⟩).step_iff action next).mp step with
      ⟨after, first, result⟩ | ⟨after, second, result⟩
    · obtain ⟨rfl, rfl⟩ := (single_step_iff ⟨0⟩ _ _).mp first
      refine ⟨0, rfl, rfl, ?_⟩
      simpa [diamondMeaning, diamond, single, empty, State.merge, State.pending] using result.symm
    · obtain ⟨rfl, rfl⟩ := (single_step_iff ⟨1⟩ _ _).mp second
      refine ⟨1, rfl, rfl, ?_⟩
      simpa [diamondMeaning, diamond, single, empty, State.merge, State.pending] using result.symm
  · change Step (single ⟨1⟩) action next at step
    obtain ⟨rfl, rfl⟩ := (single_step_iff ⟨1⟩ _ _).mp step
    exact ⟨2, rfl, rfl, rfl⟩
  · change Step (single ⟨0⟩) action next at step
    obtain ⟨rfl, rfl⟩ := (single_step_iff ⟨0⟩ _ _).mp step
    exact ⟨3, rfl, rfl, rfl⟩
  · exact False.elim (empty_terminal action next step)

private theorem diamond_left : diamond.system.Path [0, 2] 0 3 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

private theorem diamond_right : diamond.system.Path [1, 3] 0 3 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

theorem diamond_retains_distinct_ordered_words :
    diamond.system.Path [0, 2] 0 3 ∧ diamond.system.Path [1, 3] 0 3 ∧
      Scoped.system.Path [.silent ⟨0⟩, .silent ⟨1⟩]
        (diamondMeaning.endpoint 0) (diamondMeaning.endpoint 3) ∧
      Scoped.system.Path [.silent ⟨1⟩, .silent ⟨0⟩]
        (diamondMeaning.endpoint 0) (diamondMeaning.endpoint 3) ∧
      ([0, 2] : List (Fin 4)) ≠ [1, 3] ∧
      ([Action.silent ⟨0⟩, .silent ⟨1⟩] : List Action) ≠ [.silent ⟨1⟩, .silent ⟨0⟩] := by
  refine ⟨diamond_left, diamond_right, ?_, ?_, by decide, by decide⟩
  · exact diamondMeaning.path_project diamond_left
  · exact diamondMeaning.path_project diamond_right

theorem diamond_lifts_exact_word {word : List Action} {next : State}
    (path : Scoped.system.Path word (diamondMeaning.endpoint 0) next) :
    ∃ finish arrows, diamond.system.Path arrows 0 finish ∧
      arrows.map diamondMeaning.event = word ∧ diamondMeaning.endpoint finish = next :=
  diamondMeaning.path_lift diamond_complete path

theorem diamond_terminal_agrees :
    diamond.system.Terminal 3 ∧ Scoped.system.Terminal (diamondMeaning.endpoint 3) :=
  ⟨(diamondMeaning.terminal_iff diamond_complete 3).mpr empty_terminal, empty_terminal⟩

private def blockedSource : Source where
  process := .restrict ⟨7⟩ (.input ⟨9⟩ 0 .zero)
  prefixes_unique := by simp [Process.prefixes]
  origins_unique := by simp [Process.origins]

private def blocked : State := blockedSource.initial

private theorem blocked_readiness : blocked.readiness = .blocked := by decide

private theorem blocked_terminal : Scoped.system.Terminal blocked :=
  ((State.readiness_blocked blocked).mp blocked_readiness).2

private theorem blocked_isolated : Isolated blocked (single ⟨0⟩) :=
  ⟨blockedSource.initial_known, single_known ⟨0⟩, by
    simp [blocked, blockedSource, Source.initial, expose, single, State.pending,
      State.originInventory, Closure.origins, Process.origins]⟩

private theorem blocked_reach_eq {after : State} (reach : Scoped.system.Reach blocked after) :
    after = blocked := by
  obtain ⟨word, path⟩ := (LTS.reach_iff_path Scoped.system).mp reach
  cases path with
  | nil => rfl
  | cons first _ => exact False.elim (blocked_terminal _ _ first)

theorem blocked_component_survives_isolated_execution {word : List Action} {next : State}
    (path : Scoped.system.Path word (blocked.merge (single ⟨0⟩)) next) :
    ∃ peer, next = blocked.merge peer ∧ Isolated blocked peer ∧
      blocked.readiness = .blocked := by
  obtain ⟨afterLeft, afterRight, projected, isolated, represented⟩ :=
    blocked_isolated.path_decompose path
  have same := blocked_reach_eq (independent_path_components projected).1
  change afterLeft = blocked at same
  subst afterLeft
  exact ⟨afterRight, represented, isolated, blocked_readiness⟩

theorem blocked_component_allows_peer_progress :
    blocked.readiness = .blocked ∧ (blocked.merge (single ⟨0⟩)).readiness = .enabled ∧
      Step (blocked.merge (single ⟨0⟩)) (.silent ⟨0⟩) (blocked.merge empty) ∧
      (blocked.merge empty).readiness = .blocked := by
  have progress : Step (blocked.merge (single ⟨0⟩)) (.silent ⟨0⟩) (blocked.merge empty) := by
    simpa only [State.merge_comm] using (single_step ⟨0⟩).frame blocked
  exact ⟨blocked_readiness,
    (State.readiness_enabled _).mpr ⟨.silent ⟨0⟩, blocked.merge empty, progress⟩,
    progress, by decide⟩

end Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.truncated_terminal_is_semantically_live' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.truncated_terminal_is_semantically_live

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_complete

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_retains_distinct_ordered_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_retains_distinct_ordered_words

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_lifts_exact_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_lifts_exact_word

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_terminal_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.diamond_terminal_agrees

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.blocked_component_survives_isolated_execution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.blocked_component_survives_isolated_execution

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.blocked_component_allows_peer_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.CompletenessExamples.blocked_component_allows_peer_progress
