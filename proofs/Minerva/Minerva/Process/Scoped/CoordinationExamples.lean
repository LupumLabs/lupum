import Minerva.Process.Scoped.CoordinationRefinement
import Minerva.Process.Scoped.Offers
import Mathlib.Data.Fin.VecNotation

/-! Regressions for choice, merged destinations and inert residual receivers. -/

namespace Minerva.Process.Scoped.CoordinationGraph.Examples

def diamond : Graph 4 4 where
  initial := 0
  source := ![0, 0, 1, 2]
  target := ![1, 2, 3, 3]
  rank vertex := 3 - vertex.val
  decreases edge := by fin_cases edge <;> decide

theorem diamond_left : diamond.system.Path [0, 2] 0 3 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

theorem diamond_right : diamond.system.Path [1, 3] 0 3 :=
  .cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

theorem merged_destination :
    (∃ after, Scoped.system.Path (entryAction diamond .initial :: [0, 2].flatMap (edgeWord diamond))
      (source diamond).initial (state diamond after) ∧ after.phase = .done 3) ∧
    (∃ after, Scoped.system.Path (entryAction diamond .initial :: [1, 3].flatMap (edgeWord diamond))
      (source diamond).initial (state diamond after) ∧ after.phase = .done 3) := by
  obtain ⟨left, leftPath, leftPhase, _⟩ := realize diamond diamond_left
  obtain ⟨right, rightPath, rightPhase, _⟩ := realize diamond diamond_right
  exact ⟨⟨left, leftPath, leftPhase⟩, ⟨right, rightPath, rightPhase⟩⟩

theorem seven_reductions :
    (entryAction diamond .initial :: [0, 2].flatMap (edgeWord diamond)).length = 7 :=
  realization_length diamond [0, 2]

theorem losing_receiver_never_fires {pool : Multiset (Listener 4 4)}
    {after : Configuration 4 4} {word : List Action}
    (path : (machine diamond).Path word ⟨.mark 0, pool⟩ after) :
    Prefix.input ⟨5⟩ ∉ Scoped.consumed word :=
  selected_race_quiet diamond 0 1 rfl path

def residual : Configuration 4 4 := ⟨.done 3, {.entry 2, .race 1}⟩

theorem residual_reachable :
    Scoped.system.Path (entryAction diamond .initial :: [0, 2].flatMap (edgeWord diamond))
      (source diamond).initial (state diamond residual) := by
  have enter0 : Advance diamond (initial diamond) (entryAction diamond .initial)
      ⟨.race 0, {.race 0, .race 1, .entry 1, .entry 2, .entry 3}⟩ := by
    convert Advance.enter (graph := diamond) .initial {.entry 1, .entry 2, .entry 3} using 1 <;>
      (simp only [initial, Configuration.mk.injEq]; decide)
  have choose0 : Advance diamond
      ⟨.race 0, {.race 0, .race 1, .entry 1, .entry 2, .entry 3}⟩ (raceAction 0 0)
      ⟨.mark 0, {.race 1, .entry 1, .entry 2, .entry 3}⟩ :=
    .race 0 0 _ rfl
  have mark0 := Advance.mark (graph := diamond) 0 {.race 1, .entry 1, .entry 2, .entry 3}
  have enter1 : Advance diamond ⟨.enter (.edge 0), {.race 1, .entry 1, .entry 2, .entry 3}⟩
      (entryAction diamond (.edge 0)) ⟨.race 1, {.race 2, .race 1, .entry 2, .entry 3}⟩ := by
    convert Advance.enter (graph := diamond) (.edge 0) {.race 1, .entry 2, .entry 3} using 1 <;>
      (simp only [Configuration.mk.injEq]; decide)
  have choose2 : Advance diamond ⟨.race 1, {.race 2, .race 1, .entry 2, .entry 3}⟩
      (raceAction 1 2) ⟨.mark 2, {.race 1, .entry 2, .entry 3}⟩ :=
    .race 1 2 _ rfl
  have mark2 := Advance.mark (graph := diamond) 2 {.race 1, .entry 2, .entry 3}
  have enter3 : Advance diamond ⟨.enter (.edge 2), {.race 1, .entry 2, .entry 3}⟩
      (entryAction diamond (.edge 2)) residual := by
    convert Advance.enter (graph := diamond) (.edge 2) {.entry 2, .race 1} using 1 <;>
      (simp only [residual, Configuration.mk.injEq]; decide)
  exact (run_iff diamond _ _).mpr ⟨residual,
    .cons enter0 (.cons choose0 (.cons mark0 (.cons enter1
      (.cons choose2 (.cons mark2 (.cons enter3 (.nil _))))))), rfl⟩

theorem residual_blocked : (state diamond residual).readiness = .blocked := by decide

theorem unreachable_marker : ¬ ∃ next, Step (source diamond).initial (.silent ⟨0⟩) next := by
  rintro ⟨next, step⟩
  have impossible : Prefix.silent ⟨0⟩ ∉ (source diamond).initial.frontier := by decide
  exact impossible (step.consumed_active (by simp [Action.consumed]))

def parallelEdges : Graph 2 2 where
  initial := 0
  source _ := 0
  target _ := 1
  rank vertex := 1 - vertex.val
  decreases _ := by decide

theorem parallel_edges_distinct :
    parallelEdges.source 0 = parallelEdges.source 1 ∧
      parallelEdges.target 0 = parallelEdges.target 1 ∧
      markerAction (0 : Fin 2) ≠ markerAction (1 : Fin 2) := by decide

theorem parallel_edges_realized (edge : Fin 2) :
    ∃ after, Scoped.system.Path (entryAction parallelEdges .initial :: edgeWord parallelEdges edge)
      (source parallelEdges).initial (state parallelEdges after) ∧ after.phase = .done 1 := by
  have path : parallelEdges.system.Path [edge] 0 1 := .cons ⟨rfl, rfl⟩ (.nil _)
  obtain ⟨after, run, phase, _⟩ := realize parallelEdges path
  exact ⟨after, by simpa using run, phase⟩

def singleton : Graph 1 0 where
  initial := 0
  source := Fin.elim0
  target := Fin.elim0
  rank _ := 0
  decreases := Fin.elim0

theorem empty_path_realized :
    ∃ after, Scoped.system.Path [entryAction singleton .initial] (source singleton).initial
      (state singleton after) ∧ after.phase = .done 0 := by
  obtain ⟨after, path, phase, _⟩ := realize singleton (.nil 0)
  exact ⟨after, path, phase⟩

theorem self_loop_rejected {vertices edges : ℕ} (graph : Graph vertices edges) (edge : Fin edges) :
    graph.source edge ≠ graph.target edge := by
  intro same
  have decreases := graph.decreases edge
  rw [same] at decreases
  exact (Nat.lt_irrefl _ decreases)

end Minerva.Process.Scoped.CoordinationGraph.Examples

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.diamond_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.diamond_left

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.diamond_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.diamond_right

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.merged_destination' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.merged_destination

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.seven_reductions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.seven_reductions

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.losing_receiver_never_fires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.losing_receiver_never_fires

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.residual_blocked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.residual_blocked

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.unreachable_marker' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.unreachable_marker

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.parallel_edges_distinct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.parallel_edges_distinct

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.parallel_edges_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.parallel_edges_realized

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.empty_path_realized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.empty_path_realized

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.self_loop_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.self_loop_rejected

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.Examples.residual_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.Examples.residual_reachable
