import Minerva.Experiments.FutureEvidence.FixedAliasPublication
import Minerva.Experiments.FutureEvidence.FixedAliasPublicationReplay

set_option warningAsError true

namespace Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples

private def terminal (key : Nat) : Tree (List Nat) :=
  .node (some [key]) []

/-- The common subject must publish before either singleton child is known. -/
def fork : Tree (List Nat) :=
  .node (some [0, 1]) [terminal 0, terminal 1]

theorem fork_paths_match : fork.leafwise [] = true := by decide +kernel

theorem fork_has_no_policy : ¬ (∃ policy : Policy Nat, fork.check [] policy = true) := by
  rw [← Tree.viable_iff_exists_policy]
  decide +kernel

/-- The third key helps because it is permitted at the common prefix. -/
def thirdKey : Tree (List Nat) :=
  .node (some [0, 1, 2]) [terminal 0, terminal 1]

private def thirdKeyPolicy : Policy Nat
  | [] => some 2
  | [0] => some 0
  | [1] => some 1
  | _ => none

theorem third_key_policy : thirdKey.check [] thirdKeyPolicy = true := by decide +kernel

theorem third_key_occupied : thirdKey.viable [2] = false := by decide +kernel

/-- The first source event consumes no key. Its next event distinguishes
the continuation before the former common publication becomes due. -/
def delayed : Tree (List Nat) :=
  .node none
    [.node (some [0, 1]) [terminal 0],
     .node (some [0, 1]) [terminal 1]]

theorem delayed_strategy : delayed.check [] (delayed.strategy []) = true := by decide +kernel

private def ordered : Tree (List Nat) :=
  .node (some [4, 0, 2, 1]) [terminal 0, terminal 3]

/-- Skip occupied and losing candidates, then retain the first viable key
and the child decisions in delivery order. -/
example :
    let policy := ordered.strategy [4]
    ordered.check [4] policy = true ∧
      policy [] = some 2 ∧ policy [0] = some 0 ∧ policy [1] = some 3 ∧ policy [2] = none := by
  decide +kernel

private def request (subject : Nat) (keys : List Nat)
    (children : List (Tree (Replay.Request Nat Nat)) := []) : Tree (Replay.Request Nat Nat) :=
  .node (some ⟨subject, keys⟩) children

private def replayFork : Tree (Replay.Request Nat Nat) :=
  request 0 [0, 1] [request 0 [0], request 0 [1]]

theorem incompatible_replays : ¬ (∃ policy : Policy Nat, Replay.check replayFork [] policy = true) := by
  rw [← Replay.viable_iff_exists_policy]
  decide +kernel

private def compatibleReplay : Tree (Replay.Request Nat Nat) :=
  request 0 [0, 1] [request 0 [1] [request 1 [0]]]

private def compatiblePolicy : Policy Nat
  | [] => some 1
  | [0, 0] => some 0
  | _ => none

/-- The replay uses the held key and needs no allocation decision. -/
theorem replay_keeps_assigned_key : Replay.check compatibleReplay [] compatiblePolicy = true :=
  by decide +kernel

/-- The synthesized witness serves the same visible prefixes in both games. -/
example :
    let compiled := Replay.compile compatibleReplay []
    let policy := compiled.strategy []
    compiled.check [] policy = true ∧ Replay.check compatibleReplay [] policy = true ∧
      policy [] = some 1 ∧ policy [0] = none ∧ policy [0, 0] = some 0 := by
  decide +kernel

private def independentFirstPublications : Tree (Replay.Request Nat Nat) :=
  .node none [request 0 [0], request 0 [1]]

theorem independent_first_publications : Replay.viable independentFirstPublications [] = true :=
  by decide +kernel

theorem incompatible_initial_key :
    Replay.viable (request 0 [1]) [(0, 0)] = false := by decide +kernel

private def deliveryThenPublication : Tree (Replay.Request Nat Nat) :=
  .node none [request 0 [0]]

/-- A source-only event leaves first-publication status unchanged. -/
theorem source_event_only : Replay.viable deliveryThenPublication [(1, 0)] = false :=
  by decide +kernel

end Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.fork_paths_match' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.fork_paths_match

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.fork_has_no_policy' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.fork_has_no_policy

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.third_key_policy' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.third_key_policy

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.third_key_occupied' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.third_key_occupied

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.delayed_strategy' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.delayed_strategy

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.incompatible_replays' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.incompatible_replays

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.replay_keeps_assigned_key' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.replay_keeps_assigned_key

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.independent_first_publications' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.independent_first_publications

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.incompatible_initial_key' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.incompatible_initial_key

/-- info: 'Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.source_event_only' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.FixedAliasPublication.Examples.source_event_only
