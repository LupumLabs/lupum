import Minerva.Process.Deadlock.Encoding
import Minerva.Process.Scoped.Support

/-!
# A mutex and one-use completion rendezvous

The parent takes a mutex and joins a child that needs the same mutex. Holding
the guard across the join admits a stuck schedule. Releasing before the join
admits the complete rendezvous shown here. The completion output is one-use;
the final mutex token remains, so completion uses `TokensOnly`.

These closed source witnesses do not compile arbitrary `Join` scripts or
establish a reading of Rust's `JoinHandle`, panic, spawn or destructor behavior.
-/

namespace Minerva.Process.Deadlock.JoinProtocol

open MinervaOrder.Spine
open Minerva.Process.Scoped
open Minerva.Process.Deadlock.Encoding (TokensOnly)

structure Names where
  mutex : Origin
  completion : Origin
  separate : mutex ≠ completion

private def parentRelease : Process 4 := .silent ⟨0⟩ (.output ⟨1⟩ 3 3 .zero)

private def parentBody (hold : Bool) : Process 3 :=
  if hold then .input ⟨2⟩ 1 parentRelease else
    .silent ⟨0⟩ (.parallel (.output ⟨1⟩ 2 2 .zero) (.input ⟨2⟩ 1 .zero))

private def childBody : Process 3 :=
  .silent ⟨1⟩ (.parallel (.output ⟨2⟩ 2 2 .zero) (.output ⟨3⟩ 1 1 .zero))

/-- Both names are private; the single mutex token is initially free. -/
def source (names : Names) (hold : Bool) : Source where
  process := .restrict names.mutex (.restrict names.completion
    (.parallel (.output ⟨0⟩ 1 1 .zero)
      (.parallel (.input ⟨0⟩ 1 (parentBody hold)) (.input ⟨1⟩ 1 childBody))))
  prefixes_unique := by
    cases hold <;> simp [Process.prefixes, parentBody, parentRelease, childBody]
  origins_unique := by
    cases hold <;> simp [Process.origins, parentBody, parentRelease, childBody, names.separate]

private def environment (names : Names) : Environment 2 :=
  (Environment.extend Fin.elim0 names.mutex).extend names.completion

private def captured (names : Names) : Environment 3 :=
  (environment names).extend names.mutex

private def history (names : Names) : State := ⟨0, {names.mutex, names.completion}⟩

private def child (names : Names) : State :=
  expose (.input ⟨1⟩ (1 : Fin 2) childBody) (environment names)

/-- The parent has consumed the mutex token; the child has not acquired it. -/
def acquired (names : Names) (hold : Bool) : State :=
  ((expose (parentBody hold) (captured names)).merge (child names)).merge (history names)

private def waiting (names : Names) : State :=
  expose (.input ⟨2⟩ (1 : Fin 3) .zero) (captured names)

/-- The parent has released the mutex and waits only for completion. -/
def released (names : Names) : State :=
  (((expose (.output ⟨1⟩ (2 : Fin 3) 2 .zero) (captured names)).merge
    (waiting names)).merge (child names)).merge (history names)

/-- The child owns the mutex while the parent waits for completion. -/
def childAcquired (names : Names) : State :=
  ((expose childBody (captured names)).merge (waiting names)).merge (history names)

/-- The child has released the mutex and offered its one-use completion. -/
def childReturned (names : Names) : State :=
  (((expose (.output ⟨2⟩ (2 : Fin 3) 2 .zero) (captured names)).merge
    (expose (.output ⟨3⟩ (1 : Fin 3) 1 .zero) (captured names))).merge
    (waiting names)).merge (history names)

/-- The parent consumed completion; the free mutex token remains. -/
def collected (names : Names) : State :=
  (expose (.output ⟨2⟩ (2 : Fin 3) 2 .zero) (captured names)).merge (history names)

theorem parent_acquires (names : Names) (hold : Bool) :
    Step (source names hold).initial (.communicate ⟨0⟩ ⟨0⟩) (acquired names hold) := by
  convert Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 1 (1 : Fin 2) .zero (parentBody hold)
    (environment names) (environment names) ((child names).merge (history names)) rfl using 1
  · simp [source, Source.initial, expose, State.merge, State.pending, child, history,
      environment, Multiset.singleton_add]
    rw [Multiset.cons_swap]
  · cases hold <;>
      simp [acquired, captured, environment, expose, State.merge, child, history,
        Environment.extend, parentBody, parentRelease, State.pending] <;> rfl

/-- Two unmatched inputs witness the mixed mutex/completion deadlock. -/
theorem held_join_stuck (names : Names) :
    Stuck system TokensOnly (acquired names true) := by
  refine ⟨?_, ?_⟩
  · rw [State.terminal_iff]
    simp [acquired, parentBody, child, history, expose, State.merge, State.pending,
      State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]
  · intro only
    have member : Closure.input ⟨2⟩ (1 : Fin 3) parentRelease (captured names) ∈
        (acquired names true).active := by
      simp [acquired, parentBody, child, history, expose, State.merge, State.pending]
    obtain ⟨_, _, _, _, _, impossible⟩ := only _ member
    cases impossible

theorem held_join_not_deadlockFree (names : Names) :
    ¬DeadlockFree system TokensOnly (source names true).initial := by
  intro free
  have stuck := held_join_stuck names
  exact stuck.2 (free (.single (parent_acquires names true)) stuck.1)

theorem parent_releases (names : Names) :
    Step (acquired names false) (.silent ⟨0⟩) (released names) := by
  convert Step.silent ⟨0⟩
    (.parallel (.output ⟨1⟩ (2 : Fin 3) 2 .zero) (.input ⟨2⟩ 1 .zero))
    (captured names) ((child names).merge (history names)) using 1 <;>
    simp [acquired, released, parentBody, expose, State.merge, State.pending, waiting]

theorem child_acquires (names : Names) :
    Step (released names) (.communicate ⟨1⟩ ⟨1⟩) (childAcquired names) := by
  convert Step.communicate ⟨1⟩ ⟨1⟩ (2 : Fin 3) 2 (1 : Fin 2) .zero childBody
    (captured names) (environment names) ((waiting names).merge (history names)) rfl using 1
  · simp [released, child, expose, State.merge, State.pending, waiting, history]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · simp [childAcquired, expose, State.merge, captured, environment,
      Environment.extend, childBody, State.pending]
    rfl

theorem child_returns (names : Names) :
    Step (childAcquired names) (.silent ⟨1⟩) (childReturned names) := by
  convert Step.silent ⟨1⟩
    (.parallel (.output ⟨2⟩ (2 : Fin 3) 2 .zero) (.output ⟨3⟩ 1 1 .zero))
    (captured names) ((waiting names).merge (history names)) using 1 <;>
    simp [childAcquired, childReturned, childBody, expose, State.merge, State.pending]

theorem parent_joins (names : Names) :
    Step (childReturned names) (.communicate ⟨3⟩ ⟨2⟩) (collected names) := by
  convert Step.communicate ⟨3⟩ ⟨2⟩ (1 : Fin 3) 1 (1 : Fin 3) .zero .zero
    (captured names) (captured names)
    ((expose (.output ⟨2⟩ (2 : Fin 3) 2 .zero) (captured names)).merge (history names)) rfl using 1
  · simp [childReturned, waiting, expose, State.merge, State.pending, history]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · simp [collected, expose, State.merge]

/-- A complete repair schedule, including release and one-use completion consumption. -/
theorem release_before_join (names : Names) :
    system.Path [.communicate ⟨0⟩ ⟨0⟩, .silent ⟨0⟩, .communicate ⟨1⟩ ⟨1⟩,
      .silent ⟨1⟩, .communicate ⟨3⟩ ⟨2⟩] (source names false).initial (collected names) :=
  .cons (parent_acquires names false) (.cons (parent_releases names)
    (.cons (child_acquires names) (.cons (child_returns names)
      (.cons (parent_joins names) (.nil _)))))

/-- Completion retires both join offers while preserving the mutex token. -/
theorem collected_outcome (names : Names) :
    TokensOnly (collected names) ∧ (collected names).readiness = .blocked ∧
      Prefix.output ⟨3⟩ ∉ (collected names).frontier ∧
      Prefix.input ⟨2⟩ ∉ (collected names).frontier ∧
      (collected names).offers = {.output ⟨2⟩ names.mutex names.mutex} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro closure member
    simp [collected, expose, State.merge, State.pending, history] at member
    subst closure
    exact ⟨3, ⟨2⟩, 2, 2, captured names, rfl⟩
  · simp [collected, expose, State.merge, State.pending, history, State.readiness,
      State.enabled, State.offers, Closure.offer, Offer.isSilent, Offer.matches]
  · simp [collected, expose, State.merge, State.pending, history, State.frontier, Closure.head]
  · simp [collected, expose, State.merge, State.pending, history, State.frontier, Closure.head]
  · simp [collected, expose, State.merge, State.pending, history, State.offers, Closure.offer,
      captured, environment, Environment.extend]
    rfl

/-- A consumed completion cannot be offered again along any execution of either source. -/
theorem completion_retired (names : Names) (hold : Bool) {word : List Action} {after : State}
    (path : system.Path word (source names hold).initial after)
    (used : Prefix.output ⟨3⟩ ∈ consumed word) (input : InputId) (next : State) :
    ¬Step after (.communicate ⟨3⟩ input) next := by
  intro step
  have member : Prefix.output ⟨3⟩ ∈ after.prefixes :=
    step.consumed_subset (by simp [Action.consumed])
  have separate := (source names hold).run_invariants path |>.2.2.1
  exact Multiset.disjoint_left.mp separate member used

/-- The repair has a final terminal completion, with the free mutex still represented. -/
theorem repaired_hasFinalCompletion (names : Names) :
    HasFinalCompletion system TokensOnly (source names false).initial := by
  obtain ⟨only, blocked, -⟩ := collected_outcome names
  exact ⟨collected names, (release_before_join names).reach,
    ((State.readiness_blocked _).mp blocked).2, only⟩

end Minerva.Process.Deadlock.JoinProtocol

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.parent_acquires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.parent_acquires

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.held_join_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.held_join_stuck

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.held_join_not_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.held_join_not_deadlockFree

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.parent_releases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.parent_releases

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.child_acquires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.child_acquires

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.child_returns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.child_returns

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.parent_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.parent_joins

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.release_before_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.release_before_join

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.collected_outcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.collected_outcome

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.completion_retired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.completion_retired

/-- info: 'Minerva.Process.Deadlock.JoinProtocol.repaired_hasFinalCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.JoinProtocol.repaired_hasFinalCompletion
