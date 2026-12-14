import Minerva.Transition.InfiniteLifting

set_option autoImplicit false

/-!
A natural potential decreases on every full-empty legal reply at a related
boundary. It covers the complete reached concrete/abstract/memory triple.
Nonempty replies may replenish the potential. The existing recording and fold
compute both the potential and a numeric productivity modulus; no new trajectory
or observation-progress assumption is introduced.
-/

namespace Minerva.Transition.GuardedProductivity

open MinervaOrder.Spine InfiniteRecording

universe u v w x q l

variable {C : Type u} {A : Type v} {D : Type w} {B : Type x} {M : Type q}
  {concrete : LTS C A} {initial : C} {run : concrete.InfiniteRun initial}

/-- Every related legal edge whose full reply is empty decreases the reached potential. -/
def EmptyDescent (selector : FragmentSelector C A D B M) (concrete : LTS C A)
    (related : C → D → M → Prop) (rank : C → D → M → Nat) : Prop :=
  ∀ {first last : C} {state : D} {memory : M} {event : A},
    related first state memory → concrete.step first event last →
    let reply := selector.reply first state memory event last
    reply.edges = [] →
      rank last (RecordedEdges.finish state reply.edges) reply.memory < rank first state memory

variable (recording : Recording run) (selector : FragmentSelector C A D B M)
  (initialAbstract : D) (initialMemory : M) (rank : C → D → M → Nat)

/-- The potential reads the exact reached boundary and threaded memory of the existing fold. -/
def boundaryRank (n : Nat) : Nat :=
  let reply := recording.selected selector initialAbstract initialMemory n
  rank (run.state n) (RecordedEdges.finish initialAbstract reply.edges) reply.memory

/-- Each requested transition allows the current potential plus one more concrete edge. -/
def modulus : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let n := modulus k
      n + boundaryRank recording selector initialAbstract initialMemory rank n + 1

private def fragment (n : Nat) : FragmentReply D B M :=
  let before := recording.selected selector initialAbstract initialMemory n
  selector.reply (run.state n) (RecordedEdges.finish initialAbstract before.edges) before.memory
    (recording.label n) (run.state (n + 1))

variable {O : Type l} {abstract : LTS D B} {related : C → D → M → Prop}
  {observeConcrete : A → List O} {observeAbstract : B → List O}
  (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
  (reached : related initial initialAbstract initialMemory)
  (descent : EmptyDescent selector concrete related rank)

include lawful reached descent in
/-- Empty replies decrease the potential even when they change concrete state or memory. -/
theorem empty_step_decreases (n : Nat)
    (empty : (selector.reply (run.state n)
      (RecordedEdges.finish initialAbstract
        (recording.selected selector initialAbstract initialMemory n).edges)
      (recording.selected selector initialAbstract initialMemory n).memory
      (recording.label n) (run.state (n + 1))).edges = []) :
    boundaryRank recording selector initialAbstract initialMemory rank (n + 1) <
      boundaryRank recording selector initialAbstract initialMemory rank n := by
  have current := (recording.selected_lawful lawful reached n).2.1
  have lowered := descent current (recording.step n) empty
  dsimp only [boundaryRank]
  rw [recording.selected_succ]
  change rank (run.state (n + 1))
    (RecordedEdges.finish initialAbstract
      ((recording.selected selector initialAbstract initialMemory n).edges ++
        (fragment recording selector initialAbstract initialMemory n).edges))
    (fragment recording selector initialAbstract initialMemory n).memory < _
  rw [RecordedEdges.finish_append]
  exact lowered

include lawful reached descent in
private theorem gap_aux (fuel n : Nat)
    (bound : boundaryRank recording selector initialAbstract initialMemory rank n ≤ fuel) :
    (recording.selected selector initialAbstract initialMemory n).edges.length + 1 ≤
      (recording.selected selector initialAbstract initialMemory (n + fuel + 1)).edges.length := by
  induction fuel generalizing n with
  | zero =>
      cases shape : (fragment recording selector initialAbstract initialMemory n).edges with
      | nil =>
          have lowered := empty_step_decreases recording selector initialAbstract initialMemory rank
            lawful reached descent n shape
          omega
      | cons edge rest =>
          rw [Nat.add_zero, recording.selected_edges_succ]
          change _ ≤ ((recording.selected selector initialAbstract initialMemory n).edges ++
            (fragment recording selector initialAbstract initialMemory n).edges).length
          rw [shape, List.length_append, List.length_cons]
          omega
  | succ fuel ih =>
      cases shape : (fragment recording selector initialAbstract initialMemory n).edges with
      | nil =>
          have lowered := empty_step_decreases recording selector initialAbstract initialMemory rank
            lawful reached descent n shape
          have later := ih (n + 1) (by omega)
          have unchanged :
              (recording.selected selector initialAbstract initialMemory (n + 1)).edges.length =
                (recording.selected selector initialAbstract initialMemory n).edges.length := by
            rw [recording.selected_edges_succ]
            change ((_ ++ (fragment recording selector initialAbstract initialMemory n).edges).length) = _
            rw [shape, List.append_nil]
          rw [unchanged] at later
          have index : n + 1 + fuel + 1 = n + (fuel + 1) + 1 := by omega
          simpa only [index] using later
      | cons edge rest =>
          have grew :
              (recording.selected selector initialAbstract initialMemory n).edges.length + 1 ≤
                (recording.selected selector initialAbstract initialMemory (n + 1)).edges.length := by
            rw [recording.selected_edges_succ]
            change _ ≤ ((_ ++ (fragment recording selector initialAbstract initialMemory n).edges).length)
            rw [shape, List.length_append, List.length_cons]
            omega
          exact grew.trans (InfiniteLifting.selected_edges_length_mono recording selector
            initialAbstract initialMemory (n + 1) (n + (fuel + 1) + 1) (by omega))

include lawful reached descent in
/-- From any boundary, at most its potential plus one concrete edges ensure another full edge. -/
theorem gap_growth (n : Nat) :
    (recording.selected selector initialAbstract initialMemory n).edges.length + 1 ≤
      (recording.selected selector initialAbstract initialMemory
        (n + boundaryRank recording selector initialAbstract initialMemory rank n + 1)).edges.length :=
  gap_aux recording selector initialAbstract initialMemory rank lawful reached descent _ n (Nat.le_refl _)

include lawful reached descent in
/-- The computed modulus supplies the existing full-transition productivity contract. -/
theorem modulus_enough (k : Nat) :
    k ≤ (recording.selected selector initialAbstract initialMemory
      (modulus recording selector initialAbstract initialMemory rank k)).edges.length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have grew := gap_growth recording selector initialAbstract initialMemory rank lawful reached descent
        (modulus recording selector initialAbstract initialMemory rank k)
      change k + 1 ≤ _
      exact (Nat.add_le_add_right ih 1).trans grew

include lawful reached descent in
/-- Global empty descent derives productivity; it does not assume an unbounded selected length. -/
theorem productive : InfiniteLifting.Productive recording selector initialAbstract initialMemory := by
  intro k
  exact ⟨modulus recording selector initialAbstract initialMemory rank k,
    modulus_enough recording selector initialAbstract initialMemory rank lawful reached descent k⟩

end Minerva.Transition.GuardedProductivity

/-- info: 'Minerva.Transition.GuardedProductivity.EmptyDescent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.EmptyDescent

/-- info: 'Minerva.Transition.GuardedProductivity.boundaryRank' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.boundaryRank

/-- info: 'Minerva.Transition.GuardedProductivity.modulus' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.modulus

/-- info: 'Minerva.Transition.GuardedProductivity.empty_step_decreases' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.empty_step_decreases

/-- info: 'Minerva.Transition.GuardedProductivity.gap_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.gap_growth

/-- info: 'Minerva.Transition.GuardedProductivity.modulus_enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.modulus_enough

/-- info: 'Minerva.Transition.GuardedProductivity.productive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.GuardedProductivity.productive
