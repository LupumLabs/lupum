import Minerva.Transition.Matching

/-! Empty replies, multi-step replies and retained matching memory across actual suffixes. -/

namespace Minerva.Transition.Examples

open MinervaOrder.Spine

inductive ConcreteEvent where
  | silent
  | publish

def concrete : LTS (Nat × Nat) ConcreteEvent where
  step first event last := last = match event with
    | .silent => (first.1, first.2 + 1)
    | .publish => (first.1 + 1, first.2 + 1)

inductive AbstractEvent where
  | prepare
  | commit

inductive AbstractStep : (Nat × Bool) → AbstractEvent → (Nat × Bool) → Prop where
  | prepare (count : Nat) : AbstractStep (count, false) .prepare (count, true)
  | commit (count : Nat) : AbstractStep (count, true) .commit (count + 1, false)

def abstract : LTS (Nat × Bool) AbstractEvent := ⟨AbstractStep⟩

def selector : Selector (Nat × Nat) ConcreteEvent (Nat × Bool) AbstractEvent Nat where
  reply _ state memory event _ := match event with
    | .silent => ⟨[], state, memory + 1⟩
    | .publish => ⟨[.prepare, .commit], (state.1 + 1, false), memory + 1⟩

def related (concreteState : Nat × Nat) (abstractState : Nat × Bool) (memory : Nat) : Prop :=
  abstractState = (concreteState.1, false) ∧ memory = concreteState.2

def observeConcrete : ConcreteEvent → List Unit
  | .silent => []
  | .publish => [()]

def observeAbstract : AbstractEvent → List Unit
  | .prepare => []
  | .commit => [()]

theorem local_replies_correct :
    selector.Correct concrete abstract related observeConcrete observeAbstract := by
  constructor
  intro first last state memory initial event legal
  rcases initial with ⟨rfl, rfl⟩
  cases event with
  | silent =>
      change last = (first.1, first.2 + 1) at legal
      subst last
      exact ⟨.nil _, ⟨rfl, rfl⟩, rfl⟩
  | publish =>
      change last = (first.1 + 1, first.2 + 1) at legal
      subst last
      exact ⟨.cons (.prepare _) (.cons (.commit _) (.nil _)), ⟨rfl, rfl⟩, rfl⟩

private def earlier : Execution concrete (0, 0) (0, 1) :=
  .cons .silent rfl (.nil _)

private def publication : Execution concrete (0, 1) (1, 2) :=
  .cons .publish rfl (.nil _)

private def later : Execution concrete (1, 2) (1, 3) :=
  .cons .silent rfl (.nil _)

/-- Administrative steps still advance matching memory when their observed word is empty. -/
theorem empty_reply_advances_memory :
    selector.run earlier (0, false) 0 = ⟨[], (0, false), 1⟩ ∧
      selector.run (earlier.append (publication.append later)) (0, false) 0 =
        ⟨[.prepare, .commit], (1, false), 3⟩ := ⟨rfl, rfl⟩

/-- The two-step abstract reply is legal and preserves the complete observable publication. -/
theorem extended_reply_is_certified :
    abstract.Path [AbstractEvent.prepare, .commit] (0, false) (1, false) ∧
      related (1, 3) (1, false) 3 ∧
      [ConcreteEvent.silent, .publish, .silent].flatMap observeConcrete =
        [AbstractEvent.prepare, .commit].flatMap observeAbstract :=
  local_replies_correct.run (earlier.append (publication.append later)) ⟨rfl, rfl⟩

/-- Two different legal futures extend the same selected empty prefix and its memory. -/
theorem different_futures_keep_selected_prefix :
    selector.run (earlier.append publication) (0, false) 0 =
      (selector.run earlier (0, false) 0).append
        (selector.run publication (0, false) 1) ∧
      selector.run (earlier.append (.cons .silent rfl (.nil _))) (0, false) 0 =
        ⟨[], (0, false), 2⟩ :=
  ⟨selector.run_append earlier publication (0, false) 0, rfl⟩

/-- Erasing a silent word does not justify resetting its reached matching state. -/
theorem resetting_memory_breaks_representation :
    (selector.run earlier (0, false) 0).word = [] ∧
      ¬ related (0, 1) (0, false) 0 := by
  exact ⟨rfl, fun impossible => Nat.zero_ne_one impossible.2⟩

end Minerva.Transition.Examples

/-- info: 'Minerva.Transition.Examples.local_replies_correct' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Examples.local_replies_correct

/-- info: 'Minerva.Transition.Examples.empty_reply_advances_memory' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Examples.empty_reply_advances_memory

/-- info: 'Minerva.Transition.Examples.extended_reply_is_certified' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Examples.extended_reply_is_certified

/-- info: 'Minerva.Transition.Examples.different_futures_keep_selected_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Examples.different_futures_keep_selected_prefix

/-- info: 'Minerva.Transition.Examples.resetting_memory_breaks_representation' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Examples.resetting_memory_breaks_representation
