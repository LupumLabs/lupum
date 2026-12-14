import Minerva.Process.Scoped.InputChoice

/-!
# Input choice regressions

Two channels: name `0` is the free channel, name `1` the held channel. A sum offers
an input on each. The free token selects the left alternative, the held token the
right one. The losing alternative is gone after the step. Two sums race for one
token: either can win, and after the winner no step remains. A sum-free scoped
process steps the same way after the embedding.
-/

namespace Minerva.Process.Scoped.InputChoice.Examples

open MinervaOrder.Spine

def names : Environment 2 := fun index => ⟨index.val⟩

def freeToken : Closure := .output ⟨0⟩ (0 : Fin 2) 0 .zero names

def heldToken : Closure := .output ⟨1⟩ (1 : Fin 2) 1 .zero names

/-- Left: acquire and continue with silent `0`. Right: fail and continue with silent `1`. -/
def attempt : Closure := .choice ⟨0⟩ 0 (.silent ⟨0⟩ .zero) ⟨1⟩ 1 (.silent ⟨1⟩ .zero) names

def free : State := ⟨{freeToken, attempt}, 0⟩

def held : State := ⟨{heldToken, attempt}, 0⟩

def acquired : State := ⟨{.silent ⟨0⟩ .zero (names.extend ⟨0⟩)}, 0⟩

def failed : State := ⟨{.silent ⟨1⟩ .zero (names.extend ⟨1⟩)}, 0⟩

theorem fires_left : Step free (.communicate ⟨0⟩ ⟨0⟩) acquired := by
  convert Step.selectLeft ⟨0⟩ ⟨0⟩ ⟨1⟩ (0 : Fin 2) 0 (0 : Fin 2) 1 .zero (.silent ⟨0⟩ .zero)
    (.silent ⟨1⟩ .zero) names names ⟨0, 0⟩ rfl using 1 <;>
    simp [free, acquired, freeToken, attempt, expose, State.merge, State.pending, names]

theorem fires_right : Step held (.communicate ⟨1⟩ ⟨1⟩) failed := by
  convert Step.selectRight ⟨1⟩ ⟨0⟩ ⟨1⟩ (1 : Fin 2) 1 (0 : Fin 2) 1 .zero (.silent ⟨0⟩ .zero)
    (.silent ⟨1⟩ .zero) names names ⟨0, 0⟩ rfl using 1 <;>
    simp [held, failed, heldToken, attempt, expose, State.merge, State.pending, names]

/-- After the left select the right guard and its continuation are gone, and the gap
of the accounting is exactly that alternative. -/
theorem loser_gone :
    Prefix.input ⟨1⟩ ∉ acquired.prefixes ∧ Prefix.silent ⟨1⟩ ∉ acquired.prefixes ∧
      acquired.frontier = {.silent ⟨0⟩} ∧
      acquired.rank + (Action.communicate ⟨0⟩ ⟨0⟩).consumed.card + 2 = free.rank := by
  simp [acquired, free, freeToken, attempt, State.prefixes, State.frontier, State.rank,
    Closure.prefixes, Closure.heads, Process.prefixes, Action.consumed]

def rival : Closure := .choice ⟨2⟩ 0 .zero ⟨3⟩ 1 .zero names

def contender : Closure := .choice ⟨0⟩ 0 .zero ⟨1⟩ 1 .zero names

def race : State := ⟨{freeToken, contender, rival}, 0⟩

theorem first_wins : Step race (.communicate ⟨0⟩ ⟨0⟩) ⟨{rival}, 0⟩ := by
  convert Step.selectLeft ⟨0⟩ ⟨0⟩ ⟨1⟩ (0 : Fin 2) 0 (0 : Fin 2) 1 .zero .zero .zero names names
    ⟨{rival}, 0⟩ rfl using 1 <;>
    simp [race, freeToken, contender, expose, State.merge, State.pending]

theorem second_wins : Step race (.communicate ⟨0⟩ ⟨2⟩) ⟨{contender}, 0⟩ := by
  convert Step.selectLeft ⟨0⟩ ⟨2⟩ ⟨3⟩ (0 : Fin 2) 0 (0 : Fin 2) 1 .zero .zero .zero names names
    ⟨{contender}, 0⟩ rfl using 1
  · simp only [race, freeToken, rival, State.merge, State.pending, Multiset.insert_eq_cons,
      Multiset.singleton_add, add_zero, State.mk.injEq, and_true]
    rw [Multiset.cons_add, Multiset.singleton_add]
    exact congrArg (Multiset.cons _) (Multiset.cons_swap _ _ 0)
  · simp [expose, State.merge]

/-- Exactly one winner: every step from the race ends the run. -/
theorem one_winner {action : Action} {after : State} (step : Step race action after) :
    system.Terminal after := by
  refine step.sole_sender_terminal ?_ ?_ <;>
    simp [race, freeToken, contender, rival, State.prefixes, Closure.prefixes,
      Process.prefixes, isInput]

theorem no_second_step {first second : Action} {after : State} :
    ¬ system.Path [first, second] race after := by
  rintro (_ | ⟨step, _ | ⟨move, _⟩⟩)
  exact one_winner step _ _ move

def plain : Scoped.Process 0 :=
  .restrict ⟨0⟩ (.parallel (.output ⟨0⟩ 0 0 .zero) (.input ⟨0⟩ 0 .zero))

def delivered : Scoped.State := ⟨0, {⟨0⟩}⟩

theorem plain_step : Scoped.Step (Scoped.expose plain Fin.elim0) (.communicate ⟨0⟩ ⟨0⟩)
    delivered := by
  convert Scoped.Step.communicate ⟨0⟩ ⟨0⟩ (0 : Fin 1) 0 (0 : Fin 1) .zero .zero
    (Environment.extend Fin.elim0 ⟨0⟩) (Environment.extend Fin.elim0 ⟨0⟩) ⟨0, {⟨0⟩}⟩ rfl
    using 1 <;>
    simp [plain, delivered, Scoped.expose, Scoped.State.merge, Scoped.State.pending]

/-- The embedded process takes the same step to the embedded successor, which is final. -/
theorem embedded_step :
    Step (expose (embed plain) Fin.elim0) (.communicate ⟨0⟩ ⟨0⟩) (embedState delivered) ∧
      TokensOnly (embedState delivered) := by
  refine ⟨expose_embed plain Fin.elim0 ▸ step_embed plain_step, ?_⟩
  simp [TokensOnly, embedState, delivered]

end Minerva.Process.Scoped.InputChoice.Examples

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.fires_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.fires_left

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.fires_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.fires_right

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.loser_gone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.loser_gone

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.first_wins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.first_wins

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.second_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.second_wins

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.one_winner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.one_winner

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.no_second_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.no_second_step

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.embedded_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.embedded_step

/-- info: 'Minerva.Process.Scoped.InputChoice.Examples.plain_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.InputChoice.Examples.plain_step
