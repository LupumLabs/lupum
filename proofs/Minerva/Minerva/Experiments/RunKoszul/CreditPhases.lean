import Minerva.Experiments.RunKoszul.PrefixReachability

/-!
# Named crossings in a replayed exchange route

If the projection onto two names changes, the given position trace contains
an actual exchange of those names. The witness retains the prefix of the
trace, the prefix of the word, and the state at that prefix. This lets a
resource guard certify which helper phase must be present at the exchange.
-/

namespace Minerva.Experiments.RunKoszul.CreditPhases

open EndingCells EndingCells.PrefixReachability

variable {State Event : Type*} [DecidableEq Event]
variable (A : Automaton State Event) [∀ s a b, Decidable (A.declared s a b)]

/-- An exchange of `x,y` on the specified trace, at a word prefix satisfying `atHead`. -/
def CrossesAt (source : State) (start : List Event) (trace : List Nat) (x y : Event)
    (atHead : List Event → State → Prop) : Prop :=
  ∃ past future head tail state,
    trace = past ++ head.length :: future ∧
    A.execute source head = some state ∧ atHead head state ∧
    ((A.declared state x y ∧ replay A source start past = some (head ++ x :: y :: tail)) ∨
     (A.declared state y x ∧ replay A source start past = some (head ++ y :: x :: tail)))

/-- Read the two names in their actual order, retaining all their occurrences. -/
def pairOrder (x y : Event) (word : List Event) : List Event :=
  word.filter fun e => decide (e = x ∨ e = y)

private theorem other_swap_keeps_order {a b x y : Event} (head tail : List Event)
    (other : ¬((a = x ∧ b = y) ∨ (a = y ∧ b = x))) :
    pairOrder x y (head ++ a :: b :: tail) = pairOrder x y (head ++ b :: a :: tail) := by
  by_cases ha : a = x ∨ a = y <;> by_cases hb : b = x ∨ b = y
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  all_goals simp [pairOrder, ha, hb]

/-- Every successful trace changing the projected order contains a named
crossing, with any property forced at the base of that declared square. -/
theorem crossesAt_of_replay {source : State} {start finish : List Event} {trace : List Nat}
    {x y : Event} {atHead : List Event → State → Prop}
    (checked : replay A source start trace = some finish)
    (changed : pairOrder x y start ≠ pairOrder x y finish)
    (forced : ∀ head state, A.execute source head = some state → A.declared state x y →
      atHead head state) :
    CrossesAt A source start trace x y atHead := by
  induction trace generalizing start with
  | nil => exact (changed (congrArg _ (Option.some.inj checked))).elim
  | cons position rest ih =>
    cases swapped : swapAt A source position start with
    | none => simp [replay, swapped] at checked
    | some next =>
      obtain ⟨head, state, a, b, tail, index, reached, square, left, right⟩ :=
        (swapAt_eq_some_iff A).mp swapped
      by_cases pair : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      · rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨[], rest, head, tail, state, by simp [index], reached,
            forced _ _ reached square, .inl ⟨square, congrArg some left⟩⟩
        · exact ⟨[], rest, head, tail, state, by simp [index], reached,
            forced _ _ reached (A.symmetric square), .inr ⟨square, congrArg some left⟩⟩
      · have same : pairOrder x y start = pairOrder x y next := by
          rw [left, right]
          exact other_swap_keeps_order head tail pair
        obtain ⟨past, future, cut, suffix, target, traceEq, ran, holds, orient⟩ :=
          ih (by simpa [replay, swapped] using checked) (same ▸ changed)
        refine ⟨position :: past, future, cut, suffix, target, by simp [traceEq], ran, holds, ?_⟩
        simpa [replay, swapped] using orient

/-- info: 'Minerva.Experiments.RunKoszul.CreditPhases.crossesAt_of_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms crossesAt_of_replay

end Minerva.Experiments.RunKoszul.CreditPhases
