import Minerva.Experiments.RunKoszul.InverseEndings

/-!
# Controls for propagation of declarations on a common cycle

In the three-state example, every pair of actual first events is
declared everywhere. The `cdab` class still has no representative starting
with `ab` or `ba`. The two events advance around opposite cycles.

On four states, two events can share a single total cycle and be declared
everywhere, yet an outsider's two declarations can stay at opposite states.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples

namespace OppositeCycles

inductive State where
  | zero | one | two
  deriving DecidableEq

inductive Event where
  | a | b | c | d
  deriving DecidableEq

open State Event

def advance : State → State
  | zero => one
  | one => two
  | two => zero

private def next (state : State) : Event → State
  | a | c => advance state
  | b => advance (advance state)
  | d => state

private def declares (state : State) (x y : Event) : Prop :=
  x ≠ y ∧ ((x ≠ d ∧ y ≠ d) ∨ (state = one ∧ x ≠ c ∧ y ≠ c))

/-- `a,c` advance, `b` retreats, and `d` is the identity. The pairs among
`a,b,c` are declared everywhere, and `ad,bd` are declared only at state one. -/
def automaton : Automaton State Event where
  step state event := some (next state event)
  declared := declares
  symmetric := by
    rintro state x y ⟨different, h | ⟨atOne, hx, hy⟩⟩
    · exact ⟨different.symm, Or.inl h.symm⟩
    · exact ⟨different.symm, Or.inr ⟨atOne, hy, hx⟩⟩
  irreflexive := fun _ _ h => h.1 rfl
  square := by
    intro state x y _
    refine ⟨next (next state x) y, rfl, ?_⟩
    cases x <;> cases y <;> rfl

/-- All two-event orders have a common endpoint, even for undeclared pairs. -/
theorem commuting_steps (state : State) (x y : Event) :
    (automaton.step state x >>= fun q => automaton.step q y) =
      (automaton.step state y >>= fun q => automaton.step q x) := by
  cases x <;> cases y <;> rfl

theorem opposite_cycle_steps (state : State) :
    automaton.step state a = some (advance state) ∧
    automaton.step state b = some (advance (advance state)) ∧
    advance (advance (advance state)) = state ∧
    advance state ≠ state ∧ advance (advance state) ≠ state := by
  cases state <;> decide

/-- Both outsider declarations stay at state one under the opposite cycles. -/
theorem outsider_declarations (state : State) :
    (automaton.declared state d a ↔ state = one) ∧
    (automaton.declared state d b ↔ state = one) ∧
    ¬ automaton.declared state d c := by
  simp [automaton, declares]

/-- The inverse implication holds at every state for every choice of middle event. -/
theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro x m y
  cases state <;> cases x <;> cases m <;> cases y <;>
    simp [UpperHalf, LowerHalf, automaton, declares, next, advance]

theorem inverse : InverseCube automaton zero := fun base => inverse_at base.target

private def cdab : Run automaton zero := ⟨[c, d, a, b], one, rfl⟩
private def cdba : Run automaton zero := ⟨[c, d, b, a], one, rfl⟩
private def cadb : Run automaton zero := ⟨[c, a, d, b], one, rfl⟩
private def cbda : Run automaton zero := ⟨[c, b, d, a], one, rfl⟩
private def acdb : Run automaton zero := ⟨[a, c, d, b], one, rfl⟩
private def bcda : Run automaton zero := ⟨[b, c, d, a], one, rfl⟩

/-- The class of the seed word `cdab` from state zero. -/
def seedClass : RunClass automaton zero := RunClass.ofRun cdab

def representatives : List (List Event) :=
  [[a, c, d, b], [b, c, d, a], [c, a, d, b], [c, b, d, a], [c, d, a, b], [c, d, b, a]]

private theorem flip_closed {r s : Run automaton zero}
    (member : r.word ∈ representatives) (flip : Flip automaton zero r s) :
    s.word ∈ representatives := by
  cases flip with
  | swap head x y tail declared leftWord rightWord =>
    have prefixLength : head.word.length ≤ 2 := by
      have wordLength : r.word.length = 4 := by
        simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with h | h | h | h | h | h <;> rw [h] <;> rfl
      have length := congrArg List.length leftWord
      simp only [wordLength, List.length_append, List.length_cons] at length
      omega
    rw [leftWord] at member
    rw [rightWord]
    clear leftWord rightWord
    obtain ⟨pre, state, ran⟩ := head
    change pre.length ≤ 2 at prefixLength
    change automaton.declared state x y at declared
    change pre ++ x :: y :: tail ∈ representatives at member
    change pre ++ y :: x :: tail ∈ representatives
    rcases pre with _ | ⟨p, _ | ⟨q, _ | ⟨v, pre⟩⟩⟩
    case cons.cons.cons =>
      simp only [List.length_cons] at prefixLength
      omega
    all_goals
      simp only [representatives, List.nil_append, List.cons_append, List.mem_cons,
        List.not_mem_nil, or_false, List.cons.injEq] at member
      rcases member with h | h | h | h | h | h <;>
        simp_all [representatives, Automaton.execute, automaton, declares, next, advance]

/-- The six listed words are exactly the representatives of the seed class. -/
theorem class_word_iff (r : Run automaton zero) :
    RunClass.ofRun r = seedClass ↔ r.word ∈ representatives := by
  constructor
  · intro same
    have path : Flips automaton zero cdab r := RunClass.eq_iff_flips.mp same.symm
    clear same
    induction path with
    | refl => decide
    | tail _ flip ih => exact flip_closed ih flip
  · intro member
    let afterC : Run automaton zero := ⟨[c], one, rfl⟩
    let afterCD : Run automaton zero := ⟨[c, d], one, rfl⟩
    have toCadb : Flips automaton zero cdab cadb := .single <|
      .swap afterC d a [b] (by simp [afterC, automaton, declares]) rfl rfl
    have toCdba : Flips automaton zero cdab cdba := .single <|
      .swap afterCD a b [] (by simp [afterCD, automaton, declares]) rfl rfl
    have toCbda : Flips automaton zero cdab cbda := toCdba.tail <|
      .swap afterC d b [a] (by simp [afterC, automaton, declares]) rfl rfl
    have toAcdb : Flips automaton zero cdab acdb := toCadb.tail <|
      .swap (Run.empty _ _) c a [d, b] (by simp [Run.empty, automaton, declares]) rfl rfl
    have toBcda : Flips automaton zero cdab bcda := toCbda.tail <|
      .swap (Run.empty _ _) c b [d, a] (by simp [Run.empty, automaton, declares]) rfl rfl
    have ofWord {s : Run automaton zero} (word : r.word = s.word)
        (path : Flips automaton zero cdab s) : RunClass.ofRun r = seedClass :=
      (congrArg RunClass.ofRun (Run.eq_of_word word)).trans (RunClass.eq_iff_flips.mpr path).symm
    simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h
    · exact ofWord h toAcdb
    · exact ofWord h toBcda
    · exact ofWord h toCadb
    · exact ofWord h toCbda
    · exact ofWord h .refl
    · exact ofWord h toCdba

/-- The exact set of actual first events is `a,b,c`. -/
theorem first_event_iff (event : Event) :
    (∃ (r : Run automaton zero) (tail : List Event),
      RunClass.ofRun r = seedClass ∧ r.word = event :: tail) ↔ event ≠ d := by
  constructor
  · rintro ⟨r, tail, same, word⟩ rfl
    have member := (class_word_iff r).mp same
    simp [word, representatives] at member
  · intro different
    cases event with
    | a => exact ⟨acdb, [c, d, b], (class_word_iff _).mpr (by decide), rfl⟩
    | b => exact ⟨bcda, [c, d, a], (class_word_iff _).mpr (by decide), rfl⟩
    | c => exact ⟨cdab, [d, a, b], rfl, rfl⟩
    | d => exact (different rfl).elim

/-- Every pair of distinct actual first events is declared in every state. -/
theorem declared_first_events (state : State) {x y : Event} (different : x ≠ y)
    (firstX : ∃ (r : Run automaton zero) (tail : List Event),
      RunClass.ofRun r = seedClass ∧ r.word = x :: tail)
    (firstY : ∃ (r : Run automaton zero) (tail : List Event),
      RunClass.ofRun r = seedClass ∧ r.word = y :: tail) :
    automaton.declared state x y :=
  ⟨different, Or.inl ⟨(first_event_iff x).mp firstX, (first_event_iff y).mp firstY⟩⟩

/-- The declared pair `a,b` has no joint prefix in either order, for any tail. -/
theorem no_pair_prefix (r : Run automaton zero) (same : RunClass.ofRun r = seedClass)
    (tail : List Event) : r.word ≠ a :: b :: tail ∧ r.word ≠ b :: a :: tail := by
  have member := (class_word_iff r).mp same
  constructor <;> intro word <;> simp [word, representatives] at member

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.commuting_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms commuting_steps

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.opposite_cycle_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms opposite_cycle_steps

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.outsider_declarations' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms outsider_declarations

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.inverse_at' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.inverse' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.class_word_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms class_word_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.first_event_iff' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_event_iff

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.declared_first_events' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms declared_first_events

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.OppositeCycles.no_pair_prefix' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_pair_prefix

end OppositeCycles

namespace FourCycle

inductive State where
  | zero | one | two | three
  deriving DecidableEq

inductive Event where
  | a | b | d
  deriving DecidableEq

open State Event

def advance : State → State
  | zero => one
  | one => two
  | two => three
  | three => zero

private def next (state : State) : Event → State
  | a | b => advance state
  | d => state

private def declares (state : State) : Event → Event → Prop
  | a, b | b, a => True
  | a, d | d, a => state = zero
  | b, d | d, b => state = two
  | _, _ => False

/-- `a,b` share a total four-cycle. The outsider `d` is the identity. -/
def automaton : Automaton State Event where
  step state event := some (next state event)
  declared := declares
  symmetric := by
    intro _ x y h
    cases x <;> cases y <;> exact h
  irreflexive := by
    intro _ x h
    cases x <;> exact h
  square := by
    intro state x y _
    refine ⟨next (next state x) y, rfl, ?_⟩
    cases x <;> cases y <;> rfl

theorem inverse_at (state : State) : InverseCubeAt automaton state := by
  intro x m y
  cases state <;> cases x <;> cases m <;> cases y <;>
    simp [UpperHalf, LowerHalf, automaton, declares, next, advance]

theorem inverse : InverseCube automaton zero := fun base => inverse_at base.target

/-- Every state is in the orbit of each state under the common step. -/
theorem common_cycle (state target : State) :
    automaton.step state a = some (advance state) ∧
    automaton.step state b = some (advance state) ∧
    advance (advance (advance (advance state))) = state ∧
    (target = state ∨ target = advance state ∨ target = advance (advance state) ∨
      target = advance (advance (advance state))) := by
  cases state <;> cases target <;> decide

/-- An outsider can meet two globally declared neighbors at different states
of a common four-cycle without either declaration propagating. -/
theorem declarations_stay_separated :
    (∀ state, automaton.declared state a b) ∧
    (∀ state, automaton.declared state d a ↔ state = zero) ∧
    (∀ state, automaton.declared state d b ↔ state = two) :=
  ⟨fun _ => True.intro, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.FourCycle.inverse_at' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_at

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.FourCycle.inverse' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.FourCycle.common_cycle' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms common_cycle

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples.FourCycle.declarations_stay_separated' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms declarations_stay_separated

end FourCycle

end Minerva.Experiments.RunKoszul.EndingCells.CommonCycleExamples
