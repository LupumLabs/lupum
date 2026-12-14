import Minerva.Experiments.RunKoszul.EndingCells

/-!
# Ending cells under the inverse cube axiom

At a reached base, three declared faces through the outer events imply the
three faces through the middle event. The axiom refers to actual intermediate
states of the partial automaton.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells

universe u v

variable {State : Type u} {Event : Type v}

def UpperHalf (A : Automaton State Event) (state : State) (left middle right : Event) : Prop :=
  A.declared state left right ∧
    (∃ next, A.step state left = some next ∧ A.declared next middle right) ∧
    (∃ next, A.step state right = some next ∧ A.declared next left middle)

def LowerHalf (A : Automaton State Event) (state : State) (left middle right : Event) : Prop :=
  A.declared state left middle ∧ A.declared state middle right ∧
    (∃ next, A.step state middle = some next ∧ A.declared next left right)

/-- The premise already forces three distinct events by irreflexivity. -/
def InverseCubeAt (A : Automaton State Event) (state : State) : Prop :=
  ∀ left middle right, UpperHalf A state left middle right → LowerHalf A state left middle right

/-- The law is required at each state reachable from the fixed source. -/
def InverseCube (A : Automaton State Event) (source : State) : Prop :=
  ∀ base : Run A source, InverseCubeAt A base.target

variable {A : Automaton State Event} {source : State}

private theorem inverse_at_target (inverse : InverseCube A source) (base : RunClass A source) :
    InverseCubeAt A base.target := by
  obtain ⟨run, represents⟩ := Quotient.exists_rep base
  change RunClass.ofRun run = base at represents
  have target : run.target = base.target := congrArg RunClass.target represents
  exact target ▸ inverse run

/-- Distinct ending cells of this class are joined by a declared terminal square. -/
def CompleteEndings (total : RunClass A source) : Prop :=
  ∀ ⦃left right : EndingCell total⦄, left ≠ right → Nonempty (EndingEdge left right)

/-- A two-edge passage can be shortened using the two ending properties of the middle
vertex's head class. The shortcut has the original outer vertices. -/
theorem ending_shortcut (inverse : InverseCube A source) {total : RunClass A source}
    {left middle right : EndingCell total} (unique : UniqueEndingLabels middle.head)
    (complete : CompleteEndings middle.head) (first : EndingEdge left middle)
    (second : EndingEdge middle right) : left = right ∨ Nonempty (EndingEdge left right) := by
  by_cases same : left.event = right.event
  · exact .inl (first.reverse.neighbor_eq_of_event_eq unique second same)
  let leftPrefix : EndingCell middle.head := ⟨first.base, left.event, first.rightPrefix⟩
  let rightPrefix : EndingCell middle.head := ⟨second.base, right.event, second.leftPrefix⟩
  have different : leftPrefix ≠ rightPrefix := fun eq =>
    same (congrArg (fun cell : EndingCell middle.head => cell.event) eq)
  obtain ⟨below⟩ := complete different
  have throughRight : Snoc below.base right.event first.base := below.leftPrefix
  have throughLeft : Snoc below.base left.event second.base := below.rightPrefix
  have upper : UpperHalf A below.base.target left.event middle.event right.event :=
    ⟨A.symmetric below.declared,
      ⟨second.base.target, throughLeft.target, A.symmetric second.declared⟩,
      ⟨first.base.target, throughRight.target, A.symmetric first.declared⟩⟩
  obtain ⟨leftSquare, rightSquare, next, middleStep, nextSquare⟩ :=
    inverse_at_target inverse below.base left.event middle.event right.event upper
  obtain ⟨shared, throughMiddle, target⟩ := Snoc.exists_of_step middleStep
  exact .inr ⟨⟨shared,
    throughRight.exchange first.leftPrefix throughMiddle (A.symmetric rightSquare),
    throughLeft.exchange second.rightPrefix throughMiddle leftSquare,
    target.symm ▸ A.symmetric nextSquare⟩⟩

private theorem ending_walk_shortcut (inverse : InverseCube A source) {total : RunClass A source}
    (shorter : ∀ head : RunClass A source, head.length < total.length →
      UniqueEndingLabels head ∧ CompleteEndings head)
    {left right : EndingCell total}
    (path : Relation.ReflTransGen (fun p q => Nonempty (EndingEdge p q)) left right) :
    left = right ∨ Nonempty (EndingEdge left right) := by
  induction path with
  | refl => exact .inl rfl
  | @tail middle _ _ edge ih =>
    obtain ⟨second⟩ := edge
    rcases ih with same | firstEdge
    · cases same
      exact .inr ⟨second⟩
    · obtain ⟨first⟩ := firstEdge
      have length : middle.head.length < total.length := by
        rw [middle.snoc.length]
        exact Nat.lt_succ_self _
      obtain ⟨unique, complete⟩ := shorter middle.head length
      exact ending_shortcut inverse unique complete first second

/-- The reachable inverse cube law gives unique ending labels and a complete ending graph
in every class from the fixed source. -/
theorem inverse_endings (inverse : InverseCube A source) (total : RunClass A source) :
    UniqueEndingLabels total ∧ CompleteEndings total := by
  generalize length : total.length = size
  induction size using Nat.strongRecOn generalizing total with
  | ind size ih =>
    have shorter (head : RunClass A source) (short : head.length < total.length) :=
      ih head.length (length ▸ short) head rfl
    have connected (left right : EndingCell total) :=
      ending_walk_shortcut inverse shorter (ending_connected left right)
    constructor
    · intro left right same
      rcases connected left right with equal | endingEdge
      · exact equal
      · obtain ⟨edge⟩ := endingEdge
        exact (edge.events_ne same).elim
    · intro left right different
      rcases connected left right with equal | edge
      · exact (different equal).elim
      · exact edge

/-- Appending the same final event identifies its two head classes. -/
theorem snoc_right_cancel (inverse : InverseCube A source) {left right total : RunClass A source}
    {event : Event} (first : Snoc left event total) (second : Snoc right event total) :
    left = right := by
  let x : EndingCell total := ⟨left, event, first⟩
  let y : EndingCell total := ⟨right, event, second⟩
  exact congrArg EndingCell.head ((inverse_endings inverse total).1 (x := x) (y := y) rfl)

theorem flips_snoc_right_cancel (inverse : InverseCube A source) {left right : Run A source}
    {event : Event} {first last : State} {leftStep : A.step left.target event = some first}
    {rightStep : A.step right.target event = some last}
    (path : Flips A source (left.snoc event first leftStep) (right.snoc event last rightStep)) :
    Flips A source left right := by
  have same := RunClass.eq_iff_flips.mpr path
  exact RunClass.eq_iff_flips.mp (snoc_right_cancel inverse
    ⟨left, first, leftStep, rfl, rfl⟩ ⟨right, last, rightStep, rfl, same.symm⟩)

end Minerva.Experiments.RunKoszul.EndingCells

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ending_shortcut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.ending_shortcut

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.inverse_endings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.inverse_endings

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.snoc_right_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.snoc_right_cancel

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.flips_snoc_right_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.flips_snoc_right_cancel
