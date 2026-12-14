import Minerva.Experiments.RunKoszul.ReplayRefinement

/-! A hidden owner can invalidate an exchange witnessed elsewhere in the same fibre. -/

namespace Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples

inductive Action where
  | arm | takeA | takeB | inspectB
  deriving DecidableEq

inductive Owner where
  | canonical | armed | a | b
  deriving DecidableEq

private def exchange : Action → Action → Prop
  | .takeA, .takeB => True
  | .takeB, .takeA => True
  | _, _ => False

private theorem exchange_symm {a b : Action} (allowed : exchange a b) : exchange b a := by
  cases a <;> cases b <;> simp_all [exchange]

private theorem exchange_irrefl (a : Action) : ¬ exchange a a := by
  cases a <;> simp [exchange]

private def step : Owner → Action → Option Owner
  | _, .arm => some .armed
  | .canonical, .takeA | .canonical, .takeB => some .canonical
  | _, .takeA => some .a
  | _, .takeB => some .b
  | .b, .inspectB => some .b
  | _, .inspectB => none

def native : Automaton Owner Action where
  step := step
  declared cut a b := cut = .canonical ∧ exchange a b
  symmetric h := ⟨h.1, exchange_symm h.2⟩
  irreflexive _ a h := exchange_irrefl a h.2
  square := by
    rintro cut a b ⟨rfl, allowed⟩
    cases a <;> cases b <;> simp [exchange] at allowed
    all_goals exact ⟨.canonical, rfl, rfl⟩

def model : Automaton Unit Action where
  step _ _ := some ()
  declared _ := exchange
  symmetric := exchange_symm
  irreflexive _ := exchange_irrefl
  square _ := ⟨(), rfl, rfl⟩

private def forgetOwner (_ : Owner) : Unit := ()

theorem steps_project : ProjectsSteps native model forgetOwner := by
  intro _ _ _ _
  rfl

theorem squares_project : ProjectsSquares native model forgetOwner .canonical := by
  intro _ _ _ h
  exact h.2

theorem each_square_has_representative {cut : Unit} {a b : Action}
    (allowed : model.declared cut a b) : ∃ head : Run native .canonical,
    forgetOwner head.target = cut ∧ native.declared head.target a b :=
  ⟨.empty native .canonical, Subsingleton.elim _ _, rfl, allowed⟩

private def armed : Run native .canonical := ⟨[.arm], .armed, rfl⟩
private def ab : Run native .canonical := ⟨[.arm, .takeA, .takeB], .b, rfl⟩
private def ba : Run native .canonical := ⟨[.arm, .takeB, .takeA], .a, rfl⟩

theorem reached_square_fails : ¬ LiftsSquares native model forgetOwner .canonical := by
  intro lifts
  have impossible := @lifts armed .takeA .takeB trivial
  exact (by decide : armed.target ≠ .canonical) impossible.1

private theorem target_eq {State Event : Type} {system : Automaton State Event} {origin : State}
    {left right : Run system origin} (route : Flips system origin left right) :
    left.target = right.target := by
  induction route with
  | refl => rfl
  | tail _ flip ih => exact ih.trans flip.target_eq

/-- Both concrete orders execute and share a projected top. Their native route is absent. -/
theorem model_connects_distinct_native_tops :
    ∃ left right : Run native .canonical,
      Flips model () (projectRun steps_project left) (projectRun steps_project right) ∧
      ¬ Flips native .canonical left right := by
  refine ⟨ab, ba, .single (.swap (projectRun steps_project armed) .takeA .takeB [] trivial rfl rfl), ?_⟩
  intro route
  exact (by decide : ab.target ≠ ba.target) (target_eq route)

theorem native_suffix_uses_owner :
    native.execute .canonical [.arm, .takeA, .takeB, .inspectB] = some .b ∧
    native.execute .canonical [.arm, .takeB, .takeA, .inspectB] = none := ⟨rfl, rfl⟩

private def forbidExchanges : Automaton Unit Action where
  step := model.step
  declared _ _ _ := False
  symmetric h := h.elim
  irreflexive _ _ := id
  square h := h.elim

private theorem noFlips {left right : Run forbidExchanges ()}
    (route : Flips forbidExchanges () left right) : left.word = right.word := by
  induction route with
  | refl => rfl
  | tail _ last _ =>
    cases last with
    | swap _ _ _ _ impossible _ _ => exact impossible.elim

/-- Lifting alone gives no justification for transferring an abstract refusal. -/
theorem missing_projection_hides_native_route :
    ∃ (steps : ProjectsSteps native forbidExchanges forgetOwner),
      LiftsSquares native forbidExchanges forgetOwner .canonical ∧
      ∃ left right : Run native .canonical, Flips native .canonical left right ∧
        ¬ Flips forbidExchanges () (projectRun steps left) (projectRun steps right) := by
  refine ⟨by intro _ _ _ _; rfl, by intro _ _ _ h; exact h.elim, ⟨[.takeA, .takeB], .canonical, rfl⟩,
    ⟨[.takeB, .takeA], .canonical, rfl⟩, .single (.swap (.empty native .canonical) .takeA .takeB []
      ⟨rfl, trivial⟩ rfl rfl), ?_⟩
  intro route
  exact (by decide : [Action.takeA, .takeB] ≠ [.takeB, .takeA]) (noFlips route)

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.steps_project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms steps_project

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.squares_project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms squares_project

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.each_square_has_representative' depends on axioms: [propext] -/
#guard_msgs in
#print axioms each_square_has_representative

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.reached_square_fails' depends on axioms: [propext] -/
#guard_msgs in
#print axioms reached_square_fails

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.model_connects_distinct_native_tops' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms model_connects_distinct_native_tops

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.native_suffix_uses_owner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms native_suffix_uses_owner

/-- info: 'Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples.missing_projection_hides_native_route' depends on axioms: [propext] -/
#guard_msgs in
#print axioms missing_projection_hides_native_route

end Minerva.Experiments.RunKoszul.EndingCells.ReplayRefinement.Examples
