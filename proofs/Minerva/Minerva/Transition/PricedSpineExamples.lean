import Minerva.Transition.PricedSpine

set_option autoImplicit false

/-!
# Endings and spend on a priced spine

The start command can terminate early or reply with either of two cases with
different next views. The spine follows one case to a terminal-only command.
The other reply still pays its greater fee before halting.
-/

namespace Minerva.Transition.PricedSpineExamples

open TypedExitTesting PairedRowSpend PricedSpine

private inductive View where
  | start | selected | offPath

private inductive Command : View → Type where
  | enter : Command .start
  | finish : Command .selected

private def Response {v : View} : Command v → Type
  | .enter => Bool
  | .finish => Empty

private def next : {v : View} → {a : Command v} → Response a → View
  | _, .enter, true => .selected
  | _, .enter, false => .offPath
  | _, .finish, r => nomatch r

private def priced : {v : View} → (a : Command v) → ((Σ _ : Response a, Unit) ⊕ Bool) → Nat → Prop
  | _, .enter, .inl ⟨true, _⟩, k => k = 1
  | _, .enter, .inl ⟨false, _⟩, k => k = 10
  | _, .enter, .inr false, k => k = 3
  | _, .enter, .inr true, _ => False
  | _, .finish, .inl ⟨r, _⟩, _ => nomatch r
  | _, .finish, .inr true, k => k = 4
  | _, .finish, .inr false, _ => False

private def model : Interface where
  View := View
  State _ := Unit
  Command := Command
  Response := Response
  next := next
  Terminal := Bool
  row _ a o := ∃ k, priced a o k
  total _ a := by
    cases a with
    | enter => exact ⟨.inr false, 3, rfl⟩
    | finish => exact ⟨.inr true, 4, rfl⟩

private def pricing : Pricing model where
  priced _ a o k := priced a o k
  project _ _ _ := Iff.rfl

private instance responseEq {v : model.View} (a : model.Command v) : DecidableEq (model.Response a) := by
  cases a
  · exact inferInstanceAs (DecidableEq Bool)
  · exact inferInstanceAs (DecidableEq Empty)

private def finish : Spine model 1 .selected := .last .finish
private def spine : Spine model 2 .start := .follow .enter true finish

private theorem finish_runs (s : Unit) (e : Ending Bool) (k : Nat) :
    Runs pricing (finish.toClient false) s e k ↔ e = .source true ∧ k = 4 := by
  constructor
  · rintro (⟨reason, row, rfl⟩ | ⟨r, _, _, _, _, _, _⟩)
    · cases reason with
      | false => exact row.elim
      | true => exact ⟨rfl, row⟩
    · exact r.elim
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨true, rfl, rfl⟩

/-- The early terminal survives, as does the fee on the reply that halts. -/
theorem terminal_and_off_path_spend (e : Ending Bool) (k : Nat) :
    Runs pricing (spine.toClient false) () e k ↔
      (e = .source false ∧ k = 3) ∨ (e = .source true ∧ k = 5) ∨ (e = .verdict false ∧ k = 10) := by
  constructor
  · rintro (⟨reason, row, rfl⟩ | ⟨reply, s, inc, rest, row, run, rfl⟩)
    · cases reason with
      | false => exact Or.inl ⟨rfl, row⟩
      | true => exact row.elim
    · cases reply with
      | false =>
        change inc = 10 at row
        change e = .verdict false ∧ rest = 0 at run
        obtain ⟨rfl, rfl⟩ := run
        subst inc
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | true =>
        change inc = 1 at row
        obtain ⟨rfl, rfl⟩ := (finish_runs s e rest).1 run
        subst inc
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨false, rfl, rfl⟩
    · exact Or.inr ⟨true, (), 1, 4, rfl, (finish_runs ..).2 ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨false, (), 10, 0, rfl, ⟨rfl, rfl⟩, rfl⟩

end Minerva.Transition.PricedSpineExamples

/-- info: 'Minerva.Transition.PricedSpineExamples.terminal_and_off_path_spend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PricedSpineExamples.terminal_and_off_path_spend
