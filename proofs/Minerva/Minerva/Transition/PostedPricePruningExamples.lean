import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# A private surcharge on a negative row

One probe consumes the slot and returns the bit. A zero bit has two legal
charges on that very same reply and successor. Its cheap rejection cannot
remove the costly alternative from the all-run budget.
-/

namespace Minerva.Transition.PostedPricePruningExamples

open TypedExitTesting
open AffineProbeBudget (Signed)
open PairedRowSpend (Pricing Runs Safe initial safe_initial_iff signed_iff_priced ends_iff_exists_runs)

private inductive View where
  | offered | spent

private inductive Command : View → Type where
  | probe : Command .offered

private abbrev interface : Interface where
  View := View
  State _ := Bool
  Command := Command
  Response _ := Bool
  next {_} {a} _ := match a with
    | .probe => .spent
  Terminal := Empty
  row s _
    | .inl ⟨r, t⟩ => r = s ∧ t = s
    | .inr reason => reason.elim
  total s _ := ⟨.inl ⟨s, s⟩, rfl, rfl⟩

private def pricing : Pricing interface where
  priced s a o k := interface.row s a o ∧ (k = 1 ∨ s = false ∧ k = 5)
  project _ _ _ := ⟨fun row => ⟨1, row, Or.inl rfl⟩, fun ⟨_, row, _⟩ => row⟩

private def client : Client interface 1 .offered := .act .probe Client.halt

private def positive (s : Bool) : Prop := s = true
private def negative (s : Bool) : Prop := s = false
private def convention : Empty → Bool := Empty.elim

private theorem runs_client_iff (s : Bool) (e : Ending Empty) (k : Nat) :
    Runs pricing client s e k ↔ e = .verdict s ∧ (k = 1 ∨ s = false ∧ k = 5) := by
  constructor
  · rintro (⟨reason, _, _⟩ | ⟨r, t, inc, rest, ⟨⟨hr, _⟩, price⟩, ⟨ending, rfl⟩, rfl⟩)
    · exact reason.elim
    · exact ⟨ending.trans (congrArg Ending.verdict hr), price⟩
  · rintro ⟨rfl, fee⟩
    exact Or.inr ⟨s, s, k, 0, ⟨⟨rfl, rfl⟩, fee⟩, ⟨rfl, rfl⟩, (Nat.add_zero k).symm⟩

private theorem signed_client : Signed convention client positive negative := by
  apply (signed_iff_priced ..).2
  constructor
  · intro s hs e k run
    obtain ⟨rfl, _⟩ := (runs_client_iff s e k).1 run
    exact hs
  · intro s hs
    change s = false at hs
    subst s
    exact ⟨.verdict false, 1, (runs_client_iff ..).2 ⟨rfl, Or.inl rfl⟩, Bool.noConfusion⟩

/-- The same visible rejection can cost one or five. The signed witness is
safe at one over positive starts, and safe at five over all starts. -/
theorem positive_safe_and_same_reply_surcharge :
    Signed convention client positive negative ∧
    Safe pricing client (initial positive) 1 ∧ Safe pricing client (initial (fun _ => True)) 5 ∧
    Runs pricing client false (.verdict false) 1 ∧ Runs pricing client false (.verdict false) 5 := by
  refine ⟨signed_client, (safe_initial_iff ..).2 ?_, (safe_initial_iff ..).2 ?_,
    (runs_client_iff ..).2 ⟨rfl, Or.inl rfl⟩, (runs_client_iff ..).2 ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  · intro s hs e k run
    rcases (runs_client_iff s e k).1 run with ⟨_, rfl | ⟨h, _⟩⟩
    · exact Nat.le_refl _
    · exact Bool.noConfusion (hs.symm.trans h)
  · intro s _ e k run
    rcases (runs_client_iff s e k).1 run with ⟨_, rfl | ⟨_, rfl⟩⟩ <;> decide

/-- Even with a cheap negative witness, every signed client's all-run budget
must cover the surcharge. Halting without probing gives one verdict to both
signs, and the surcharge is incurred before the probe's child runs. -/
theorem all_run_budget_ge_five {d b : Nat} (c : Client interface d .offered)
    (signed : Signed convention c positive negative)
    (safe : Safe pricing c (initial (fun _ => True)) b) : 5 ≤ b := by
  revert signed safe
  refine Client.casesOn (motive := fun _ _ current =>
    Signed convention current positive negative → Safe pricing current (initial (fun _ => True)) b →
    5 ≤ b) c ?_ ?_
  · intro _ _ _ signs _
    obtain ⟨e, ends, rejected⟩ := signs.2 false rfl
    exact (rejected (signs.1 true rfl e ends)).elim
  · intro _ _ a branch _ bound
    cases a
    obtain ⟨e, ends⟩ := (branch false).exists_ending false
    obtain ⟨rest, tail⟩ := (ends_iff_exists_runs pricing _ _ _).1 ends
    have run : Runs pricing (.act .probe branch) false e (5 + rest) :=
      Or.inr ⟨false, false, 5, rest, ⟨⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩, tail, rfl⟩
    exact (Nat.le_add_right 5 rest).trans ((safe_initial_iff ..).1 bound false trivial e _ run)

end Minerva.Transition.PostedPricePruningExamples

/-- info: 'Minerva.Transition.PostedPricePruningExamples.positive_safe_and_same_reply_surcharge' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruningExamples.positive_safe_and_same_reply_surcharge

/-- info: 'Minerva.Transition.PostedPricePruningExamples.all_run_budget_ge_five' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.PostedPricePruningExamples.all_run_budget_ge_five
