import Minerva.Transition.PairedRowObservation

set_option autoImplicit false

namespace Minerva.Transition.PairedRowObservationExamples

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend
open Minerva.Transition.PairedRowObservation

private def model (singleton : Bool) : Interface where
  View := Unit
  State _ := Bool
  Command _ := Unit
  Response _ := Empty
  next r := nomatch r
  Terminal := Bool
  row s _
    | .inr reason => singleton = true → reason = s
    | .inl ⟨r, _⟩ => nomatch r
  total s _ := ⟨.inr s, fun _ => rfl⟩

private def price (s reason : Bool) : Nat :=
  if reason = s then 2 else 0

private def prices (singleton : Bool) : Pricing (model singleton) where
  priced s _
    | .inr reason => fun k => (singleton = true → reason = s) ∧ k = price s reason
    | .inl ⟨r, _⟩ => nomatch r
  project s _ o := by
    rcases o with ⟨r, _⟩ | reason
    · cases r
    · exact ⟨fun row => ⟨price s reason, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

private def policy (singleton : Bool) : Client (model singleton) 1 () :=
  .act () (fun r => nomatch r)

private theorem policy_run {singleton s : Bool} {e : Ending Bool} {k : Nat} :
    Runs (prices singleton) (policy singleton) s e k ↔
      ∃ reason, (singleton = true → reason = s) ∧ e = .source reason ∧ k = price s reason := by
  constructor
  · rintro (⟨reason, ⟨allowed, paid⟩, ending⟩ | ⟨r, _⟩)
    · exact ⟨reason, allowed, ending, paid⟩
    · cases r
  · rintro ⟨reason, allowed, ending, paid⟩
    exact Or.inl ⟨reason, ⟨allowed, paid⟩, ending⟩

private theorem all_reasons_match : Match (prices false) (fun {_} _ _ => True) where
  continuing := by
    intro _ _ _ _ r
    cases r
  terminalReason := fun {_ _ t _ reason _} _ _ =>
    ⟨price t reason, fun impossible => Bool.noConfusion impossible, rfl⟩
  terminalSpend := by
    intro _ s t _ reason k _ paid
    obtain ⟨_, rfl⟩ := paid
    refine ⟨t, 2, ⟨fun _ => rfl, ?_⟩, ?_⟩
    · simp [price]
    · unfold price
      split <;> decide

/-- Both states expose both reasons and worst spend two. Charging two for the
same reason would distinguish them. -/
theorem reason_priced_separately :
    (∀ (d : Nat) (c : Client (model false) d ()),
      (∀ e, c.Ends false e ↔ c.Ends true e) ∧
      (∀ b, Safe (prices false) c (initial (· = false)) b ↔
        Safe (prices false) c (initial (· = true)) b)) ∧
    Runs (prices false) (policy false) true (.source true) 2 ∧
    ¬ Runs (prices false) (policy false) false (.source true) 2 := by
  refine ⟨fun _ c => all_reasons_match.observations (fun _ => trivial) c trivial, ?_, ?_⟩
  · exact policy_run.2 ⟨true, by decide, rfl, rfl⟩
  · intro run
    obtain ⟨reason, _, ending, paid⟩ := policy_run.1 run
    obtain rfl := Ending.source.inj ending.symm
    contradiction

/-- The maximum is attained and identical at both states even though the
available source reasons differ. -/
theorem terminal_peak_without_reasons :
    (∀ s, Runs (prices true) (policy true) s (.source s) 2 ∧
      ∀ e k, Runs (prices true) (policy true) s e k → k = 2) ∧
    ¬ (policy true).Ends false (.source true) ∧ (policy true).Ends true (.source true) := by
  have occurs (s : Bool) : Runs (prices true) (policy true) s (.source s) 2 :=
    policy_run.2 ⟨s, fun _ => rfl, rfl, by simp [price]⟩
  refine ⟨?_, ?_, (ends_iff_exists_runs ..).2 ⟨2, occurs true⟩⟩
  · intro s
    refine ⟨occurs s, ?_⟩
    intro e k run
    obtain ⟨reason, allowed, _, rfl⟩ := policy_run.1 run
    obtain rfl := allowed rfl
    simp [price]
  · intro ending
    obtain ⟨_, run⟩ := (ends_iff_exists_runs ..).1 ending
    obtain ⟨reason, allowed, same, _⟩ := policy_run.1 run
    obtain rfl := Ending.source.inj same.symm
    cases allowed rfl

end Minerva.Transition.PairedRowObservationExamples

/-- info: 'Minerva.Transition.PairedRowObservationExamples.reason_priced_separately' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowObservationExamples.reason_priced_separately

/-- info: 'Minerva.Transition.PairedRowObservationExamples.terminal_peak_without_reasons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowObservationExamples.terminal_peak_without_reasons
