import Minerva.Transition.PostedPricePruning
import Minerva.Verification.Desc.OnceTwoSlotBudget

set_option autoImplicit false

/-!
# A posted envelope for the mixed two-slot interface

Force costs one upon entry at home and zero at a foreign startup refusal.
Discard costs zero. Every actual return keeps its entrance. The signed AND
test's positive starts are therefore in the closed home invariant where the
envelope is exact.
-/

namespace Minerva.Verification.Desc.OnceTwoSlot

open Minerva.Transition.TypedExitTesting (Client)
open Minerva.Transition.AffineProbeBudget (Charge Signed)
open Minerva.Transition.PairedRowSpend (Safe initial)
open Minerva.Transition.PostedPricePruning (PriceEnvelope priced_feasible_iff_positive_of_envelope)

def envelopeCharge : Charge interface
  | _, ⟨_, .force⟩ => 1
  | _, ⟨_, .discard⟩ => 0

def HomeEntrance : Entrance → Prop
  | .home .. => True
  | .foreign => False

/-- Each bound is for the documented fee of the actual paired return. -/
theorem priceEnvelope : PriceEnvelope pricing envelopeCharge (fun _ => HomeEntrance) := by
  constructor
  · intro v s a o k row
    rcases o with ⟨q, t⟩ | reason
    · change Step s a q t k at row
      obtain ⟨_, _, rfl⟩ := (step_iff ..).1 row
      obtain ⟨pick, port⟩ := a
      cases s <;> cases port <;> simp [fee, envelopeCharge]
    · exact reason.elim
  · intro v s a o k home row
    rcases o with ⟨q, t⟩ | reason
    · change Step s a q t k at row
      obtain ⟨_, _, rfl⟩ := (step_iff ..).1 row
      obtain ⟨pick, port⟩ := a
      cases s with
      | home l r => cases port <;> rfl
      | foreign => exact home.elim
    · exact reason.elim
  · intro v s a q t k home row
    change Step s a q t k at row
    obtain ⟨_, rfl, _⟩ := (step_iff ..).1 row
    exact home

/-- The same public force can enter at home or refuse at startup for free. -/
theorem no_exact_posted_charge :
    ¬ ∃ charge : Charge interface,
      ∀ {v} {s : interface.State v} {a : interface.Command v} {o k},
        pricing.priced s a o k → k = charge a := by
  rintro ⟨charge, posted⟩
  let probe : Command .both := ⟨.first .left, .force⟩
  have entered : pricing.priced (.home true true) probe (.inl ⟨some true, .home true true⟩) 1 :=
    (step_iff ..).2 ⟨rfl, rfl, rfl⟩
  have refused : pricing.priced .foreign probe (.inl ⟨none, .foreign⟩) 0 :=
    (step_iff ..).2 ⟨rfl, rfl, rfl⟩
  exact Nat.noConfusion ((posted entered).trans (posted refused).symm)

/-- The cost domain changes from all five entrances to the all-true entrance.
Every negative, including the foreign Store, remains in the signed obligation. -/
theorem signed_feasible_iff_positive (b : Nat) :
    (∃ (d : Nat) (c : Client interface d .both),
      Signed Empty.elim c (fun i => target i = true) (fun i => target i = false) ∧
      Safe pricing c (initial (fun _ => True)) b) ↔
    (∃ (d : Nat) (c : Client interface d .both),
      Signed Empty.elim c (fun i => target i = true) (fun i => target i = false) ∧
      Safe pricing c (initial (fun i => target i = true)) b) := by
  refine priced_feasible_iff_positive_of_envelope pricing envelopeCharge priceEnvelope
    Empty.elim _ _ _ b ?_ (fun _ _ => trivial)
  intro s passing
  cases s with
  | home l r => trivial
  | foreign => exact Bool.noConfusion passing

end Minerva.Verification.Desc.OnceTwoSlot

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.envelopeCharge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.envelopeCharge

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.HomeEntrance' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.HomeEntrance

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.priceEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.priceEnvelope

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.no_exact_posted_charge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.no_exact_posted_charge

/-- info: 'Minerva.Verification.Desc.OnceTwoSlot.signed_feasible_iff_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Desc.OnceTwoSlot.signed_feasible_iff_positive
