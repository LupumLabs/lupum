import Kripke.Exact
import MinervaOrder.SpineChecked

/-! Independent safety from the existing single-root graph checker. Acceptance
    and invariant evaluation are premises; no producer verdict is trusted. -/

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

namespace Kripke

variable {I S A V : Type} [DecidableEq S] [DecidableEq A]
variable {system : LTS S A} {n : Nat}

/-- Invariant rechecking turns graph acceptance into safety for its declared root. -/
theorem certificate_safe (E : Checked.Enumerator system) (initial : S)
    (raw : Checked.Candidate S A n) (checked : Checked.Accepted E initial raw)
    (II : kripke.Invariant I S V) (invariant : I)
    (holds : ∀ i, Holds II invariant (raw.decode i))
    {P : S → Prop} (accepts : ∀ s, Holds II invariant s → P s) :
    system.interior P initial := by
  intro s hs
  rw [← checked.initial_eq] at hs
  obtain ⟨i, _, hi⟩ := (checked.presentation.reach_iff (0 : Fin (n + 1)) s).mp hs
  rw [← hi]
  exact accepts _ (holds i)

end Kripke

/-- info: 'Kripke.certificate_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.certificate_safe
