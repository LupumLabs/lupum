import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Prod

/-! # Endpoint charges for a four-block refusal -/

namespace Lupum.Order.Checkpoint

/-- A site charged in both mixed roles. -/
def Double {α : Type} (O : α → Prop) (R : α → α → Prop) (v : α) : Prop :=
  ¬ O v ∧ (∃ i, O i ∧ R i v) ∧ (∃ j, O j ∧ R v j)

/-- Local sufficient conditions for the four-block counting bound.
`O` marks ordinary checkpoints and `R` the minimal forbidden pairs. -/
structure FourRoles {α : Type} (O : α → Prop) (R : α → α → Prop)
    (p q : α → ℕ) : Prop where
  gap : ∀ v, 5 ≤ p v + q v
  positive : ∀ v, ¬ O v → 1 ≤ p v ∧ 1 ≤ q v
  cost : ∀ i j, R i j → p i + q j ≤ 3
  start : ∀ i j u v, R i j → R u v → O i → O u → p i = p u → i = u
  finish : ∀ i j u v, R i j → R u v → O j → O v → q j = q v → j = v
  incoming : ∀ i u v, R i v → R u v → O i → O u → i = u
  outgoing : ∀ i j v, R i j → R i v → O j → O v → j = v
  lost : ∀ v, Double O R v → (∀ u, O u → p u ≠ 2) ∨ (∀ u, O u → q u ≠ 2)
  left : ∀ v, Double O R v → p v = 2 → (∀ u, ¬ O u → q u ≠ 2) →
    ∀ w, ¬ O w → q w ≤ 2 → ∀ i, O i → ¬ R i w
  right : ∀ v, Double O R v → q v = 2 → (∀ u, ¬ O u → p u ≠ 2) →
    ∀ w, ¬ O w → p w ≤ 2 → ∀ j, O j → ¬ R w j

end Lupum.Order.Checkpoint

/-- info: 'Lupum.Order.Checkpoint.Double' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.Double

/-- info: 'Lupum.Order.Checkpoint.FourRoles' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.Checkpoint.FourRoles
