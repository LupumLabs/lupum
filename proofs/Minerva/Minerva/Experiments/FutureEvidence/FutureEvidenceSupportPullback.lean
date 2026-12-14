import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Basic

/-! Ordinary Kleisli pullback need not preserve free retained-support motives.

The terminal-world model is finite powerset, including empty support. The
obstruction concerns constants and free retained-support motives. It does not
refute arbitrary dependent-effect models or retained dependent composition.

The constant singleton kernel from Bool to Unit pulls back a free unit-tail
motive to carriers of size one at empty support and two at every nonempty
support. Matching its singleton fibres forces singleton tails; retaining both
inputs then gives a free carrier of size four. No fibrewise equivalence exists,
even before imposing naturality or algebra-map laws.
-/

namespace MinervaOrder.FutureEvidence.SupportPullback

open scoped BigOperators

/-- A selected input and its dependent tail, restricted to the actual support. -/
abbrev Support {A : Type} (D : A → Type) (s : Finset A) := Σ a : s, D a.val

abbrev FreeSupport {A : Type} (D : A → Type) (s : Finset A) := Finset (Support D s)

theorem card_support {A : Type} (D : A → Type) [∀ a, Fintype (D a)] (s : Finset A) :
    Fintype.card (Support D s) = ∑ a ∈ s, Fintype.card (D a) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_attach s (fun a => Fintype.card (D a))

theorem card_freeSupport {A : Type} (D : A → Type) [∀ a, Fintype (D a)] (s : Finset A) :
    Fintype.card (FreeSupport D s) = 2 ^ (∑ a ∈ s, Fintype.card (D a)) := by
  rw [Fintype.card_finset, card_support]

/-- Both input values have the same singleton image. -/
def collapse : Bool → Finset Unit := fun _ => {()}

abbrev Pullback (s : Finset Bool) := FreeSupport (fun _ : Unit => Unit) (s.biUnion collapse)

theorem card_pullback_empty : Fintype.card (Pullback ∅) = 1 := by
  simp [Pullback]

theorem card_pullback_singleton (a : Bool) : Fintype.card (Pullback {a}) = 2 := by
  simp [Pullback, collapse]

theorem card_pullback_full : Fintype.card (Pullback Finset.univ) = 2 := by
  simp [Pullback, collapse]

private theorem no_finite_retained_equiv (D : Bool → Type) [∀ a, Fintype (D a)]
    (compare : ∀ s, Pullback s ≃ FreeSupport D s) : False := by
  have singleton (a : Bool) : 2 = 2 ^ Fintype.card (D a) := by
    have h := Fintype.card_congr (compare {a})
    rw [card_pullback_singleton, card_freeSupport] at h
    simpa only [Finset.sum_singleton] using h
  have tails (a : Bool) : Fintype.card (D a) = 1 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    simpa using (singleton a).symm
  have full := Fintype.card_congr (compare Finset.univ)
  rw [card_pullback_full, card_freeSupport] at full
  simp [tails] at full

/-- A tail value gives a distinct singleton output at its input's singleton profile. -/
def tailEmbedding (D : Bool → Type) (a : Bool) : D a ↪ FreeSupport D {a} where
  toFun d := {⟨⟨a, Finset.mem_singleton_self a⟩, d⟩}
  inj' := by
    intro d e h
    have pair := Finset.singleton_injective h
    cases pair
    rfl

/-- Even arbitrary tail types cannot repair the retained-support presentation. -/
theorem no_retained_equiv (D : Bool → Type)
    (compare : ∀ s, Pullback s ≃ FreeSupport D s) : False := by
  have finite (a : Bool) : Finite (D a) :=
    Finite.of_injective ((compare {a}).symm ∘ tailEmbedding D a)
      ((compare {a}).symm.injective.comp (tailEmbedding D a).injective)
  letI : ∀ a, Fintype (D a) := fun a => @Fintype.ofFinite _ (finite a)
  exact no_finite_retained_equiv D compare

/-- Empty and singleton profiles rule out every constant carrier. -/
theorem no_constant_equiv (K : Type) (compare : ∀ s, Pullback s ≃ K) : False := by
  have h := Fintype.card_congr ((compare ∅).trans (compare {false}).symm)
  rw [card_pullback_empty, card_pullback_singleton] at h
  contradiction

end MinervaOrder.FutureEvidence.SupportPullback

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.Support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.Support

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.FreeSupport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.FreeSupport

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.card_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.card_support

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.card_freeSupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.card_freeSupport

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.collapse

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.Pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.Pullback

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.card_pullback_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.card_pullback_empty

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.card_pullback_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.card_pullback_singleton

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.card_pullback_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.card_pullback_full

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.tailEmbedding' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.tailEmbedding

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.no_retained_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.no_retained_equiv

/-- info: 'MinervaOrder.FutureEvidence.SupportPullback.no_constant_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.SupportPullback.no_constant_equiv
