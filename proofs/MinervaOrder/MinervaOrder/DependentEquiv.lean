import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Card

/-! An equivalence over a base equivalence must transport every dependent fiber. -/

namespace MinervaOrder.DependentEquiv

universe u v w z

variable {A : Type u} {D : Type v} {P : A → Type w} {Q : D → Type z}

def fiber (a : A) : P a ≃ {p : Sigma P // p.1 = a} where
  toFun x := ⟨⟨a, x⟩, rfl⟩
  invFun p := cast (congrArg P p.property) p.val.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨a, x⟩, rfl⟩; rfl

def restrict (σ : A ≃ D) (e : Sigma P ≃ Sigma Q)
    (over : ∀ p, (e p).1 = σ p.1) (a : A) : P a ≃ Q (σ a) :=
  (fiber a).trans ((e.subtypeEquiv (fun p => show p.1 = a ↔ (e p).1 = σ a from
    ⟨fun h => by rw [over p, h], fun h => σ.injective ((over p).symm.trans h)⟩)).trans
      (fiber (σ a)).symm)

theorem card_eq (σ : A ≃ D) (e : Sigma P ≃ Sigma Q)
    (over : ∀ p, (e p).1 = σ p.1) (a : A) [Fintype (P a)] [Fintype (Q (σ a))] :
    Fintype.card (P a) = Fintype.card (Q (σ a)) :=
  Fintype.card_congr (restrict σ e over a)

def lift (σ : A ≃ D) (transport : ∀ a, P a ≃ Q (σ a)) : Sigma P ≃ Sigma Q :=
  Equiv.sigmaCongr σ transport

theorem lift_fst (σ : A ≃ D) (transport : ∀ a, P a ≃ Q (σ a)) (p : Sigma P) :
    (lift σ transport p).1 = σ p.1 := rfl

theorem lift_refl : lift (Equiv.refl A) (fun a => Equiv.refl (P a)) = Equiv.refl (Sigma P) := by
  apply Equiv.ext
  intro p
  rfl

theorem lift_trans {T : Type*} {R : T → Type*} (σ : A ≃ D) (τ : D ≃ T)
    (first : ∀ a, P a ≃ Q (σ a)) (second : ∀ d, Q d ≃ R (τ d)) :
    (lift σ first).trans (lift τ second) =
      lift (σ.trans τ) (fun a => (first a).trans (second (σ a))) := by
  apply Equiv.ext
  intro p
  rfl

theorem exists_lift_iff (σ : A ≃ D) :
    (∃ e : Sigma P ≃ Sigma Q, ∀ p, (e p).1 = σ p.1) ↔
      Nonempty (∀ a, P a ≃ Q (σ a)) := by
  constructor
  · rintro ⟨e, over⟩
    exact ⟨restrict σ e over⟩
  · rintro ⟨transport⟩
    exact ⟨lift σ transport, lift_fst σ transport⟩

end MinervaOrder.DependentEquiv

/-- info: 'MinervaOrder.DependentEquiv.fiber' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.fiber

/-- info: 'MinervaOrder.DependentEquiv.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.restrict

/-- info: 'MinervaOrder.DependentEquiv.card_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.card_eq

/-- info: 'MinervaOrder.DependentEquiv.lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.lift

/-- info: 'MinervaOrder.DependentEquiv.lift_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.lift_fst

/-- info: 'MinervaOrder.DependentEquiv.lift_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.lift_refl

/-- info: 'MinervaOrder.DependentEquiv.lift_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.lift_trans

/-- info: 'MinervaOrder.DependentEquiv.exists_lift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.DependentEquiv.exists_lift_iff
