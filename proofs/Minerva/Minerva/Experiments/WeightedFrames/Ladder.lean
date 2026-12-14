import Minerva.Intuit.WeightedObserver.NeutralSpending
import Minerva.Intuit.FiniteFuture

/-! # Rieger-Nishimura ladder from a cone-exact index

The question. In an intuitionistic Kripke model, when does a natural-number
index on an up-closed set of worlds decide the Rieger-Nishimura formulas of one
atom, so that equal theories force equal indices?

What the module owns. `rnAt a`, the ladder of `NeutralSpending.rn` over an
arbitrary atom `a` (`rnAt_unit` identifies the two over `Unit`), the structure
`LadderIndex` (atom, forth and back conditions for the order `BudgetAccess`
of `NeutralSpending`), the truth law `LadderIndex.truth`, and
`LadderIndex.index_eq_of_theory_eq`. This generalizes the private `rn_truth`
of `NeutralSpending` from one execution to any model and any up-closed set.

Non-claims. No frame or execution is fixed here; `CheapAtom` supplies the
index. The other formulas of one atom are not classified. -/

namespace Minerva.Experiments.WeightedFrames

open MinervaOrder.Intuitionistic
open Minerva.Intuit.WeightedObserver.NeutralSpending (BudgetAccess)

universe u a

variable {Atom : Type a}

/-- One-based ladder over the atom `p`; level zero is unused. -/
def rnAt (p : Atom) : ℕ → Formula Atom × Formula Atom
  | 0 => (.bot, .bot)
  | 1 => ((Formula.atom p).neg, .atom p)
  | n + 2 => (.imp (rnAt p (n + 1)).1 (rnAt p (n + 1)).2,
      .or (rnAt p (n + 1)).1 (rnAt p (n + 1)).2)

theorem rnAt_unit : rnAt () = Minerva.Intuit.WeightedObserver.NeutralSpending.rn := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | n + 2, ih =>
      simp only [rnAt, Minerva.Intuit.WeightedObserver.NeutralSpending.rn, ih (n + 1) (by omega)]

variable {W : Type u} [Preorder W]

/-- An index exact for the ladder order on the up-closed set `U`. -/
structure LadderIndex (M : Model W Atom) (p : Atom) (U : W → Prop) where
  index : W → ℕ
  upward : ∀ x y, U x → x ≤ y → U y
  positive : ∀ x, U x → 0 < index x
  atom : ∀ x, U x → (M.Forces x (.atom p) ↔ index x = 1)
  forth : ∀ x y, U x → x ≤ y → BudgetAccess (index x) (index y)
  back : ∀ x m, U x → 0 < m → BudgetAccess (index x) m → ∃ y, x ≤ y ∧ index y = m

namespace LadderIndex

variable {M : Model W Atom} {p : Atom} {U : W → Prop}

/-- `φ_(n+1)` holds at indices `1..n` and `n + 2`; `ψ_(n+1)` at `1..n+1`. -/
theorem truth (L : LadderIndex M p U) (n : ℕ) :
    (∀ x, U x → (M.Forces x (rnAt p (n + 1)).1 ↔ L.index x ≤ n ∨ L.index x = n + 2)) ∧
    (∀ x, U x → (M.Forces x (rnAt p (n + 1)).2 ↔ L.index x ≤ n + 1)) := by
  induction n with
  | zero =>
    constructor
    · intro x hx
      change M.Forces x (Formula.imp (.atom p) .bot) ↔ L.index x ≤ 0 ∨ L.index x = 0 + 2
      have positive := L.positive x hx
      constructor
      · intro forcing
        have excluded : ¬ BudgetAccess (L.index x) 1 := by
          intro access
          obtain ⟨y, le, value⟩ := L.back x 1 hx one_pos access
          exact forcing y le ((L.atom y (L.upward x y hx le)).mpr value)
        unfold BudgetAccess at excluded
        omega
      · intro value y le atom
        have access := L.forth x y hx le
        have one := (L.atom y (L.upward x y hx le)).mp atom
        unfold BudgetAccess at access
        omega
    · intro x hx
      change M.Forces x (.atom p) ↔ L.index x ≤ 0 + 1
      rw [L.atom x hx]
      have := L.positive x hx
      omega
  | succ n ih =>
    constructor
    · intro x hx
      change M.Forces x (.imp (rnAt p (n + 1)).1 (rnAt p (n + 1)).2) ↔
        L.index x ≤ n + 1 ∨ L.index x = n + 1 + 2
      constructor
      · intro forcing
        have excluded : ¬ BudgetAccess (L.index x) (n + 2) := by
          intro access
          obtain ⟨y, le, value⟩ := L.back x (n + 2) hx (by omega) access
          have hy := L.upward x y hx le
          have antecedent := (ih.1 y hy).mpr (Or.inr value)
          have consequent := (ih.2 y hy).mp (forcing y le antecedent)
          omega
        unfold BudgetAccess at excluded
        omega
      · intro value y le antecedent
        have hy := L.upward x y hx le
        have access := L.forth x y hx le
        have truth := (ih.1 y hy).mp antecedent
        apply (ih.2 y hy).mpr
        unfold BudgetAccess at access
        omega
    · intro x hx
      change (M.Forces x (rnAt p (n + 1)).1 ∨ M.Forces x (rnAt p (n + 1)).2) ↔
        L.index x ≤ n + 1 + 1
      rw [ih.1 x hx, ih.2 x hx]
      omega

theorem forces_psi_iff (L : LadderIndex M p U) {x : W} (hx : U x) (n : ℕ) :
    M.Forces x (rnAt p (n + 1)).2 ↔ L.index x ≤ n + 1 := (L.truth n).2 x hx

/-- Equal full theories inside `U` force equal indices. -/
theorem index_eq_of_theory_eq (L : LadderIndex M p U) {x y : W} (hx : U x) (hy : U y)
    (same : Minerva.Intuit.theory M x = Minerva.Intuit.theory M y) : L.index x = L.index y := by
  have forces : ∀ φ, M.Forces x φ ↔ M.Forces y φ := fun φ => by
    change φ ∈ Minerva.Intuit.theory M x ↔ φ ∈ Minerva.Intuit.theory M y
    rw [same]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (L.positive x hx).ne'
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (L.positive y hy).ne'
  have first := (L.forces_psi_iff hy i).mp ((forces _).mp ((L.forces_psi_iff hx i).mpr hi.le))
  have second := (L.forces_psi_iff hx j).mp ((forces _).mpr ((L.forces_psi_iff hy j).mpr hj.le))
  omega

end LadderIndex

end Minerva.Experiments.WeightedFrames

/-- info: 'Minerva.Experiments.WeightedFrames.rnAt_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.rnAt_unit

/-- info: 'Minerva.Experiments.WeightedFrames.LadderIndex.truth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.LadderIndex.truth

/-- info: 'Minerva.Experiments.WeightedFrames.LadderIndex.forces_psi_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.LadderIndex.forces_psi_iff

/-- info: 'Minerva.Experiments.WeightedFrames.LadderIndex.index_eq_of_theory_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.WeightedFrames.LadderIndex.index_eq_of_theory_eq
