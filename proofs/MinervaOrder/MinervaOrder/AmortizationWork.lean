/- An abstract exception-traffic cost beside the semantic amortization ledger.

The R-167 ledger counts semantic work: prefix advance, funded exactly
by potential and charge. This module defines a distinct model cost
which charges the exception region of both merge inputs even when the
prefix does not advance. It states that model exactly and separately
(R-163: unlike resources never add): visits equal the live standing
potential plus the charged traffic, the standing term does not
telescope, and a kernel witness shows the potential-plus-charge
budget does not cover visits. Semantic work stays below visits
pointwise, so the ledger's bound is the floor of this model cost,
never its ceiling.

Classification only. No schedule recommendation, no optimization lane
(R-168, R-171), implementation counter, Rust refinement, or clock:
visits count elements in the support shadow only.
-/
import MinervaOrder.Amortization

namespace MinervaOrder

namespace Amortization

open FiniteSupport GradeAbstraction VectorShell

/-! ## The generic sum and bound laws

Two small additions to the trace toolkit: `spend` splits over a
pointwise sum, and `spend` is monotone under a pointwise bound. -/

section Ledger

variable {σ α : Type*}

/-- Spend splits over a pointwise sum of step quantities. -/
theorem spend_add (apply : α → σ → σ) (q r : α → σ → ℕ)
    (steps : List α) (s : σ) :
    spend apply (fun a t => q a t + r a t) steps s
      = spend apply q steps s + spend apply r steps s := by
  induction steps generalizing s with
  | nil => simp [spend]
  | cons a rest ih =>
    simp only [spend, ih]
    omega

/-- Spend is monotone under a pointwise step bound. -/
theorem spend_le_spend (apply : α → σ → σ) {q r : α → σ → ℕ}
    (bound : ∀ a s, q a s ≤ r a s) (steps : List α) (s : σ) :
    spend apply q steps s ≤ spend apply r steps s := by
  induction steps generalizing s with
  | nil => simp [spend]
  | cons a rest ih =>
    simp only [spend]
    exact Nat.add_le_add (bound a s) (ih (apply a s))

end Ledger

/-! ## The visit currency -/

/-- An abstract exception-traffic cost over the live support: a merge
charges both exception regions, and a prefix removal charges the
displaced prefix members. This definition has no source-observation
claim. -/
def Step.visits : Step → Supp → ℕ
  | .merge B, S => excess S + excess B
  | .remove d, S => if d ∈ Finset.Icc 1 (floor S) then floor S - d else 0

/-- The standing term: the live potential a merge walks again. This is
the term no telescoping removes. -/
def Step.standing : Step → Supp → ℕ
  | .merge _, S => excess S
  | .remove _, _ => 0

/-- Every step's visits split exactly into the standing term and the
charge. Exact equality first; every bound below is a corollary. -/
theorem visits_cert (a : Step) (S : Supp) :
    a.visits S = a.standing S + a.charge S := by
  cases a <;> simp [Step.visits, Step.standing, Step.charge]

/-- The session visit equation: total visits equal the accumulated
standing potential plus the charged traffic. The standing term reads
the live state at every step, so the equation is exact and
unamortized: no potential difference absorbs it. -/
theorem session_visits (steps : List Step) (S : Supp) :
    spend Step.apply Step.visits steps S
      = spend Step.apply Step.standing steps S
        + spend Step.apply Step.charge steps S := by
  have pointwise : Step.visits = fun a t => a.standing t + a.charge t := by
    funext a t
    exact visits_cert a t
  rw [pointwise, spend_add]

/-- The refutation: the amortization budget does not price visits. One
parked exception and two disjoint prefix-shaped merges make the
standing term outrun initial potential plus total charge, so no
Tarjan-shaped bound over this potential exists for the visit
currency. Repairing the statement into a bound is an error, not a
strengthening. -/
theorem visits_not_amortized :
    ∃ (S : Supp) (steps : List Step),
      excess S + spend Step.apply Step.charge steps S
        < spend Step.apply Step.visits steps S := by
  exact ⟨{1, 3}, [.merge {1}, .merge {1}], by decide⟩

/-- The load-bearing model divergence: absorbing the full exception
run into an established prefix advances nothing, while `visits`
charges every exceptional element of both sides. -/
theorem work_zero_visits_large (n : ℕ) (hn : 2 ≤ n) :
    Step.work (.merge (Finset.Icc 2 n)) (Finset.Icc 1 n) = 0 ∧
    Step.visits (.merge (Finset.Icc 2 n)) (Finset.Icc 1 n) = n - 1 := by
  have union : Finset.Icc 1 n ∪ Finset.Icc 2 n = Finset.Icc 1 n :=
    Finset.union_eq_left.mpr (Finset.Icc_subset_Icc (by omega) le_rfl)
  constructor
  · simp only [Step.work, advance, union]
    have hB : floor (Finset.Icc 2 n) = 0 := floor_Icc_of_two_le le_rfl
    simp [hB]
  · simp only [Step.visits, excess_Icc_one, excess_Icc_of_two_le le_rfl]
    omega

/-- Semantic work never exceeds the abstract visit cost. The converse
direction is refuted above. -/
theorem work_le_visits (a : Step) (S : Supp) :
    a.work S ≤ a.visits S := by
  cases a with
  | merge B =>
    have h := merge_cert S B
    simp only [Step.work, Step.visits]
    omega
  | remove d =>
    simp [Step.work]

/-- The session reading of the currency order. -/
theorem session_work_le_visits (steps : List Step) (S : Supp) :
    spend Step.apply Step.work steps S
      ≤ spend Step.apply Step.visits steps S :=
  spend_le_spend Step.apply work_le_visits steps S

/-- info: 'MinervaOrder.Amortization.spend_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.spend_add

/-- info: 'MinervaOrder.Amortization.spend_le_spend' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.spend_le_spend

/-- info: 'MinervaOrder.Amortization.visits_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.visits_cert

/-- info: 'MinervaOrder.Amortization.session_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_visits

/-- info: 'MinervaOrder.Amortization.visits_not_amortized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.visits_not_amortized

/-- info: 'MinervaOrder.Amortization.work_zero_visits_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.work_zero_visits_large

/-- info: 'MinervaOrder.Amortization.work_le_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.work_le_visits

/-- info: 'MinervaOrder.Amortization.session_work_le_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Amortization.session_work_le_visits

end Amortization

end MinervaOrder
