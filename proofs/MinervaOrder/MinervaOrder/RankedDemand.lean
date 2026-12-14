import MinervaOrder.Completion
import MinervaOrder.UnitEnvelope

/-!
# Ranked-demand soundness

Support and strict rank descent exclude terminal deficits without demand
monotonicity. Monotone demand then supplies the unit-action barrier. Finite
fair least closure is a separate consequence of the existing execution kernel.
The evidence names the exact target, demand, and ranks; it is not a checker.
-/

namespace MinervaOrder.RankedDemand

open MinervaOrder.SignedEnvelope MinervaOrder.FairClosure

variable {ι : Type*} {h : ι → ℕ}

/-- A deficit concerns demand, independently of actual enablement. -/
def Deficit (d : Net h) (s : Box h) (i : ι) : Prop := s.1 i < (d s).1 i

/-- The semantic kernel needs a smaller-rank deficit, not a stored blocker graph. -/
structure Certificate (F d : Net h) (rank : ι → ℕ) : Prop where
  inflationary : Inflationary F
  support : ∀ s i, Enabled F s i → Deficit d s i
  descent : ∀ s i, Deficit d s i → ¬Enabled F s i →
    ∃ j, rank j < rank i ∧ Deficit d s j

variable {F d : Net h} {rank : ι → ℕ}

/-- Neither demand monotonicity nor finite scheduling enters this correspondence. -/
theorem Certificate.fixed_iff (c : Certificate F d rank) (z : Box h) :
    F z = z ↔ d z ≤ z := by
  constructor
  · intro hz
    have no_deficit : ∀ r i, rank i = r → ¬Deficit d z i := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro i hi hd
        have hn : ¬Enabled F z i := by simp [Enabled, hz]
        obtain ⟨j, hj, hdj⟩ := c.descent z i hd hn
        exact ih (rank j) (hi ▸ hj) j rfl hdj
    exact fun i => Nat.le_of_not_lt (no_deficit (rank i) i rfl)
  · intro hd
    apply le_antisymm _ (c.inflationary z)
    intro i
    apply Nat.le_of_not_lt
    intro he
    exact Nat.not_lt_of_ge (hd i) (c.support z i he)

variable [DecidableEq ι]

/-- This boundary can be reused with another proof excluding terminal deficits. -/
theorem barrier_of_support_fixed (hs : ∀ s i, Enabled F s i → Deficit d s i)
    (hf : ∀ z, CommonFixed (unit F) z → d z ≤ z) (hd : Monotone d) :
    Barrier (unit F) := by
  intro x z hx hz i
  by_cases he : Enabled F x i
  · rw [unit_of_enabled he]
    intro j
    by_cases hji : j = i
    · subst j
      simp only [fire, raise_apply_self]
      exact (Nat.succ_le_of_lt (hs x i he)).trans ((hd hx i).trans (hf z hz i))
    · change (raise x i he.lt_height).1 j ≤ z.1 j
      rw [raise_apply_ne x he.lt_height hji]
      exact hx j
  · rw [unit_of_not_enabled he]
    exact hx

theorem Certificate.barrier (c : Certificate F d rank) (hd : Monotone d) :
    Barrier (unit F) :=
  barrier_of_support_fixed c.support
    (fun z hz => (c.fixed_iff z).mp ((commonFixed_unit_iff c.inflationary z).mp hz)) hd

theorem Certificate.leastClosure [Fintype ι] (c : Certificate F d rank)
    (hd : Monotone d) (a : Box h) : LeastClosure (unit F) a :=
  (barrier_iff_all_leastClosure (le_unit F)).mp (c.barrier hd) a

/-- A supplied completed trace has no fairness or finite-station premise. -/
theorem Certificate.observed_completion (c : Certificate F d rank) (hd : Monotone d)
    {a z : Box h} (hz : Reachable (unit F) a z) (hfixed : F z = z) :
    LeastCommonFixed (unit F) a z :=
  (c.barrier hd).observed_completion (fun x _ i => le_unit F i x) hz
    ((commonFixed_unit_iff c.inflationary z).mpr hfixed)

noncomputable def Certificate.completion [Fintype ι] (c : Certificate F d rank)
    (hd : Monotone d) : Completion (unit F) :=
  Completion.ofLeastClosure (c.leastClosure hd)

theorem Certificate.completion_fixed_iff [Fintype ι] (c : Certificate F d rank)
    (hd : Monotone d) (z : Box h) :
    (c.completion hd).endpoint z = z ↔ F z = z := by
  rw [Completion.fixed_iff, commonFixed_unit_iff c.inflationary]

/-- Shared demand equates endpoints, without equating execution behavior. -/
theorem Certificate.same_demand_completion [Fintype ι] {G : Net h} {rankG : ι → ℕ}
    (c : Certificate F d rank) (g : Certificate G d rankG) (hd : Monotone d) :
    (c.completion hd).endpoint = (g.completion hd).endpoint := by
  apply Completion.eq_of_commonFixed_iff
  intro z
  rw [commonFixed_unit_iff c.inflationary, commonFixed_unit_iff g.inflationary,
    c.fixed_iff, g.fixed_iff]

end MinervaOrder.RankedDemand

/-- info: 'MinervaOrder.RankedDemand.Certificate.fixed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.fixed_iff

/-- info: 'MinervaOrder.RankedDemand.barrier_of_support_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.barrier_of_support_fixed

/-- info: 'MinervaOrder.RankedDemand.Certificate.barrier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.barrier

/-- info: 'MinervaOrder.RankedDemand.Certificate.leastClosure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.leastClosure

/-- info: 'MinervaOrder.RankedDemand.Certificate.observed_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.observed_completion

/-- info: 'MinervaOrder.RankedDemand.Certificate.completion_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.completion_fixed_iff

/-- info: 'MinervaOrder.RankedDemand.Certificate.same_demand_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.RankedDemand.Certificate.same_demand_completion
