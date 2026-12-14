import Minerva.Intuit.WeightedObserver.Canonical
import Minerva.Intuit.WeightedObserver.Cardinality

/-! Kernel-checked scalar examples and drain controls. Credits range over all
naturals. These pure return models do not change any native request policy. -/

namespace Minerva.Intuit.WeightedObserver.Examples

open MinervaOrder.Intuitionistic

def weightedPair : Cost (Fin 2) where
  weight atom := if atom = 0 then 2 else 3
  positive atom := by split <;> decide

def unitPair : Cost (Fin 2) where
  weight _ := 1
  positive _ := by decide

theorem weighted_critical_empty : weightedPair.critical ∅ = {0, 2, 3, 5} := by decide

theorem weighted_critical_P : weightedPair.critical {0} = {0, 3} := by decide

theorem weighted_critical_Q : weightedPair.critical {1} = {0, 2} := by decide

theorem weighted_critical_both : weightedPair.critical Finset.univ = {0} := by decide

theorem weighted_world_count : Fintype.card (World weightedPair) = 9 := by
  rw [world_card]
  decide

theorem unit_critical_empty : unitPair.critical ∅ = {0, 1, 2} := by decide

theorem unit_critical_P : unitPair.critical {0} = {0, 1} := by decide

theorem unit_critical_Q : unitPair.critical {1} = {0, 1} := by decide

theorem unit_critical_both : unitPair.critical Finset.univ = {0} := by decide

theorem unit_world_count : Fintype.card (World unitPair) = 8 := by
  rw [world_card]
  decide

theorem weighted_forces_exact (source : Canonical.State (Fin 2)) (formula : Formula (Fin 2)) :
    ((Canonical.execution weightedPair).model weightedPair (Canonical.covered weightedPair)).Forces
      ⟨source⟩ formula ↔
      (model weightedPair).Forces (weightedPair.classify source.present source.credit) formula :=
  Canonical.forces_exact weightedPair source formula

theorem weighted_gap_same_class :
    weightedPair.classify ∅ 3 = weightedPair.classify ∅ 4 := by
  apply World.ext weightedPair rfl
  decide

theorem weighted_gap_same_theory (formula : Formula (Fin 2)) :
    ((Canonical.execution weightedPair).model weightedPair (Canonical.covered weightedPair)).Forces
      ⟨⟨∅, 3⟩⟩ formula ↔
    ((Canonical.execution weightedPair).model weightedPair (Canonical.covered weightedPair)).Forces
      ⟨⟨∅, 4⟩⟩ formula := by
  rw [weighted_forces_exact, weighted_forces_exact, weighted_gap_same_class]

/- The alternative neutral request has a declared scalar cost, including zero
to disable it by refusal. This request type makes no unit-cost promise. -/
namespace Control

inductive Request (Atom : Type)
  | acquire (atom : Atom)
  | neutral
  | refuse

structure Receipt (Atom : Type) where
  request : Request Atom
  effect : Effect Atom
  returnedOwner : Canonical.State Atom

variable {Atom : Type} [DecidableEq Atom]

def invoke (w : Cost Atom) (neutralCost : Nat) (source : Canonical.State Atom)
    (request : Request Atom) : Receipt Atom :=
  match request with
  | .acquire atom =>
      if atom ∉ source.present ∧ w.weight atom ≤ source.credit then
        ⟨request, .acquire atom, ⟨insert atom source.present, source.credit - w.weight atom⟩⟩
      else ⟨request, .refused, source⟩
  | .neutral =>
      if 0 < neutralCost ∧ neutralCost ≤ source.credit then
        ⟨request, .neutral, ⟨source.present, source.credit - neutralCost⟩⟩
      else ⟨request, .refused, source⟩
  | .refuse => ⟨request, .refused, source⟩

def execution (w : Cost Atom) (neutralCost : Nat) :
    Execution Atom (Canonical.State Atom) (Receipt Atom) where
  present := Canonical.State.present
  credit := Canonical.State.credit
  returns source receipt := receipt = invoke w neutralCost source receipt.request
  returnedOwner := Receipt.returnedOwner
  effect _ := Receipt.effect

private theorem invoke_request (w : Cost Atom) (neutralCost : Nat)
    (source : Canonical.State Atom) (request : Request Atom) :
    (invoke w neutralCost source request).request = request := by
  cases request with
  | acquire atom => simp only [invoke]; split <;> rfl
  | neutral => simp only [invoke]; split <;> rfl
  | refuse => rfl

private theorem returns_invoke (w : Cost Atom) (neutralCost : Nat)
    (source : Canonical.State Atom) (request : Request Atom) :
    (execution w neutralCost).returns source (invoke w neutralCost source request) := by
  change invoke w neutralCost source request =
    invoke w neutralCost source (invoke w neutralCost source request).request
  rw [invoke_request]

private theorem invoke_policy (w : Cost Atom) (neutralCost : Nat)
    (source : Canonical.State Atom) (request : Request Atom) :
    match (invoke w neutralCost source request).effect with
    | .acquire atom =>
        atom ∉ source.present ∧
        (invoke w neutralCost source request).returnedOwner.present = insert atom source.present ∧
        (invoke w neutralCost source request).returnedOwner.credit + w.weight atom = source.credit
    | .neutral =>
        (invoke w neutralCost source request).returnedOwner.present = source.present ∧
        (invoke w neutralCost source request).returnedOwner.credit ≤ source.credit
    | .refused =>
        (invoke w neutralCost source request).returnedOwner.present = source.present ∧
        (invoke w neutralCost source request).returnedOwner.credit = source.credit := by
  cases request with
  | acquire atom =>
      by_cases enabled : atom ∉ source.present ∧ w.weight atom ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | neutral =>
      by_cases enabled : 0 < neutralCost ∧ neutralCost ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | refuse => simp [invoke]

private theorem covered (w : Cost Atom) (neutralCost : Nat) :
    (execution w neutralCost).Covered w := by
  intro source receipt actual
  change receipt = invoke w neutralCost source receipt.request at actual
  generalize retained : receipt.request = request at actual
  change match receipt.effect with
    | .acquire atom =>
        atom ∉ source.present ∧
        receipt.returnedOwner.present = insert atom source.present ∧
        receipt.returnedOwner.credit + w.weight atom = source.credit
    | .neutral =>
        receipt.returnedOwner.present = source.present ∧
        receipt.returnedOwner.credit ≤ source.credit
    | .refused =>
        receipt.returnedOwner.present = source.present ∧
        receipt.returnedOwner.credit = source.credit
  rw [actual]
  exact invoke_policy w neutralCost source request

private theorem uniform (w : Cost Atom) (neutralCost : Nat) :
    (execution w neutralCost).Uniform w := by
  intro source atom missing affordable
  change atom ∉ source.present at missing
  change w.weight atom ≤ source.credit at affordable
  refine ⟨invoke w neutralCost source (.acquire atom),
    returns_invoke w neutralCost source _, ?_⟩
  simp [execution, invoke, missing, affordable]

end Control

def twoCost : Cost (Fin 1) where
  weight _ := 2
  positive _ := by decide

def oneCost : Cost (Fin 1) where
  weight _ := 1
  positive _ := by decide

def evenExecution := Control.execution twoCost 2

def acquisitionOnly := Control.execution oneCost 0

theorem even_covered : evenExecution.Covered twoCost := Control.covered twoCost 2

theorem even_uniform : evenExecution.Uniform twoCost := Control.uniform twoCost 2

theorem acquisitionOnly_covered : acquisitionOnly.Covered oneCost := Control.covered oneCost 0

theorem acquisitionOnly_uniform : acquisitionOnly.Uniform oneCost := Control.uniform oneCost 0

private theorem single_mask_cases (S : Finset (Fin 1)) : S = ∅ ∨ S = Finset.univ := by
  by_cases present : (0 : Fin 1) ∈ S
  · right
    ext atom
    have zero : atom = 0 := Subsingleton.elim _ _
    subst atom
    simp [present]
  · left
    ext atom
    have zero : atom = 0 := Subsingleton.elim _ _
    subst atom
    simp [present]

private theorem two_critical_empty : twoCost.critical ∅ = {0, 2} := by decide

private theorem two_critical_full : twoCost.critical Finset.univ = {0} := by decide

private theorem two_floor_full (k : Nat) : twoCost.floor Finset.univ k = 0 := by
  have member := twoCost.floor_mem Finset.univ k
  simpa only [two_critical_full, Finset.mem_singleton] using member

private theorem two_floor_small (k : Nat) (small : k < 2) : twoCost.floor ∅ k = 0 := by
  have member := twoCost.floor_mem ∅ k
  have below := twoCost.floor_le ∅ k
  rw [two_critical_empty] at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  omega

private theorem even_drain (S : Finset (Fin 1)) (k : Nat) :
    ∃ receipts, evenExecution.calls.Path receipts ⟨S, k⟩ ⟨S, k % 2⟩ := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      by_cases paid : 2 ≤ k
      · let source : Canonical.State (Fin 1) := ⟨S, k⟩
        let receipt := Control.invoke twoCost 2 source .neutral
        have actual : evenExecution.calls.step source receipt ⟨S, k - 2⟩ := by
          refine ⟨Control.returns_invoke twoCost 2 source .neutral, ?_⟩
          simp [evenExecution, Control.execution, receipt, source, Control.invoke, paid]
        obtain ⟨receipts, path⟩ := ih (k - 2) (by omega)
        have residue : (k - 2) % 2 = k % 2 := by omega
        rw [residue] at path
        exact ⟨receipt :: receipts, .cons actual path⟩
      · have small : k < 2 := by omega
        rw [Nat.mod_eq_of_lt small]
        exact ⟨[], .nil _⟩

theorem even_predecessor : evenExecution.PredecessorCoverage twoCost := by
  intro source positive
  change 0 < twoCost.floor source.present source.credit at positive
  rcases single_mask_cases source.present with empty | full
  · have critical := twoCost.floor_mem source.present source.credit
    rw [empty, two_critical_empty] at critical
    simp only [Finset.mem_insert, Finset.mem_singleton] at critical
    have level : twoCost.floor source.present source.credit = 2 := by
      rw [empty] at positive ⊢
      omega
    obtain ⟨receipts, path⟩ := even_drain source.present source.credit
    refine ⟨⟨source.present, source.credit % 2⟩, receipts, path, rfl, ?_⟩
    change twoCost.floor source.present (source.credit % 2) =
      twoCost.floor source.present (twoCost.floor source.present source.credit - 1)
    rw [level, empty]
    rw [two_floor_small _ (Nat.mod_lt _ (by decide)), two_floor_small 1 (by decide)]
  · rw [full, two_floor_full] at positive
    omega

private theorem even_step_parity {source target : Canonical.State (Fin 1)}
    {receipt : Control.Receipt (Fin 1)} (actual : evenExecution.calls.step source receipt target) :
    target.credit % 2 = source.credit % 2 := by
  rcases actual with ⟨returned, rfl⟩
  change receipt = Control.invoke twoCost 2 source receipt.request at returned
  generalize retained : receipt.request = request at returned
  change receipt.returnedOwner.credit % 2 = source.credit % 2
  rw [returned]
  cases request with
  | acquire atom =>
      by_cases enabled : atom ∉ source.present ∧ twoCost.weight atom ≤ source.credit
      · have paid : 2 ≤ source.credit := enabled.2
        simp only [Control.invoke, enabled]
        change (source.credit - 2) % 2 = source.credit % 2
        omega
      · simp [Control.invoke, enabled]
  | neutral =>
      by_cases paid : 2 ≤ source.credit
      · simp only [Control.invoke, show 0 < 2 ∧ 2 ≤ source.credit from ⟨by decide, paid⟩]
        change (source.credit - 2) % 2 = source.credit % 2
        omega
      · simp [Control.invoke, paid]
  | refuse => rfl

private theorem even_path_parity {source target : Canonical.State (Fin 1)}
    {receipts : List (Control.Receipt (Fin 1))} (path : evenExecution.calls.Path receipts source target) :
    target.credit % 2 = source.credit % 2 := by
  induction path with
  | nil source => rfl
  | cons actual _ ih => exact ih.trans (even_step_parity actual)

theorem even_no_raw_three_to_two :
    ¬ evenExecution.calls.Reach ⟨∅, 3⟩ ⟨∅, 2⟩ := by
  intro reachable
  obtain ⟨receipts, path⟩ := evenExecution.calls.reach_iff_path.mp reachable
  exact (by decide : ¬ ((2 : Nat) % 2 = (3 : Nat) % 2)) (even_path_parity path)

theorem even_not_unitDrain : ¬ evenExecution.UnitDrain := by
  intro unit
  obtain ⟨target, receipts, path, sameMask, credit⟩ :=
    evenExecution.drain_budget unit ⟨∅, 3⟩ 2 (by decide)
  change target.present = ∅ at sameMask
  change target.credit = 2 at credit
  have same : target = ⟨∅, 2⟩ := by
    cases target
    cases sameMask
    cases credit
    rfl
  rw [same] at path
  exact even_no_raw_three_to_two path.reach

theorem even_forces_exact (source : Canonical.State (Fin 1)) (formula : Formula (Fin 1)) :
    (evenExecution.model twoCost even_covered).Forces ⟨source⟩ formula ↔
      (model twoCost).Forces (twoCost.classify source.present source.credit) formula :=
  evenExecution.forces_exact twoCost even_covered even_uniform even_predecessor ⟨source⟩ formula

private theorem acquisitionOnly_no_neutral (source : Canonical.State (Fin 1))
    (receipt : Control.Receipt (Fin 1)) (actual : acquisitionOnly.returns source receipt) :
    acquisitionOnly.effect source receipt ≠ .neutral := by
  change receipt = Control.invoke oneCost 0 source receipt.request at actual
  generalize retained : receipt.request = request at actual
  change receipt.effect ≠ .neutral
  rw [actual]
  cases request with
  | acquire atom => simp only [Control.invoke]; split <;> simp
  | neutral => simp [Control.invoke]
  | refuse => simp [Control.invoke]

private theorem acquisitionOnly_credit_of_same_mask
    {source target : Canonical.State (Fin 1)} {receipts : List (Control.Receipt (Fin 1))}
    (path : acquisitionOnly.calls.Path receipts source target) :
    acquisitionOnly.present target = acquisitionOnly.present source →
      acquisitionOnly.credit target = acquisitionOnly.credit source := by
  induction path with
  | nil source => intro _; rfl
  | @cons receipt source middle target receipts actual rest ih =>
      intro sameMask
      rcases actual with ⟨returned, rfl⟩
      have policy := acquisitionOnly_covered source receipt returned
      cases effect : acquisitionOnly.effect source receipt with
      | acquire atom =>
          rw [effect] at policy
          have nested := (acquisitionOnly.path_accounting oneCost acquisitionOnly_covered rest).1
          have member : atom ∈ acquisitionOnly.present target := by
            apply nested
            rw [policy.2.1]
            exact Finset.mem_insert_self _ _
          exact False.elim (policy.1 (sameMask ▸ member))
      | neutral => exact False.elim (acquisitionOnly_no_neutral source receipt returned effect)
      | refused =>
          rw [effect] at policy
          exact (ih (sameMask.trans policy.1.symm)).trans policy.2

theorem acquisitionOnly_no_predecessor : ¬ acquisitionOnly.PredecessorCoverage oneCost := by
  intro predecessor
  obtain ⟨target, receipts, path, sameMask, threshold⟩ :=
    predecessor ⟨∅, 1⟩ (by decide)
  have credit := acquisitionOnly_credit_of_same_mask path sameMask
  change target.present = ∅ at sameMask
  change target.credit = 1 at credit
  change oneCost.floor target.present target.credit =
    oneCost.floor ∅ (oneCost.floor ∅ 1 - 1) at threshold
  rw [sameMask, credit] at threshold
  exact (by decide : ¬ (oneCost.floor ∅ 1 = oneCost.floor ∅ (oneCost.floor ∅ 1 - 1))) threshold

end Minerva.Intuit.WeightedObserver.Examples

/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_critical_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_critical_empty
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_critical_P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_critical_P
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_critical_Q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_critical_Q
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_critical_both' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_critical_both
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_world_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_world_count
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.unit_critical_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.unit_critical_empty
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.unit_critical_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.unit_critical_P
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.unit_critical_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.unit_critical_Q
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.unit_critical_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.unit_critical_both
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.unit_world_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.unit_world_count
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_forces_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_forces_exact
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_gap_same_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_gap_same_class
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.weighted_gap_same_theory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.weighted_gap_same_theory
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.even_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.even_covered
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.even_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.even_uniform
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.acquisitionOnly_covered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.acquisitionOnly_covered
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.acquisitionOnly_uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.acquisitionOnly_uniform
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.even_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.even_predecessor
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.even_no_raw_three_to_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.even_no_raw_three_to_two
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.even_not_unitDrain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.even_not_unitDrain
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.even_forces_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.even_forces_exact
/-- info: 'Minerva.Intuit.WeightedObserver.Examples.acquisitionOnly_no_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Examples.acquisitionOnly_no_predecessor
