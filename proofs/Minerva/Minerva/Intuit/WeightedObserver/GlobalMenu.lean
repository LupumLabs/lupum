import Minerva.Intuit.WeightedObserver.CriticalGap
import Minerva.Intuit.WeightedObserver.Realization

/-! Exact global neutral menus discharge classified predecessor coverage.
Necessity additionally requires every mask and raw credit to be represented. -/

namespace Minerva.Intuit.WeightedObserver

structure Menu where
  demands : Finset Nat
  positive : ∀ demand ∈ demands, 0 < demand

namespace Menu

variable (menu : Menu)

def minimum (nonempty : menu.demands.Nonempty) : Nat := menu.demands.min' nonempty

theorem minimum_mem (nonempty : menu.demands.Nonempty) :
    menu.minimum nonempty ∈ menu.demands := Finset.min'_mem _ _

theorem minimum_positive (nonempty : menu.demands.Nonempty) :
    0 < menu.minimum nonempty := menu.positive _ (menu.minimum_mem nonempty)

theorem minimum_le (nonempty : menu.demands.Nonempty) {demand : Nat}
    (member : demand ∈ menu.demands) : menu.minimum nonempty ≤ demand :=
  Finset.min'_le _ _ member

end Menu

namespace Execution

universe u v r

variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : Execution Atom State Return) (w : Cost Atom) (menu : Menu)

/-- Every actual neutral return charges a listed demand; each affordable demand
is realized from every state, including actual returned owners. -/
structure GlobalMenu : Prop where
  covered : e.Covered w
  spending : ∀ source receipt, e.returns source receipt →
    e.effect source receipt = .neutral → ∃ demand ∈ menu.demands,
      e.credit (e.returnedOwner receipt) + demand = e.credit source
  available : ∀ source demand, demand ∈ menu.demands → demand ≤ e.credit source →
    ∃ receipt, e.returns source receipt ∧ e.effect source receipt = .neutral ∧
      e.credit (e.returnedOwner receipt) + demand = e.credit source

/-- The necessity direction ranges over the full mask and natural-credit family. -/
def ReadbackComplete : Prop := ∀ present : Finset Atom, ∀ credit : Nat,
  ∃ source, e.present source = present ∧ e.credit source = credit

theorem same_mask_spending_bound (policy : e.GlobalMenu w menu) (lower : Nat)
    (least : ∀ demand ∈ menu.demands, lower ≤ demand)
    {source target : State} {receipts : List Return}
    (path : e.calls.Path receipts source target) (same : e.present target = e.present source) :
    e.credit target = e.credit source ∨ e.credit target + lower ≤ e.credit source := by
  induction path with
  | nil source => exact Or.inl rfl
  | @cons receipt source middle target receipts actual tail ih =>
      rcases actual with ⟨returned, rfl⟩
      have covered := policy.covered source receipt returned
      have accounting := e.path_accounting w policy.covered tail
      cases effect : e.effect source receipt with
      | acquire atom =>
          rw [effect] at covered
          rcases covered with ⟨missing, present, _⟩
          have acquired : atom ∈ e.present target :=
            accounting.1 (by rw [present]; exact Finset.mem_insert_self _ _)
          exact False.elim (missing (same ▸ acquired))
      | neutral =>
          obtain ⟨demand, member, credit⟩ := policy.spending source receipt returned effect
          have bound := least demand member
          have remaining := accounting.2
          exact Or.inr (by omega)
      | refused =>
          rw [effect] at covered
          rcases ih (same.trans covered.1.symm) with unchanged | spent
          · exact Or.inl (unchanged.trans covered.2)
          · exact Or.inr (by omega)

omit [Fintype Atom] in
theorem drain_menu_multiple (policy : e.GlobalMenu w menu) {demand : Nat}
    (member : demand ∈ menu.demands) (amount : Nat) (source : State) (goal : Nat)
    (credit : e.credit source = goal + demand * amount) :
    ∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = e.present source ∧ e.credit target = goal := by
  induction amount generalizing source with
  | zero => exact ⟨source, [], .nil source, rfl, by simpa using credit⟩
  | succ amount ih =>
      rw [Nat.mul_succ] at credit
      obtain ⟨receipt, returned, effect, nextCredit⟩ :=
        policy.available source demand member (by omega)
      have covered := policy.covered source receipt returned
      rw [effect] at covered
      obtain ⟨target, receipts, path, targetMask, targetCredit⟩ :=
        ih (e.returnedOwner receipt) (by omega)
      exact ⟨target, receipt :: receipts, .cons ⟨returned, rfl⟩ path,
        targetMask.trans covered.1, targetCredit⟩

theorem predecessor_of_menu_gap [Nonempty Atom] (policy : e.GlobalMenu w menu)
    (nonempty : menu.demands.Nonempty) (applicable : menu.minimum nonempty ≤ w.minimumGap) :
    e.PredecessorCoverage w := by
  intro source positive
  let threshold := w.floor (e.present source) (e.credit source)
  let previous := w.floor (e.present source) (threshold - 1)
  let demand := menu.minimum nonempty
  let goal := previous + ((e.credit source - previous) % demand)
  have demandPositive : 0 < demand := menu.minimum_positive nonempty
  have thresholdPositive : 0 < threshold := positive
  have previousBelow : previous < threshold := by
    have below := w.floor_le (e.present source) (threshold - 1)
    dsimp [previous]
    omega
  have thresholdBelow : threshold ≤ e.credit source := w.floor_le _ _
  have gap : demand ≤ threshold - previous :=
    applicable.trans (w.minimumGap_le_local (w.floor_mem _ _) positive)
  have remainder := Nat.mod_lt (e.credit source - previous) demandPositive
  have goalBelow : goal < threshold := by dsimp [goal]; omega
  have goalAbove : previous ≤ goal := Nat.le_add_right _ _
  have decomposition := Nat.mod_add_div (e.credit source - previous) demand
  have credit : e.credit source = goal + demand * ((e.credit source - previous) / demand) := by
    dsimp [goal]
    omega
  obtain ⟨target, receipts, path, sameMask, targetCredit⟩ :=
    e.drain_menu_multiple w menu policy (menu.minimum_mem nonempty)
      ((e.credit source - previous) / demand) source goal credit
  refine ⟨target, receipts, path, sameMask, ?_⟩
  rw [sameMask, targetCredit]
  exact w.floor_eq_on_predecessor goalBelow goalAbove

theorem menu_gap_of_predecessor [Nonempty Atom] (policy : e.GlobalMenu w menu)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty)
    (predecessor : e.PredecessorCoverage w) : menu.minimum nonempty ≤ w.minimumGap := by
  obtain ⟨threshold, member, positive, gap⟩ := w.mem_gaps_iff.mp w.minimumGap_mem
  obtain ⟨source, mask, credit⟩ := readback ∅ threshold
  have classified : w.floor (e.present source) (e.credit source) = threshold := by
    rw [mask, credit]
    exact w.floor_eq_of_mem member
  obtain ⟨target, receipts, path, sameMask, targetClass⟩ :=
    predecessor source (by rw [classified]; exact positive)
  rw [classified, sameMask, mask] at targetClass
  have previousBelow : w.floor ∅ (threshold - 1) < threshold := by
    have below := w.floor_le ∅ (threshold - 1)
    omega
  have targetBelow : e.credit target < threshold := by
    have notAffordable : ¬ threshold ≤ e.credit target := by
      intro affordable
      have above := (w.floor_critical_iff member).mpr affordable
      rw [targetClass] at above
      omega
    omega
  have targetAbove : w.floor ∅ (threshold - 1) ≤ e.credit target := by
    have below := w.floor_le (e.present target) (e.credit target)
    rw [sameMask, mask, targetClass] at below
    exact below
  rcases e.same_mask_spending_bound w menu policy (menu.minimum nonempty)
      (fun demand member => menu.minimum_le nonempty member) path sameMask with unchanged | spent
  · omega
  · rw [credit] at spent
    omega

/-- Exact criterion for the full raw-credit family; failure only rejects this premise. -/
theorem predecessor_iff_menu_gap [Nonempty Atom] (policy : e.GlobalMenu w menu)
    (readback : e.ReadbackComplete) (nonempty : menu.demands.Nonempty) :
    e.PredecessorCoverage w ↔ menu.minimum nonempty ≤ w.minimumGap :=
  ⟨e.menu_gap_of_predecessor w menu policy readback nonempty,
    e.predecessor_of_menu_gap w menu policy nonempty⟩

theorem not_predecessor_of_empty_menu [Nonempty Atom] (policy : e.GlobalMenu w menu)
    (readback : e.ReadbackComplete) (empty : menu.demands = ∅) :
    ¬ e.PredecessorCoverage w := by
  intro predecessor
  obtain ⟨threshold, member, positive, _⟩ := w.mem_gaps_iff.mp w.minimumGap_mem
  obtain ⟨source, mask, credit⟩ := readback ∅ threshold
  have classified : w.floor (e.present source) (e.credit source) = threshold := by
    rw [mask, credit]
    exact w.floor_eq_of_mem member
  obtain ⟨target, receipts, path, sameMask, targetClass⟩ :=
    predecessor source (by rw [classified]; exact positive)
  have least : ∀ demand ∈ menu.demands, threshold + 1 ≤ demand := by simp [empty]
  rcases e.same_mask_spending_bound w menu policy (threshold + 1) least path sameMask with
      unchanged | spent
  · rw [sameMask, unchanged, classified] at targetClass
    have below := w.floor_le (e.present source) (threshold - 1)
    omega
  · rw [credit] at spent
    omega

theorem predecessor_of_isEmpty [IsEmpty Atom] : e.PredecessorCoverage w := by
  intro source positive
  rw [w.floor_of_isEmpty] at positive
  omega

theorem forces_exact_of_menu_gap [Nonempty Atom] (policy : e.GlobalMenu w menu)
    (uniform : e.Uniform w)
    (nonempty : menu.demands.Nonempty) (applicable : menu.minimum nonempty ≤ w.minimumGap)
    (source : e.World) (formula : MinervaOrder.Intuitionistic.Formula Atom) :
    (e.model w policy.covered).Forces source formula ↔
      (WeightedObserver.model w).Forces (e.classifier w policy.covered source) formula :=
  e.forces_exact w policy.covered uniform
    (e.predecessor_of_menu_gap w menu policy nonempty applicable) source formula

theorem forces_exact_of_isEmpty [IsEmpty Atom] (covered : e.Covered w)
    (source : e.World) (formula : MinervaOrder.Intuitionistic.Formula Atom) :
    (e.model w covered).Forces source formula ↔
      (WeightedObserver.model w).Forces (e.classifier w covered source) formula := by
  have uniform : e.Uniform w := fun _ atom => isEmptyElim atom
  exact e.forces_exact w covered uniform (e.predecessor_of_isEmpty w) source formula

end Execution
end Minerva.Intuit.WeightedObserver

/-- info: 'Minerva.Intuit.WeightedObserver.Menu.minimum_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.minimum_mem
/-- info: 'Minerva.Intuit.WeightedObserver.Menu.minimum_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.minimum_positive
/-- info: 'Minerva.Intuit.WeightedObserver.Menu.minimum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.minimum_le
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.same_mask_spending_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.same_mask_spending_bound
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.drain_menu_multiple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.drain_menu_multiple
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.predecessor_of_menu_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.predecessor_of_menu_gap
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.menu_gap_of_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.menu_gap_of_predecessor
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.predecessor_iff_menu_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.predecessor_iff_menu_gap
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.not_predecessor_of_empty_menu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.not_predecessor_of_empty_menu
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.predecessor_of_isEmpty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.predecessor_of_isEmpty
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.forces_exact_of_menu_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.forces_exact_of_menu_gap
/--
info: 'Minerva.Intuit.WeightedObserver.Execution.forces_exact_of_isEmpty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.forces_exact_of_isEmpty
