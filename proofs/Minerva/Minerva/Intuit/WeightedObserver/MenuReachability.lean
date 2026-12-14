import Minerva.Intuit.WeightedObserver.GlobalMenu

/-! Exact spending retains complete-return paths and realizes coordinates at some
returned owner. Equal coordinates never identify arbitrary owners. -/

namespace Minerva.Intuit.WeightedObserver.Menu

abbrev Counts (menu : Menu) := menu.demands → Nat

def spend (menu : Menu) (counts : menu.Counts) : Nat :=
  ∑ demand : menu.demands, counts demand * demand.val

@[simp] theorem spend_zero (menu : Menu) : menu.spend 0 = 0 := by
  simp [spend]

theorem spend_add (menu : Menu) (first second : menu.Counts) :
    menu.spend (first + second) = menu.spend first + menu.spend second := by
  simp [spend, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]

@[simp] theorem spend_single (menu : Menu) (demand : menu.demands) (amount : Nat) :
    menu.spend (Function.update 0 demand amount) = amount * demand.val := by
  classical
  unfold spend
  rw [Finset.sum_eq_single demand]
  · simp
  · intro other _ different
    simp [Function.update_of_ne different]
  · simp

theorem spend_of_empty (menu : Menu) (empty : menu.demands = ∅) (counts : menu.Counts) :
    menu.spend counts = 0 := by
  have : IsEmpty menu.demands := ⟨fun d => by simpa [empty] using d.property⟩
  simp [spend]

end Minerva.Intuit.WeightedObserver.Menu

namespace Minerva.Intuit.WeightedObserver.Execution

universe u v r
variable {Atom : Type u} [Fintype Atom] [DecidableEq Atom]
variable {State : Type v} {Return : Type r}
variable (e : Execution Atom State Return) (w : Cost Atom) (menu : Menu)

/-- Every actual path has exact original-demand accounting. -/
theorem path_expenditure (policy : e.GlobalMenu w menu) {source target : State}
    {receipts : List Return} (path : e.calls.Path receipts source target) :
    e.present source ⊆ e.present target ∧ ∃ counts : menu.Counts,
      e.credit source = e.credit target + w.sum (e.present target \ e.present source) +
        menu.spend counts := by
  classical
  induction path with
  | nil source => exact ⟨Finset.Subset.refl _, 0, by simp [Cost.sum]⟩
  | @cons receipt source middle target receipts actual tail ih =>
      rcases actual with ⟨returned, rfl⟩
      obtain ⟨nested, counts, tailCredit⟩ := ih
      have cov := policy.covered source receipt returned
      cases effect : e.effect source receipt with
      | acquire atom =>
          rw [effect] at cov
          obtain ⟨missing, mask, credit⟩ := cov
          have first : e.present source ⊆ e.present (e.returnedOwner receipt) := by
            rw [mask]; exact Finset.subset_insert _ _
          have cost := w.sum_sdiff_add first nested
          have stepCost : w.sum (e.present (e.returnedOwner receipt) \ e.present source) =
              w.weight atom := by
            rw [mask, Finset.insert_sdiff_cancel missing]
            simp [Cost.sum]
          rw [stepCost] at cost
          exact ⟨first.trans nested, counts, by omega⟩
      | neutral =>
          rw [effect] at cov
          obtain ⟨demand, member, credit⟩ := policy.spending source receipt returned effect
          refine ⟨cov.1 ▸ nested, counts + Function.update (0 : menu.Counts) ⟨demand, member⟩ 1, ?_⟩
          rw [menu.spend_add, menu.spend_single]
          simp only [Nat.one_mul]
          rw [cov.1] at tailCredit
          omega
      | refused =>
          rw [effect] at cov
          refine ⟨cov.1 ▸ nested, counts, ?_⟩
          rw [cov.1, cov.2] at tailCredit
          exact tailCredit

omit [Fintype Atom] in
/-- Arbitrary count vectors can be drained at actual returned owners. -/
theorem drain_menu_counts (policy : e.GlobalMenu w menu) (counts : menu.Counts)
    (source : State) (goal : Nat) (credit : e.credit source = goal + menu.spend counts) :
    ∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = e.present source ∧ e.credit target = goal := by
  classical
  have drain : ∀ batch : Finset menu.demands, ∀ source : State,
      e.credit source = goal + ∑ d ∈ batch, counts d * d.val →
      ∃ target receipts, e.calls.Path receipts source target ∧
        e.present target = e.present source ∧ e.credit target = goal := by
    intro batch
    induction batch using Finset.induction_on with
    | empty =>
        intro source credit
        exact ⟨source, [], .nil source, rfl, by simpa using credit⟩
    | @insert d batch missing ih =>
        intro source credit
        rw [Finset.sum_insert missing] at credit
        obtain ⟨middle, first, firstPath, firstMask, firstCredit⟩ :=
          e.drain_menu_multiple w menu policy d.property (counts d) source
            (goal + ∑ j ∈ batch, counts j * j.val) (by simpa [Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using credit)
        obtain ⟨target, second, secondPath, secondMask, secondCredit⟩ := ih middle firstCredit
        exact ⟨target, first ++ second, firstPath.append secondPath,
          secondMask.trans firstMask, secondCredit⟩
  exact drain Finset.univ source credit

/-- Coordinate realization is existential, not equality with a chosen owner. -/
theorem realize_coordinates_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (source : State) (T : Finset Atom) (j : Nat) :
    (∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = T ∧ e.credit target = j) ↔
    (e.present source ⊆ T ∧ ∃ counts : menu.Counts,
      e.credit source = j + w.sum (T \ e.present source) + menu.spend counts) := by
  constructor
  · rintro ⟨target, receipts, path, mask, credit⟩
    simpa [mask, credit] using e.path_expenditure w menu policy path
  · rintro ⟨nested, counts, credit⟩
    obtain ⟨middle, first, firstPath, firstMask, firstCredit⟩ :=
      e.acquire_set w policy.covered uniform source (T \ e.present source)
        (fun _ member => (Finset.mem_sdiff.mp member).2) (by omega)
    have mask : e.present middle = T := by
      rw [firstMask, Finset.union_sdiff_of_subset nested]
    obtain ⟨target, second, secondPath, secondMask, secondCredit⟩ :=
      e.drain_menu_counts w menu policy counts middle j (by omega)
    exact ⟨target, first ++ second, firstPath.append secondPath,
      secondMask.trans mask, secondCredit⟩

/-- With no neutral demands, potential is exactly conserved along each path. -/
theorem empty_menu_path_energy (policy : e.GlobalMenu w menu) (empty : menu.demands = ∅)
    {source target : State} {receipts : List Return}
    (path : e.calls.Path receipts source target) :
    e.present source ⊆ e.present target ∧
      e.credit source = e.credit target + w.sum (e.present target \ e.present source) := by
  obtain ⟨nested, counts, credit⟩ := e.path_expenditure w menu policy path
  exact ⟨nested, by simpa [menu.spend_of_empty empty counts] using credit⟩

theorem empty_menu_realize_iff (policy : e.GlobalMenu w menu) (uniform : e.Uniform w)
    (empty : menu.demands = ∅) (source : State) (T : Finset Atom) (j : Nat) :
    (∃ target receipts, e.calls.Path receipts source target ∧
      e.present target = T ∧ e.credit target = j) ↔
    (e.present source ⊆ T ∧ e.credit source = j + w.sum (T \ e.present source)) := by
  rw [e.realize_coordinates_iff w menu policy uniform]
  simp only [menu.spend_of_empty empty, Nat.add_zero, exists_const]

end Minerva.Intuit.WeightedObserver.Execution

/-- info: 'Minerva.Intuit.WeightedObserver.Menu.spend_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.spend_zero
/-- info: 'Minerva.Intuit.WeightedObserver.Menu.spend_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.spend_add
/-- info: 'Minerva.Intuit.WeightedObserver.Menu.spend_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.spend_single
/-- info: 'Minerva.Intuit.WeightedObserver.Menu.spend_of_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Menu.spend_of_empty
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.path_expenditure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.path_expenditure
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.drain_menu_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.drain_menu_counts
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.realize_coordinates_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.realize_coordinates_iff
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.empty_menu_path_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.empty_menu_path_energy
/-- info: 'Minerva.Intuit.WeightedObserver.Execution.empty_menu_realize_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Execution.empty_menu_realize_iff
