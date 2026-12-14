import Minerva.Intuit.WeightedObserver.Principal.Realization
import Minerva.Intuit.WeightedObserver.Principal.Cardinality
import Minerva.Intuit.WeightedObserver.GlobalMenuExamples

/-! Complete-return controls reuse the reference menu execution. Refusal and
acquisition records retain their actual returned owners. -/

namespace Minerva.Intuit.WeightedObserver.Principal.Examples

open MinervaOrder.Intuitionistic
open GlobalMenuExamples

private theorem two_nonempty : spendTwo.demands.Nonempty := by decide
private theorem two_three_nonempty : spendTwoThree.demands.Nonempty := by decide

def spendTwoFour : Menu where
  demands := {2, 4}
  positive := by
    intro demand member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl <;> decide

def spendFive : Menu where
  demands := {5}
  positive := by
    intro demand member
    have equal : demand = 5 := Finset.mem_singleton.mp member
    omega

private theorem two_four_nonempty : spendTwoFour.demands.Nonempty := by decide
private theorem five_nonempty : spendFive.demands.Nonempty := by decide

theorem menu_two_principal : spendTwo.Principal two_nonempty := by
  intro demand member
  have equal : demand = 2 := Finset.mem_singleton.mp member
  subst demand
  have minimum : spendTwo.minimum two_nonempty = 2 := by decide
  rw [minimum]

theorem menu_two_four_principal : spendTwoFour.Principal two_four_nonempty := by
  intro demand member
  have minimum : spendTwoFour.minimum two_four_nonempty = 2 := by decide
  rw [minimum]
  simp only [spendTwoFour, Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl <;> decide

theorem menu_two_three_not_principal : ¬ spendTwoThree.Principal two_three_nonempty := by
  intro principal
  have impossible := principal 3 (by decide)
  have minimum : spendTwoThree.minimum two_three_nonempty = 2 := by decide
  rw [minimum] at impossible
  exact (by decide : ¬ 2 ∣ 3) impossible

theorem menu_five_principal : spendFive.Principal five_nonempty := by
  intro demand member
  have equal : demand = 5 := Finset.mem_singleton.mp member
  subst demand
  have minimum : spendFive.minimum five_nonempty = 5 := by decide
  rw [minimum]

theorem weight_one_menu_two_exact (source : Canonical.State Unit) (formula : Formula Unit) :
    ((execution one spendTwo).model one (covered one spendTwo)).Forces ⟨source⟩ formula ↔
      (model one 2).Forces (classify one 2 (by decide) source.present source.credit) formula := by
  exact Execution.forces_exact (execution one spendTwo) one spendTwo two_nonempty
    (policy one spendTwo) menu_two_principal (uniform one spendTwo) ⟨source⟩ formula

theorem weight_one_menu_two_four_exact (source : Canonical.State Unit) (formula : Formula Unit) :
    ((execution one spendTwoFour).model one (covered one spendTwoFour)).Forces ⟨source⟩ formula ↔
      (model one 2).Forces (classify one 2 (by decide) source.present source.credit) formula := by
  exact Execution.forces_exact (execution one spendTwoFour) one spendTwoFour two_four_nonempty
    (policy one spendTwoFour) menu_two_four_principal (uniform one spendTwoFour) ⟨source⟩ formula

theorem weight_one_menu_two_full_family :
    Function.Surjective (Execution.classifier (execution one spendTwo) one spendTwo two_nonempty
      (policy one spendTwo) menu_two_principal) :=
  Execution.classifier_surjective (execution one spendTwo) one spendTwo two_nonempty
    (policy one spendTwo) menu_two_principal (readback one spendTwo)

def evenSector : Sector one 2 := ⟨0, by decide⟩
def oddSector : Sector one 2 := ⟨1, by decide⟩

def dead : World one 2 := ⟨evenSector, ∅, 0, by decide⟩
def evenLive : World one 2 := ⟨evenSector, ∅, 1, by decide⟩
def evenTrue : World one 2 := ⟨evenSector, {()}, 1, by decide⟩
def oddLive : World one 2 := ⟨oddSector, ∅, 0, by decide⟩
def oddTrue : World one 2 := ⟨oddSector, {()}, 0, by decide⟩

theorem weight_one_two_world_count : Fintype.card (World one 2) = 5 := by
  rw [world_card]
  decide

theorem weight_one_two_displayed (x : World one 2) :
    x = dead ∨ x = evenLive ∨ x = evenTrue ∨ x = oddLive ∨ x = oddTrue := by
  have sectors : starts one 2 = {0, 1} := by decide
  have sectorMember := x.sector.property
  simp only [sectors, Finset.mem_insert, Finset.mem_singleton] at sectorMember
  have masks : x.present = ∅ ∨ x.present = {()} := by
    by_cases member : () ∈ x.present
    · right
      ext atom
      cases atom
      simp [member]
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro atom
      cases atom
      exact member
  rcases sectorMember with sector | sector
  · have same : x.sector = evenSector := Subtype.ext sector
    have member := x.member
    rcases masks with mask | mask
    · rw [same, mask] at member
      have values : table one 2 evenSector ∅ = {0, 1} := by decide
      rw [values] at member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with threshold | threshold
      · exact Or.inl (World.ext one 2 same mask threshold)
      · exact Or.inr (Or.inl (World.ext one 2 same mask threshold))
    · rw [same, mask] at member
      have values : table one 2 evenSector {()} = {1} := by decide
      rw [values] at member
      exact Or.inr (Or.inr (Or.inl (World.ext one 2 same mask (Finset.mem_singleton.mp member))))
  · have same : x.sector = oddSector := Subtype.ext sector
    have member := x.member
    rcases masks with mask | mask
    · rw [same, mask] at member
      have values : table one 2 oddSector ∅ = {0} := by decide
      rw [values] at member
      exact Or.inr (Or.inr (Or.inr (Or.inl
        (World.ext one 2 same mask (Finset.mem_singleton.mp member)))))
    · rw [same, mask] at member
      have values : table one 2 oddSector {()} = {0} := by decide
      rw [values] at member
      exact Or.inr (Or.inr (Or.inr (Or.inr
        (World.ext one 2 same mask (Finset.mem_singleton.mp member)))))

private theorem dead_negation : (model one 2).Forces dead (Formula.atom ()).neg := by
  intro future access truth
  have legal := (boundary_le_iff one 2 (by decide) future.sector.val future.threshold future.present).mp
    (table_legal one 2 (by decide) future.member)
  have sector : future.sector.val = 0 := congrArg Subtype.val access.1.symm
  have threshold : future.threshold = 0 := Nat.eq_zero_of_le_zero access.2.2
  have member : () ∈ future.present := truth
  have cost : 1 ≤ one.sum future.present := by
    simpa [one, Cost.sum] using one.sum_mono (Finset.singleton_subset_iff.mpr member)
  rw [sector, threshold] at legal
  omega

theorem odd_double_negation : (model one 2).Forces oddLive (Formula.atom ()).neg.neg := by
  intro future access negation
  apply negation oddTrue
  · refine ⟨access.1.symm, ?_, Nat.zero_le _⟩
    intro atom _
    cases atom
    simp [oddTrue]
  · exact Finset.mem_singleton_self ()

theorem even_double_negation_fails : ¬ (model one 2).Forces evenLive (Formula.atom ()).neg.neg := by
  intro truth
  exact truth dead ⟨rfl, Finset.Subset.refl _, by decide⟩ dead_negation

theorem one_credit_odd : classify one 2 (by decide) ∅ 1 = oddLive := by
  apply World.ext one 2 <;> decide

theorem two_credit_even : classify one 2 (by decide) ∅ 2 = evenLive := by
  apply World.ext one 2 <;> decide

theorem odd_credit_class (amount : Nat) :
    classify one 2 (by decide) ∅ (2 * amount + 1) = oddLive := by
  let x := classify one 2 (by decide) ∅ (2 * amount + 1)
  have residue : potential one ∅ (2 * amount + 1) % 2 = 1 := by
    simp only [potential, Cost.sum_empty, Nat.add_zero]
    omega
  have sector : x.sector = oddSector := by
    change sectorOf one 2 (potential one ∅ (2 * amount + 1) % 2) = oddSector
    rw [residue]
    decide
  have member := x.member
  have mask : x.present = ∅ := rfl
  rw [sector, mask] at member
  have values : table one 2 oddSector ∅ = {0} := by decide
  rw [values] at member
  exact World.ext one 2 sector rfl (Finset.mem_singleton.mp member)

theorem positive_even_credit_class (amount : Nat) :
    classify one 2 (by decide) ∅ (2 * (amount + 1)) = evenLive := by
  let x := classify one 2 (by decide) ∅ (2 * (amount + 1))
  have residue : potential one ∅ (2 * (amount + 1)) % 2 = 0 := by
    simp only [potential, Cost.sum_empty, Nat.add_zero]
    omega
  have sector : x.sector = evenSector := by
    change sectorOf one 2 (potential one ∅ (2 * (amount + 1)) % 2) = evenSector
    rw [residue]
    decide
  have member := x.member
  have mask : x.present = ∅ := rfl
  rw [sector, mask] at member
  have values : table one 2 evenSector ∅ = {0, 1} := by decide
  rw [values] at member
  have upper : x.threshold ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    omega
  have critical : 1 ∈ table one 2 x.sector ∅ := by rw [sector, values]; decide
  have lower : 1 ≤ x.threshold := by
    apply (floor_table_iff one 2 (classify_legal one 2 (by decide) ∅ (2 * (amount + 1))) critical).mpr
    simp only [potential, Cost.sum_empty, Nat.add_zero]
    omega
  exact World.ext one 2 sector rfl (Nat.le_antisymm upper lower)

theorem parity_double_negation (amount : Nat) :
    ((execution one spendTwo).model one (covered one spendTwo)).Forces
      ⟨⟨∅, 2 * amount + 1⟩⟩ (Formula.atom ()).neg.neg ∧
    ¬ ((execution one spendTwo).model one (covered one spendTwo)).Forces
      ⟨⟨∅, 2 * (amount + 1)⟩⟩ (Formula.atom ()).neg.neg := by
  simp only [weight_one_menu_two_exact, odd_credit_class, positive_even_credit_class]
  exact ⟨odd_double_negation, even_double_negation_fails⟩

theorem one_credit_double_negation :
    ((execution one spendTwo).model one (covered one spendTwo)).Forces
      ⟨⟨∅, 1⟩⟩ (Formula.atom ()).neg.neg := by
  rw [weight_one_menu_two_exact, one_credit_odd]
  exact odd_double_negation

theorem two_credit_double_negation_fails :
    ¬ ((execution one spendTwo).model one (covered one spendTwo)).Forces
      ⟨⟨∅, 2⟩⟩ (Formula.atom ()).neg.neg := by
  rw [weight_one_menu_two_exact, two_credit_even]
  exact even_double_negation_fails

theorem acquisition_preserves_potential_changes_raw_residue :
    let receipt := invoke one spendTwo ⟨∅, 1⟩ (.acquire ())
    receipt.effect = .acquire () ∧
    potential one receipt.returnedOwner.present receipt.returnedOwner.credit = potential one ∅ 1 ∧
    receipt.returnedOwner.credit % 2 = 0 ∧ 1 % 2 = 1 := ⟨rfl, rfl, rfl, rfl⟩

theorem zero_credit_refusal :
    invoke one spendTwo ⟨∅, 0⟩ (.spend 2) = ⟨.spend 2, .refused, ⟨∅, 0⟩⟩ := rfl

theorem breakpoint_endpoints : boundary one 5 0 {()} = 1 ∧
    boundary one 5 1 {()} = 0 ∧ boundary one 5 4 {()} = 0 := by decide

theorem duplicate_residues : starts duplicateWeights 2 = {0} := by decide

theorem large_grid_two_sectors : Fintype.card (Sector one 1000000) = 2 := by
  rw [sector_card]
  decide

theorem empty_atoms_one_world (d : Nat) (positive : 0 < d) :
    Fintype.card (World noAtoms d) = 1 := by
  have nonempty : Nonempty (World noAtoms d) := ⟨classify noAtoms d positive ∅ 0⟩
  have lower := Fintype.card_pos_iff.mpr nonempty
  have upper := world_card_le noAtoms d
  simp only [Fintype.card_eq_zero, pow_zero] at upper
  omega

theorem empty_atoms_exact (source : Canonical.State Empty) (formula : Formula Empty) :
    ((execution noAtoms spendTwo).model noAtoms (covered noAtoms spendTwo)).Forces ⟨source⟩ formula ↔
      (model noAtoms 2).Forces (classify noAtoms 2 (by decide) source.present source.credit) formula :=
  Execution.forces_exact (execution noAtoms spendTwo) noAtoms spendTwo two_nonempty
    (policy noAtoms spendTwo) menu_two_principal (uniform noAtoms spendTwo) ⟨source⟩ formula

def fiveFull : World one 5 := ⟨⟨1, by decide⟩, {()}, 0, by decide⟩

theorem interior_residues_lift (credit : Nat) (listed : credit = 17 ∨ credit = 19) :
    ∃ next receipts, (execution one spendFive).calls.Path receipts ⟨∅, credit⟩ next ∧
      classify one 5 (by decide) next.present next.credit = fiveFull ∧
      (next.credit % 5 = 1 ∨ next.credit % 5 = 3) := by
  let e := execution one spendFive
  have future : classify one (spendFive.minimum five_nonempty)
      (spendFive.minimum_positive five_nonempty) (e.present ⟨∅, credit⟩) (e.credit ⟨∅, credit⟩) ≤
        fiveFull := by
    rcases listed with rfl | rfl
    all_goals change _ = _ ∧ _ ⊆ _ ∧ _ ≤ _
    all_goals decide
  obtain ⟨next, receipts, path, image⟩ := Execution.rooted_path_lift e one spendFive five_nonempty
    (policy one spendFive) (uniform one spendFive) ⟨∅, credit⟩ fiveFull future
  have mask : next.present = {()} := congrArg World.present image
  have coordinates := Execution.path_coordinates e one spendFive five_nonempty
    (policy one spendFive) menu_five_principal path
  have minimum : spendFive.minimum five_nonempty = 5 := by decide
  rw [minimum] at coordinates
  have same := coordinates.1
  change (credit + one.sum ∅) % 5 = (next.credit + one.sum next.present) % 5 at same
  simp only [Cost.sum_empty, Nat.add_zero, mask] at same
  have singleton : one.sum {()} = 1 := by decide
  rw [singleton] at same
  refine ⟨next, receipts, path, image, ?_⟩
  rcases listed with rfl | rfl <;> omega

end Minerva.Intuit.WeightedObserver.Principal.Examples

/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.menu_two_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.menu_two_principal
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.menu_two_four_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.menu_two_four_principal
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.menu_two_three_not_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.menu_two_three_not_principal
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.menu_five_principal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.menu_five_principal
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_menu_two_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_menu_two_exact
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_menu_two_four_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_menu_two_four_exact
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_menu_two_full_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_menu_two_full_family
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_two_world_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_two_world_count
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_two_displayed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.weight_one_two_displayed
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.odd_double_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.odd_double_negation
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.even_double_negation_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.even_double_negation_fails
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.one_credit_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.one_credit_odd
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.two_credit_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.two_credit_even
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.odd_credit_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.odd_credit_class
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.positive_even_credit_class' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.positive_even_credit_class
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.parity_double_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.parity_double_negation
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.one_credit_double_negation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.one_credit_double_negation
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.two_credit_double_negation_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.two_credit_double_negation_fails
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.acquisition_preserves_potential_changes_raw_residue' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.acquisition_preserves_potential_changes_raw_residue
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.zero_credit_refusal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.zero_credit_refusal
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.breakpoint_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.breakpoint_endpoints
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.duplicate_residues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.duplicate_residues
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.large_grid_two_sectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.large_grid_two_sectors
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.empty_atoms_one_world' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.empty_atoms_one_world
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.empty_atoms_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.empty_atoms_exact
/--
info: 'Minerva.Intuit.WeightedObserver.Principal.Examples.interior_residues_lift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.Principal.Examples.interior_residues_lift
