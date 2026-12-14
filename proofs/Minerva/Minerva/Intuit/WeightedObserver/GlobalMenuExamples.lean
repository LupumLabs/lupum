import Minerva.Intuit.WeightedObserver.GlobalMenu
import Minerva.Intuit.WeightedObserver.Canonical

/-! Complete-return controls for accepted and rejected global menus. -/

namespace Minerva.Intuit.WeightedObserver.GlobalMenuExamples

inductive Request (Atom : Type*)
  | acquire (atom : Atom)
  | spend (demand : Nat)
  | refuse

structure Receipt (Atom : Type*) where
  request : Request Atom
  effect : Effect Atom
  returnedOwner : Canonical.State Atom

variable {Atom : Type*} [DecidableEq Atom]

def invoke (w : Cost Atom) (menu : Menu) (source : Canonical.State Atom)
    (request : Request Atom) : Receipt Atom :=
  match request with
  | .acquire atom =>
      if atom ∉ source.present ∧ w.weight atom ≤ source.credit then
        ⟨request, .acquire atom, ⟨insert atom source.present, source.credit - w.weight atom⟩⟩
      else ⟨request, .refused, source⟩
  | .spend demand =>
      if demand ∈ menu.demands ∧ demand ≤ source.credit then
        ⟨request, .neutral, ⟨source.present, source.credit - demand⟩⟩
      else ⟨request, .refused, source⟩
  | .refuse => ⟨request, .refused, source⟩

def execution (w : Cost Atom) (menu : Menu) :
    Execution Atom (Canonical.State Atom) (Receipt Atom) where
  present := Canonical.State.present
  credit := Canonical.State.credit
  returns source receipt := receipt = invoke w menu source receipt.request
  returnedOwner := Receipt.returnedOwner
  effect _ := Receipt.effect

private theorem invoke_request (w : Cost Atom) (menu : Menu) (source : Canonical.State Atom)
    (request : Request Atom) : (invoke w menu source request).request = request := by
  cases request with
  | acquire atom => simp only [invoke]; split <;> rfl
  | spend demand => simp only [invoke]; split <;> rfl
  | refuse => rfl

private theorem returns_invoke (w : Cost Atom) (menu : Menu) (source : Canonical.State Atom)
    (request : Request Atom) : (execution w menu).returns source (invoke w menu source request) := by
  change invoke w menu source request = invoke w menu source (invoke w menu source request).request
  rw [invoke_request]

private theorem invoke_policy (w : Cost Atom) (menu : Menu) (source : Canonical.State Atom)
    (request : Request Atom) :
    match (invoke w menu source request).effect with
    | .acquire atom =>
        atom ∉ source.present ∧
        (invoke w menu source request).returnedOwner.present = insert atom source.present ∧
        (invoke w menu source request).returnedOwner.credit + w.weight atom = source.credit
    | .neutral =>
        (invoke w menu source request).returnedOwner.present = source.present ∧
        (invoke w menu source request).returnedOwner.credit ≤ source.credit
    | .refused =>
        (invoke w menu source request).returnedOwner.present = source.present ∧
        (invoke w menu source request).returnedOwner.credit = source.credit := by
  cases request with
  | acquire atom =>
      by_cases enabled : atom ∉ source.present ∧ w.weight atom ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | spend demand =>
      by_cases enabled : demand ∈ menu.demands ∧ demand ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | refuse => simp [invoke]

theorem covered (w : Cost Atom) (menu : Menu) : (execution w menu).Covered w := by
  intro source receipt actual
  change receipt = invoke w menu source receipt.request at actual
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
  exact invoke_policy w menu source request

theorem uniform (w : Cost Atom) (menu : Menu) : (execution w menu).Uniform w := by
  intro source atom missing affordable
  change atom ∉ source.present at missing
  change w.weight atom ≤ source.credit at affordable
  refine ⟨invoke w menu source (.acquire atom), returns_invoke w menu source _, ?_⟩
  simp [execution, invoke, missing, affordable]

theorem policy (w : Cost Atom) (menu : Menu) : (execution w menu).GlobalMenu w menu := by
  refine ⟨covered w menu, ?_, ?_⟩
  · intro source receipt actual neutral
    change receipt = invoke w menu source receipt.request at actual
    generalize retained : receipt.request = request at actual
    change receipt.effect = .neutral at neutral
    rw [actual] at neutral
    cases request with
    | acquire atom =>
        simp only [invoke] at neutral
        split at neutral <;> contradiction
    | spend demand =>
        by_cases enabled : demand ∈ menu.demands ∧ demand ≤ source.credit
        · refine ⟨demand, enabled.1, ?_⟩
          change receipt.returnedOwner.credit + demand = source.credit
          rw [actual]
          simp [invoke, enabled]
        · simp [invoke, enabled] at neutral
    | refuse => simp [invoke] at neutral
  · intro source demand member affordable
    change demand ≤ source.credit at affordable
    refine ⟨invoke w menu source (.spend demand), returns_invoke w menu source _, ?_, ?_⟩
    · simp [execution, invoke, member, affordable]
    · simp [execution, invoke, member, affordable]

theorem readback (w : Cost Atom) (menu : Menu) : (execution w menu).ReadbackComplete :=
  fun present credit => ⟨⟨present, credit⟩, rfl, rfl⟩

def one : Cost Unit := ⟨fun _ => 1, fun _ => by decide⟩
def two : Cost Unit := ⟨fun _ => 2, fun _ => by decide⟩

def spendTwo : Menu where
  demands := {2}
  positive := by
    intro demand member
    have value : demand = 2 := Finset.mem_singleton.mp member
    omega

def spendTwoThree : Menu where
  demands := {2, 3}
  positive := by
    intro demand member
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl <;> decide

def noSpending : Menu := ⟨∅, by simp⟩

private theorem two_nonempty : spendTwo.demands.Nonempty := by decide
private theorem two_three_nonempty : spendTwoThree.demands.Nonempty := by decide

theorem weight_two_menu_two_three_passes :
    (execution two spendTwoThree).PredecessorCoverage two :=
  (execution two spendTwoThree).predecessor_of_menu_gap two spendTwoThree
    (policy two spendTwoThree) two_three_nonempty (by decide)

theorem weight_two_menu_two_three_exact (source : Canonical.State Unit)
    (formula : MinervaOrder.Intuitionistic.Formula Unit) :
    ((execution two spendTwoThree).model two (covered two spendTwoThree)).Forces ⟨source⟩ formula ↔
      (WeightedObserver.model two).Forces (two.classify source.present source.credit) formula :=
  (execution two spendTwoThree).forces_exact_of_menu_gap two spendTwoThree
    (policy two spendTwoThree) (uniform two spendTwoThree) two_three_nonempty (by decide)
    ⟨source⟩ formula

theorem weight_two_menu_two_three_no_unitDrain : ¬ (execution two spendTwoThree).UnitDrain := by
  intro unit
  obtain ⟨receipt, actual, effect, _, credit⟩ := unit ⟨∅, 1⟩ (by decide)
  obtain ⟨demand, member, spending⟩ := (policy two spendTwoThree).spending _ _ actual effect
  have least : 2 ≤ demand := by
    have minimum : spendTwoThree.minimum two_three_nonempty = 2 := by decide
    simpa [minimum] using spendTwoThree.minimum_le two_three_nonempty member
  change receipt.returnedOwner.credit + demand = 1 at spending
  omega

theorem weight_one_menu_two_fails : ¬ (execution one spendTwo).PredecessorCoverage one := by
  rw [(execution one spendTwo).predecessor_iff_menu_gap one spendTwo
    (policy one spendTwo) (readback one spendTwo) two_nonempty]
  decide

theorem weight_one_menu_two_three_fails :
    ¬ (execution one spendTwoThree).PredecessorCoverage one := by
  rw [(execution one spendTwoThree).predecessor_iff_menu_gap one spendTwoThree
    (policy one spendTwoThree) (readback one spendTwoThree) two_three_nonempty]
  decide

theorem zero_credit_refusal :
    invoke two spendTwoThree ⟨∅, 0⟩ (.spend 2) = ⟨.spend 2, .refused, ⟨∅, 0⟩⟩ := rfl

theorem one_credit_refusal :
    invoke two spendTwoThree ⟨∅, 1⟩ (.spend 2) = ⟨.spend 2, .refused, ⟨∅, 1⟩⟩ := rfl

theorem two_credit_neutral :
    invoke two spendTwoThree ⟨∅, 2⟩ (.spend 2) = ⟨.spend 2, .neutral, ⟨∅, 0⟩⟩ := rfl

theorem unlisted_demand_refusal :
    invoke two spendTwoThree ⟨∅, 8⟩ (.spend 1) = ⟨.spend 1, .refused, ⟨∅, 8⟩⟩ := rfl

theorem top_class_predecessor_path : ∃ target receipts,
    (execution two spendTwoThree).calls.Path receipts ⟨∅, 101⟩ target ∧
      target.present = ∅ ∧ target.credit = 1 :=
  (execution two spendTwoThree).drain_menu_multiple two spendTwoThree
    (policy two spendTwoThree) (show 2 ∈ spendTwoThree.demands by decide)
    50 ⟨∅, 101⟩ 1 (by decide)

def duplicateWeights : Cost Bool := ⟨fun _ => 2, fun _ => by decide⟩

theorem duplicate_subset_sums : duplicateWeights.critical ∅ = {0, 2, 4} := by decide

theorem duplicate_subset_gap : duplicateWeights.minimumGap = 2 := by decide

theorem duplicate_weights_passes :
    (execution duplicateWeights spendTwoThree).PredecessorCoverage duplicateWeights :=
  (execution duplicateWeights spendTwoThree).predecessor_of_menu_gap duplicateWeights spendTwoThree
    (policy duplicateWeights spendTwoThree) two_three_nonempty (by decide)

theorem empty_menu_fails : ¬ (execution one noSpending).PredecessorCoverage one :=
  (execution one noSpending).not_predecessor_of_empty_menu one noSpending
    (policy one noSpending) (readback one noSpending) rfl

def noAtoms : Cost Empty := ⟨Empty.elim, fun atom => atom.elim⟩

theorem empty_atoms_need_no_menu : (execution noAtoms noSpending).PredecessorCoverage noAtoms :=
  (execution noAtoms noSpending).predecessor_of_isEmpty noAtoms

end Minerva.Intuit.WeightedObserver.GlobalMenuExamples

/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.covered
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.uniform
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.policy
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.readback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.readback

/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_two_menu_two_three_passes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_two_menu_two_three_passes
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_two_menu_two_three_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_two_menu_two_three_exact
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_two_menu_two_three_no_unitDrain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_two_menu_two_three_no_unitDrain
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_one_menu_two_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_one_menu_two_fails
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_one_menu_two_three_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.weight_one_menu_two_three_fails
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.zero_credit_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.zero_credit_refusal
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.one_credit_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.one_credit_refusal
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.two_credit_neutral' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.two_credit_neutral
/-- info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.unlisted_demand_refusal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.unlisted_demand_refusal
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.top_class_predecessor_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.top_class_predecessor_path
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.duplicate_subset_sums' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.duplicate_subset_sums
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.duplicate_subset_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.duplicate_subset_gap
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.duplicate_weights_passes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.duplicate_weights_passes
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.empty_menu_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.empty_menu_fails
/--
info: 'Minerva.Intuit.WeightedObserver.GlobalMenuExamples.empty_atoms_need_no_menu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.GlobalMenuExamples.empty_atoms_need_no_menu
