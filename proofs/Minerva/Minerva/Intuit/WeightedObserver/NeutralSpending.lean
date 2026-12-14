import Minerva.Intuit.WeightedObserver.Execution
import Mathlib.Data.Fintype.EquivFin

/-! A complete-return counterexample with one persistent atom. Acquisition costs
one; neutral requests spend two or three; refused requests preserve the owner.
The reachable frame is derived from this invocation policy. Its infinitely many
full intuitionistic theories rule out any finite classifier for all formulas
and all initial budgets. This is mathematical execution, with no native Rust or
compiler correspondence claim. -/

namespace Minerva.Intuit.WeightedObserver.NeutralSpending

open MinervaOrder.Intuitionistic

structure State where
  hasP : Bool
  credit : Nat
  deriving DecidableEq, Repr

def missing (credit : Nat) : State := ⟨false, credit⟩

def acquired (credit : Nat) : State := ⟨true, credit⟩

inductive Request
  | acquire
  | spendTwo
  | spendThree
  | refuse
  deriving DecidableEq, Repr

structure Receipt where
  request : Request
  effect : Effect Unit
  returnedOwner : State

def cost : Cost Unit := ⟨fun _ => 1, fun _ => by decide⟩

def present (source : State) : Finset Unit :=
  if source.hasP then {()} else ∅

/-- Each request retains its complete return, including the actual owner. -/
def invoke (source : State) (request : Request) : Receipt :=
  match request with
  | .acquire =>
      if source.hasP = false ∧ 1 ≤ source.credit then
        ⟨request, .acquire (), acquired (source.credit - 1)⟩
      else ⟨request, .refused, source⟩
  | .spendTwo =>
      if 2 ≤ source.credit then
        ⟨request, .neutral, ⟨source.hasP, source.credit - 2⟩⟩
      else ⟨request, .refused, source⟩
  | .spendThree =>
      if 3 ≤ source.credit then
        ⟨request, .neutral, ⟨source.hasP, source.credit - 3⟩⟩
      else ⟨request, .refused, source⟩
  | .refuse => ⟨request, .refused, source⟩

def execution : Execution Unit State Receipt where
  present := present
  credit := State.credit
  returns source receipt := receipt = invoke source receipt.request
  returnedOwner := Receipt.returnedOwner
  effect _ := Receipt.effect

theorem invoke_request (source : State) (request : Request) :
    (invoke source request).request = request := by
  cases request with
  | acquire => simp only [invoke]; split <;> rfl
  | spendTwo => simp only [invoke]; split <;> rfl
  | spendThree => simp only [invoke]; split <;> rfl
  | refuse => rfl

theorem returns_invoke (source : State) (request : Request) :
    execution.returns source (invoke source request) := by
  change invoke source request = invoke source (invoke source request).request
  rw [invoke_request]

theorem deterministic (source : State) (request : Request) (first second : Receipt)
    (firstActual : execution.returns source first)
    (secondActual : execution.returns source second)
    (firstRequest : first.request = request) (secondRequest : second.request = request) :
    first = second := by
  change first = invoke source first.request at firstActual
  change second = invoke source second.request at secondActual
  rw [firstRequest] at firstActual
  rw [secondRequest] at secondActual
  exact firstActual.trans secondActual.symm

private theorem invoke_policy (source : State) (request : Request) :
    match (invoke source request).effect with
    | .acquire atom =>
        atom ∉ present source ∧
        present (invoke source request).returnedOwner = insert atom (present source) ∧
        (invoke source request).returnedOwner.credit + cost.weight atom = source.credit
    | .neutral =>
        present (invoke source request).returnedOwner = present source ∧
        (invoke source request).returnedOwner.credit ≤ source.credit
    | .refused =>
        present (invoke source request).returnedOwner = present source ∧
        (invoke source request).returnedOwner.credit = source.credit := by
  cases request with
  | acquire =>
      by_cases enabled : source.hasP = false ∧ 1 ≤ source.credit
      · simp [invoke, enabled, present, acquired, cost]
      · simp [invoke, enabled]
  | spendTwo =>
      by_cases enabled : 2 ≤ source.credit
      · simp [invoke, enabled, present]
      · simp [invoke, enabled]
  | spendThree =>
      by_cases enabled : 3 ≤ source.credit
      · simp [invoke, enabled, present]
      · simp [invoke, enabled]
  | refuse => simp [invoke]

theorem covered : execution.Covered cost := by
  intro source receipt actual
  change receipt = invoke source receipt.request at actual
  generalize retained : receipt.request = request at actual
  simp only [execution]
  rw [actual]
  have policy := invoke_policy source request
  cases effect : (invoke source request).effect <;>
    simp only [effect] at policy ⊢ <;> exact policy

theorem uniform : execution.Uniform cost := by
  intro source atom absent affordable
  cases atom
  change () ∉ present source at absent
  change 1 ≤ source.credit at affordable
  have missingP : source.hasP = false := by
    cases h : source.hasP <;> simp_all [present]
  refine ⟨invoke source .acquire, returns_invoke source _, ?_⟩
  simp [execution, invoke, missingP, affordable]

private theorem invoke_shape (source : State) (request : Request) :
    (invoke source request).returnedOwner = source ∨
    (source.hasP = false ∧ 1 ≤ source.credit ∧
      (invoke source request).returnedOwner = acquired (source.credit - 1)) ∨
    (2 ≤ source.credit ∧
      (invoke source request).returnedOwner = ⟨source.hasP, source.credit - 2⟩) ∨
    (3 ≤ source.credit ∧
      (invoke source request).returnedOwner = ⟨source.hasP, source.credit - 3⟩) := by
  cases request with
  | acquire =>
      by_cases enabled : source.hasP = false ∧ 1 ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | spendTwo =>
      by_cases enabled : 2 ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | spendThree =>
      by_cases enabled : 3 ≤ source.credit
      · simp [invoke, enabled]
      · simp [invoke, enabled]
  | refuse => simp [invoke]

/-- All transitions, including stutters, follow from complete returned receipts. -/
theorem move_iff (source target : State) : execution.calls.Move source target ↔
    target = source ∨
    (source.hasP = false ∧ 1 ≤ source.credit ∧ target = acquired (source.credit - 1)) ∨
    (2 ≤ source.credit ∧ target = ⟨source.hasP, source.credit - 2⟩) ∨
    (3 ≤ source.credit ∧ target = ⟨source.hasP, source.credit - 3⟩) := by
  constructor
  · rintro ⟨receipt, actual, rfl⟩
    change receipt = invoke source receipt.request at actual
    generalize retained : receipt.request = request at actual
    rw [actual]
    exact invoke_shape source request
  · intro shape
    rcases shape with same | ⟨absent, affordable, rfl⟩ | ⟨affordable, rfl⟩ |
      ⟨affordable, rfl⟩
    · subst target
      exact ⟨invoke source .refuse, returns_invoke source _, rfl⟩
    · refine ⟨invoke source .acquire, returns_invoke source _, ?_⟩
      simp [execution, invoke, absent, affordable]
    · refine ⟨invoke source .spendTwo, returns_invoke source _, ?_⟩
      simp [execution, invoke, affordable]
    · refine ⟨invoke source .spendThree, returns_invoke source _, ?_⟩
      simp [execution, invoke, affordable]

/-- Positive neutral spending cannot consume exactly one unit. -/
theorem no_unitDrain : ¬ execution.UnitDrain := by
  intro drain
  obtain ⟨receipt, actual, neutral, _, credit⟩ := drain (missing 1) (by decide)
  change receipt = invoke (missing 1) receipt.request at actual
  generalize retained : receipt.request = request at actual
  rw [actual] at neutral credit
  cases request <;> simp [execution, invoke, missing, acquired] at neutral credit

def BudgetAccess (source target : Nat) : Prop := source = target ∨ target + 2 ≤ source

private theorem budgetAccess_trans {source middle target : Nat}
    (first : BudgetAccess source middle) (second : BudgetAccess middle target) :
    BudgetAccess source target := by
  unfold BudgetAccess at *
  omega

private theorem move_invariant {source target : State}
    (actual : execution.calls.Move source target) :
    (source.hasP = true → target.hasP = true) ∧
    (target.hasP = false → source.hasP = false ∧ BudgetAccess source.credit target.credit) := by
  rcases (move_iff source target).mp actual with rfl | ⟨absent, _, rfl⟩ |
    ⟨affordable, rfl⟩ | ⟨affordable, rfl⟩
  · simp [BudgetAccess]
  · simp [acquired, absent]
  · constructor
    · exact id
    · intro absent
      exact ⟨absent, Or.inr (by change source.credit - 2 + 2 ≤ source.credit; omega)⟩
  · constructor
    · exact id
    · intro absent
      exact ⟨absent, Or.inr (by change source.credit - 3 + 2 ≤ source.credit; omega)⟩

private theorem reach_invariant {source target : State}
    (reachable : execution.calls.Reach source target) :
    (source.hasP = true → target.hasP = true) ∧
    (target.hasP = false → source.hasP = false ∧ BudgetAccess source.credit target.credit) := by
  obtain ⟨receipts, path⟩ := execution.calls.reach_iff_path.mp reachable
  clear reachable
  induction path with
  | nil source => simp [BudgetAccess]
  | @cons receipt source middle target receipts actual _ ih =>
      have first := move_invariant (show execution.calls.Move source middle from ⟨receipt, actual⟩)
      constructor
      · exact fun present => ih.1 (first.1 present)
      · intro absent
        have last := ih.2 absent
        have initial := first.2 last.1
        exact ⟨initial.1, budgetAccess_trans initial.2 last.2⟩

private theorem neutral_reach (hasP : Bool) (source target : Nat)
    (accessible : BudgetAccess source target) :
    execution.calls.Reach ⟨hasP, source⟩ ⟨hasP, target⟩ := by
  induction source using Nat.strong_induction_on generalizing target with
  | h source ih =>
      rcases accessible with same | lower
      · subst target
        exact .refl _ _
      · by_cases two : source = target + 2
        · apply Relation.ReflTransGen.single
          apply (move_iff _ _).mpr
          dsimp only
          exact Or.inr (Or.inr (Or.inl ⟨by omega, by congr 1; omega⟩))
        · by_cases three : source = target + 3
          · apply Relation.ReflTransGen.single
            apply (move_iff _ _).mpr
            dsimp only
            exact Or.inr (Or.inr (Or.inr ⟨by omega, by congr 1; omega⟩))
          · have first : execution.calls.Reach ⟨hasP, source⟩ ⟨hasP, source - 2⟩ := by
              apply Relation.ReflTransGen.single
              apply (move_iff _ _).mpr
              dsimp only
              exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
            exact first.trans (ih (source - 2) (by omega) target (Or.inr (by omega)))

theorem reach_missing_iff (source target : Nat) :
    execution.calls.Reach (missing source) (missing target) ↔ BudgetAccess source target := by
  constructor
  · intro reachable
    exact ((reach_invariant reachable).2 rfl).2
  · exact neutral_reach false source target

theorem reach_preserves_p {source target : State}
    (reachable : execution.calls.Reach source target) (present : source.hasP = true) :
    target.hasP = true := (reach_invariant reachable).1 present

/-- The true states collapse observationally; acquisition is possible iff budget is positive. -/
theorem reach_acquired_iff (source : Nat) :
    (∃ target, execution.calls.Reach (missing source) (acquired target)) ↔ 1 ≤ source := by
  constructor
  · rintro ⟨target, reachable⟩
    have accounting := (execution.reach_accounting cost covered reachable).2
    simp [execution, present, missing, acquired, Cost.sum, cost] at accounting
    omega
  · intro affordable
    refine ⟨source - 1, Relation.ReflTransGen.single ((move_iff _ _).mpr ?_)⟩
    exact Or.inr (Or.inl ⟨rfl, affordable, rfl⟩)

abbrev World := execution.World

def model : Model World Unit := execution.model cost covered

/-- Once `P` is present, remaining credit does not change any full theory. -/
theorem true_theory_eq (source target : State) (sourceTrue : source.hasP = true)
    (targetTrue : target.hasP = true) (formula : Formula Unit) :
    model.Forces ⟨source⟩ formula ↔ model.Forces ⟨target⟩ formula := by
  induction formula generalizing source target with
  | atom atom =>
      cases atom
      change () ∈ present source ↔ () ∈ present target
      simp [present, sourceTrue, targetTrue]
  | bot => rfl
  | and left right ihLeft ihRight =>
      exact and_congr (ihLeft source target sourceTrue targetTrue)
        (ihRight source target sourceTrue targetTrue)
  | or left right ihLeft ihRight =>
      exact or_congr (ihLeft source target sourceTrue targetTrue)
        (ihRight source target sourceTrue targetTrue)
  | imp left right ihLeft ihRight =>
      constructor
      · intro forcing next reachable antecedent
        have nextTrue := reach_preserves_p reachable targetTrue
        have atSource := (ihLeft source next.state sourceTrue nextTrue).mpr antecedent
        exact (ihRight source next.state sourceTrue nextTrue).mp
          (forcing ⟨source⟩ (.refl _ _) atSource)
      · intro forcing next reachable antecedent
        have nextTrue := reach_preserves_p reachable sourceTrue
        have atTarget := (ihLeft target next.state targetTrue nextTrue).mpr antecedent
        exact (ihRight target next.state targetTrue nextTrue).mp
          (forcing ⟨target⟩ (.refl _ _) atTarget)

/-- `1` is the true class; missing budget `k` has index `k + 2`. -/
def index (source : State) : Nat := if source.hasP then 1 else source.credit + 2

theorem index_positive (source : State) : 0 < index source := by
  cases h : source.hasP <;> simp [index, h]

theorem reach_index {source target : State}
    (reachable : execution.calls.Reach source target) :
    BudgetAccess (index source) (index target) := by
  cases source with
  | mk sourceP sourceCredit =>
    cases sourceP with
    | false =>
      cases target with
      | mk targetP targetCredit =>
        cases targetP with
        | false =>
          have budgets := (reach_missing_iff sourceCredit targetCredit).mp reachable
          simp only [BudgetAccess, index, Bool.false_eq_true, ↓reduceIte] at *
          omega
        | true =>
          have positive := (reach_acquired_iff sourceCredit).mp ⟨targetCredit, reachable⟩
          simp [BudgetAccess, index]
          omega
    | true =>
      have preserved := reach_preserves_p reachable rfl
      simp [BudgetAccess, index, preserved]

/-- Every positive accessible index has a representative on an actual return path. -/
theorem lift_index (source : State) (target : Nat) (positive : 0 < target)
    (accessible : BudgetAccess (index source) target) :
    ∃ next, execution.calls.Reach source next ∧ index next = target := by
  cases source with
  | mk hasP credit =>
    cases hasP with
    | true =>
      have same : target = 1 := by simp [index, BudgetAccess] at accessible; omega
      exact ⟨acquired credit, .refl _ _, by simp [index, acquired, same]⟩
    | false =>
      by_cases isTrue : target = 1
      · have affordable : 1 ≤ credit := by simp [index, BudgetAccess, isTrue] at accessible; omega
        refine ⟨acquired (credit - 1), ?_, by simp [index, acquired, isTrue]⟩
        apply Relation.ReflTransGen.single
        apply (move_iff _ _).mpr
        exact Or.inr (Or.inl ⟨rfl, affordable, rfl⟩)
      · have atLeastTwo : 2 ≤ target := by omega
        refine ⟨missing (target - 2), (reach_missing_iff credit (target - 2)).mpr ?_, ?_⟩
        · simp only [index, Bool.false_eq_true, ↓reduceIte, BudgetAccess] at accessible ⊢
          omega
        · simp [index, missing]
          omega

def p : Formula Unit := .atom ()

/-- One-based Rieger–Nishimura formulas; level zero is unused. -/
def rn : Nat → Formula Unit × Formula Unit
  | 0 => (.bot, .bot)
  | 1 => (p.neg, p)
  | n + 2 => (.imp (rn (n + 1)).1 (rn (n + 1)).2,
      .or (rn (n + 1)).1 (rn (n + 1)).2)

def phi (n : Nat) : Formula Unit := (rn n).1

def psi (n : Nat) : Formula Unit := (rn n).2

theorem forces_p_iff (source : State) : model.Forces ⟨source⟩ p ↔ index source = 1 := by
  change () ∈ present source ↔ index source = 1
  cases h : source.hasP <;> simp [present, index, h]

private theorem rn_truth (n : Nat) :
    (∀ source : State, model.Forces ⟨source⟩ (phi (n + 1)) ↔
      index source ≤ n ∨ index source = n + 2) ∧
    (∀ source : State, model.Forces ⟨source⟩ (psi (n + 1)) ↔ index source ≤ n + 1) := by
  induction n with
  | zero =>
      constructor
      · intro source
        change model.Forces ⟨source⟩ p.neg ↔ index source ≤ 0 ∨ index source = 2
        constructor
        · intro forcing
          have excluded : ¬ BudgetAccess (index source) 1 := by
            intro accessible
            obtain ⟨next, reachable, image⟩ := lift_index source 1 (by decide) accessible
            exact forcing ⟨next⟩ reachable ((forces_p_iff next).mpr image)
          have positive := index_positive source
          unfold BudgetAccess at excluded
          omega
        · intro support target reachable atom
          change False
          have access := reach_index reachable
          dsimp only at access
          have image := (forces_p_iff target.state).mp atom
          unfold BudgetAccess at access
          have positive := index_positive source
          omega
      · intro source
        change model.Forces ⟨source⟩ p ↔ index source ≤ 1
        rw [forces_p_iff]
        have positive := index_positive source
        omega
  | succ n ih =>
      constructor
      · intro source
        change model.Forces ⟨source⟩ (.imp (phi (n + 1)) (psi (n + 1))) ↔
          index source ≤ n + 1 ∨ index source = n + 3
        constructor
        · intro forcing
          have excluded : ¬ BudgetAccess (index source) (n + 2) := by
            intro accessible
            obtain ⟨next, reachable, image⟩ := lift_index source (n + 2) (by omega) accessible
            have antecedent := (ih.1 next).mpr (Or.inr image)
            have consequent := (ih.2 next).mp (forcing ⟨next⟩ reachable antecedent)
            omega
          unfold BudgetAccess at excluded
          omega
        · intro support target reachable antecedent
          have access := reach_index reachable
          dsimp only at access
          have truth := (ih.1 target.state).mp antecedent
          apply (ih.2 target.state).mpr
          unfold BudgetAccess at access
          omega
      · intro source
        change (model.Forces ⟨source⟩ (phi (n + 1)) ∨
          model.Forces ⟨source⟩ (psi (n + 1))) ↔ index source ≤ n + 2
        rw [ih.1 source, ih.2 source]
        omega

/-- `φ_n` holds at indices `1..n-1` and `n+1`. -/
theorem forces_phi_iff (n : Nat) (positive : 0 < n) (source : State) :
    model.Forces ⟨source⟩ (phi n) ↔ index source < n ∨ index source = n + 1 := by
  obtain ⟨level, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.succ_eq_add_one, Nat.lt_add_one_iff, Nat.add_assoc] using (rn_truth level).1 source

/-- `ψ_n` holds at exactly the positive indices `1..n`. -/
theorem forces_psi_iff (n : Nat) (positive : 0 < n) (source : State) :
    model.Forces ⟨source⟩ (psi n) ↔ index source ≤ n := by
  obtain ⟨level, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (rn_truth level).2 source

/-- Arbitrarily high budgets are separated by supported intuitionistic formulas. -/
theorem separator (source target : Nat) :
    model.Forces ⟨missing target⟩ (psi (source + 2)) ↔ target ≤ source := by
  rw [forces_psi_iff (source + 2) (by omega)]
  simp [index, missing]

theorem missing_theory_eq_iff (source target : Nat) :
    (∀ formula : Formula Unit,
      model.Forces ⟨missing source⟩ formula ↔ model.Forces ⟨missing target⟩ formula) ↔
      source = target := by
  constructor
  · intro same
    have first : target ≤ source := (separator source target).mp
      ((same (psi (source + 2))).mp ((separator source source).mpr le_rfl))
    have second : source ≤ target := (separator target source).mp
      ((same (psi (target + 2))).mpr ((separator target target).mpr le_rfl))
    exact Nat.le_antisymm second first
  · rintro rfl formula
    rfl

def theory (source : State) : Set (Formula Unit) := {formula | model.Forces ⟨source⟩ formula}

theorem missing_theories_injective : Function.Injective (fun credit => theory (missing credit)) := by
  intro source target same
  change theory (missing source) = theory (missing target) at same
  apply (missing_theory_eq_iff source target).mp
  intro formula
  change formula ∈ theory (missing source) ↔ formula ∈ theory (missing target)
  rw [same]

theorem infinitely_many_theories : Set.Infinite (Set.range (fun credit => theory (missing credit))) :=
  Set.infinite_range_of_injective missing_theories_injective

/-- Even a classifier with arbitrary class truth predicates must retain every budget. -/
theorem classifier_injective {Class : Type*} (classify : State → Class)
    (preserves : ∀ source target, classify source = classify target →
      ∀ formula : Formula Unit, model.Forces ⟨source⟩ formula ↔ model.Forces ⟨target⟩ formula) :
    Function.Injective (fun credit => classify (missing credit)) := by
  intro source target same
  exact (missing_theory_eq_iff source target).mp (preserves _ _ same)

/-- No finite classes preserve the full theory at every admitted initial budget. -/
theorem no_finite_classifier {Class : Type*} [Finite Class] (classify : State → Class)
    (truth : Class → Formula Unit → Prop) :
    ¬ (∀ source formula, model.Forces ⟨source⟩ formula ↔ truth (classify source) formula) := by
  intro exact
  have injective := classifier_injective classify (by
    intro source target same formula
    exact (exact source formula).trans (same ▸ (exact target formula).symm))
  exact not_injective_infinite_finite _ injective

end Minerva.Intuit.WeightedObserver.NeutralSpending

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.invoke_request' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.invoke_request

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.returns_invoke' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.returns_invoke

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.deterministic

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.covered

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.uniform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.uniform

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.move_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.move_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.no_unitDrain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.no_unitDrain

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.reach_missing_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.reach_missing_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.reach_preserves_p' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.reach_preserves_p

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.reach_acquired_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.reach_acquired_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.true_theory_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.true_theory_eq

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.index_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.index_positive

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.reach_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.reach_index

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.lift_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.lift_index

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.forces_p_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.forces_p_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.forces_phi_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.forces_phi_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.forces_psi_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.forces_psi_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.separator

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.missing_theory_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.missing_theory_eq_iff

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.missing_theories_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.missing_theories_injective

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.infinitely_many_theories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.infinitely_many_theories

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.classifier_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.classifier_injective

/-- info: 'Minerva.Intuit.WeightedObserver.NeutralSpending.no_finite_classifier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Intuit.WeightedObserver.NeutralSpending.no_finite_classifier
