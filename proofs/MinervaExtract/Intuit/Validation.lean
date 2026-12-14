import Intuit.Memory

/-! Resource-aware validation scans retain a concrete rejection or exact remaining work. -/

namespace Intuit.Validation

open Aeneas Aeneas.Std Result ControlFlow WP
open intuit

def Outcome {α : Type} (P : Prop) (initial cost : ℕ) (finish : error.Budget → α) :
    core.result.Result α error.Error → Prop
  | .Ok value => ∃ remaining, value = finish remaining ∧
      remaining.remaining.val + cost = initial ∧ P
  | .Err e => (e = workError ∧ initial < cost) ∨
      (∃ rejection, e = .Rejected rejection) ∧ ¬P

def charge (test : error.Budget → Result (core.result.Result error.Budget error.Error))
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let result ← error.Budget.spend budget
  match result with
  | .Err e => ok (.Err (.Refused e))
  | .Ok rest => test rest

theorem charged (P : Prop) (cost : ℕ)
    (test : error.Budget → Result (core.result.Result error.Budget error.Error))
    (checked : ∀ budget, ∃ r, test budget = ok r ∧
      Outcome P budget.remaining.val cost id r)
    (budget : error.Budget) :
    ∃ r, charge test budget = ok r ∧ Outcome P budget.remaining.val (cost + 1) id r := by
  obtain ⟨result, hr, hp⟩ := spend budget
  rw [charge, hr]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    exact ⟨_, rfl, Or.inl ⟨by simpa [workError] using congrArg error.Error.Refused hp.1, by omega⟩⟩
  | Ok rest =>
    obtain ⟨result, hr, hc⟩ := checked rest
    refine ⟨result, hr, ?_⟩
    cases result with
    | Err e =>
      rcases hc with ⟨he, hn⟩ | hbad
      · exact Or.inl ⟨he, by omega⟩
      · exact Or.inr hbad
    | Ok value =>
      rcases hc with ⟨remaining, he, hn, hvalid⟩
      exact ⟨remaining, he, by omega, hvalid⟩

def prefixCost (cost : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => prefixCost cost n + cost n

def andThen
    (first next : error.Budget → Result (core.result.Result error.Budget error.Error))
    (budget : error.Budget) : Result (core.result.Result error.Budget error.Error) := do
  let result ← first budget
  match result with
  | .Err e => ok (.Err e)
  | .Ok remaining => next remaining

theorem and_then (P Q : Prop) (firstCost nextCost : ℕ)
    (first next : error.Budget → Result (core.result.Result error.Budget error.Error))
    (first_checked : ∀ budget, ∃ r, first budget = ok r ∧ Outcome P budget.remaining.val firstCost id r)
    (next_checked : ∀ budget, P → ∃ r, next budget = ok r ∧ Outcome Q budget.remaining.val nextCost id r)
    (budget : error.Budget) :
    ∃ r, andThen first next budget = ok r ∧
      Outcome (P ∧ Q) budget.remaining.val (firstCost + nextCost) id r := by
  obtain ⟨result, returned, outcome⟩ := first_checked budget
  rw [andThen, returned]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    refine ⟨_, rfl, ?_⟩
    rcases outcome with ⟨same, short⟩ | ⟨rejected, invalid⟩
    · exact Or.inl ⟨same, by omega⟩
    · exact Or.inr ⟨rejected, fun both => invalid both.1⟩
  | Ok rest =>
    obtain ⟨remaining, same, used, valid⟩ := outcome
    change rest = remaining at same
    subst remaining
    obtain ⟨result, returned, outcome⟩ := next_checked rest valid
    refine ⟨result, returned, ?_⟩
    cases result with
    | Err e =>
      rcases outcome with ⟨same, short⟩ | ⟨rejected, invalid⟩
      · exact Or.inl ⟨same, by omega⟩
      · exact Or.inr ⟨rejected, fun both => invalid both.2⟩
    | Ok current =>
      obtain ⟨remaining, same, usedNext, validNext⟩ := outcome
      exact ⟨remaining, same, by omega, valid, validNext⟩

private theorem prefixCost_mono (cost : ℕ → ℕ) : Monotone (prefixCost cost) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [prefixCost]
  omega

/-- Nonuniform scans charge every visited position, including disabled slots. -/
theorem scan_from {α : Type} (first last : Std.Usize) (ordered : first.val ≤ last.val)
    (cost : ℕ → ℕ) (P : ℕ → Prop)
    (test : Std.Usize → error.Budget → Result (core.result.Result error.Budget error.Error))
    (finish : error.Budget → α)
    (body : error.Budget × Std.Usize → Result
      (ControlFlow (error.Budget × Std.Usize) (core.result.Result α error.Error)))
    (body_eq : ∀ budget i, body (budget, i) = do
      if i < last then do
        let result ← test i budget
        match result with
        | .Err e => ok (done (.Err e))
        | .Ok rest => do
          let next ← i + 1#usize
          ok (cont (rest, next))
      else ok (done (.Ok (finish budget))))
    (checked : ∀ i, first.val ≤ i.val → i.val < last.val → ∀ budget,
      ∃ r, test i budget = ok r ∧ Outcome (P i.val) budget.remaining.val (cost i.val) id r)
    (budget : error.Budget) :
    ∃ r, loop body (budget, first) = ok r ∧
      Outcome (∀ i, first.val ≤ i → i < last.val → P i) budget.remaining.val
        (prefixCost cost last.val - prefixCost cost first.val) finish r := by
  let inv := fun p : error.Budget × Std.Usize =>
    first.val ≤ p.2.val ∧ p.2.val ≤ last.val ∧
      p.1.remaining.val + prefixCost cost p.2.val = budget.remaining.val + prefixCost cost first.val ∧
      ∀ i, first.val ≤ i → i < p.2.val → P i
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => last.val - p.2.val)
  · rintro ⟨remaining, i⟩ ⟨lower, upper, spent, prior⟩
    dsimp at lower upper spent prior ⊢
    rw [body_eq]
    by_cases inside : i.val < last.val
    · have testBound : i < last := inside
      simp only [testBound, ite_true]
      obtain ⟨result, returned, outcome⟩ := checked i lower inside remaining
      rw [returned]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [spec_ok]
        rcases outcome with ⟨same, short⟩ | ⟨rejected, invalid⟩
        · refine Or.inl ⟨same, ?_⟩
          have after := prefixCost_mono cost (show i.val + 1 ≤ last.val by omega)
          simp only [prefixCost] at after
          omega
        · exact Or.inr ⟨rejected, fun all => invalid (all i.val lower inside)⟩
      | Ok rest =>
        rcases outcome with ⟨retained, same, used, valid⟩
        change rest = retained at same
        subst retained
        obtain ⟨next, advanced, position⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have position' : next.val = i.val + 1 := by simpa using position
        rw [advanced]
        simp only [bind_tc_ok, spec_ok]
        dsimp only [inv]
        refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
        · rw [position', prefixCost]
          omega
        · intro j begin before
          by_cases earlier : j < i.val
          · exact prior j begin earlier
          · have same : j = i.val := by omega
            exact same ▸ valid
    · have testBound : ¬i < last := inside
      have atEnd : i.val = last.val := by omega
      simp only [testBound, ite_false, spec_ok]
      refine ⟨remaining, rfl, ?_, fun j begin before => prior j begin (by omega)⟩
      have enough := prefixCost_mono cost ordered
      rw [atEnd] at spent
      omega
  · refine ⟨le_rfl, ordered, rfl, ?_⟩
    dsimp
    omega

theorem scan {α : Type} (n : Std.Usize) (cost : ℕ) (P : ℕ → Prop)
    (test : Std.Usize → error.Budget → Result (core.result.Result error.Budget error.Error))
    (finish : error.Budget → α)
    (body : error.Budget × Std.Usize → Result
      (ControlFlow (error.Budget × Std.Usize) (core.result.Result α error.Error)))
    (body_eq : ∀ budget i, body (budget, i) = do
      if i < n then do
        let result ← test i budget
        match result with
        | .Err e => ok (done (.Err e))
        | .Ok rest => do
          let next ← i + 1#usize
          ok (cont (rest, next))
      else ok (done (.Ok (finish budget))))
    (checked : ∀ i, i.val < n.val → ∀ budget,
      ∃ r, test i budget = ok r ∧ Outcome (P i.val) budget.remaining.val cost id r)
    (budget : error.Budget) :
    ∃ r, loop body (budget, 0#usize) = ok r ∧
      Outcome (∀ i, i < n.val → P i) budget.remaining.val (n.val * cost) finish r := by
  have costs : ∀ n, prefixCost (fun _ => cost) n = n * cost := by
    intro n
    induction n with
    | zero => simp [prefixCost]
    | succ n ih => simp [prefixCost, ih, Nat.add_mul]
  simpa only [costs, show (0#usize).val = 0 from rfl, Nat.zero_mul, Nat.sub_zero, Nat.zero_le,
    true_implies] using scan_from 0#usize n (Nat.zero_le _) (fun _ => cost) P test finish body body_eq
      (fun i _ inside => checked i inside) budget

theorem unit_accepted {P : Prop} {initial cost : ℕ} {r : core.result.Result Unit error.Error}
    (outcome : Outcome P initial cost (fun _ => ()) r) :
    r = .Ok () ↔ P ∧ cost ≤ initial := by
  cases r with
  | Err e =>
    constructor
    · intro h; cases h
    · rintro ⟨hp, hc⟩
      rcases outcome with ⟨_, hcost⟩ | ⟨_, hbad⟩
      · omega
      · exact False.elim (hbad hp)
  | Ok value =>
    cases value
    rcases outcome with ⟨remaining, _, hcost, hp⟩
    exact ⟨fun _ => ⟨hp, by omega⟩, fun _ => rfl⟩

end Intuit.Validation

/-- info: 'Intuit.Validation.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Validation.charged

/-- info: 'Intuit.Validation.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Validation.scan

/-- info: 'Intuit.Validation.unit_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Validation.unit_accepted

/-- info: 'Intuit.Validation.Outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Validation.Outcome

/-- info: 'Intuit.Validation.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Validation.charge

/-- info: 'Intuit.Validation.prefixCost' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Validation.prefixCost

/-- info: 'Intuit.Validation.andThen' does not depend on any axioms -/
#guard_msgs in
#print axioms Intuit.Validation.andThen

/-- info: 'Intuit.Validation.and_then' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Validation.and_then

/-- info: 'Intuit.Validation.scan_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Validation.scan_from
