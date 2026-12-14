import Intuit.Validation

/-! Concrete transport errors use the same charged finite-scan discipline. -/

namespace Minerva.Verification.Intuit.ClassificationTransport

open Aeneas Aeneas.Std Result ControlFlow WP intuit

def workFailure : transport.TransportError := .Refused Intuit.workRefusal

def Outcome {α : Type} (P : Prop) (initial cost : ℕ) (finish : error.Budget → α) :
    core.result.Result α transport.TransportError → Prop
  | .Ok value => ∃ remaining, value = finish remaining ∧
      remaining.remaining.val + cost = initial ∧ P
  | .Err e => (e = workFailure ∧ initial < cost) ∨
      (∃ rejection, e = .Rejected rejection) ∧ ¬P

def charge (test : error.Budget → Result (core.result.Result error.Budget transport.TransportError))
    (budget : error.Budget) : Result (core.result.Result error.Budget transport.TransportError) := do
  let result ← error.Budget.spend budget
  match result with
  | .Err e => ok (.Err (.Refused e))
  | .Ok rest => test rest

theorem charged (P : Prop) (cost : ℕ)
    (test : error.Budget → Result (core.result.Result error.Budget transport.TransportError))
    (checked : ∀ budget, ∃ r, test budget = ok r ∧
      Outcome P budget.remaining.val cost id r)
    (budget : error.Budget) :
    ∃ r, charge test budget = ok r ∧ Outcome P budget.remaining.val (cost + 1) id r := by
  obtain ⟨result, hr, hp⟩ := Intuit.spend budget
  rw [charge, hr]
  simp only [bind_tc_ok]
  cases result with
  | Err e =>
    exact ⟨_, rfl, Or.inl ⟨by simpa [workFailure] using congrArg transport.TransportError.Refused hp.1, by omega⟩⟩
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

def andThen
    (first next : error.Budget → Result (core.result.Result error.Budget transport.TransportError))
    (budget : error.Budget) : Result (core.result.Result error.Budget transport.TransportError) := do
  let result ← first budget
  match result with
  | .Err e => ok (.Err e)
  | .Ok remaining => next remaining

theorem and_then (P Q : Prop) (firstCost nextCost : ℕ)
    (first next : error.Budget → Result (core.result.Result error.Budget transport.TransportError))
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

theorem scan {α : Type} (n : Std.Usize) (cost : ℕ) (P : ℕ → Prop)
    (test : Std.Usize → error.Budget → Result (core.result.Result error.Budget transport.TransportError))
    (finish : error.Budget → α)
    (body : error.Budget × Std.Usize → Result
      (ControlFlow (error.Budget × Std.Usize) (core.result.Result α transport.TransportError)))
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
  let inv := fun p : error.Budget × Std.Usize =>
    p.2.val ≤ n.val ∧ p.1.remaining.val + p.2.val * cost = budget.remaining.val ∧
      ∀ i, i < p.2.val → P i
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => n.val - p.2.val)
  · rintro ⟨remaining, i⟩ ⟨upper, spent, prior⟩
    dsimp at upper spent prior ⊢
    rw [body_eq]
    by_cases inside : i.val < n.val
    · have testBound : i < n := inside
      simp only [testBound, ite_true]
      obtain ⟨result, returned, outcome⟩ := checked i inside remaining
      rw [returned]
      simp only [bind_tc_ok]
      cases result with
      | Err e =>
        simp only [spec_ok]
        rcases outcome with ⟨same, short⟩ | ⟨rejected, invalid⟩
        · refine Or.inl ⟨same, ?_⟩
          have after := Nat.mul_le_mul_right cost (show i.val + 1 ≤ n.val by omega)
          simp only [Nat.add_mul, Nat.one_mul] at after
          omega
        · exact Or.inr ⟨rejected, fun all => invalid (all i.val inside)⟩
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
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [position', Nat.add_mul, Nat.one_mul]
          omega
        · intro j before
          by_cases earlier : j < i.val
          · exact prior j earlier
          · have same : j = i.val := by omega
            exact same ▸ valid
    · have testBound : ¬i < n := inside
      have atEnd : i.val = n.val := by omega
      simp only [testBound, ite_false, spec_ok]
      refine ⟨remaining, rfl, ?_, fun j before => prior j (by omega)⟩
      rw [atEnd] at spent
      exact spent
  · refine ⟨by simp, by simp, ?_⟩
    dsimp
    intro i before
    have zero : (0#usize).val = 0 := rfl
    rw [zero] at before
    exact False.elim (Nat.not_lt_zero i before)

end Minerva.Verification.Intuit.ClassificationTransport

/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.workFailure' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.workFailure
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.Outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.Outcome
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.charge
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.charged
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.andThen' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.andThen
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.and_then' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.and_then
/-- info: 'Minerva.Verification.Intuit.ClassificationTransport.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.ClassificationTransport.scan
