import Minerva.Experiments.FutureEvidence.BudgetedDependentClient
import Minerva.Experiments.FutureEvidence.CallableObservation

/-!
Closing a finite source client gives a dialogue. Its keys include actual
origins, so a single profile supplies all answers across the whole run.
-/

namespace Minerva.Experiments.FutureEvidence.BudgetedClientObservation

open scoped BigOperators
open BudgetedDependentClient (Data Signature World Event)
open CallableObservation (Profile)

variable {O : Type} {S : Signature O} {Γ : Data} {A : Γ → Data}

abbrev Key (S : Signature O) := (origin : O) × S.arg origin

abbrev Reply (S : Signature O) (key : Key S) : Type := S.reply key.1 key.2

def record (event : Event S) : Sigma (Reply S) :=
  ⟨⟨event.origin, event.argument⟩, event.answer⟩

def profileOfWorld (world : World S) : Profile (Reply S) := fun key => world key.1 key.2

def compile : {Γ : Data} → {A : Γ → Data} → BudgetedDependentClient.Client S Γ A →
    (γ : Γ) → CallableObservation.Client (Reply S) (A γ)
  | _, _, .ret v, γ => .done (v γ)
  | _, _, .ask origin arg, γ => .ask ⟨origin, arg γ⟩ .done
  | _, _, .letVal value body, γ => compile body ⟨γ, value γ⟩
  | _, _, .bind first body, γ =>
    (compile first γ).bind (fun value => compile body ⟨γ, value⟩)
  | _, _, .branch test yes no, γ =>
    if h : test γ = true then compile yes ⟨γ, h⟩
    else compile no ⟨γ, Bool.eq_false_iff.mpr h⟩

theorem run_compile (client : BudgetedDependentClient.Client S Γ A) (world : World S) (γ : Γ) :
    CallableObservation.run (compile client γ) (profileOfWorld world) =
      (let result := BudgetedDependentClient.eval client world γ
       (result.1.map record, result.2)) := by
  induction client with
  | ret => rfl
  | ask => rfl
  | letVal value body ih => exact ih ⟨γ, value γ⟩
  | bind first body ihFirst ihBody =>
    rw [compile, CallableObservation.run_bind, ihFirst γ]
    dsimp only
    rw [ihBody ⟨γ, (BudgetedDependentClient.eval first world γ).2⟩]
    simp only [BudgetedDependentClient.eval, List.map_append]
  | branch test yes no hy hn =>
    by_cases h : test γ = true
    · simpa only [compile, BudgetedDependentClient.eval, dif_pos h] using hy ⟨γ, h⟩
    · simpa only [compile, BudgetedDependentClient.eval, dif_neg h] using
        hn ⟨γ, Bool.eq_false_iff.mpr h⟩

private theorem sum_single [Fintype O] [DecidableEq O] (origin : O) :
    (∑ key, BudgetedDependentClient.single origin key) = 1 := by
  rw [Finset.sum_eq_single origin]
  · simp [BudgetedDependentClient.single]
  · intro key _ different
    simp [BudgetedDependentClient.single, Ne.symm different]
  · simp

theorem length_eq_sum_counts [Fintype O] [DecidableEq O] (events : List (Event S)) :
    events.length = ∑ origin, BudgetedDependentClient.count origin events := by
  induction events with
  | nil => simp [BudgetedDependentClient.count]
  | cons event tail ih =>
    simp only [List.length_cons, BudgetedDependentClient.count, Finset.sum_add_distrib,
      sum_single, ← ih, Nat.add_comm]

theorem compile_bounded [Fintype O] [DecidableEq O] (client : BudgetedDependentClient.Client S Γ A)
    (γ : Γ) :
    CallableObservation.BoundedOn (compile client γ)
      (∑ origin, BudgetedDependentClient.grade client origin) Set.univ := by
  intro profile _
  let world : World S := fun origin arg => profile ⟨origin, arg⟩
  change (CallableObservation.run (compile client γ) (profileOfWorld world)).1.length ≤ _
  rw [run_compile]
  simp only [List.length_map]
  rw [length_eq_sum_counts]
  exact Finset.sum_le_sum fun origin _ => (BudgetedDependentClient.eval_sound client world γ).2 origin

abbrev booleans : Data := Data.ofType Bool

/-- Every finite table in the shared interface has a source client using its
own query rule and pure branch test. -/
def tableClient [∀ key : Key S, DecidableEq (Reply S key)] :
    {Γ : Data} → List (Sigma (Reply S)) → BudgetedDependentClient.Client S Γ (fun _ => booleans)
  | _, [] => .ret fun _ => true
  | _, ⟨⟨origin, argument⟩, expected⟩ :: rows =>
    .bind (.ask origin (fun _ => argument))
      (.branch (fun input => decide (expected = input.2)) (tableClient rows) (.ret fun _ => false))

theorem compile_tableClient [∀ key : Key S, DecidableEq (Reply S key)]
    (rows : List (Sigma (Reply S))) (γ : Γ) :
    compile (tableClient rows) γ = CallableObservation.matchTable rows := by
  induction rows generalizing Γ with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨⟨origin, argument⟩, expected⟩ := row
    simp only [tableClient, compile, CallableObservation.Client.bind, CallableObservation.matchTable]
    congr 1
    funext answer
    by_cases h : expected = answer
    · simp [h, ih]
    · simp [h]

theorem tableClient_grade [Fintype O] [DecidableEq O] [∀ key : Key S, DecidableEq (Reply S key)]
    (rows : List (Sigma (Reply S))) :
    (∑ origin, BudgetedDependentClient.grade (tableClient (Γ := Γ) rows) origin) = rows.length := by
  induction rows generalizing Γ with
  | nil => simp [tableClient, BudgetedDependentClient.grade]
  | cons row rows ih =>
    obtain ⟨⟨origin, argument⟩, expected⟩ := row
    simp [tableClient, BudgetedDependentClient.grade, Finset.sum_add_distrib, sum_single,
      ih, Nat.add_comm]

/-- Exact reflection at the source checker's total budget. Contexts close
over the same pure valuation, and profile agreement covers tagged keys. -/
theorem source_boolean_inclusion_iff [Fintype O] [DecidableEq O]
    [∀ key : Key S, DecidableEq (Reply S key)] (γ : Γ) (F G : Set (Profile (Reply S))) (k : Nat) :
    (∀ client : BudgetedDependentClient.Client S Γ (fun _ => booleans),
      (∑ origin, BudgetedDependentClient.grade client origin) ≤ k →
        CallableObservation.returns (compile client γ) F ⊆
          CallableObservation.returns (compile client γ) G) ↔ CallableObservation.Covers k F G := by
  constructor
  · intro included
    apply (CallableObservation.table_returns_subset_iff F G k).mp
    intro rows short
    rw [← compile_tableClient rows γ]
    exact included (tableClient rows) (by simpa only [tableClient_grade] using short)
  · intro cover client gradeBound
    exact CallableObservation.returns_subset
      (fun profile _ => ((compile_bounded client γ) profile (Set.mem_univ profile)).trans gradeBound)
      cover

end Minerva.Experiments.FutureEvidence.BudgetedClientObservation

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedClientObservation.run_compile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedClientObservation.run_compile

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedClientObservation.length_eq_sum_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedClientObservation.length_eq_sum_counts

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedClientObservation.compile_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedClientObservation.compile_bounded

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedClientObservation.compile_tableClient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedClientObservation.compile_tableClient

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedClientObservation.tableClient_grade' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedClientObservation.tableClient_grade

/-- info: 'Minerva.Experiments.FutureEvidence.BudgetedClientObservation.source_boolean_inclusion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.BudgetedClientObservation.source_boolean_inclusion_iff
