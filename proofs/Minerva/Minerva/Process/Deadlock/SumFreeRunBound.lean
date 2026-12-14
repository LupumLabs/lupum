import Minerva.Process.Deadlock.SumFreeNoGo

/-!
# The run bound of the sum-free calculus

A second test beside the counting law of `SumFreeNoGo`, in its namespace: from a source state
realized with a final maximal run of length `d`, no run is longer than `d`.

## The bound

`budget σ` counts the input and silent prefixes of `σ`, guarded ones included. Each
action consumes exactly one of them (`consumed_nonOutput`), so a run of length `n` from
`σ` to `σ'` has `n + budget σ' = budget σ` (`budget_path`) and no run from `σ` is longer
than `budget σ` (`run_bound`). A `NoResidue` designation accepts only states of budget
zero (`budget_eq_zero`).

## Claims

* `related_budget`: through an erased strong bisimulation whose terminal pairs agree with
  a `NoResidue` designation, a target state related to a source state with a final
  maximal run of length `d` has budget exactly `d`.
* `realized_run_bound`: from such a source state no run is longer than `d`. With the
  counting law (`final_runs_equal`) these are the two tests a realizable source passes.

The example that fails the bound but passes the law (`rb_not_realized`) is pinned in
`SumFreeRunBoundExamples`.

## Credit

Termination by prefix decrease is in print: Demangeon, thesis 2010, §2.2.3 p. 23 (τ-free,
replicated input removed). Prefix counts invariant under strong bisimilarity of µCCS: Hirschkoff
and Pous, LMCS 4(2:4) 2008, Lemma 1.3 (a labelled invariant of terms). The counting law and the
run bound were not found in print (scoped search).

## Excluded shapes

| Shape | Status |
| --- | --- |
| Bound on output prefixes of a realization | not claimed; outputs are unbounded |
| Designation that accepts residue | outside the bound, as for the law |
| Weak transport | not claimed |
-/

namespace Minerva.Process.Deadlock.SumFreeNoGo

open MinervaOrder.Spine
open Minerva.Process.Scoped

/-- The non-output budget: input and silent prefixes, guarded ones included. -/
def budget (σ : State) : ℕ := (σ.prefixes.filter fun p => NonOutput p = true).card

/-- Exact form: a run spends one unit of budget per step. -/
theorem budget_path {σ σ' : State} {w : List Action} (h : system.Path w σ σ') :
    w.length + budget σ' = budget σ := by
  have e := congrArg (fun m => (m.filter (fun p => NonOutput p = true)).card)
    (path_prefixes h)
  simp only [Multiset.filter_add, Multiset.card_add, consumed_nonOutput] at e
  simp only [budget]
  omega

/-- The run bound: every run is at most the non-output count of its start. -/
theorem run_bound {σ σ' : State} {w : List Action} (h : system.Path w σ σ') :
    w.length ≤ budget σ := by
  have := budget_path h
  omega

/-- A `NoResidue` designation accepts only states of budget zero. -/
theorem budget_eq_zero {F : State → Prop} (hF : NoResidue F) {σ : State} (h : F σ) :
    budget σ = 0 := by
  simp only [budget, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro p hp
  simp [hF σ h p hp]

section Lift

universe u v
variable {S : Type u} {A : Type v}

/-- The run bound through a realization: from a source state with a final maximal run of
length `d`, no run is longer than `d`. Any `NoResidue` designation; `TokensOnly` is one. -/
theorem realized_run_bound {T : LTS S A} {final : S → Prop} {F : State → Prop}
    (hF : NoResidue F) {R : S → State → Prop}
    (hb : Bisimulation (T.relabel fun _ => ()) (system.relabel fun _ => ()) R)
    (agree : ∀ p q, R p q → T.Terminal p → (final p ↔ F q))
    {p p₁ p₂ : S} {σ : State} (hr : R p σ) {w₁ w₂ : List A}
    (h₁ : T.Path w₁ p p₁) (t₁ : T.Terminal p₁) (f₁ : final p₁) (h₂ : T.Path w₂ p p₂) :
    w₂.length ≤ w₁.length := by
  obtain ⟨σ₁, v₁, k₁, l₁, r₁⟩ := lift_run hb hr h₁
  obtain ⟨σ₂, v₂, k₂, l₂, -⟩ := lift_run hb hr h₂
  have e₁ := budget_path k₁
  rw [budget_eq_zero hF ((agree _ _ r₁ t₁).mp f₁)] at e₁
  have b₂ := run_bound k₂
  omega

/-- Every target state related to a source state with a final maximal run of length `d`
has budget exactly `d`. -/
theorem related_budget {T : LTS S A} {final : S → Prop} {F : State → Prop}
    (hF : NoResidue F) {R : S → State → Prop}
    (hb : Bisimulation (T.relabel fun _ => ()) (system.relabel fun _ => ()) R)
    (agree : ∀ p q, R p q → T.Terminal p → (final p ↔ F q))
    {p p₁ : S} {σ : State} (hr : R p σ) {w₁ : List A}
    (h₁ : T.Path w₁ p p₁) (t₁ : T.Terminal p₁) (f₁ : final p₁) :
    budget σ = w₁.length := by
  obtain ⟨σ₁, v₁, k₁, l₁, r₁⟩ := lift_run hb hr h₁
  have e₁ := budget_path k₁
  rw [budget_eq_zero hF ((agree _ _ r₁ t₁).mp f₁)] at e₁
  omega

end Lift

end Minerva.Process.Deadlock.SumFreeNoGo

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.budget_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.budget_path

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.run_bound

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.budget_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.budget_eq_zero

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.realized_run_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.realized_run_bound

/-- info: 'Minerva.Process.Deadlock.SumFreeNoGo.related_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SumFreeNoGo.related_budget
