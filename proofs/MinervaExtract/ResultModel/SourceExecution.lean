import Vav.Sequential
import ResultModel.State

/-! Algebraic reduction preserves complete outcomes of a typed sequential interpreter. -/

namespace MinervaExtract.ResultModel.State.Source

open Aeneas Aeneas.Std Result Vav.Sequential Vav.Indexed

variable {I : Type} {Op : I → I → Type} {H : I → Type} {E S : Type}

def execute (atom : ∀ {i j}, Op i j → H i → S → Computation (H j) E S) {arity : Nat}
    (env : Env arity) : {i j : I} → Program Op arity i j → H i → S → Computation (H j) E S
  | _, _, .identity, h, s => ok (.Ok h, s)
  | _, _, .atom op, h, s => atom op h s
  | _, _, .seq p q, h, s => chain (execute @atom env p h s) (execute @atom env q)
  | _, _, .branch g p q, h, s =>
    if eval g env then execute @atom env p h s else execute @atom env q h s

theorem execute_substitute
    (atom : ∀ {i j}, Op i j → H i → S → Computation (H j) E S)
    {source target : Nat} (σ : Substitution source target) (env : Env target)
    {i j : I} (p : Program Op source i j) (h : H i) (s : S) :
    execute @atom env (p.substitute σ) h s = execute @atom (σ.inputs env) p h s := by
  induction p generalizing s with
  | identity | atom => rfl
  | seq p q ihp ihq =>
    simp only [Program.substitute, execute, ihp]
    congr 1
    funext h s
    exact ihq h s
  | branch g p q ihp ihq => simp only [Program.substitute, execute, eval_substitute, ihp, ihq]

private theorem chain_identity {A : Type} (r : Computation A E S) :
    chain r (fun a s => ok (.Ok a, s)) = r := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair => rcases pair with ⟨result, s⟩; cases result <;> rfl

theorem step_execute
    (atom : ∀ {i j}, Op i j → H i → S → Computation (H j) E S)
    {arity : Nat} (env : Env arity) {i j : I} {p q : Program Op arity i j}
    (step : Step p q) (h : H i) (s : S) : execute @atom env p h s = execute @atom env q h s := by
  induction step generalizing s with
  | identity_left => exact chain_return _ _ _
  | identity_right => exact chain_identity _
  | associate => exact chain_assoc _ _ _
  | yes | no => rfl
  | same => simp [execute]
  | guard _ _ hg => simp only [execute, hg.eval]
  | branch_left _ _ _ ih | branch_right _ _ _ ih => simp only [execute, ih]
  | seq_left _ _ ih => simp only [execute, ih]
  | seq_right _ _ ih =>
    simp only [execute]
    congr 1
    funext h s
    exact ih h s

theorem steps_execute
    (atom : ∀ {i j}, Op i j → H i → S → Computation (H j) E S)
    {arity : Nat} (env : Env arity) {i j : I} {p q : Program Op arity i j}
    (steps : Steps p q) (h : H i) (s : S) : execute @atom env p h s = execute @atom env q h s := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact ih.trans (step_execute @atom env step h s)

/-- Primitive prefix evidence propagates through every admitted command constructor. -/
theorem execute_retains
    (atom : ∀ {i j}, Op i j → H i → S → Computation (H j) E S)
    (R : ∀ {i j}, H i → H j → Prop)
    (identity : ∀ {i} (h : H i), R h h)
    (compose : ∀ {i j k} {a : H i} {b : H j} {c : H k}, R a b → R b c → R a c)
    (primitive : ∀ {i j} (op : Op i j) (h : H i) s (out : H j) after,
      atom op h s = ok (.Ok out, after) → R h out)
    {arity : Nat} (env : Env arity) {i j : I} (p : Program Op arity i j)
    (h : H i) (s : S) (out : H j) (after : S)
    (returned : execute @atom env p h s = ok (.Ok out, after)) : R h out := by
  induction p generalizing s after with
  | identity => cases returned; exact identity h
  | atom op => exact primitive op h s out after returned
  | seq p q ihp ihq =>
    obtain ⟨middle, state, first, second⟩ := (chain_success _ _ _ _).mp returned
    exact compose (ihp h s middle state first) (ihq middle state out after second)
  | branch g p q ihp ihq =>
    simp only [execute] at returned
    split at returned
    · exact ihp h s out after returned
    · exact ihq h s out after returned

end MinervaExtract.ResultModel.State.Source

/-- info: 'MinervaExtract.ResultModel.State.Source.execute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Source.execute

/-- info: 'MinervaExtract.ResultModel.State.Source.execute_substitute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Source.execute_substitute

/-- info: 'MinervaExtract.ResultModel.State.Source.step_execute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Source.step_execute

/-- info: 'MinervaExtract.ResultModel.State.Source.steps_execute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Source.steps_execute

/-- info: 'MinervaExtract.ResultModel.State.Source.execute_retains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.Source.execute_retains
