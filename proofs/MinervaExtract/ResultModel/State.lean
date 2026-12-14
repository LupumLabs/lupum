import ResultModel.Dependent

namespace MinervaExtract.ResultModel.State

open Aeneas Aeneas.Std Result

/-- Returned mutable state exists on both Rust branches, but not on outer failure. -/
abbrev Computation (A E S : Type) := Result ((core.result.Result A E) × S)

def normalize {A E S : Type} : Computation A E S → Dependent.Computation (A × S) (E × S)
  | .ok (.Ok a, s) => ok (.Ok (a, s))
  | .ok (.Err e, s) => ok (.Err (e, s))
  | .fail e => fail e
  | .div => div

def restore {A E S : Type} : Dependent.Computation (A × S) (E × S) → Computation A E S
  | .ok (.Ok (a, s)) => ok (.Ok a, s)
  | .ok (.Err (e, s)) => ok (.Err e, s)
  | .fail e => fail e
  | .div => div

theorem restore_normalize {A E S : Type} (r : Computation A E S) :
    restore (normalize r) = r := by
  cases r with
  | ok p => rcases p with ⟨r, s⟩; cases r <;> rfl
  | fail _ => rfl
  | div => rfl

theorem normalize_restore {A E S : Type} (r : Dependent.Computation (A × S) (E × S)) :
    normalize (restore r) = r := by
  cases r with
  | ok r => cases r <;> rfl
  | fail _ => rfl
  | div => rfl

theorem normalize_success {A E S : Type} (r : Computation A E S) (a : A) (s : S) :
    normalize r = ok (.Ok (a, s)) ↔ r = ok (.Ok a, s) := by
  constructor
  · intro h
    have := congrArg restore h
    rwa [restore_normalize] at this
  · rintro rfl
    rfl

theorem normalize_refusal {A E S : Type} (r : Computation A E S) (e : E) (s : S) :
    normalize r = ok (.Err (e, s)) ↔ r = ok (.Err e, s) := by
  constructor
  · intro h
    have := congrArg restore h
    rwa [restore_normalize] at this
  · rintro rfl
    rfl

/-- A continuation receives the exact state returned by the successful call. -/
def chain {A B E S : Type} (r : Computation A E S)
    (k : A → S → Computation B E S) : Computation B E S :=
  restore (Dependent.chain (normalize r) (fun p => normalize (k p.1 p.2)))

theorem normalize_chain {A B E S : Type} (r : Computation A E S)
    (k : A → S → Computation B E S) :
    normalize (chain r k) =
      Dependent.chain (normalize r) (fun p => normalize (k p.1 p.2)) :=
  normalize_restore _

theorem chain_return {A B E S : Type} (a : A) (s : S)
    (k : A → S → Computation B E S) : chain (ok (.Ok a, s)) k = k a s :=
  restore_normalize _

theorem chain_refusal {A B E S : Type} (e : E) (s : S)
    (k : A → S → Computation B E S) :
    chain (ok (.Err e, s)) k = ok (.Err e, s) := rfl

theorem chain_fail {A B E S : Type} (e : Error)
    (k : A → S → Computation B E S) : chain (fail e) k = fail e := rfl

theorem chain_div {A B E S : Type} (k : A → S → Computation B E S) :
    chain div k = div := rfl

/-- A later refusal retains its own state, including any writes before refusal. -/
theorem chain_refusal_state {A B E S : Type} (r : Computation A E S)
    (k : A → S → Computation B E S) (a : A) (before after : S) (e : E)
    (first : r = ok (.Ok a, before)) (second : k a before = ok (.Err e, after)) :
    chain r k = ok (.Err e, after) := by
  rw [first, chain_return, second]

theorem chain_assoc {A B C E S : Type} (r : Computation A E S)
    (k : A → S → Computation B E S) (h : B → S → Computation C E S) :
    chain (chain r k) h = chain r (fun a s => chain (k a s) h) := by
  simp only [chain, normalize_restore, Dependent.chain_assoc]

theorem chain_success {A B E S : Type} (r : Computation A E S)
    (k : A → S → Computation B E S) (b : B) (s : S) :
    chain r k = ok (.Ok b, s) ↔
      ∃ a t, r = ok (.Ok a, t) ∧ k a t = ok (.Ok b, s) := by
  rw [← normalize_success, normalize_chain, Dependent.chain_success]
  simp only [Prod.exists, normalize_success]

/-- Existing dependent certification erases to the complete generated return. -/
theorem certifyType_erases {A E S : Type} (P : A × S → Type) (r : Computation A E S)
    (witness : ∀ p, normalize r = ok (.Ok p) → P p) :
    restore (Dependent.chain (Dependent.certifyType P (normalize r) witness)
      (fun p => ok (.Ok p.1))) = r := by
  rw [Dependent.certifyType_erases, restore_normalize]

end MinervaExtract.ResultModel.State

/-- info: 'MinervaExtract.ResultModel.State.restore_normalize' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.restore_normalize

/-- info: 'MinervaExtract.ResultModel.State.normalize_restore' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.normalize_restore

/-- info: 'MinervaExtract.ResultModel.State.normalize_success' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.normalize_success

/-- info: 'MinervaExtract.ResultModel.State.normalize_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.normalize_refusal

/-- info: 'MinervaExtract.ResultModel.State.normalize_chain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.normalize_chain

/-- info: 'MinervaExtract.ResultModel.State.chain_return' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_return

/-- info: 'MinervaExtract.ResultModel.State.chain_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_refusal

/-- info: 'MinervaExtract.ResultModel.State.chain_fail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_fail

/-- info: 'MinervaExtract.ResultModel.State.chain_div' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_div

/-- info: 'MinervaExtract.ResultModel.State.chain_refusal_state' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_refusal_state

/-- info: 'MinervaExtract.ResultModel.State.chain_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_assoc

/-- info: 'MinervaExtract.ResultModel.State.chain_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.chain_success

/-- info: 'MinervaExtract.ResultModel.State.certifyType_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.certifyType_erases
