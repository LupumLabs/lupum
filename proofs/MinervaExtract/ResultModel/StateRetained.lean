import ResultModel.StateDependent

/-! Dependent sequencing retains the producer across both returned tail branches. -/

namespace MinervaExtract.ResultModel.State

open Aeneas Aeneas.Std Result

def retain {A E F S : Type} {B : A → Type} (r : Computation A E S)
    (k : ∀ a, S → Computation (B a) F S) :
    Computation (Σ a, core.result.Result (B a) F) E S :=
  chain r fun a s =>
    (do
      let (result, after) ← k a s
      ok (.Ok ⟨a, result⟩, after) : Result _)

theorem retain_return {A E F S : Type} {B : A → Type}
    (a : A) (s : S) (k : ∀ a, S → Computation (B a) F S) :
    retain (E := E) (ok (.Ok a, s)) k =
      (do let (result, after) ← k a s; ok (.Ok ⟨a, result⟩, after) : Result _) :=
  chain_return _ _ _

theorem retain_refusal {A E F S : Type} {B : A → Type}
    (e : E) (s : S) (k : ∀ a, S → Computation (B a) F S) :
    retain (ok (.Err e, s)) k = ok (.Err e, s) := rfl

theorem retain_fail {A E F S : Type} {B : A → Type}
    (error : Error) (k : ∀ a, S → Computation (B a) F S) :
    retain (E := E) (fail error) k = fail error := rfl

theorem retain_div {A E F S : Type} {B : A → Type}
    (k : ∀ a, S → Computation (B a) F S) : retain (E := E) div k = div := rfl

theorem retain_result {A E F S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S)
    (a : A) (tail : core.result.Result (B a) F) (after : S) :
    retain r k = ok (.Ok ⟨a, tail⟩, after) ↔
      ∃ middle, r = ok (.Ok a, middle) ∧ k a middle = ok (tail, after) := by
  rw [retain, chain_success]
  constructor
  · rintro ⟨value, middle, first, second⟩
    cases call : k value middle with
    | fail _ => simp [call] at second
    | div => simp [call] at second
    | ok pair =>
      rcases pair with ⟨result, state⟩
      simp only [call, bind_tc_ok] at second
      cases second
      exact ⟨middle, first, call⟩
  · rintro ⟨middle, first, second⟩
    exact ⟨a, middle, first, by simp [second]⟩

theorem retain_refused_iff {A E F S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S) (e : E) (s : S) :
    retain r k = ok (.Err e, s) ↔ r = ok (.Err e, s) := by
  cases r with
  | fail _ => simp [retain_fail]
  | div => simp [retain_div]
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => simp [retain_refusal]
    | Ok a =>
      rw [retain_return]
      cases call : k a before <;> simp_all

theorem retain_failed_iff {A E F S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S) (error : Error) :
    retain r k = fail error ↔ r = fail error ∨
      ∃ a middle, r = ok (.Ok a, middle) ∧ k a middle = fail error := by
  cases r with
  | fail _ => simp [retain_fail]
  | div => simp [retain_div]
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => simp [retain_refusal]
    | Ok a =>
      rw [retain_return]
      constructor
      · intro failed
        right
        refine ⟨a, before, rfl, ?_⟩
        cases call : k a before <;> simp_all
      · rintro (impossible | ⟨value, middle, same, failed⟩)
        · cases impossible
        · cases same
          simp [failed]

theorem retain_diverged_iff {A E F S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) F S) :
    retain r k = div ↔ r = div ∨
      ∃ a middle, r = ok (.Ok a, middle) ∧ k a middle = div := by
  cases r with
  | fail _ => simp [retain_fail]
  | div => simp [retain_div]
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => simp [retain_refusal]
    | Ok a =>
      rw [retain_return]
      constructor
      · intro diverged
        right
        refine ⟨a, before, rfl, ?_⟩
        cases call : k a before <;> simp_all
      · rintro (impossible | ⟨value, middle, same, diverged⟩)
        · cases impossible
        · cases same
          simp [diverged]

/-- Erasure restores the ordinary tail error, discarding its retained producer on refusal. -/
def forget {A E S : Type} {B : A → Type}
    (r : Computation (Σ a, core.result.Result (B a) E) E S) : Computation (Sigma B) E S :=
  chain r fun ⟨a, result⟩ s =>
    match result with
    | .Ok b => ok (.Ok ⟨a, b⟩, s)
    | .Err error => ok (.Err error, s)

theorem forget_retain {A E S : Type} {B : A → Type}
    (r : Computation A E S) (k : ∀ a, S → Computation (B a) E S) :
    forget (retain r k) = chain r (fun a s => mapValue (Sigma.mk a) (k a s)) := by
  rw [forget, retain, chain_assoc]
  congr 1
  funext a s
  cases call : k a s with
  | fail _ => rfl
  | div => rfl
  | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

/-- Reindex the producer and its dependent payload without changing either error or state. -/
theorem retain_reindex {A D E F S : Type} {B : A → Type}
    (σ : D → A) (r : Computation D E S) (k : ∀ a, S → Computation (B a) F S) :
    retain (mapValue σ r) k =
      mapValue (fun p : Σ d, core.result.Result (B (σ d)) F => ⟨σ p.1, p.2⟩)
        (retain r (fun d => k (σ d))) := by
  cases r with
  | fail _ => rfl
  | div => rfl
  | ok pair =>
    rcases pair with ⟨result, before⟩
    cases result with
    | Err _ => rfl
    | Ok d =>
      simp only [mapValue, chain_return, retain_return]
      cases k (σ d) before with
      | fail _ => rfl
      | div => rfl
      | ok pair => rcases pair with ⟨result, after⟩; rfl

end MinervaExtract.ResultModel.State

/-- info: 'MinervaExtract.ResultModel.State.retain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain

/-- info: 'MinervaExtract.ResultModel.State.retain_return' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_return

/-- info: 'MinervaExtract.ResultModel.State.retain_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_refusal

/-- info: 'MinervaExtract.ResultModel.State.retain_fail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_fail

/-- info: 'MinervaExtract.ResultModel.State.retain_div' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_div

/-- info: 'MinervaExtract.ResultModel.State.retain_result' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_result

/-- info: 'MinervaExtract.ResultModel.State.retain_refused_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_refused_iff

/-- info: 'MinervaExtract.ResultModel.State.retain_failed_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_failed_iff

/-- info: 'MinervaExtract.ResultModel.State.retain_diverged_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_diverged_iff

/-- info: 'MinervaExtract.ResultModel.State.forget' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.forget

/-- info: 'MinervaExtract.ResultModel.State.forget_retain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.forget_retain

/-- info: 'MinervaExtract.ResultModel.State.retain_reindex' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.retain_reindex
