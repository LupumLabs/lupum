/-
Dependent sequencing over the actual pinned Aeneas and Rust Result carriers.
These are generated-model equations. They assert no source-level relation for
panic, divergence, or refusal, and do not change the translators or their types.
-/
import ResultModel

namespace MinervaExtract.ResultModel.Dependent

open Aeneas Aeneas.Std Result

/-- The two effects remain separate: Rust refusals are normal Aeneas returns. -/
abbrev Computation (A E : Type) := Result (core.result.Result A E)

/-- Ordinary sequencing of a generated Rust Result, with exact propagation. -/
def chain {A B E : Type} (r : Computation A E) (k : A → Computation B E) :
    Computation B E :=
  match r with
  | .ok (.Ok a) => k a
  | .ok (.Err e) => ok (.Err e)
  | .fail e => fail e
  | .div => div

/-- The case presentation is exactly the pinned outer monad's bind. -/
theorem chain_eq_bind {A B E : Type} (r : Computation A E)
    (k : A → Computation B E) :
    chain r k = Aeneas.Std.bind r (fun inner => match inner with
      | .Ok a => k a
      | .Err e => ok (.Err e)) := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- Every tail argument belongs to the current result fibre. -/
def extendTail {A E : Type} {T : Computation A E → Type}
    {B : (r : Computation A E) → T r → Type}
    (k : ∀ a (t : T (ok (.Ok a))), Computation (B (ok (.Ok a)) t) E) :
    ∀ r (t : T r), Computation (B r t) E
  | .ok (.Ok a), t => k a t
  | .ok (.Err e), _ => ok (.Err e)
  | .fail e, _ => fail e
  | .div, _ => div

theorem extendTail_unit {A E : Type} {T : Computation A E → Type}
    {B : (r : Computation A E) → T r → Type}
    (k : ∀ a (t : T (ok (.Ok a))), Computation (B (ok (.Ok a)) t) E)
    (a : A) (t : T (ok (.Ok a))) : extendTail k (ok (.Ok a)) t = k a t := rfl

theorem extendTail_comp {I A E : Type} {T : Computation A E → Type}
    {B : (r : Computation A E) → T r → Type}
    (g : I → Computation A E)
    (k : ∀ a (t : T (ok (.Ok a))), Computation (B (ok (.Ok a)) t) E)
    (r : Computation I E) (t : T (chain r g)) :
    extendTail k (chain r g) t =
      extendTail (T := fun s => T (chain s g)) (B := fun s t => B (chain s g) t)
        (fun i t => extendTail k (g i) t) r t := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem extendTail_agrees {A D E : Type} {B : D → Type}
    (k : A → ∀ d, Computation (B d) E) (r : Computation A E) (d : D) :
    extendTail (T := fun _ => D) (B := fun _ d => B d) k r d = chain r (fun a => k a d) := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- Tail substitution needs no predecessor or inverse transport. -/
theorem extendTail_reindex {A E : Type} {T D : Computation A E → Type}
    {B : (r : Computation A E) → T r → Type}
    (σ : ∀ r, D r → T r)
    (k : ∀ a (t : T (ok (.Ok a))), Computation (B (ok (.Ok a)) t) E)
    (r : Computation A E) (d : D r) :
    extendTail (T := D) (B := fun s d => B s (σ s d))
      (fun a d => k a (σ (ok (.Ok a)) d)) r d = extendTail k r (σ r d) := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- Dependent extension owes a continuation only at the actual success fibre.
Typed refusals, outer errors, and divergence propagate into every target fibre. -/
def extend {A E : Type} {B : Computation A E → Type}
    (k : ∀ a, Computation (B (ok (.Ok a))) E) :
    ∀ r : Computation A E, Computation (B r) E :=
  fun r => extendTail (T := fun _ => Unit) (B := fun r _ => B r) (fun a _ => k a) r ()

theorem extend_unit {A E : Type} {B : Computation A E → Type}
    (k : ∀ a, Computation (B (ok (.Ok a))) E) (a : A) :
    extend k (ok (.Ok a)) = k a := rfl

theorem extend_agrees {A B E : Type} (k : A → Computation B E) (r : Computation A E) :
    extend (B := fun _ => B) k r = chain r k := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- The dependent counterpart of the equation excluded for powerset.
No monotonicity, totality, or natural-section condition is required here. -/
theorem extend_comp {I A E : Type} {B : Computation A E → Type}
    (g : I → Computation A E) (k : ∀ a, Computation (B (ok (.Ok a))) E)
    (r : Computation I E) :
    extend k (chain r g) =
      extend (B := fun t => B (chain t g)) (fun i => extend k (g i)) r := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem extend_unique {A E : Type} {B : Computation A E → Type}
    (k : ∀ a, Computation (B (ok (.Ok a))) E)
    (h : ∀ r, Computation (B r) E)
    (hs : ∀ a, h (ok (.Ok a)) = k a)
    (hr : ∀ e, h (ok (.Err e)) = ok (.Err e))
    (hf : ∀ e, h (fail e) = fail e) (hd : h div = div) : h = extend k := by
  funext r
  cases r with
  | ok inner => cases inner with
    | Ok a => exact hs a
    | Err e => exact hr e
  | fail e => exact hf e
  | div => exact hd

theorem chain_assoc {A B C E : Type} (r : Computation A E)
    (k : A → Computation B E) (h : B → Computation C E) :
    chain (chain r k) h = chain r (fun a => chain (k a) h) := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- A continuation can use equality to the exact successful generated return. -/
def bindWith {A B E : Type} (r : Computation A E)
    (k : ∀ a, r = ok (.Ok a) → Computation B E) : Computation B E :=
  match r with
  | .ok (.Ok a) => k a rfl
  | .ok (.Err e) => ok (.Err e)
  | .fail e => fail e
  | .div => div

theorem bindWith_eq_chain {A B E : Type} (r : Computation A E)
    (k : ∀ a, r = ok (.Ok a) → Computation B E) (next : A → Computation B E)
    (agrees : ∀ a h, k a h = next a) : bindWith r k = chain r next := by
  cases r with
  | ok inner => cases inner with
    | Ok a => exact agrees a rfl
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

/-- Refine an actual successful return by a proved predicate on that return. -/
def certify {A E : Type} (P : A → Prop) (r : Computation A E)
    (sound : ∀ a, r = ok (.Ok a) → P a) : Computation {a // P a} E :=
  bindWith r (fun a h => ok (.Ok ⟨a, sound a h⟩))

/-- Erasing the proof recovers every generated branch, including its error. -/
theorem certify_erases {A E : Type} (P : A → Prop) (r : Computation A E)
    (sound : ∀ a, r = ok (.Ok a) → P a) :
    chain (certify P r sound) (fun a => ok (.Ok a.val)) = r := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem certify_success {A E : Type} (P : A → Prop) (r : Computation A E)
    (sound : ∀ a, r = ok (.Ok a) → P a) (a : {a // P a}) :
    certify P r sound = ok (.Ok a) ↔ r = ok (.Ok a.val) := by
  cases r with
  | ok inner => cases inner with
    | Ok v => simp [certify, bindWith, Subtype.ext_iff]
    | Err _ => simp [certify, bindWith]
  | fail _ => simp [certify, bindWith]
  | div => simp [certify, bindWith]

/-- A proof-dependent continuation erases to its ordinary generated step. -/
theorem chain_certify {A B E : Type} (P : A → Prop) (r : Computation A E)
    (sound : ∀ a, r = ok (.Ok a) → P a)
    (k : {a // P a} → Computation B E) (next : A → Computation B E)
    (agrees : ∀ a, k a = next a.val) :
    chain (certify P r sound) k = chain r next := by
  cases r with
  | ok inner => cases inner with
    | Ok a => exact agrees ⟨a, sound a rfl⟩
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

/-- Attach actual evidence to the successful return, preserving all effects. -/
def certifyType {A E : Type} (P : A → Type) (r : Computation A E)
    (witness : ∀ a, r = ok (.Ok a) → P a) : Computation (Sigma P) E :=
  bindWith r (fun a h => ok (.Ok ⟨a, witness a h⟩))

theorem certifyType_erases {A E : Type} (P : A → Type) (r : Computation A E)
    (witness : ∀ a, r = ok (.Ok a) → P a) :
    chain (certifyType P r witness) (fun a => ok (.Ok a.fst)) = r := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem certifyType_return {A E : Type} (P : A → Type) (a : A)
    (witness : ∀ b, (ok (.Ok a) : Computation A E) = ok (.Ok b) → P b) :
    certifyType P (ok (.Ok a)) witness = ok (.Ok ⟨a, witness a rfl⟩) := rfl

theorem certifyType_of_return {A E : Type} (P : A → Type) (r : Computation A E)
    (witness : ∀ a, r = ok (.Ok a) → P a) (a : A) (returned : r = ok (.Ok a)) :
    certifyType P r witness = ok (.Ok ⟨a, witness a returned⟩) := by
  subst r
  rfl

/-- Evidence may affect proof construction while the underlying step stays exact. -/
theorem chain_certifyType {A B E : Type} (P : A → Type) (r : Computation A E)
    (witness : ∀ a, r = ok (.Ok a) → P a)
    (k : Sigma P → Computation B E) (next : A → Computation B E)
    (agrees : ∀ a, k a = next a.fst) :
    chain (certifyType P r witness) k = chain r next := by
  cases r with
  | ok inner => cases inner with
    | Ok a => exact agrees ⟨a, witness a rfl⟩
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

/-- Success inversion retains the precise intermediate result and both steps. -/
theorem chain_success {A B E : Type} (r : Computation A E)
    (k : A → Computation B E) (b : B) :
    chain r k = ok (.Ok b) ↔ ∃ a, r = ok (.Ok a) ∧ k a = ok (.Ok b) := by
  cases r with
  | ok inner => cases inner <;> simp [chain]
  | fail _ => simp [chain]
  | div => simp [chain]

/-- Map only the Rust error; the outer effect is unchanged. -/
def mapError {A E F : Type} (f : E → F) (r : Computation A E) : Computation A F :=
  match r with
  | .ok (.Ok a) => ok (.Ok a)
  | .ok (.Err e) => ok (.Err (f e))
  | .fail e => fail e
  | .div => div

theorem mapError_success {A E F : Type} (f : E → F) (r : Computation A E) (a : A) :
    mapError f r = ok (.Ok a) ↔ r = ok (.Ok a) := by
  cases r with
  | ok inner => cases inner <;> simp [mapError]
  | fail _ => simp [mapError]
  | div => simp [mapError]

/-- Error labelling commutes with generated Rust sequencing. -/
theorem mapError_chain {A B E F : Type} (f : E → F) (r : Computation A E)
    (k : A → Computation B E) :
    mapError f (chain r k) = chain (mapError f r) (fun a => mapError f (k a)) := by
  cases r with
  | ok inner => cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

theorem refusal_is_normal {A E : Type} (e : E) :
    WP.spec (ok (.Err e) : Computation A E) (fun r => r = .Err e) := rfl

theorem refusal_ne_outer_failure {A E : Type} (e : E) (f : Error) :
    (ok (.Err e) : Computation A E) ≠ fail f := by intro h; cases h

theorem refusal_ne_divergence {A E : Type} (e : E) :
    (ok (.Err e) : Computation A E) ≠ div := by intro h; cases h

end MinervaExtract.ResultModel.Dependent

/-- info: 'MinervaExtract.ResultModel.Dependent.chain_eq_bind' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.chain_eq_bind

/-- info: 'MinervaExtract.ResultModel.Dependent.extend_unit' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extend_unit

/-- info: 'MinervaExtract.ResultModel.Dependent.extend_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extend_agrees

/-- info: 'MinervaExtract.ResultModel.Dependent.extend_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extend_comp

/-- info: 'MinervaExtract.ResultModel.Dependent.extend_unique' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extend_unique

/-- info: 'MinervaExtract.ResultModel.Dependent.chain_assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.chain_assoc

/-- info: 'MinervaExtract.ResultModel.Dependent.bindWith_eq_chain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.bindWith_eq_chain

/-- info: 'MinervaExtract.ResultModel.Dependent.certify_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.certify_erases

/-- info: 'MinervaExtract.ResultModel.Dependent.certify_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.certify_success

/-- info: 'MinervaExtract.ResultModel.Dependent.chain_certify' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.chain_certify

/-- info: 'MinervaExtract.ResultModel.Dependent.chain_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.chain_success

/-- info: 'MinervaExtract.ResultModel.Dependent.mapError_success' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.mapError_success

/-- info: 'MinervaExtract.ResultModel.Dependent.mapError_chain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.mapError_chain

/-- info: 'MinervaExtract.ResultModel.Dependent.refusal_is_normal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.refusal_is_normal

/-- info: 'MinervaExtract.ResultModel.Dependent.refusal_ne_outer_failure' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.refusal_ne_outer_failure

/-- info: 'MinervaExtract.ResultModel.Dependent.refusal_ne_divergence' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.refusal_ne_divergence

/-- info: 'MinervaExtract.ResultModel.Dependent.extendTail_unit' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extendTail_unit

/-- info: 'MinervaExtract.ResultModel.Dependent.extendTail_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extendTail_comp

/-- info: 'MinervaExtract.ResultModel.Dependent.extendTail_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extendTail_agrees

/-- info: 'MinervaExtract.ResultModel.Dependent.extendTail_reindex' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.extendTail_reindex

/-- info: 'MinervaExtract.ResultModel.Dependent.certifyType_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.certifyType_erases

/-- info: 'MinervaExtract.ResultModel.Dependent.certifyType_return' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.certifyType_return

/-- info: 'MinervaExtract.ResultModel.Dependent.certifyType_of_return' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.certifyType_of_return

/-- info: 'MinervaExtract.ResultModel.Dependent.chain_certifyType' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.Dependent.chain_certifyType
