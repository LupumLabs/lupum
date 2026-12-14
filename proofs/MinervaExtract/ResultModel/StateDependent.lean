import ResultModel.State

/-!
# Dependent continuations over the actual mutable-state return

Both the tail and result type may depend on the complete preceding return.
The equations use the pinned Aeneas/Rust carriers, not native future evidence.
-/

namespace MinervaExtract.ResultModel.State

open Aeneas Aeneas.Std Result

/-- Only a successful return supplies a value and state to the dependent continuation. -/
def extendTail {A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S) :
    ∀ r (t : T r), Computation (B r t) E S
  | .ok (.Ok a, s), t => k a s t
  | .ok (.Err e, s), _ => ok (.Err e, s)
  | .fail e, _ => fail e
  | .div, _ => div

theorem extendTail_unit {A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (a : A) (s : S) (t : T (ok (.Ok a, s))) :
    extendTail k (ok (.Ok a, s)) t = k a s t := rfl

theorem extendTail_refusal {A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (e : E) (s : S) (t : T (ok (.Err e, s))) :
    extendTail k (ok (.Err e, s)) t = ok (.Err e, s) := rfl

theorem extendTail_fail {A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (e : Error) (t : T (fail e)) : extendTail k (fail e) t = fail e := rfl

theorem extendTail_div {A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (t : T div) : extendTail k div t = div := rfl

theorem extendTail_agrees {A D E S : Type} {B : D → Type}
    (k : A → S → ∀ d, Computation (B d) E S) (r : Computation A E S) (d : D) :
    extendTail (T := fun _ => D) (B := fun _ d => B d) k r d =
      chain r (fun a s => k a s d) := by
  cases r with
  | ok p => rcases p with ⟨inner, s⟩; cases inner with
    | Ok a => exact (restore_normalize (k a s d)).symm
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

/-- The existing chain unit supplies the actual dependent-fibre comparison. -/
def stageTail {I A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (g : I → S → Computation A E S)
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (i : I) (s : S) :
    ∀ t : T (chain (ok (.Ok i, s)) g), Computation (B (chain (ok (.Ok i, s)) g) t) E S :=
  (chain_return i s g).symm ▸ extendTail k (g i s)

theorem stageTail_eq {I A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (g : I → S → Computation A E S)
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (i : I) (s : S) : stageTail g k i s = extendTail k (chain (ok (.Ok i, s)) g) := by
  have transport (x y : Computation A E S) (same : x = y) :
      (same.symm ▸ extendTail k y) = extendTail k x := by
    cases same
    rfl
  exact transport _ _ (chain_return i s g)

/-- The intermediate state is the one returned by g at the first success. -/
theorem extendTail_comp {I A E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (g : I → S → Computation A E S)
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (r : Computation I E S) (t : T (chain r g)) :
    extendTail k (chain r g) t =
      extendTail (T := fun q => T (chain q g)) (B := fun q t => B (chain q g) t)
        (stageTail g k) r t := by
  cases r with
  | ok p => rcases p with ⟨inner, s⟩; cases inner with
    | Ok i => exact congrFun (stageTail_eq g k i s).symm t
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

theorem extendTail_reindex {A E S : Type} {T D : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (σ : ∀ r, D r → T r)
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (r : Computation A E S) (d : D r) :
    extendTail (T := D) (B := fun q d => B q (σ q d))
      (fun a s d => k a s (σ (ok (.Ok a, s)) d)) r d =
      extendTail k r (σ r d) := by
  cases r with
  | ok p => rcases p with ⟨inner, s⟩; cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- Mapping the payload retains the exact state on both Rust branches. -/
def mapValue {A B E S : Type} (f : A → B) (r : Computation A E S) : Computation B E S :=
  chain r (fun a s => ok (.Ok (f a), s))

theorem mapValue_comp {A B V E S : Type} (f : A → B) (g : B → V)
    (r : Computation A E S) :
    mapValue g (mapValue f r) = mapValue (g ∘ f) r := by
  cases r with
  | ok p => rcases p with ⟨inner, s⟩; cases inner <;> rfl
  | fail _ => rfl
  | div => rfl

/-- The pointwise observation equation lifts without changing any returned branch or state. -/
theorem mapValue_observation {A B V E S : Type} (cast : A → B)
    (source : A → V) (target : B → V)
    (commutes : ∀ a, target (cast a) = source a) (r : Computation A E S) :
    mapValue target (mapValue cast r) = mapValue source r := by
  cases r with
  | ok p => rcases p with ⟨inner, s⟩; cases inner with
    | Ok a => exact congrArg (fun v : V => (ok (.Ok v, s) : Computation V E S)) (commutes a)
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

theorem mapValue_success {A B E S : Type} (f : A → B) (r : Computation A E S)
    (b : B) (s : S) :
    mapValue f r = ok (.Ok b, s) ↔ ∃ a, r = ok (.Ok a, s) ∧ f a = b := by
  rw [mapValue, chain_success]
  simp only [Result.ok.injEq, Prod.mk.injEq, core.result.Result.Ok.injEq]
  constructor
  · rintro ⟨a, state, returned, same, rfl⟩
    exact ⟨a, returned, same⟩
  · rintro ⟨a, returned, same⟩
    exact ⟨a, s, returned, same, rfl⟩

theorem mapValue_refusal {A B E S : Type} (f : A → B) (r : Computation A E S)
    (e : E) (s : S) : mapValue f r = ok (.Err e, s) ↔ r = ok (.Err e, s) := by
  cases r with
  | ok p => rcases p with ⟨inner, state⟩; cases inner <;>
      simp [mapValue, chain, normalize, Dependent.chain, restore]
  | fail _ => simp [mapValue, chain, normalize, Dependent.chain, restore]
  | div => simp [mapValue, chain, normalize, Dependent.chain, restore]

/-- Erasure must agree with the actual ordinary step at every successful fibre. -/
theorem extendTail_erases {A V E S : Type} {T : Computation A E S → Type}
    {B : (r : Computation A E S) → T r → Type}
    (k : ∀ a s (t : T (ok (.Ok a, s))), Computation (B (ok (.Ok a, s)) t) E S)
    (erase : ∀ r t, B r t → V) (next : A → S → Computation V E S)
    (agrees : ∀ a s t, mapValue (erase (ok (.Ok a, s)) t) (k a s t) = next a s)
    (r : Computation A E S) (t : T r) :
    mapValue (erase r t) (extendTail k r t) = chain r next := by
  cases r with
  | ok p => rcases p with ⟨inner, s⟩; cases inner with
    | Ok a => exact (agrees a s t).trans (chain_return a s next).symm
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

end MinervaExtract.ResultModel.State

/-- info: 'MinervaExtract.ResultModel.State.extendTail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail

/-- info: 'MinervaExtract.ResultModel.State.extendTail_unit' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_unit

/-- info: 'MinervaExtract.ResultModel.State.extendTail_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_refusal

/-- info: 'MinervaExtract.ResultModel.State.extendTail_fail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_fail

/-- info: 'MinervaExtract.ResultModel.State.extendTail_div' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_div

/-- info: 'MinervaExtract.ResultModel.State.extendTail_agrees' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_agrees

/-- info: 'MinervaExtract.ResultModel.State.stageTail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.stageTail

/-- info: 'MinervaExtract.ResultModel.State.stageTail_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.stageTail_eq

/-- info: 'MinervaExtract.ResultModel.State.extendTail_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_comp

/-- info: 'MinervaExtract.ResultModel.State.extendTail_reindex' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_reindex

/-- info: 'MinervaExtract.ResultModel.State.mapValue' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.mapValue

/-- info: 'MinervaExtract.ResultModel.State.mapValue_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.mapValue_comp

/-- info: 'MinervaExtract.ResultModel.State.mapValue_observation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.mapValue_observation

/-- info: 'MinervaExtract.ResultModel.State.mapValue_success' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.mapValue_success

/-- info: 'MinervaExtract.ResultModel.State.mapValue_refusal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.mapValue_refusal

/-- info: 'MinervaExtract.ResultModel.State.extendTail_erases' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.extendTail_erases
