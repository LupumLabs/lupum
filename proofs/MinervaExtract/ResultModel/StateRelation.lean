import ResultModel.StateDependent

/-!
# Relations on actual returned values and worlds

Both Rust branches carry their returned state. Outer failure and divergence
cannot establish this returning relation. Native realization is a separate premise.
-/

namespace MinervaExtract.ResultModel.State

open Aeneas Aeneas.Std Result

/-- Success and refusal have independent postconditions over their actual states. -/
inductive ReturnedRel {A₁ A₂ E₁ E₂ S₁ S₂ : Type}
    (success : A₁ → S₁ → A₂ → S₂ → Prop)
    (refusal : E₁ → S₁ → E₂ → S₂ → Prop) :
    Computation A₁ E₁ S₁ → Computation A₂ E₂ S₂ → Prop
  | success {a₁ s₁ a₂ s₂} (post : success a₁ s₁ a₂ s₂) :
      ReturnedRel success refusal (ok (.Ok a₁, s₁)) (ok (.Ok a₂, s₂))
  | refusal {e₁ s₁ e₂ s₂} (post : refusal e₁ s₁ e₂ s₂) :
      ReturnedRel success refusal (ok (.Err e₁, s₁)) (ok (.Err e₂, s₂))

namespace ReturnedRel

instance decidable {A₁ A₂ E₁ E₂ S₁ S₂ : Type}
    {P : A₁ → S₁ → A₂ → S₂ → Prop} {D : E₁ → S₁ → E₂ → S₂ → Prop}
    [∀ a₁ s₁ a₂ s₂, Decidable (P a₁ s₁ a₂ s₂)]
    [∀ e₁ s₁ e₂ s₂, Decidable (D e₁ s₁ e₂ s₂)]
    (r₁ : Computation A₁ E₁ S₁) (r₂ : Computation A₂ E₂ S₂) :
    Decidable (ReturnedRel P D r₁ r₂) := by
  cases r₁ with
  | ok p₁ =>
      rcases p₁ with ⟨v₁, s₁⟩
      cases r₂ with
      | ok p₂ =>
          rcases p₂ with ⟨v₂, s₂⟩
          cases v₁ <;> cases v₂
          · exact decidable_of_iff _ ⟨ReturnedRel.success, fun h => by cases h; assumption⟩
          · exact isFalse (fun h => by cases h)
          · exact isFalse (fun h => by cases h)
          · exact decidable_of_iff _ ⟨ReturnedRel.refusal, fun h => by cases h; assumption⟩
      | fail _ => exact isFalse (fun h => by cases h)
      | div => exact isFalse (fun h => by cases h)
  | fail _ => exact isFalse (fun h => by cases h)
  | div => exact isFalse (fun h => by cases h)

theorem returns {A₁ A₂ E₁ E₂ S₁ S₂ : Type}
    {P : A₁ → S₁ → A₂ → S₂ → Prop} {D : E₁ → S₁ → E₂ → S₂ → Prop}
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    (related : ReturnedRel P D r₁ r₂) :
    (∃ v₁ s₁, r₁ = ok (v₁, s₁)) ∧ (∃ v₂ s₂, r₂ = ok (v₂, s₂)) := by
  cases related <;> exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩

theorem mono {A₁ A₂ E₁ E₂ S₁ S₂ : Type}
    {P Q : A₁ → S₁ → A₂ → S₂ → Prop} {D F : E₁ → S₁ → E₂ → S₂ → Prop}
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    (related : ReturnedRel P D r₁ r₂)
    (success : ∀ a₁ s₁ a₂ s₂, P a₁ s₁ a₂ s₂ → Q a₁ s₁ a₂ s₂)
    (refusal : ∀ e₁ s₁ e₂ s₂, D e₁ s₁ e₂ s₂ → F e₁ s₁ e₂ s₂) :
    ReturnedRel Q F r₁ r₂ := by
  cases related with
  | success post => exact .success (success _ _ _ _ post)
  | refusal post => exact .refusal (refusal _ _ _ _ post)

theorem trans {A₁ A₂ A₃ E₁ E₂ E₃ S₁ S₂ S₃ : Type}
    {P₁₂ : A₁ → S₁ → A₂ → S₂ → Prop} {P₂₃ : A₂ → S₂ → A₃ → S₃ → Prop}
    {P₁₃ : A₁ → S₁ → A₃ → S₃ → Prop}
    {D₁₂ : E₁ → S₁ → E₂ → S₂ → Prop} {D₂₃ : E₂ → S₂ → E₃ → S₃ → Prop}
    {D₁₃ : E₁ → S₁ → E₃ → S₃ → Prop}
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    {r₃ : Computation A₃ E₃ S₃}
    (left : ReturnedRel P₁₂ D₁₂ r₁ r₂) (right : ReturnedRel P₂₃ D₂₃ r₂ r₃)
    (success : ∀ a₁ s₁ a₂ s₂ a₃ s₃,
      P₁₂ a₁ s₁ a₂ s₂ → P₂₃ a₂ s₂ a₃ s₃ → P₁₃ a₁ s₁ a₃ s₃)
    (refusal : ∀ e₁ s₁ e₂ s₂ e₃ s₃,
      D₁₂ e₁ s₁ e₂ s₂ → D₂₃ e₂ s₂ e₃ s₃ → D₁₃ e₁ s₁ e₃ s₃) :
    ReturnedRel P₁₃ D₁₃ r₁ r₃ := by
  cases left with
  | success post₁ =>
      cases right with
      | success post₂ => exact .success (success _ _ _ _ _ _ post₁ post₂)
  | refusal post₁ =>
      cases right with
      | refusal post₂ => exact .refusal (refusal _ _ _ _ _ _ post₁ post₂)

/-- The head's postcondition establishes the selected tails' relation at their returned worlds. -/
theorem chain {A₁ A₂ B₁ B₂ E₁ E₂ S₁ S₂ : Type}
    {P : A₁ → S₁ → A₂ → S₂ → Prop} {Q : B₁ → S₁ → B₂ → S₂ → Prop}
    {D : E₁ → S₁ → E₂ → S₂ → Prop}
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    (k₁ : A₁ → S₁ → Computation B₁ E₁ S₁)
    (k₂ : A₂ → S₂ → Computation B₂ E₂ S₂)
    (head : ReturnedRel P D r₁ r₂)
    (tail : ∀ a₁ s₁ a₂ s₂, P a₁ s₁ a₂ s₂ →
      ReturnedRel Q D (k₁ a₁ s₁) (k₂ a₂ s₂)) :
    ReturnedRel Q D (State.chain r₁ k₁) (State.chain r₂ k₂) := by
  cases head with
  | success post => simpa only [chain_return] using tail _ _ _ _ post
  | refusal post => exact .refusal post

theorem mapValue {A₁ A₂ B₁ B₂ E₁ E₂ S₁ S₂ : Type}
    {P : A₁ → S₁ → A₂ → S₂ → Prop} {Q : B₁ → S₁ → B₂ → S₂ → Prop}
    {D : E₁ → S₁ → E₂ → S₂ → Prop}
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) (related : ReturnedRel P D r₁ r₂)
    (preserves : ∀ a₁ s₁ a₂ s₂, P a₁ s₁ a₂ s₂ → Q (f₁ a₁) s₁ (f₂ a₂) s₂) :
    ReturnedRel Q D (State.mapValue f₁ r₁) (State.mapValue f₂ r₂) :=
  related.chain _ _ (fun _ _ _ _ post => .success (preserves _ _ _ _ post))

theorem extendTail {A₁ A₂ E₁ E₂ S₁ S₂ : Type}
    {T₁ : Computation A₁ E₁ S₁ → Type} {T₂ : Computation A₂ E₂ S₂ → Type}
    {B₁ : ∀ r, T₁ r → Type} {B₂ : ∀ r, T₂ r → Type}
    {P : A₁ → S₁ → A₂ → S₂ → Prop} {D : E₁ → S₁ → E₂ → S₂ → Prop}
    (Q : ∀ r₁ t₁ r₂ t₂, B₁ r₁ t₁ → S₁ → B₂ r₂ t₂ → S₂ → Prop)
    (k₁ : ∀ a s (t : T₁ (ok (.Ok a, s))), Computation (B₁ (ok (.Ok a, s)) t) E₁ S₁)
    (k₂ : ∀ a s (t : T₂ (ok (.Ok a, s))), Computation (B₂ (ok (.Ok a, s)) t) E₂ S₂)
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    (head : ReturnedRel P D r₁ r₂)
    (tail : ∀ a₁ s₁ a₂ s₂ t₁ t₂, P a₁ s₁ a₂ s₂ →
      ReturnedRel (Q (ok (.Ok a₁, s₁)) t₁ (ok (.Ok a₂, s₂)) t₂) D
        (k₁ a₁ s₁ t₁) (k₂ a₂ s₂ t₂))
    (t₁ : T₁ r₁) (t₂ : T₂ r₂) :
    ReturnedRel (Q r₁ t₁ r₂ t₂) D
      (State.extendTail k₁ r₁ t₁) (State.extendTail k₂ r₂ t₂) := by
  cases head with
  | success post => exact tail _ _ _ _ t₁ t₂ post
  | refusal post => exact .refusal post

end ReturnedRel

/-- Recovery receives the refusal's returned state, including any charged attempt. -/
def handle {A B E F S : Type} (r : Computation A E S)
    (success : A → S → Computation B F S) (refusal : E → S → Computation B F S) :
    Computation B F S :=
  match r with
  | .ok (.Ok a, s) => success a s
  | .ok (.Err e, s) => refusal e s
  | .fail e => fail e
  | .div => div

theorem handle_chain {A B E S : Type} (r : Computation A E S)
    (k : A → S → Computation B E S) :
    handle r k (fun e s => ok (.Err e, s)) = chain r k := by
  cases r with
  | ok p => rcases p with ⟨v, s⟩; cases v with
    | Ok a => exact (chain_return a s k).symm
    | Err _ => rfl
  | fail _ => rfl
  | div => rfl

theorem ReturnedRel.handle {A₁ A₂ B₁ B₂ E₁ E₂ F₁ F₂ S₁ S₂ : Type}
    {P : A₁ → S₁ → A₂ → S₂ → Prop} {D : E₁ → S₁ → E₂ → S₂ → Prop}
    {Q : B₁ → S₁ → B₂ → S₂ → Prop} {R : F₁ → S₁ → F₂ → S₂ → Prop}
    {r₁ : Computation A₁ E₁ S₁} {r₂ : Computation A₂ E₂ S₂}
    (k₁ : A₁ → S₁ → Computation B₁ F₁ S₁) (h₁ : E₁ → S₁ → Computation B₁ F₁ S₁)
    (k₂ : A₂ → S₂ → Computation B₂ F₂ S₂) (h₂ : E₂ → S₂ → Computation B₂ F₂ S₂)
    (head : ReturnedRel P D r₁ r₂)
    (success : ∀ a₁ s₁ a₂ s₂, P a₁ s₁ a₂ s₂ → ReturnedRel Q R (k₁ a₁ s₁) (k₂ a₂ s₂))
    (refusal : ∀ e₁ s₁ e₂ s₂, D e₁ s₁ e₂ s₂ → ReturnedRel Q R (h₁ e₁ s₁) (h₂ e₂ s₂)) :
    ReturnedRel Q R (handle r₁ k₁ h₁) (handle r₂ k₂ h₂) := by
  cases head with
  | success post => exact success _ _ _ _ post
  | refusal post => exact refusal _ _ _ _ post

end MinervaExtract.ResultModel.State

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.decidable' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.decidable

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.returns' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.returns

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.mono

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.trans

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.chain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.chain

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.mapValue' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.mapValue

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.extendTail' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.extendTail

/-- info: 'MinervaExtract.ResultModel.State.handle' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.handle

/-- info: 'MinervaExtract.ResultModel.State.handle_chain' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.handle_chain

/-- info: 'MinervaExtract.ResultModel.State.ReturnedRel.handle' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.ReturnedRel.handle
