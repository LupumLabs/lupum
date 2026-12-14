import ResultModel.StateRelation

/-!
# Exact response matching for finite demand interfaces

The depth bounds primitive calls, including denial handlers. Primitive return,
native ownership, and the cost of checking remain separate contracts.
-/

namespace MinervaExtract.ResultModel.State.FiniteDemand

open Aeneas Aeneas.Std Result

/-- Each actual response selects a strictly shallower interface. -/
inductive Interface (Request Reply Refusal : Type) : Nat → Type
  | done {n} : Interface Request Reply Refusal n
  | request {n} (action : Request)
      (success : Reply → Interface Request Reply Refusal n)
      (refusal : Refusal → Interface Request Reply Refusal n) :
      Interface Request Reply Refusal (n + 1)

/-- Clients can inspect replies only through the interface's declared branches. -/
inductive Client {Request Reply Refusal : Type} (A : Type) :
    {n : Nat} → Interface Request Reply Refusal n → Type
  | done {n} (value : A) : Client A (.done (n := n))
  | refuse {n} (error : Refusal) : Client A (.done (n := n))
  | request {n action success refusal}
      (onSuccess : ∀ reply, Client A (success reply))
      (onRefusal : ∀ error, Client A (refusal error)) :
      Client A (.request (n := n) action success refusal)

variable {Request Reply Refusal A B S Observation : Type}

def run (step : Request → S → Computation Reply Refusal S) :
    {n : Nat} → {i : Interface Request Reply Refusal n} → Client A i → S → Computation A Refusal S
  | _, _, .done a, s => ok (.Ok a, s)
  | _, _, .refuse error, s => ok (.Err error, s)
  | _, .request action _ _, .request yes no, s =>
      handle (step action s) (fun reply next => run step (yes reply) next)
        (fun error next => run step (no error) next)

/-- Protected observations and downstream demands hold at every declared endpoint. -/
def Supports (step : Request → S → Computation Reply Refusal S)
    (valid : S → Prop) (observe : S → Observation) (Q : S → S → Prop) :
    {n : Nat} → Interface Request Reply Refusal n → S → S → Prop
  | _, i, s₁, s₂ => valid s₁ ∧ valid s₂ ∧ observe s₁ = observe s₂ ∧
      match i with
      | .done => Q s₁ s₂
      | .request action yes no =>
          ReturnedRel
            (fun reply₁ next₁ reply₂ next₂ => reply₁ = reply₂ ∧
              Supports step valid observe Q (yes reply₁) next₁ next₂)
            (fun error₁ next₁ error₂ next₂ => error₁ = error₂ ∧
              Supports step valid observe Q (no error₁) next₁ next₂)
            (step action s₁) (step action s₂)

instance supportsDecidable [DecidableEq Reply] [DecidableEq Refusal] [DecidableEq Observation]
    (step : Request → S → Computation Reply Refusal S)
    (valid : S → Prop) [DecidablePred valid] (observe : S → Observation)
    (Q : S → S → Prop) [∀ s₁ s₂, Decidable (Q s₁ s₂)] :
    {n : Nat} → (i : Interface Request Reply Refusal n) →
      (s₁ s₂ : S) → Decidable (Supports step valid observe Q i s₁ s₂)
  | _, .done, _, _ => by unfold Supports; infer_instance
  | _, .request _ yes no, _, _ => by
      haveI (r : Reply) (s₁ s₂ : S) := supportsDecidable step valid observe Q (yes r) s₁ s₂
      haveI (e : Refusal) (s₁ s₂ : S) := supportsDecidable step valid observe Q (no e) s₁ s₂
      unfold Supports
      infer_instance

def check [DecidableEq Reply] [DecidableEq Refusal] [DecidableEq Observation]
    (step : Request → S → Computation Reply Refusal S)
    (valid : S → Prop) [DecidablePred valid] (observe : S → Observation)
    (Q : S → S → Prop) [∀ s₁ s₂, Decidable (Q s₁ s₂)]
    {n : Nat} (i : Interface Request Reply Refusal n) (s₁ s₂ : S) : Bool :=
  decide (Supports step valid observe Q i s₁ s₂)

/-- Related immutable captures must produce related values on every response-selected branch. -/
inductive Compatible (R : A → B → Prop) :
    {n : Nat} → {i : Interface Request Reply Refusal n} → Client A i → Client B i → Prop
  | done {n a b} (related : R a b) : Compatible R (.done (n := n) a) (.done b)
  | refuse {n error} : Compatible R (.refuse (n := n) error) (.refuse error)
  | request {n : Nat} {action : Request}
      {yes : Reply → Interface Request Reply Refusal n}
      {no : Refusal → Interface Request Reply Refusal n}
      {a₁ : ∀ reply, Client A (yes reply)} {a₂ : ∀ reply, Client B (yes reply)}
      {b₁ : ∀ error, Client A (no error)} {b₂ : ∀ error, Client B (no error)}
      (success : ∀ reply, Compatible R (a₁ reply) (a₂ reply))
      (refusal : ∀ error, Compatible R (b₁ error) (b₂ error)) :
      Compatible R (.request (n := n) (action := action) a₁ b₁) (.request a₂ b₂)

theorem Supports.sound {step : Request → S → Computation Reply Refusal S}
    {valid : S → Prop} {observe : S → Observation} {Q : S → S → Prop}
    {R : A → B → Prop} {n : Nat} {i : Interface Request Reply Refusal n}
    {c₁ : Client A i} {c₂ : Client B i} (clients : Compatible R c₁ c₂)
    {s₁ s₂ : S} (worlds : Supports step valid observe Q i s₁ s₂) :
    ReturnedRel (fun a next₁ b next₂ => R a b ∧ valid next₁ ∧ valid next₂ ∧
      observe next₁ = observe next₂ ∧ Q next₁ next₂)
      (fun e₁ next₁ e₂ next₂ => e₁ = e₂ ∧ valid next₁ ∧ valid next₂ ∧
        observe next₁ = observe next₂ ∧ Q next₁ next₂)
      (run step c₁ s₁) (run step c₂ s₂) := by
  induction clients generalizing s₁ s₂ with
  | done related => exact .success ⟨related, worlds⟩
  | refuse => exact .refusal ⟨rfl, worlds⟩
  | request yes no ihYes ihNo =>
      apply worlds.2.2.2.handle
      · rintro reply₁ next₁ reply₂ next₂ ⟨rfl, related⟩
        exact ihYes _ related
      · rintro error₁ next₁ error₂ next₂ ⟨rfl, related⟩
        exact ihNo _ related

theorem check_sound [DecidableEq Reply] [DecidableEq Refusal] [DecidableEq Observation]
    {step : Request → S → Computation Reply Refusal S}
    {valid : S → Prop} [DecidablePred valid] {observe : S → Observation}
    {Q : S → S → Prop} [∀ s₁ s₂, Decidable (Q s₁ s₂)]
    {R : A → B → Prop} {n : Nat} {i : Interface Request Reply Refusal n}
    {c₁ : Client A i} {c₂ : Client B i} (clients : Compatible R c₁ c₂)
    {s₁ s₂ : S} (accepted : check step valid observe Q i s₁ s₂ = true) :
    ReturnedRel (fun a next₁ b next₂ => R a b ∧ valid next₁ ∧ valid next₂ ∧
      observe next₁ = observe next₂ ∧ Q next₁ next₂)
      (fun e₁ next₁ e₂ next₂ => e₁ = e₂ ∧ valid next₁ ∧ valid next₂ ∧
        observe next₁ = observe next₂ ∧ Q next₁ next₂)
      (run step c₁ s₁) (run step c₂ s₂) :=
  Supports.sound clients (of_decide_eq_true accepted)

theorem Supports.trans {step : Request → S → Computation Reply Refusal S}
    {valid : S → Prop} {observe : S → Observation} {Q : S → S → Prop}
    (post : ∀ s₁ s₂ s₃, Q s₁ s₂ → Q s₂ s₃ → Q s₁ s₃)
    {n : Nat} (i : Interface Request Reply Refusal n) {s₁ s₂ s₃ : S}
    (left : Supports step valid observe Q i s₁ s₂)
    (right : Supports step valid observe Q i s₂ s₃) :
    Supports step valid observe Q i s₁ s₃ := by
  induction i generalizing s₁ s₂ s₃ with
  | done => exact ⟨left.1, right.2.1, left.2.2.1.trans right.2.2.1,
      post _ _ _ left.2.2.2 right.2.2.2⟩
  | request action yes no ihYes ihNo =>
      refine ⟨left.1, right.2.1, left.2.2.1.trans right.2.2.1, ?_⟩
      apply left.2.2.2.trans right.2.2.2
      · rintro _ _ _ _ _ _ ⟨rfl, first⟩ ⟨rfl, second⟩
        exact ⟨rfl, ihYes _ first second⟩
      · rintro _ _ _ _ _ _ ⟨rfl, first⟩ ⟨rfl, second⟩
        exact ⟨rfl, ihNo _ first second⟩

/-- Reflexivity requires returning, validity-preserving primitives on the admitted domain. -/
theorem Supports.refl {step : Request → S → Computation Reply Refusal S}
    {valid : S → Prop} {observe : S → Observation} {Q : S → S → Prop}
    (primitive : ∀ action s, valid s →
      ∃ reply next, step action s = ok (reply, next) ∧ valid next)
    (post : ∀ s, valid s → Q s s)
    {n : Nat} (i : Interface Request Reply Refusal n) {s : S} (wf : valid s) :
    Supports step valid observe Q i s s := by
  induction i generalizing s with
  | done => exact ⟨wf, wf, rfl, post s wf⟩
  | request action yes no ihYes ihNo =>
      refine ⟨wf, wf, rfl, ?_⟩
      obtain ⟨reply, next, returned, nextWf⟩ := primitive action s wf
      rw [returned]
      cases reply with
      | Ok value => exact .success ⟨rfl, ihYes value nextWf⟩
      | Err error => exact .refusal ⟨rfl, ihNo error nextWf⟩

/-- The same actual producer value indexes both tail results. -/
inductive RetainedRel {A : Type} {B₁ B₂ : A → Type}
    (R : ∀ a, B₁ a → B₂ a → Prop) : Sigma B₁ → Sigma B₂ → Prop
  | intro {a b₁ b₂} (related : R a b₁ b₂) : RetainedRel R ⟨a, b₁⟩ ⟨a, b₂⟩

/-- This retains logical payloads; native owners and stopped residuals require their own realization. -/
theorem chain_dependent {B₁ B₂ : A → Type}
    {step : Request → S → Computation Reply Refusal S}
    {valid : S → Prop} {observe : S → Observation} {Q : S → S → Prop}
    {R : ∀ a, B₁ a → B₂ a → Prop} {D : Refusal → S → Refusal → S → Prop}
    {n : Nat} (demand : A → Interface Request Reply Refusal n)
    (c₁ : ∀ a, Client (B₁ a) (demand a)) (c₂ : ∀ a, Client (B₂ a) (demand a))
    (clients : ∀ a, Compatible (R a) (c₁ a) (c₂ a))
    (refusalPost : ∀ error s₁ s₂, valid s₁ ∧ valid s₂ ∧ observe s₁ = observe s₂ ∧ Q s₁ s₂ →
      D error s₁ error s₂)
    {r₁ r₂ : Computation A Refusal S}
    (head : ReturnedRel (fun a₁ s₁ a₂ s₂ => a₁ = a₂ ∧
      Supports step valid observe Q (demand a₁) s₁ s₂) D r₁ r₂) :
    ReturnedRel (fun p₁ next₁ p₂ next₂ => RetainedRel R p₁ p₂ ∧
      valid next₁ ∧ valid next₂ ∧ observe next₁ = observe next₂ ∧ Q next₁ next₂) D
      (chain r₁ (fun a s => mapValue (Sigma.mk a) (run step (c₁ a) s)))
      (chain r₂ (fun a s => mapValue (Sigma.mk a) (run step (c₂ a) s))) := by
  apply head.chain
  rintro a₁ s₁ a₂ s₂ ⟨rfl, worlds⟩
  have tails := worlds.sound (clients a₁)
  have related := tails.mono (fun _ _ _ _ h => h) (by
    rintro e₁ next₁ e₂ next₂ ⟨rfl, post⟩
    exact refusalPost e₁ next₁ next₂ post)
  apply related.mapValue
  rintro b₁ next₁ b₂ next₂ ⟨related, post⟩
  exact ⟨.intro related, post⟩

end MinervaExtract.ResultModel.State.FiniteDemand

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Interface' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Interface

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Client' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Client

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.run' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.run

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Supports' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Supports

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.supportsDecidable' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.supportsDecidable

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.check' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.check

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Compatible' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Compatible

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Supports.sound' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Supports.sound

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.check_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.check_sound

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Supports.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Supports.trans

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Supports.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Supports.refl

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.RetainedRel' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.RetainedRel

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.chain_dependent' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.chain_dependent
