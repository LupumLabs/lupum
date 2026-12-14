import ResultModel.FiniteDemand

/-! A named grant demonstrates charged denial, dependent demands, and exact handler observations. -/

namespace MinervaExtract.ResultModel.State.FiniteDemand.Examples

open Aeneas Aeneas.Std Result

private structure Ticket where
  amount : Nat
  fee : Nat
  deriving DecidableEq

private structure World where
  work : Nat
  spent : Nat := 0
  attempts : Nat := 0
  ticket : Option Ticket := none
  providerAccepts : Bool := true
  protectedSource : Nat := 0
  deriving DecidableEq

private inductive Request
  | spend (amount : Nat)
  | ensure (amount : Nat)

private inductive Denial
  | shortage
  | absent
  | fee
  | provider
  deriving DecidableEq

private def spend (d : Nat) (w : World) : Computation Unit Denial World :=
  if d ≤ w.work then ok (.Ok (), { w with work := w.work - d, spent := w.spent + d })
  else ok (.Err .shortage, w)

private def ensure (d : Nat) (w : World) : Computation Unit Denial World :=
  if d ≤ w.work then ok (.Ok (), w)
  else match w.ticket with
  | none => ok (.Err .absent, w)
  | some t =>
      if t.fee ≤ w.work then
        let next := { w with
          work := w.work - t.fee
          spent := w.spent + t.fee
          attempts := w.attempts + 1
          ticket := none }
        if w.providerAccepts then
          let funded := { next with work := next.work + t.amount }
          if d ≤ funded.work then ok (.Ok (), funded) else ok (.Err .shortage, funded)
        else ok (.Err .provider, next)
      else ok (.Err .fee, w)

private def step : Request → World → Computation Unit Denial World
  | .spend d, w => spend d w
  | .ensure d, w => ensure d w

private def observe := World.protectedSource
private abbrev valid (_ : World) : Prop := True
private abbrev terminal (_ _ : World) : Prop := True

private def ask (action : Request) : Interface Request Unit Denial 1 :=
  .request action (fun _ => .done) (fun _ => .done)

private def outcome (action : Request) : Client Bool (ask action) :=
  .request (fun _ => .done true) (fun _ => .done false)

private theorem outcome_compatible (action : Request) :
    Compatible Eq (outcome action) (outcome action) :=
  .request (fun _ => .done rfl) (fun _ => .done rfl)

private theorem primitive_returns (action : Request) (w : World) (_ : valid w) :
    ∃ reply next, step action w = ok (reply, next) ∧ valid next := by
  cases action with
  | spend d => dsimp only [step, spend]; split <;> exact ⟨_, _, rfl, trivial⟩
  | ensure d =>
      dsimp only [step, ensure]
      split
      · exact ⟨_, _, rfl, trivial⟩
      · split
        · exact ⟨_, _, rfl, trivial⟩
        · split
          · split
            · split <;> exact ⟨_, _, rfl, trivial⟩
            · exact ⟨_, _, rfl, trivial⟩
          · exact ⟨_, _, rfl, trivial⟩

theorem exact_reflexivity {n : Nat} (i : Interface Request Unit Denial n) (w : World) :
    Supports step valid observe terminal i w w :=
  Supports.refl primitive_returns (fun _ _ => trivial) i trivial

theorem exact_transitivity {n : Nat} (i : Interface Request Unit Denial n)
    (a b c : World) (ab : Supports step valid observe terminal i a b)
    (bc : Supports step valid observe terminal i b c) :
    Supports step valid observe terminal i a c :=
  ab.trans (fun _ _ _ _ _ => trivial) i bc

theorem empty_interface_does_not_promise_work :
    check step valid observe terminal (.done : Interface Request Unit Denial 0)
        { work := 2 } { work := 0 } = true ∧
    check step valid observe terminal (ask (.spend 1)) { work := 2 } { work := 0 } = false := by decide

theorem downstream_postcondition_rejects_empty_certificate :
    check step valid observe (Supports step valid observe terminal (ask (.spend 1)))
      (.done : Interface Request Unit Denial 0) { work := 2 } { work := 0 } = false := by decide

theorem extra_work_can_change_exact_observation :
    check step valid observe terminal (ask (.spend 1)) { work := 0 } { work := 1 } = false ∧
    run step (outcome (.spend 1)) { work := 0 } = ok (.Ok false, { work := 0 }) ∧
    run step (outcome (.spend 1)) { work := 1 } =
      ok (.Ok true, { work := 0, spent := 1 }) := ⟨by decide, rfl, rfl⟩

theorem charged_denial (d : Nat) (w : World) (t : Ticket)
    (needed : ¬ d ≤ w.work) (ticket : w.ticket = some t)
    (fee : t.fee ≤ w.work) (denied : w.providerAccepts = false) :
    ensure d w = ok (.Err .provider, { w with
      work := w.work - t.fee
      spent := w.spent + t.fee
      attempts := w.attempts + 1
      ticket := none }) := by
  simp [ensure, needed, ticket, fee, denied]

private def denialHandler : Interface Request Unit Denial 2 :=
  .request (.ensure 3) (fun _ => .done) (fun _ => ask (.spend 1))

private def observeDenial : Client Bool denialHandler :=
  .request (fun _ => .done true) (fun _ => outcome (.spend 1))

theorem failure_handler_uses_charged_world :
    run step observeDenial { work := 1, ticket := some ⟨10, 1⟩, providerAccepts := false } =
      ok (.Ok false, { work := 0, spent := 1, attempts := 1, providerAccepts := false }) := rfl

theorem charged_failure_worlds_can_separate :
    check step valid observe terminal denialHandler
      { work := 1, ticket := some ⟨10, 1⟩, providerAccepts := false }
      { work := 2, ticket := some ⟨10, 1⟩, providerAccepts := false } = false := by decide

theorem checked_handler_observations (first second : World)
    (accepted : check step valid observe terminal denialHandler first second = true) :
    ReturnedRel (fun a s₁ b s₂ => a = b ∧ valid s₁ ∧ valid s₂ ∧
      observe s₁ = observe s₂ ∧ terminal s₁ s₂)
      (fun e₁ s₁ e₂ s₂ => e₁ = e₂ ∧ valid s₁ ∧ valid s₂ ∧
        observe s₁ = observe s₂ ∧ terminal s₁ s₂)
      (run step observeDenial first) (run step observeDenial second) :=
  check_sound (.request (fun _ => .done rfl) (fun _ => outcome_compatible _)) accepted

theorem changed_denial_handler_rejected :
    ¬ Compatible Eq (outcome (.spend 1))
      (.request (fun _ => .done true) (fun _ => .done true)) := by
  intro clients
  cases clients with
  | request _ refusal =>
      have branch := refusal .shortage
      cases branch with
      | done related => cases related

theorem fee_is_not_future_work :
    ensure 1 { work := 0, ticket := some ⟨10, 1⟩ } =
      ok (.Err .fee, { work := 0, ticket := some ⟨10, 1⟩ }) := rfl

private def propagate (action : Request) : Client Unit (ask action) :=
  .request (fun _ => .done ()) (fun error => .refuse error)

theorem terminal_refusal_keeps_charged_world :
    run step (propagate (.ensure 3))
        { work := 1, ticket := some ⟨10, 1⟩, providerAccepts := false } =
      ok (.Err .provider, { work := 0, spent := 1, attempts := 1, providerAccepts := false }) := rfl

theorem checked_terminal_refusal (first second : World)
    (accepted : check step valid observe terminal (ask (.ensure 3)) first second = true) :
    ReturnedRel (fun a s₁ b s₂ => a = b ∧ valid s₁ ∧ valid s₂ ∧
      observe s₁ = observe s₂ ∧ terminal s₁ s₂)
      (fun e₁ s₁ e₂ s₂ => e₁ = e₂ ∧ valid s₁ ∧ valid s₂ ∧
        observe s₁ = observe s₂ ∧ terminal s₁ s₂)
      (run step (propagate (.ensure 3)) first) (run step (propagate (.ensure 3)) second) :=
  check_sound (.request (fun _ => .done rfl) (fun _ => .refuse)) accepted

theorem nonreturn_rejected :
    check (fun (_ : Request) (_ : World) => (div : Computation Unit Denial World))
      valid observe terminal (ask (.spend 1)) { work := 1 } { work := 1 } = false := by decide

theorem outer_failure_rejected (error : Error) :
    check (fun (_ : Request) (_ : World) => (fail error : Computation Unit Denial World))
      valid observe terminal (ask (.spend 1)) { work := 1 } { work := 1 } = false := rfl

theorem invalid_world_rejected :
    check step (fun w => w.work ≤ 2) observe terminal (.done : Interface Request Unit Denial 0)
      { work := 3 } { work := 3 } = false := by decide

theorem protected_source_rejected :
    check step valid observe terminal (.done : Interface Request Unit Denial 0)
      { work := 1, protectedSource := 0 } { work := 1, protectedSource := 1 } = false := by decide

private structure Package where
  witness : Bool
  bits : List Bool
  selected : Bool
  deriving DecidableEq

private def demand (p : Package) : Interface Request Unit Denial 1 :=
  ask (.spend (if p.selected then p.bits.length + 1 else p.bits.count true + 1))

private def dependentClient (p : Package) : Client (Fin (p.bits.length + 1)) (demand p) :=
  .request (fun _ => .done ⟨p.bits.length, Nat.lt_succ_self _⟩)
    (fun _ => .done ⟨0, Nat.zero_lt_succ _⟩)

theorem dependent_post_world {first second : Computation Package Denial World}
    (head : ReturnedRel (fun a s₁ b s₂ => a = b ∧
      Supports step valid observe terminal (demand a) s₁ s₂)
      (fun e₁ s₁ e₂ s₂ => e₁ = e₂ ∧ observe s₁ = observe s₂) first second) :
    ReturnedRel
      (fun p₁ s₁ p₂ s₂ => RetainedRel (fun (_ : Package) a b => a = b) p₁ p₂ ∧
        valid s₁ ∧ valid s₂ ∧ observe s₁ = observe s₂ ∧ terminal s₁ s₂)
      (fun e₁ s₁ e₂ s₂ => e₁ = e₂ ∧ observe s₁ = observe s₂)
      (chain first (fun a s => mapValue (Sigma.mk a) (run step (dependentClient a) s)))
      (chain second (fun a s => mapValue (Sigma.mk a) (run step (dependentClient a) s))) :=
  chain_dependent demand dependentClient dependentClient
    (fun _ => .request (fun _ => .done rfl) (fun _ => .done rfl))
    (fun _ _ _ post => ⟨rfl, post.2.2.1⟩) head

theorem selected_demand_matters :
    check step valid observe terminal (demand ⟨false, [false], false⟩)
        { work := 1 } { work := 2 } = true ∧
    check step valid observe terminal (demand ⟨false, [false], true⟩)
        { work := 1 } { work := 2 } = false := by decide

theorem empty_witnesses_remain_distinct :
    ¬ RetainedRel (fun (p : Package) (a b : Fin (p.bits.length + 1)) => a = b)
      ⟨⟨false, [], false⟩, ⟨0, by decide⟩⟩ ⟨⟨true, [], false⟩, ⟨0, by decide⟩⟩ := by
  intro related
  cases related

end MinervaExtract.ResultModel.State.FiniteDemand.Examples

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.exact_reflexivity' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.exact_reflexivity

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.exact_transitivity' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.exact_transitivity

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.empty_interface_does_not_promise_work' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.empty_interface_does_not_promise_work

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.downstream_postcondition_rejects_empty_certificate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.downstream_postcondition_rejects_empty_certificate

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.extra_work_can_change_exact_observation' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.extra_work_can_change_exact_observation

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.charged_denial' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.charged_denial

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.failure_handler_uses_charged_world' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.failure_handler_uses_charged_world

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.charged_failure_worlds_can_separate' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.charged_failure_worlds_can_separate

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.checked_handler_observations' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.checked_handler_observations

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.changed_denial_handler_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.changed_denial_handler_rejected

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.fee_is_not_future_work' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.fee_is_not_future_work

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.terminal_refusal_keeps_charged_world' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.terminal_refusal_keeps_charged_world

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.checked_terminal_refusal' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.checked_terminal_refusal

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.nonreturn_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.nonreturn_rejected

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.outer_failure_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.outer_failure_rejected

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.invalid_world_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.invalid_world_rejected

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.protected_source_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.protected_source_rejected

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.dependent_post_world' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.dependent_post_world

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.selected_demand_matters' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.selected_demand_matters

/-- info: 'MinervaExtract.ResultModel.State.FiniteDemand.Examples.empty_witnesses_remain_distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaExtract.ResultModel.State.FiniteDemand.Examples.empty_witnesses_remain_distinct
