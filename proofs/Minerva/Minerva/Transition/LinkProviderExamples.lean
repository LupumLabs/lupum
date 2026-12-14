import Minerva.Transition.PairedRowObservation

set_option autoImplicit false

/-!
# Persistent provider correlation

Boot chooses a mode once for a fixed world bit `delta`. Each available port
can be read once. The read preserves the private provider state and removes
only that port from the public menu. The two roots agree on both observations
in each isolated interface. A client using both ports exposes their reply
correlation.
-/

namespace Minerva.Transition.LinkProviderExamples

open Minerva.Transition.TypedExitTesting (Interface Client Ending)
open Minerva.Transition.PairedRowSpend
open Minerva.Transition.PairedRowObservation

inductive Port where
  | a
  | b

structure Menu where
  a : Bool
  b : Bool

def Menu.only : Port → Menu
  | .a => ⟨true, false⟩
  | .b => ⟨false, true⟩

def Menu.both : Menu := ⟨true, true⟩

private def Menu.available (menu : Menu) : Port → Bool
  | .a => menu.a
  | .b => menu.b

private def Menu.consume (menu : Menu) : Port → Menu
  | .a => {menu with a := false}
  | .b => {menu with b := false}

private theorem Menu.only_admits {chosen port : Port}
    (admitted : (Menu.only chosen).available port = true) : port = chosen := by
  cases chosen <;> cases port <;> first | rfl | contradiction

inductive View where
  | start
  | ready (menu : Menu)

private structure Provider where
  delta : Bool
  mode : Bool

private def reply (port : Port) (provider : Provider) : Bool :=
  match port with
  | .a => provider.mode
  | .b => Bool.xor provider.mode provider.delta

private def State : View → Type
  | .start => Bool
  | .ready _ => Provider

private inductive Command (ports : Menu) : View → Type where
  | boot : Command ports .start
  | read {menu : Menu} (port : Port) (admitted : ports.available port = true)
      (unused : menu.available port = true) : Command ports (.ready menu)

private def Response {ports : Menu} {view : View} : Command ports view → Type
  | .boot => Unit
  | .read .. => Bool

private def next {ports : Menu} {view : View} : (command : Command ports view) →
    Response command → View
  | .boot, _ => .ready ports
  | .read (menu := menu) port _ _, _ => .ready (menu.consume port)

private def row {ports : Menu} {view : View} (command : Command ports view) :
    State view → ((Σ bit : Response command, State (next command bit)) ⊕ Empty) → Prop :=
  match command with
  | .boot => fun delta result =>
      match result with
      | .inl ⟨_, successor⟩ => successor.delta = delta
      | .inr _ => False
  | .read port _ _ => fun provider result =>
      match result with
      | .inl ⟨bit, successor⟩ => bit = reply port provider ∧ successor = provider
      | .inr _ => False

def model (ports : Menu) : Interface where
  View := View
  State := State
  Command := Command ports
  Response := Response
  next := next _
  Terminal := Empty
  row s command result := row command s result
  total s command := by
    cases command with
    | boot => exact ⟨.inl ⟨(), ⟨s, false⟩⟩, rfl⟩
    | read port _ _ => exact ⟨.inl ⟨reply port s, s⟩, rfl, rfl⟩

def prices (ports : Menu) : Pricing (model ports) :=
  uniform (fun {_} command => match command with
    | .boot => 0
    | .read .. => 1)

private def isolatedRelation (port : Port) : StateRelation (model (Menu.only port)) :=
  fun {view} => match view with
  | .start => fun _ _ => True
  | .ready _ => fun s t => reply port s = reply port t

private theorem reply_involutive (port : Port) (delta bit : Bool) :
    reply port ⟨delta, reply port ⟨delta, bit⟩⟩ = bit := by
  cases port <;> cases delta <;> cases bit <;> rfl

private theorem isolated_match (chosen : Port) :
    Match (prices (Menu.only chosen)) (isolatedRelation chosen) where
  continuing := by
    intro view s t command bit successor k related paid
    cases command with
    | boot =>
      obtain ⟨_, rfl⟩ := paid
      let matchedMode := reply chosen ⟨t, reply chosen successor⟩
      exact ⟨⟨t, matchedMode⟩, 0, ⟨rfl, rfl⟩, (reply_involutive ..).symm, Nat.le_refl _⟩
    | read port admitted _ =>
      have samePort := Menu.only_admits admitted
      subst port
      obtain ⟨⟨bitEq, sameProvider⟩, fee⟩ := paid
      refine ⟨t, 1, ⟨⟨bitEq.trans related, rfl⟩, rfl⟩, ?_, fee.le⟩
      change reply chosen successor = reply chosen t
      rw [show (successor : Provider) = s from sameProvider]
      exact related
  terminalReason := fun {_ _ _ _ reason _} _ _ => nomatch reason
  terminalSpend := fun {_ _ _ _ reason _} _ _ => nomatch reason

/-- Either isolated port agrees on every finite client's ending support and all-run budgets. -/
theorem isolated_provider_observations (port : Port) {depth : Nat}
    (client : Client (model (Menu.only port)) depth View.start) :
    (∀ e, client.Ends false e ↔ client.Ends true e) ∧
    (∀ budget, Safe (prices (Menu.only port)) client (initial (· = false)) budget ↔
      Safe (prices (Menu.only port)) client (initial (· = true)) budget) := by
  refine (isolated_match port).observations ?_ client trivial
  intro view s t related
  cases view with
  | start => trivial
  | ready _ => exact Eq.symm related

/-- Boot, read A, read B, and test equality of the two public replies. -/
def separator : Client (model Menu.both) 3 View.start :=
  .act Command.boot fun _ =>
    .act (Command.read .a rfl rfl) fun a =>
      .act (Command.read .b rfl rfl) fun b => .halt (BEq.beq (α := Bool) a b)

private theorem reply_agreement (provider : Provider) :
    (reply .a provider == reply .b provider) = !provider.delta := by
  rcases provider with ⟨delta, mode⟩
  cases delta <;> cases mode <;> rfl

/-- The exact run support gives opposite verdicts at an attained fee of two. -/
theorem linked_provider_runs (delta : Bool) (e : Ending Empty) (k : Nat) :
    Runs (prices Menu.both) separator delta e k ↔ e = .verdict (!delta) ∧ k = 2 := by
  constructor
  · rintro (⟨reason, _, _⟩ | ⟨_, provider, _, _, ⟨deltaFixed, rfl⟩, tail, rfl⟩)
    · exact nomatch reason
    rcases tail with ⟨reason, _, _⟩ | ⟨a, afterA, _, _, ⟨⟨replyA, stateA⟩, rfl⟩, tail, rfl⟩
    · exact nomatch reason
    rcases tail with ⟨reason, _, _⟩ | ⟨b, _, _, _, ⟨⟨replyB, _⟩, rfl⟩, halt, rfl⟩
    · exact nomatch reason
    obtain ⟨ending, rfl⟩ := halt
    change e = .verdict (BEq.beq (α := Bool) a b) at ending
    change (a : Bool) = reply .a provider at replyA
    change (b : Bool) = reply .b afterA at replyB
    change (afterA : Provider) = provider at stateA
    change (provider : Provider).delta = delta at deltaFixed
    rw [replyA, replyB, stateA, reply_agreement, deltaFixed] at ending
    exact ⟨ending, rfl⟩
  · rintro ⟨rfl, rfl⟩
    let provider : Provider := ⟨delta, false⟩
    exact Or.inr ⟨(), provider, 0, 2, ⟨rfl, rfl⟩,
      Or.inr ⟨reply .a provider, provider, 1, 1, ⟨⟨rfl, rfl⟩, rfl⟩,
        Or.inr ⟨reply .b provider, provider, 1, 0, ⟨⟨rfl, rfl⟩, rfl⟩,
          ⟨congrArg Ending.verdict (reply_agreement provider).symm, rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem linked_provider_observations (delta : Bool) :
    (∀ e, separator.Ends delta e ↔ e = .verdict (!delta)) ∧
    (∀ budget, Safe (prices Menu.both) separator (initial (· = delta)) budget ↔ 2 ≤ budget) := by
  constructor
  · intro e
    refine (ends_iff_exists_runs (prices Menu.both) separator delta e).trans ?_
    exact ⟨fun ⟨k, run⟩ => (linked_provider_runs delta e k).1 run |>.1,
      fun ending => ⟨2, (linked_provider_runs delta e 2).2 ⟨ending, rfl⟩⟩⟩
  · intro budget
    refine (safe_initial_iff (prices Menu.both) separator (· = delta) budget).trans ?_
    constructor
    · intro safe
      exact safe delta rfl _ 2 ((linked_provider_runs delta _ 2).2 ⟨rfl, rfl⟩)
    · intro bound state isRoot e k run
      subst state
      obtain ⟨_, rfl⟩ := (linked_provider_runs delta e k).1 run
      exact bound

/-- The linked separator rules out every directed row match between opposite roots. -/
theorem no_linked_provider_match {R : StateRelation (model Menu.both)}
    (matchRows : Match (prices Menu.both) R) (delta : Bool) :
    ¬ R (v := View.start) delta (!delta) := by
  intro related
  have ending := ((linked_provider_observations delta).1 (.verdict (!delta))).2 rfl
  have ending' := matchRows.ends separator _ related ending
  have impossible : (!delta) = !(!delta) :=
    Ending.verdict.inj (((linked_provider_observations (!delta)).1 _).1 ending')
  cases delta <;> contradiction

end Minerva.Transition.LinkProviderExamples

/-- info: 'Minerva.Transition.LinkProviderExamples.isolated_provider_observations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.LinkProviderExamples.isolated_provider_observations

/-- info: 'Minerva.Transition.LinkProviderExamples.linked_provider_runs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkProviderExamples.linked_provider_runs

/-- info: 'Minerva.Transition.LinkProviderExamples.linked_provider_observations' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkProviderExamples.linked_provider_observations

/-- info: 'Minerva.Transition.LinkProviderExamples.no_linked_provider_match' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.LinkProviderExamples.no_linked_provider_match
