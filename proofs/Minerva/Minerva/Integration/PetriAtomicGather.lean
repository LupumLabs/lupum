import Minerva.Process.Atomic.Gather
import MinervaOrder.PetriNet

/-!
# Place-sensitive atomic participants

A plan accounts for the leader as one of the consumed tokens. Pair-indexed
channels distinguish both transition identity and follower place. Frame tokens
stay outside the gather. No operational encoding of the full Multi-CCS language
or implementation by binary scoped communication is asserted here.
-/

namespace Minerva.Integration.PetriAtomicGather

open Minerva.Process.Atomic MinervaOrder.PetriNet

variable {P A : Type*} [DecidableEq P] {N : Net P A} {a : A}

structure Plan (N : Net P A) (a : A) where
  leader : P
  followers : List P
  demand : ∀ p, (leader :: followers).count p = N.pre p a

def channel (a : A) (p : P) : A × P := (a, p)

omit [DecidableEq P] in
theorem channel_injective (a : A) : Function.Injective (channel (P := P) a) := by
  intro p q equal
  exact congrArg Prod.snd equal

theorem Plan.matches (plan : Plan N a) (offered : List P) :
    Gather (channel a) (plan.followers.map (channel a)) offered ↔
      offered.Perm plan.followers :=
  gather_iff_perm (channel_injective a) plan.followers offered

structure Selection (plan : Plan N a) (marking : P → ℕ) where
  offered : List P
  gathered : Gather (channel a) (plan.followers.map (channel a)) offered
  available : ∀ p, (plan.leader :: offered).count p ≤ marking p

theorem Selection.exact {plan : Plan N a} {marking : P → ℕ}
    (selection : Selection plan marking) (p : P) :
    (plan.leader :: selection.offered).count p = N.pre p a := by
  have order := (plan.matches selection.offered).mp selection.gathered
  exact ((order.cons plan.leader).count_eq p).trans (plan.demand p)

theorem Selection.enabled {plan : Plan N a} {marking : P → ℕ}
    (selection : Selection plan marking) : Enabled N marking a := by
  intro p
  rw [← selection.exact p]
  exact selection.available p

def Plan.select (plan : Plan N a) {marking : P → ℕ}
    (enabled : Enabled N marking a) : Selection plan marking where
  offered := plan.followers
  gathered := Gather.canonical (channel a) plan.followers
  available p := by rw [plan.demand]; exact enabled p

theorem Plan.enabled_iff (plan : Plan N a) (marking : P → ℕ) :
    Enabled N marking a ↔ Nonempty (Selection plan marking) :=
  ⟨fun enabled => ⟨plan.select enabled⟩, fun ⟨selection⟩ => selection.enabled⟩

/-- All resources are reserved before any output token is published. -/
theorem Selection.fire {plan : Plan N a} {marking : P → ℕ}
    (selection : Selection plan marking) :
    fire N marking a selection.enabled =
      fun p => marking p - (plan.leader :: selection.offered).count p + N.post p a := by
  funext p
  rw [selection.exact]
  rfl

end Minerva.Integration.PetriAtomicGather

/-- info: 'Minerva.Integration.PetriAtomicGather.channel_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.channel_injective

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.matches

/-- info: 'Minerva.Integration.PetriAtomicGather.Selection.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Selection.exact

/-- info: 'Minerva.Integration.PetriAtomicGather.Selection.enabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Selection.enabled

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.enabled_iff

/-- info: 'Minerva.Integration.PetriAtomicGather.Selection.fire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Selection.fire
