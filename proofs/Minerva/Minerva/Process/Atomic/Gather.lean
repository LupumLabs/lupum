import Mathlib.Data.List.Perm.Basic

/-!
# Exact participants of a single atomic rendezvous

Requests are the leader's strong input prefixes; offers are singleton output
participants. A derivation assembles one atomic step, not a sequence of observable
acquisitions. Continuations, choice, restriction and recursive process definitions
are outside this kernel.
-/

namespace Minerva.Process.Atomic

variable {R C : Type*}

inductive Gather (channel : R → C) : List C → List R → Prop
  | done : Gather channel [] []
  | take {requests offers} (role : R) (rest : Gather channel requests offers) :
      Gather channel (channel role :: requests) (role :: offers)
  | permute {requests offers reordered} (order : offers.Perm reordered)
      (gather : Gather channel requests reordered) : Gather channel requests offers

theorem Gather.channels {channel : R → C} {requests offers}
    (gather : Gather channel requests offers) : (offers.map channel).Perm requests := by
  induction gather with
  | done => exact .nil
  | take role _ ih => exact .cons _ ih
  | permute order _ ih => exact (order.map channel).trans ih

theorem Gather.canonical (channel : R → C) (roles : List R) :
    Gather channel (roles.map channel) roles := by
  induction roles with
  | nil => exact .done
  | cons role roles ih => exact .take role ih

/-- Injective channels retain role multiplicity, not just participant count. -/
theorem gather_iff_perm {channel : R → C} (distinct : Function.Injective channel)
    (required offered : List R) :
    Gather channel (required.map channel) offered ↔ offered.Perm required := by
  constructor
  · intro gather
    exact (List.map_perm_map_iff distinct).mp gather.channels
  · intro order
    exact .permute order (Gather.canonical channel required)

end Minerva.Process.Atomic

/-- info: 'Minerva.Process.Atomic.Gather.channels' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Atomic.Gather.channels

/-- info: 'Minerva.Process.Atomic.Gather.canonical' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Atomic.Gather.canonical

/-- info: 'Minerva.Process.Atomic.gather_iff_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Atomic.gather_iff_perm
