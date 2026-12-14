import Minerva.Process.Deadlock.JoinOrderEncoding
import Minerva.Process.Deadlock.JoinExamples

/-!
# Ranked mixed-order certificates and their limits

The released repair has a certificate for all admitted interleavings. Holding
its mutex across the join has none, at any natural-number resource ranking.
Order alone still permits spent-completion blockage without global join linearity.
-/

namespace Minerva.Process.Deadlock.Join.Order.Examples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.JoinExamples
open Minerva.Process.Scoped (expose)
open Minerva.Process.Deadlock.Encoding (TokensOnly)

/-- Parent completion, child completion, then mutex. -/
def releasedRank : Fin 1 ⊕ Fin 2 → ℕ
  | .inl _ => 2
  | .inr i => i.val

/-- Prefix admission accepts release before join with these three ranks. -/
theorem releasedJoin_resourceOrdered :
    ResourceOrdered (fun a b => releasedRank a < releasedRank b) releasedJoin :=
  (resourceOrdered_iff _ releasedJoin).mpr (by decide)

/-- The accepted certificate proves deadlock freedom for every model execution. -/
theorem releasedJoin_deadlockFree : DeadlockFree system Final (root releasedJoin) := by
  haveI : IsStrictOrder (Fin 1 ⊕ Fin 2) (fun a b => releasedRank a < releasedRank b) :=
    { irrefl := fun _ => Nat.lt_irrefl _, trans := fun _ _ _ => Nat.lt_trans }
  exact deadlockFree_of_resourceOrdered _ released_join_valid.1 released_join_valid.2.1
    released_join_valid.2.2.1 releasedJoin_resourceOrdered

/-- The same certificate transfers to the scoped encoding through exact correspondence. -/
theorem releasedJoin_encode_deadlockFree :
    DeadlockFree Scoped.system TokensOnly (expose (JoinEncoding.encode releasedJoin) Fin.elim0) := by
  haveI : IsStrictOrder (Fin 1 ⊕ Fin 2) (fun a b => releasedRank a < releasedRank b) :=
    { irrefl := fun _ => Nat.lt_irrefl _, trans := fun _ _ _ => Nat.lt_trans }
  exact encode_deadlockFree_of_resourceOrdered _ released_join_valid.1 released_join_valid.2.1
    released_join_valid.2.2.1 releasedJoin_resourceOrdered

/-- The held join requires mutex < child completion < mutex at every natural ranking. -/
theorem heldJoin_not_resourceOrdered (rank : Fin 1 ⊕ Fin 2 → ℕ) :
    ¬ResourceOrdered (fun a b => rank a < rank b) heldJoin := by
  intro ord
  have hjoin := ord 0 [.acquire 0] (.join 1) [.release 0] rfl
  have hacquire := ord 1 [] (.acquire 0) [.release 0] rfl
  exact Nat.lt_asymm (hjoin.2 0 (by decide)) hacquire.1

/-- Self-join requires its completion to be strictly below itself. -/
theorem selfJoin_not_resourceOrdered (lt : (Fin 0 ⊕ Fin 1) → (Fin 0 ⊕ Fin 1) → Prop)
    [Std.Irrefl lt] : ¬ResourceOrdered lt selfJoin := by
  intro ord
  have hjoin := ord 0 [] (.join 0) [] rfl
  exact irrefl_of lt (.inr 0) hjoin.1

/-- Rank an already finished target above every consumer, with no mutex resources. -/
def finishedTargetRank {n : ℕ} : Fin 0 ⊕ Fin n → ℕ
  | .inl l => Fin.elim0 l
  | .inr i => if i.val = 0 then 1 else 0

/-- Repeated consumption satisfies order but reaches the previously proved spent blockage. -/
theorem repeatedJoin_ordered_but_stuck :
    ResourceOrdered (fun a b => finishedTargetRank a < finishedTargetRank b) reusedJoin ∧
      WF reusedJoin ∧ Balanced reusedJoin ∧ ¬JoinLinear reusedJoin ∧
      ∃ s, system.Reach (root reusedJoin) s ∧ Stuck system Final s ∧ ¬WaitCycle s := by
  obtain ⟨wf, bal, lin, s, hs, -, hstuck, hcycle⟩ := repeated_join_refused
  exact ⟨by decide, wf, bal, lin, s, hs, hstuck, hcycle⟩

/-- Shared consumers likewise satisfy order and still need global completion linearity. -/
theorem sharedJoin_ordered_but_stuck :
    ResourceOrdered (fun a b => finishedTargetRank a < finishedTargetRank b) sharedJoin ∧
      WF sharedJoin ∧ Balanced sharedJoin ∧ ¬JoinLinear sharedJoin ∧
      ∃ s, system.Reach (root sharedJoin) s ∧ Stuck system Final s ∧ ¬WaitCycle s := by
  obtain ⟨wf, bal, lin, s, hs, -, hstuck, hcycle⟩ := shared_join_refused
  exact ⟨by decide, wf, bal, lin, s, hs, hstuck, hcycle⟩

end Minerva.Process.Deadlock.Join.Order.Examples

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.releasedJoin_resourceOrdered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.releasedJoin_resourceOrdered

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.releasedJoin_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.releasedJoin_deadlockFree

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.releasedJoin_encode_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.releasedJoin_encode_deadlockFree

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.heldJoin_not_resourceOrdered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.heldJoin_not_resourceOrdered

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.selfJoin_not_resourceOrdered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.selfJoin_not_resourceOrdered

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.repeatedJoin_ordered_but_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.repeatedJoin_ordered_but_stuck

/-- info: 'Minerva.Process.Deadlock.Join.Order.Examples.sharedJoin_ordered_but_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Join.Order.Examples.sharedJoin_ordered_but_stuck
