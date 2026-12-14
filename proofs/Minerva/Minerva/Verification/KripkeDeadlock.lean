import Kripke.Exact
import Petri.Cycle
import Minerva.Process.Deadlock.Basic

/-!
# Complete runs as deadlock freedom

Reads the verdicts of the generated Kripke explorer over a designated exact
system (`Kripke.Designated`) in the vocabulary of `Minerva.Process.Deadlock.Basic`.
A `Complete` run gives `DeadlockFree` at every declared root. A `Stuck` run gives
a reachable `Stuck` state and so the failure of `DeadlockFree` at its root. Under
`MustComplete`, a `Complete` run also gives a final completion from every
reachable state. The Petri cycle under `NoTerminal` inhabits the join through its
own resource-certificate seam, not through `Kripke.Designated`.

Not claimed:
* An `Incomplete` run says nothing.
* The designation law and root and step exactness are premises. They do not show
  that the declared predicate names the intended success states, or that the
  enumerator is adequate to an intended model.
* A row of endless disabled slots never reaches its end marker, so it is never
  reported as stuck.
* A partial deadlock at a state that still has a step is outside this verdict.
  It is the subject of `Minerva.Process.Deadlock.Locks.WaitCycle`; for a
  terminating system, `WaitCycle.closure_stuck` brings it back to a reachable
  stuck state.
-/

namespace Minerva.Verification.KripkeDeadlock

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Process.Deadlock (DeadlockFree Stuck HasFinalCompletion deadlockFree_iff_interior
  deadlockFree_iff_interior_hasFinalCompletion)

variable {M I F S A E V R : Type}
variable {MI : kripke.Model M S A E} {FI : kripke.Final F S R} {model : M} {terminal : F}
variable {system : LTS S A} {initial : S → Prop} {final : S → Prop}

/-- A complete run: the declared system is deadlock free at every declared root. -/
theorem complete_deadlockFree
    (designated : Kripke.Designated MI FI model terminal system initial final)
    (II : kripke.Invariant I S V) (invariant : I)
    (total : Kripke.Total MI II model invariant) (sound : Kripke.EqSound MI)
    (answers : Kripke.Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats)) :
    ∀ r, initial r → DeadlockFree system final r :=
  fun r hr => deadlockFree_iff_interior.mpr
    (designated.complete II invariant total sound answers limits stats run r hr)

/-- A stuck run: a declared root reaches a stuck state, so the declared system is
not deadlock free at that root. -/
theorem stuck_not_deadlockFree
    (designated : Kripke.Designated MI FI model terminal system initial final)
    (II : kripke.Invariant I S V) (invariant : I)
    (total : Kripke.Total MI II model invariant) (sound : Kripke.EqSound MI)
    (answers : Kripke.Answers FI terminal) (limits : kripke.Limits) (refusal : R)
    (trace : kripke.Trace S A) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Stuck refusal trace stats)) :
    ∃ r s, initial r ∧ system.Reach r s ∧ Stuck system final s ∧
      ¬DeadlockFree system final r := by
  obtain ⟨root, path, stopped, unfinished⟩ :=
    designated.stuck II invariant total sound answers limits refusal trace stats run
  exact ⟨_, _, root, path.reach, ⟨stopped, unfinished⟩,
    fun free => unfinished (free path.reach stopped)⟩

/-- The progress reading: when every run from a declared root completes, a
complete run gives a final completion from every state reachable from it. -/
theorem complete_hasFinalCompletion
    (designated : Kripke.Designated MI FI model terminal system initial final)
    (II : kripke.Invariant I S V) (invariant : I)
    (total : Kripke.Total MI II model invariant) (sound : Kripke.EqSound MI)
    (answers : Kripke.Answers FI terminal) (limits : kripke.Limits) (stats : kripke.Statistics)
    (run : kripke.search.check MI II FI model invariant terminal limits = ok (.Complete stats))
    {r : S} (root : initial r) (completes : system.MustComplete r) :
    system.interior (HasFinalCompletion system final) r :=
  (deadlockFree_iff_interior_hasFinalCompletion completes).mp
    (complete_deadlockFree designated II invariant total sound answers limits stats run r root)

open MinervaOrder.PetriNet (ReachableMarking)

/-- The Petri cycle under `NoTerminal`: a complete run makes the declared net
deadlock free for the empty final designation, so every reachable marking has a
step. The instance goes through the cycle's resource certificate. -/
theorem cycle_deadlockFree (limits : kripke.Limits) (stats : kripke.Statistics)
    (returned : metis.petri.cycle.check_cycle limits = ok (.Complete stats)) :
    DeadlockFree Petri.Cycle.certificate.system (fun _ => False)
      (ReachableMarking.start MinervaOrder.PetriNet.Cycle.net) :=
  deadlockFree_iff_interior.mpr (Petri.Cycle.complete_deadlock_free limits stats returned)

end Minerva.Verification.KripkeDeadlock

/-- info: 'Minerva.Verification.KripkeDeadlock.complete_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeDeadlock.complete_deadlockFree

/-- info: 'Minerva.Verification.KripkeDeadlock.stuck_not_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeDeadlock.stuck_not_deadlockFree

/-- info: 'Minerva.Verification.KripkeDeadlock.complete_hasFinalCompletion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeDeadlock.complete_hasFinalCompletion

/-- info: 'Minerva.Verification.KripkeDeadlock.cycle_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeDeadlock.cycle_deadlockFree
