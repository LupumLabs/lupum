import Minerva.Process.Deadlock.TryLocks
import Minerva.Process.Scoped.Offers

/-!
# Tree lock exhibits

Pins for `Deadlock.TryLocks`. Locks and threads are `Fin` indices; lock `0` is `a`
and lock `1` is `b`.

* Three tries on one free lock: in each of the six orders exactly one thread wins
  and holds the lock; the other two fail.
* A try fails on a lock the caller holds and on a lock another thread holds; it
  changes no holder and waits for no thread.
* An added try can create a deadlock: a successful try holds a lock.
* The parallel macro: a try as a success guard and a failure guard in
  parallel in the scoped calculus, with no sum. After the success step the failure
  guard can still take the held token, so the macro has a second step where the
  source try has none. No bisimulation relates the roots after label erasure.

These are semantic witnesses, not claims about a Rust source program.
-/

namespace Minerva.Process.Deadlock.TryLocksExamples

open MinervaOrder.Spine
open Minerva.Process.Deadlock.TryLocks

/-! ## The try rule -/

/-- Three threads try `a`; a winner releases it, a loser ends. -/
abbrev tries : Fin 3 → Script (Fin 1) :=
  fun _ => .tryLock 0 (.release 0 .done) .done

/-- In every order of the three tries, exactly one thread wins, the winner is the
holder, and every other thread has failed. -/
theorem tries_one_winner :
    ∀ w ∈ ([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List (Fin 3))), (run (root tries) w).any (fun s =>
      decide ((Finset.univ.filter fun i => s.program i = .release 0 .done).card = 1 ∧
        ∀ i, (s.program i = .release 0 .done ↔ s.holder 0 = some i) ∧
          (s.program i = .release 0 .done ∨ s.program i = .done))) = true := by
  decide

/-- Thread `0` takes `a`, then tries `a` again. Thread `1` tries `a` after it. -/
abbrev heldTries : Fin 2 → Script (Fin 1)
  | 0 => .acquire 0 (.tryLock 0 .done (.release 0 .done))
  | 1 => .tryLock 0 (.release 0 .done) .done

/-- A try on a lock that the caller holds fails, and so does a try on a lock that
another thread holds. Neither changes the holder, and neither thread waits. -/
theorem heldTries_fail :
    ∃ s, run (root heldTries) [0, 0, 1] = some s ∧ s.program 0 = .release 0 .done ∧
      s.program 1 = .done ∧ s.holder 0 = some 0 ∧
      (fire ((run (root heldTries) [0]).getD (root heldTries)) 0).isSome ∧
      ∀ i j, ¬WaitsFor ((run (root heldTries) [0]).getD (root heldTries)) i j :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, by
    intro i j
    fin_cases i
    · exact not_waitsFor_of_tryLock rfl
    · exact not_waitsFor_of_tryLock rfl⟩

/-! ## An added try -/

/-- Thread `0` tries `b`; on success it takes `a` and returns both. Thread `1` takes
`a` then `b`. -/
abbrev tryBA : Fin 2 → Script (Fin 2)
  | 0 => .tryLock 1 (.acquire 0 (.release 0 (.release 1 .done))) .done
  | 1 => .acquire 0 (.acquire 1 (.release 1 (.release 0 .done)))

/-- `tryBA` with the try replaced by its failure branch, as list scripts. -/
abbrev failBA : Fin 2 → List (Locks.Op (Fin 2))
  | 0 => []
  | 1 => [.acquire 0, .acquire 1, .release 1, .release 0]

/-- The state after both first steps of `tryBA`. -/
abbrev tryBAWait : State (Fin 2) (Fin 2) :=
  (run (root tryBA) [0, 1]).getD (root tryBA)

/-- Deadlock freedom does not survive an added try. `failBA` is deadlock free by the
lock order law through the embedding. `tryBA` is `WF` and `Balanced`, and reaches a
stuck state with a wait-for cycle: the successful try holds `b`. -/
theorem tryLock_creates_deadlock :
    DeadlockFree system Final (root (ofList ∘ failBA)) ∧ WF tryBA ∧ Balanced tryBA ∧
      system.Reach (root tryBA) tryBAWait ∧ Stuck system Final tryBAWait ∧
      WaitCycle tryBAWait ∧ ¬DeadlockFree system Final (root tryBA) := by
  have hstuck : Stuck system Final tryBAWait := by
    refine ⟨?_, ?_⟩
    · rw [terminal_iff]
      decide
    · unfold Final
      decide
  have hreach : system.Reach (root tryBA) tryBAWait := (run_path (w := [0, 1]) rfl).reach
  refine ⟨(deadlockFree_embed_iff (Locks.root failBA)).mpr
      (Locks.deadlockFree_of_ordered (· < ·) ((Locks.wf_iff failBA).mpr (by decide))
        (by unfold Locks.Balanced; decide) ((Locks.ordered_iff _ failBA).mpr (by decide))),
    (wf_iff tryBA).mpr (by decide), (balanced_iff tryBA).mpr (by decide), hreach, hstuck,
    ⟨0, .tail (.single ⟨0, _, rfl, rfl⟩) ⟨1, _, rfl, rfl⟩⟩, fun h => ?_⟩
  exact hstuck.2 (h hreach hstuck.1)

/-! ## The parallel macro -/

section Macro

open Minerva.Process.Scoped (Closure Environment Origin expose)

/-- One thread tries `a` and ends on both branches. -/
abbrev oneTry : Fin 1 → Script (Fin 1) :=
  fun _ => .tryLock 0 .done .done

/-- The parallel macro for `oneTry` at a free lock. Origin `0` is the free channel `f`,
origin `1` the held channel `h`; under both binders index `1` is `f` and index `0` is
`h`. The token on `f` is the free lock. The success guard takes it from `f` and puts a
token on `h`; the failure guard takes a token from `h` and puts it back. -/
def parallelTry : Scoped.Process 0 :=
  .restrict ⟨0⟩ (.restrict ⟨1⟩
    (.parallel (.output ⟨0⟩ 1 1 .zero)
      (.parallel (.input ⟨0⟩ 1 (.output ⟨1⟩ 1 1 .zero))
        (.input ⟨1⟩ 0 (.output ⟨2⟩ 1 1 .zero)))))

/-- The environment under both binders. -/
def macroEnv : Environment 2 :=
  (Scoped.Environment.extend Fin.elim0 ⟨0⟩).extend ⟨1⟩

/-- The macro after the success step: a held token and the failure guard. -/
def afterSuccess : Scoped.State :=
  ((expose .zero macroEnv).merge
    (expose (.output ⟨1⟩ 1 1 .zero) (macroEnv.extend (macroEnv 1)))).merge
    ⟨{.input ⟨1⟩ 0 (.output ⟨2⟩ 1 1 .zero) macroEnv}, {⟨0⟩, ⟨1⟩}⟩

/-- The parallel macro is not a one-step encoding of the try. Every step of
the source root ends in a terminal state. The macro root has a success step to a
state that still has a step, the failure guard on the held token. So no bisimulation
relates the roots after label erasure, whatever the final designation. -/
theorem parallelTry_two_steps :
    (∀ i t, system.step (root oneTry) i t → system.Terminal t) ∧
      Scoped.system.step (expose parallelTry Fin.elim0) (.communicate ⟨0⟩ ⟨0⟩) afterSuccess ∧
      ¬Scoped.system.Terminal afterSuccess ∧
      ¬∃ R, Bisimulation (system.relabel fun _ => ()) (Scoped.system.relabel fun _ => ()) R ∧
        R (root oneTry) (expose parallelTry Fin.elim0) := by
  have hsrc : ∀ i t, system.step (root oneTry) i t → system.Terminal t := by
    intro i t h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have ht : fire (root oneTry) 0 = some ((run (root oneTry) [0]).getD (root oneTry)) := rfl
    obtain rfl := Option.some.inj ((show fire (root oneTry) 0 = some t from h).symm.trans ht)
    rw [terminal_iff]
    decide
  have hstep : Scoped.system.step (expose parallelTry Fin.elim0) (.communicate ⟨0⟩ ⟨0⟩)
      afterSuccess := by
    show Scoped.Step _ _ _
    convert Scoped.Step.communicate ⟨0⟩ ⟨0⟩ (1 : Fin 2) 1 (1 : Fin 2) .zero
      (.output ⟨1⟩ 1 1 .zero) macroEnv macroEnv
      ⟨{.input ⟨1⟩ 0 (.output ⟨2⟩ 1 1 .zero) macroEnv}, {⟨0⟩, ⟨1⟩}⟩ rfl using 1
    · simp [parallelTry, macroEnv, expose, Scoped.State.merge, Scoped.State.pending]
      rw [Multiset.cons_swap]
    · rfl
  have hlive : ¬Scoped.system.Terminal afterSuccess := by
    rw [Scoped.State.terminal_iff]
    decide
  refine ⟨hsrc, hstep, hlive, ?_⟩
  rintro ⟨R, hR, h0⟩
  obtain ⟨t, ⟨i, hi, -⟩, ht⟩ := hR.2 h0 ⟨_, hstep, rfl⟩
  have hterm := (LTS.relabel_terminal_iff system (fun _ => ()) t).mpr (hsrc i t hi)
  have hσ := (Bisimulation.terminal_iff hR (show R t afterSuccess from ht)).mp hterm
  exact hlive ((LTS.relabel_terminal_iff Scoped.system (fun _ => ()) afterSuccess).mp hσ)

end Macro

end Minerva.Process.Deadlock.TryLocksExamples

/-- info: 'Minerva.Process.Deadlock.TryLocksExamples.tries_one_winner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocksExamples.tries_one_winner

/-- info: 'Minerva.Process.Deadlock.TryLocksExamples.heldTries_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocksExamples.heldTries_fail

/-- info: 'Minerva.Process.Deadlock.TryLocksExamples.tryLock_creates_deadlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocksExamples.tryLock_creates_deadlock

/-- info: 'Minerva.Process.Deadlock.TryLocksExamples.parallelTry_two_steps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocksExamples.parallelTry_two_steps
