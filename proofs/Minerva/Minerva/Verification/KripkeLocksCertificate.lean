import Minerva.Verification.KripkeLocksDiagnosis

/-!
# Wait cycles as checkable certificates

THEOREM. A list of wait edges that is closed under the generated wait reading
`waitsRef` is a wait-for cycle of the decoded lock-system state. Every cycle that the
generated `diagnose` returns is closed. So each `Stuck` verdict with a cycle is an
integer-only certificate: a list of `(waiter, lock)` pairs. A reader that has the
encoded state can check the list with no search. This module gives no checker and no
`Decidable Closed`. Reachability comes from the trace (`closed_never_final`).

Setting. The generated lock-program model (`minerva/src/deadlock.rs`, `Kripke.Locks`,
`Kripke.LocksDiagnosis`) and its reading in `Minerva.Verification.KripkeLocks`. The
check is `Kripke.LocksDiagnosis.Closed`: the list is not empty, the lock of each edge is
held by the waiter of the next edge, and the lock of the last edge is held by the
waiter of the first edge. Each field is a `u8` thread index or a `u16` lock index.

This module owns:
* `closed_waitCycle`: a closed list at an encoded state gives a `Locks.WaitCycle`, and
  each edge is a wait-for edge of the decoded state through the named lock. No
  premise on the program set.
* `diagnose_closed`: a cycle that `diagnose` returns is closed.
* `waitCycle_sound`: every cycle that `diagnose` returns is a wait-for cycle of the
  decoded state. This restates the landed D5 result
  `KripkeLocksDiagnosis.diagnose_cycle`. The new content is `closed_waitCycle` (any
  edge list, no `built` premise), `closed_never_final`, and `stuck_cycle_sound`.
* `closed_never_final`: at an encoded state reachable from the root, a closed list
  gives a partial deadlock: no reachable state is final, and a stuck state is
  reachable.
* `stuck_cycle_sound`: a `Stuck` run whose last state `diagnose` reads as a cycle gives
  a reachable stuck lock-system state with that wait-for cycle. It drops the
  `Balanced` premise of `KripkeLocks.stuck_reachable` when `diagnose` reads a cycle.

Non-claims. No Rust checker: `check_wait_cycle` waits on P75, P88 and O62. No new
extraction root and no Rust change. A closed list is sound at any encoded state, but
only reachability from the root makes it a deadlock of the program. No claim about a
leak diagnosis beyond `KripkeLocksDiagnosis.diagnose_leak`. No completeness claim:
`diagnose` can return a leak at a stuck state that also has a cycle. The proof of
`closed_waitCycle` copies the body of `diagnose_cycle`; a later slice can make
`diagnose_cycle` a corollary. No claim about Rust source
programs: the lock model has no `try_lock`, poisoning, `RwLock`, `Condvar`, or join.

Placement. A sibling of `KripkeLocksDiagnosis`, which does not change.
-/

namespace Minerva.Verification.KripkeLocksCertificate

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine
open Minerva.Process.Deadlock
open Minerva.Verification.KripkeLocks
open Minerva.Verification.KripkeLocksDiagnosis
open Kripke.LocksDiagnosis (waitsRef Closed)

variable {p : deadlock.Programs}

/-- A closed list of wait edges at an encoded state is a wait-for cycle of the decoded
state, edge by edge. -/
theorem closed_waitCycle {s : deadlock.LockState} {σ : Locks.State Std.U16 (Thread p)}
    (henc : Encodes p s σ) {edges : List deadlock.WaitEdge}
    (h : Closed p.threads.val s edges) :
    Locks.WaitCycle σ ∧ ∃ hlen : 0 < edges.length,
      (∀ k (hk : k + 1 < edges.length), EdgeTo σ edges[k] edges[k + 1]) ∧
      EdgeTo σ (edges[edges.length - 1]'(by omega)) edges[0] := by
  obtain ⟨-, rfl⟩ := henc
  obtain ⟨hpos, hstep, hlast⟩ := h
  have hlt : ∀ k (hk : k < edges.length), edges[k].waiter.val < p.threads.val.length := by
    intro k hk
    rcases Nat.lt_or_ge (k + 1) edges.length with h' | h'
    · exact Kripke.LocksDiagnosis.waitsRef_lt (hstep k h')
    · have : k = edges.length - 1 := by omega
      subst this
      exact Kripke.LocksDiagnosis.waitsRef_lt hlast
  have edge : ∀ {e e' : deadlock.WaitEdge} {k' : ℕ} (hk' : k' < edges.length),
      edges[k'] = e' → waitsRef p.threads.val s e.waiter.val = some (e.lock, e'.waiter) →
      EdgeTo (decode p s) e e' := by
    intro e e' k' hk' he' hw
    have ho : e'.waiter.val < p.threads.val.length := he' ▸ hlt k' hk'
    obtain ⟨_, hvia⟩ := waitsRef_waitsVia hw ho
    exact ⟨_, _, rfl, rfl, hvia⟩
  have hsteps : ∀ k (hk : k + 1 < edges.length), EdgeTo (decode p s) edges[k] edges[k + 1] :=
    fun k hk => edge hk rfl (hstep k hk)
  have hclose : EdgeTo (decode p s) (edges[edges.length - 1]'(by omega)) edges[0] :=
    edge hpos rfl hlast
  refine ⟨?_, hpos, hsteps, hclose⟩
  -- The first waiter reaches every waiter, and the last edge closes the cycle.
  let t : ∀ k, k < edges.length → Thread p := fun k hk => ⟨edges[k].waiter.val, hlt k hk⟩
  have reach : ∀ k (hk : k < edges.length),
      Relation.ReflTransGen (Locks.WaitsFor (decode p s)) (t 0 hpos) (t k hk) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      obtain ⟨i, j, hi, hj, hvia⟩ := hsteps k hk
      have hi' : i = t k (by omega) := Fin.ext hi
      have hj' : j = t (k + 1) hk := Fin.ext hj
      rw [hi', hj'] at hvia
      exact (ih (by omega)).tail hvia.waitsFor
  obtain ⟨i, j, hi, hj, hvia⟩ := hclose
  have hi' : i = t (edges.length - 1) (by omega) := Fin.ext hi
  have hj' : j = t 0 hpos := Fin.ext hj
  rw [hi', hj'] at hvia
  exact ⟨t 0 hpos, Relation.TransGen.tail' (reach _ _) hvia.waitsFor⟩

/-- A cycle that `diagnose` returns is closed. -/
theorem diagnose_closed {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {s : deadlock.LockState}
    {wc : deadlock.WaitCycle} (h : deadlock.diagnose p s = ok (some (.Cycle wc))) :
    Closed p.threads.val s wc.edges.val := by
  obtain ⟨r, hr, hexp, -⟩ :=
    Kripke.LocksDiagnosis.diagnose_spec p s (built_of_new p built).valid.threads
  rw [h] at hr
  cases ok.inj hr
  exact hexp

/-- Every cycle that `diagnose` returns is a wait-for cycle of the decoded state. -/
theorem waitCycle_sound {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {s : deadlock.LockState}
    {σ : Locks.State Std.U16 (Thread p)} (henc : Encodes p s σ) {wc : deadlock.WaitCycle}
    (h : deadlock.diagnose p s = ok (some (.Cycle wc))) : Locks.WaitCycle σ :=
  (closed_waitCycle henc (diagnose_closed built h)).1

/-- At a reachable encoded state, a closed list gives a partial deadlock: no reachable
state is final, and a stuck state is reachable. -/
theorem closed_never_final {s : deadlock.LockState} {σ : Locks.State Std.U16 (Thread p)}
    (henc : Encodes p s σ) (hreach : Locks.system.Reach (Locks.root (program p)) σ)
    {edges : List deadlock.WaitEdge} (h : Closed p.threads.val s edges) :
    Locks.system.interior (fun t => ¬Locks.Final t) σ ∧
      Locks.system.closure (Stuck Locks.system Locks.Final) (Locks.root (program p)) := by
  have hc := (closed_waitCycle henc h).1
  obtain ⟨z, hz, hstuck⟩ := hc.closure_stuck
  exact ⟨hc.never_final, ⟨z, hreach.trans hz, hstuck⟩⟩

/-- A `Stuck` run whose last state `diagnose` reads as a cycle gives a reachable stuck
lock-system state, encoded by the last trace state, with a wait-for cycle. -/
theorem stuck_cycle_sound {locks : Std.Usize}
    {threads : alloc.vec.Vec (alloc.vec.Vec deadlock.Op)}
    (built : deadlock.Programs.new locks threads = ok (.Ok p)) {limits : kripke.Limits}
    {refusal : deadlock.Unfinished}
    {trace : kripke.Trace deadlock.LockState deadlock.ThreadId} {stats : kripke.Statistics}
    (run : deadlock.check_locks p limits = ok (.Stuck refusal trace stats))
    {wc : deadlock.WaitCycle}
    (h : deadlock.diagnose p (Kripke.lastState trace.initial trace.steps.val) =
      ok (some (.Cycle wc))) :
    ∃ σ, Locks.system.Reach (Locks.root (program p)) σ ∧ Stuck Locks.system Locks.Final σ ∧
      Encodes p (Kripke.lastState trace.initial trace.steps.val) σ ∧ Locks.WaitCycle σ := by
  obtain ⟨σ, hreach, hstuck, henc, -⟩ := stuck_reachable built run
  exact ⟨σ, hreach, hstuck, henc, waitCycle_sound built henc h⟩

end Minerva.Verification.KripkeLocksCertificate

/-- info: 'Minerva.Verification.KripkeLocksCertificate.closed_waitCycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksCertificate.closed_waitCycle

/-- info: 'Minerva.Verification.KripkeLocksCertificate.diagnose_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksCertificate.diagnose_closed

/-- info: 'Minerva.Verification.KripkeLocksCertificate.waitCycle_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksCertificate.waitCycle_sound

/-- info: 'Minerva.Verification.KripkeLocksCertificate.closed_never_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksCertificate.closed_never_final

/-- info: 'Minerva.Verification.KripkeLocksCertificate.stuck_cycle_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.KripkeLocksCertificate.stuck_cycle_sound
