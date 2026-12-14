import Minerva.Process.Deadlock.Locks

/-!
# The cut law for lock programs

THEOREM. Cut each thread at its first acquire of a lock that it holds, and keep that
acquire. The cut program and the original program have the same reachable states up
to the dropped suffixes, the same stuck states, and the same wait-for edges. At a
reachable state, no thread executes its cut acquire.

Setting. `Minerva.Process.Deadlock.Locks`. `cutAt H w` reads the word `w` from the
held set `H` (a Boolean map) and stops after the first acquire of a held lock. The
held set follows `record`: an acquire adds its lock and a release removes it. This is
the reading of the test adapter `cut` in `minerva/src/kripke_fixtures/locks.rs`. The Rust
`cut` is not extracted: the only link between it and `cut` here is the adapter
proptest `reference` (`minerva/src/kripke_fixtures/locks/tests.rs:595-647`). `trunc s` cuts
each remaining program from the locks that the thread holds in `s`.

This module owns:
* `wf_cut`: the cut of a `WF` program is `WF`. The exact premise of the verdict
  theorems is `WF (cut P)`, which is weaker: a release after the cut is not checked.
  `WF (cut P)` is the check that `Programs::new` makes on the cut programs. The
  `reenter` fixture needs the weaker premise: it is not `WF`, and its cut is.
* `fire_trunc`: one step of `trunc s` is one step of `s` by the same thread, in both
  directions. `trunc_root` maps the root of `P` to the root of `cut P`.
* `cut_reach_iff`: a state is reachable from `root (cut P)` exactly when it is the
  truncation of a state reachable from `root P`. `trunc_injOn` makes the map
  injective on reachable states. `reach_prefix`: the executed prefix of each thread
  is a prefix of its cut word, so no thread passes its cut point
  (`cut_unfinished`).
* `cut_stuck_iff` and `deadlockFree_cut_iff`: stuck reachability and deadlock
  freedom agree for `P` and `cut P`. `waitsFor_trunc_iff` and
  `waitCycle_trunc_iff`: the wait-for edges agree state by state.
* `cutPoint_selfWait`: a reachable thread at its cut point waits for itself, a
  wait-for cycle of length one. The self-wait holds only at the cut point: a cut
  thread can wait earlier for another thread
  (`CutExamples.cutThread_waits_elsewhere`).
* `stuck_waitCycle_cut`: with `WF (cut P)` and balance of each uncut thread, a
  reachable stuck state of `P` carries a wait-for cycle, and so does its truncation.
  `deadlockFree_iff_no_waitCycle_cut` is the exact verdict under the same premises.

Non-claims.
* No change to horatio or to Rust code. No claim about the premises of the skeleton
  reader. The theorems are about the lock model, not a Rust program.
* No theorem equates the generated `program p` with `cut` of the skeleton rows. So
  `deadlockFree_cut_iff` is not composed with `KripkeLocks.complete_deadlockFree` at
  the generated code.
* Applied to the generated programs, which are already cut, the balance premise of
  `stuck_waitCycle_cut` demands that every thread is balanced. No corollary states
  the premise on `Q = cut P` alone (every thread of `Q` balanced or ending at an
  acquire of a lock that it holds); that form needs a separate invariant on finished
  threads.
* The model reads a re-acquire as a call that never returns, as `Locks` and the
  adapter do. No reentrant mutex, and no distinction of a panic.
* No `try_lock`: the `TryLocks` trees, where a failed self-try continues and is not a
  cut (Q377, part 3), are not addressed. No join.
* The verdict theorems `stuck_waitCycle_cut` and `deadlockFree_iff_no_waitCycle_cut`
  need `Finite Θ` or `Fintype Θ`. `cut_reach_iff` and `cut_stuck_iff` do not.

Placement. A sibling of `Locks`; `Locks` does not change. Pins in `CutExamples`.
-/

namespace Minerva.Process.Deadlock.Cut

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L Θ : Type*} [DecidableEq L]

/-- The word up to and including the first acquire of a lock in the held set. -/
def cutAt : (L → Bool) → List (Op L) → List (Op L)
  | _, [] => []
  | H, .acquire l :: rest =>
      if H l then [.acquire l] else .acquire l :: cutAt (Function.update H l true) rest
  | H, .release l :: rest => .release l :: cutAt (Function.update H l false) rest

/-- Each thread cut at its first re-acquire, from the empty held set. -/
def cut (P : Θ → List (Op L)) : Θ → List (Op L) :=
  fun i => cutAt (fun _ => false) (P i)

theorem cutAt_cons (H : L → Bool) (op : Op L) (rest : List (Op L)) :
    ∃ x, cutAt H (op :: rest) = op :: x := by
  cases op with
  | acquire l => by_cases h : H l <;> simp [cutAt, h]
  | release l => simp [cutAt]

theorem cutAt_eq_cons {H : L → Bool} {w : List (Op L)} {op : Op L} {x : List (Op L)}
    (h : cutAt H w = op :: x) : ∃ r, w = op :: r := by
  cases w with
  | nil => simp [cutAt] at h
  | cons op' r =>
    obtain ⟨y, hy⟩ := cutAt_cons H op' r
    rw [hy, List.cons.injEq] at h
    exact ⟨r, by rw [h.1]⟩

theorem cutAt_eq_nil {H : L → Bool} {w : List (Op L)} : cutAt H w = [] ↔ w = [] := by
  cases w with
  | nil => simp [cutAt]
  | cons op r =>
    obtain ⟨y, hy⟩ := cutAt_cons H op r
    simp [hy]

theorem cutAt_prefix : ∀ (H : L → Bool) (w : List (Op L)), cutAt H w <+: w
  | _, [] => List.prefix_refl _
  | H, .acquire l :: rest => by
    by_cases h : H l
    · simp [cutAt, h]
    · simpa [cutAt, h] using cutAt_prefix (Function.update H l true) rest
  | H, .release l :: rest => by
    simpa [cutAt] using cutAt_prefix (Function.update H l false) rest

/-- The cut of a `WF` program is `WF`. -/
theorem wf_cut {P : Θ → List (Op L)} (wf : WF P) : WF (cut P) := by
  intro i u l v h
  obtain ⟨t, ht⟩ := cutAt_prefix (fun _ => false) (P i)
  exact wf i u l (v ++ t) (by rw [← ht, cut] at *; rw [h]; simp)

variable [DecidableEq Θ]

/-- The locks that thread `i` holds in `s`. -/
def heldBy (s : State L Θ) (i : Θ) : L → Bool :=
  fun l => decide (s.holder l = some i)

/-- Each remaining program cut from the locks that its thread holds. -/
def trunc (s : State L Θ) : State L Θ :=
  ⟨fun i => cutAt (heldBy s i) (s.program i), s.holder⟩

theorem trunc_root (P : Θ → List (Op L)) : trunc (root P) = root (cut P) := by
  unfold trunc root cut heldBy
  simp

/-- One step of the truncation is one step of the state by the same thread. -/
theorem trunc_fire {s t : State L Θ} {i : Θ} (h : fire s i = some t) :
    fire (trunc s) i = some (trunc t) := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hp, hl, rfl⟩ | ⟨l, rest, hp, hl, rfl⟩
  · have hH : heldBy s i l = false := by simp [heldBy, hl]
    refine fire_eq_some_iff.mpr (Or.inl ⟨l, cutAt (Function.update (heldBy s i) l true) rest,
      by simp [trunc, hp, cutAt, hH], hl, ?_⟩)
    simp only [trunc, State.mk.injEq, and_true]
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      congr 1
      funext m
      by_cases hm : m = l
      · subst hm; simp [heldBy]
      · simp [heldBy, hm]
    · simp only [Function.update_of_ne hj]
      congr 1
      funext m
      by_cases hm : m = l
      · subst hm; simp [heldBy, hl, Ne.symm hj]
      · simp [heldBy, hm]
  · have hH : heldBy s i l = true := by simp [heldBy, hl]
    refine fire_eq_some_iff.mpr (Or.inr ⟨l, cutAt (Function.update (heldBy s i) l false) rest,
      by simp [trunc, hp, cutAt], hl, ?_⟩)
    simp only [trunc, State.mk.injEq, and_true]
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      congr 1
      funext m
      by_cases hm : m = l
      · subst hm; simp [heldBy]
      · simp [heldBy, hm]
    · simp only [Function.update_of_ne hj]
      congr 1
      funext m
      by_cases hm : m = l
      · subst hm; simp [heldBy, hl, Ne.symm hj]
      · simp [heldBy, hm]

/-- The truncation fires exactly when the state fires, to the truncated successor. -/
theorem fire_trunc (s : State L Θ) (i : Θ) : fire (trunc s) i = (fire s i).map trunc := by
  cases hs : fire s i with
  | some t => exact trunc_fire hs
  | none =>
    rw [Option.map_none, Option.eq_none_iff_forall_ne_some]
    intro t' h
    rcases fire_eq_some_iff.mp h with ⟨l, x, hp, hl, -⟩ | ⟨l, x, hp, hl, -⟩
    · obtain ⟨r, hr⟩ := cutAt_eq_cons hp
      rw [fire_eq_some_iff.mpr (Or.inl ⟨l, r, hr, hl, rfl⟩)] at hs
      cases hs
    · obtain ⟨r, hr⟩ := cutAt_eq_cons hp
      rw [fire_eq_some_iff.mpr (Or.inr ⟨l, r, hr, hl, rfl⟩)] at hs
      cases hs

theorem trunc_reach {s t : State L Θ} (h : system.Reach s t) :
    system.Reach (trunc s) (trunc t) := by
  induction h with
  | refl => exact LTS.Reach.refl _ _
  | tail _ hm ih =>
    obtain ⟨i, hi⟩ := hm
    exact ih.tail (a := i) (trunc_fire hi)

theorem reach_of_trunc {s t' : State L Θ} (h : system.Reach (trunc s) t') :
    ∃ t, system.Reach s t ∧ trunc t = t' := by
  induction h with
  | refl => exact ⟨s, LTS.Reach.refl _ _, rfl⟩
  | tail _ hm ih =>
    obtain ⟨t, hst, rfl⟩ := ih
    obtain ⟨i, hi⟩ := hm
    have hi' : (fire t i).map trunc = some _ := (fire_trunc t i).symm.trans hi
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hi'
    exact ⟨u, hst.tail (a := i) hu, rfl⟩

/-- The reachable states of `cut P` are the truncations of the reachable states of `P`. -/
theorem cut_reach_iff {P : Θ → List (Op L)} {t' : State L Θ} :
    system.Reach (root (cut P)) t' ↔ ∃ s, system.Reach (root P) s ∧ trunc s = t' := by
  rw [← trunc_root]
  exact ⟨reach_of_trunc, fun ⟨s, hs, ht⟩ => ht ▸ trunc_reach hs⟩

private theorem step_program {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    ∃ op, s.program k = op :: t.program k ∧ ∀ j, j ≠ k → t.program j = s.program j := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hp, -, rfl⟩ | ⟨l, rest, hp, -, rfl⟩
  · exact ⟨_, by simpa using hp, fun j hj => by simp [Function.update_of_ne hj]⟩
  · exact ⟨_, by simpa using hp, fun j hj => by simp [Function.update_of_ne hj]⟩

/-- The executed prefix of each thread is a prefix of its cut word. -/
theorem reach_prefix {P : Θ → List (Op L)} {s : State L Θ} (h : system.Reach (root P) s)
    (i : Θ) : ∃ u, P i = u ++ s.program i ∧ cut P i = u ++ (trunc s).program i := by
  induction h generalizing i with
  | refl => exact ⟨[], rfl, by rw [trunc_root]; rfl⟩
  | tail _ hm ih =>
    rename_i s t _
    obtain ⟨k, hk⟩ := hm
    obtain ⟨u, hP, hc⟩ := ih i
    obtain ⟨op, hs, hother⟩ := step_program hk
    obtain ⟨op', hs', hother'⟩ := step_program (show system.step _ k _ from trunc_fire hk)
    by_cases hik : i = k
    · subst hik
      obtain ⟨x, hx⟩ := cutAt_cons (heldBy s i) op (t.program i)
      have hx' : (trunc s).program i = op :: x := by simp [trunc, hs, hx]
      rw [hx', List.cons.injEq] at hs'
      refine ⟨u ++ [op], by rw [hP, hs]; simp, ?_⟩
      rw [hc, hx', hs'.2]
      simp
    · exact ⟨u, by rw [hP, hother i hik], by rw [hc, hother' i hik]⟩

/-- A reachable thread with a re-acquire never finishes. -/
theorem cut_unfinished {P : Θ → List (Op L)} {s : State L Θ} (h : system.Reach (root P) s)
    {i : Θ} (hcut : cut P i ≠ P i) : s.program i ≠ [] := by
  intro hnil
  obtain ⟨u, hP, hc⟩ := reach_prefix h i
  have : (trunc s).program i = [] := by simp [trunc, hnil, cutAt]
  rw [hnil] at hP
  rw [this] at hc
  exact hcut (by rw [hc, hP])

/-- The truncation is injective on reachable states. -/
theorem trunc_injOn {P : Θ → List (Op L)} {s s' : State L Θ} (hs : system.Reach (root P) s)
    (hs' : system.Reach (root P) s') (h : trunc s = trunc s') : s = s' := by
  have hprog : s.program = s'.program := by
    funext i
    obtain ⟨u, hP, hc⟩ := reach_prefix hs i
    obtain ⟨u', hP', hc'⟩ := reach_prefix hs' i
    rw [h] at hc
    have hu : u = u' := List.append_cancel_right (hc.symm.trans hc')
    subst hu
    exact List.append_cancel_left (hP.symm.trans hP')
  have hhold : s.holder = s'.holder := by
    have := congrArg State.holder h
    simpa [trunc] using this
  cases s
  cases s'
  simp_all

/-! ## Stuck states and wait-for edges -/

theorem waitsFor_trunc_iff {s : State L Θ} {i j : Θ} :
    WaitsFor (trunc s) i j ↔ WaitsFor s i j := by
  constructor
  · rintro ⟨l, x, hp, hl⟩
    obtain ⟨r, hr⟩ := cutAt_eq_cons hp
    exact ⟨l, r, hr, hl⟩
  · rintro ⟨l, r, hp, hl⟩
    obtain ⟨x, hx⟩ := cutAt_cons (heldBy s i) (.acquire l) r
    exact ⟨l, x, by simp [trunc, hp, hx], hl⟩

theorem waitCycle_trunc_iff {s : State L Θ} : WaitCycle (trunc s) ↔ WaitCycle s := by
  have : WaitsFor (trunc s) = WaitsFor s := by
    funext i j
    exact propext waitsFor_trunc_iff
  simp only [WaitCycle, this]

theorem final_trunc_iff {s : State L Θ} : Final (trunc s) ↔ Final s := by
  simp [Final, trunc, cutAt_eq_nil]

theorem terminal_trunc_iff {s : State L Θ} : system.Terminal (trunc s) ↔ system.Terminal s := by
  simp only [terminal_iff, fire_trunc, Option.map_eq_none_iff]

theorem stuck_trunc_iff {s : State L Θ} :
    Stuck system Final (trunc s) ↔ Stuck system Final s := by
  simp only [Stuck, terminal_trunc_iff, final_trunc_iff]

/-- Stuck reachability agrees for `P` and `cut P`. -/
theorem cut_stuck_iff {P : Θ → List (Op L)} :
    (∃ s, system.Reach (root P) s ∧ Stuck system Final s) ↔
      ∃ t, system.Reach (root (cut P)) t ∧ Stuck system Final t := by
  constructor
  · rintro ⟨s, hs, hst⟩
    exact ⟨trunc s, cut_reach_iff.mpr ⟨s, hs, rfl⟩, stuck_trunc_iff.mpr hst⟩
  · rintro ⟨t, ht, hst⟩
    obtain ⟨s, hs, rfl⟩ := cut_reach_iff.mp ht
    exact ⟨s, hs, stuck_trunc_iff.mp hst⟩

/-- Deadlock freedom agrees for `P` and `cut P`. -/
theorem deadlockFree_cut_iff {P : Θ → List (Op L)} :
    DeadlockFree system Final (root P) ↔ DeadlockFree system Final (root (cut P)) := by
  simp only [deadlockFree_iff_not_closure_stuck, LTS.closure]
  exact not_congr cut_stuck_iff

/-- A reachable thread at its cut point waits for itself. -/
theorem cutPoint_selfWait {P : Θ → List (Op L)} {s : State L Θ}
    (h : system.Reach (root P) s) {i : Θ} {l : L} (hcut : cut P i ≠ P i)
    (hat : (trunc s).program i = [.acquire l]) :
    s.holder l = some i ∧ WaitsFor s i i ∧ WaitsFor (trunc s) i i ∧ WaitCycle (trunc s) := by
  obtain ⟨r, hr⟩ := cutAt_eq_cons hat
  have hheld : s.holder l = some i := by
    by_contra hl
    have hH : heldBy s i l = false := by simp [heldBy, hl]
    have hat' := hat
    simp only [trunc, hr, cutAt, hH, Bool.false_eq_true, if_false, List.cons.injEq,
      true_and, cutAt_eq_nil] at hat'
    subst hat'
    obtain ⟨u, hP, hc⟩ := reach_prefix h i
    exact hcut (by rw [hc, hat, hP, hr])
  have hw : WaitsFor s i i := ⟨l, r, hr, hheld⟩
  have hw' : WaitsFor (trunc s) i i := waitsFor_trunc_iff.mpr hw
  exact ⟨hheld, hw, hw', ⟨i, .single hw'⟩⟩

/-- With `WF (cut P)` and balance of each uncut thread, a reachable stuck state carries a
wait-for cycle, and so does its truncation. -/
theorem stuck_waitCycle_cut [Finite Θ] {P : Θ → List (Op L)} (wf : WF (cut P))
    (bal : ∀ i, cut P i = P i → held (P i) = ∅) {s : State L Θ}
    (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) :
    WaitCycle s ∧ WaitCycle (trunc s) := by
  have hreach' : system.Reach (root (cut P)) (trunc s) := cut_reach_iff.mpr ⟨s, hreach, rfl⟩
  have hstuck' := stuck_trunc_iff.mpr hstuck
  obtain ⟨i, hi⟩ : ∃ i, (trunc s).program i ≠ [] := by
    by_contra hne
    exact hstuck'.2 fun i => by simpa using (not_exists.mp hne) i
  rcases terminal_cycle_or_leak wf hreach' hstuck'.1 hi with ⟨j, -, hj⟩ | ⟨j, hij, hj⟩
  · exact ⟨waitCycle_trunc_iff.mp ⟨j, hj⟩, ⟨j, hj⟩⟩
  · exfalso
    obtain ⟨k, -, l, x, -, hl⟩ := Relation.TransGen.tail'_iff.mp hij
    have hsj : s.program j = [] := by simpa [trunc, cutAt_eq_nil] using hj
    obtain ⟨u, hP, hc⟩ := reach_prefix hreach j
    rw [hsj, List.append_nil] at hP
    rw [hj, List.append_nil] at hc
    have hbal := bal j (by rw [hc, hP])
    obtain ⟨u', hP', hH⟩ := tracks_of_reach hreach j
    rw [hsj, List.append_nil] at hP'
    have hmem := (hH l).mp hl
    rw [← hP', hbal] at hmem
    simp at hmem

/-- For `WF (cut P)` and balanced uncut threads, deadlock freedom is the absence of a
reachable wait-for cycle. -/
theorem deadlockFree_iff_no_waitCycle_cut [Fintype Θ] {P : Θ → List (Op L)}
    (wf : WF (cut P)) (bal : ∀ i, cut P i = P i → held (P i) = ∅) :
    DeadlockFree system Final (root P) ↔ system.interior (fun t => ¬WaitCycle t) (root P) := by
  refine ⟨no_waitCycle_of_deadlockFree, fun h => ?_⟩
  rw [deadlockFree_iff_not_closure_stuck]
  rintro ⟨s, hs, hstuck⟩
  exact h hs (stuck_waitCycle_cut wf bal hs hstuck).1

end Minerva.Process.Deadlock.Cut

/-- info: 'Minerva.Process.Deadlock.Cut.cutAt_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cutAt_cons

/-- info: 'Minerva.Process.Deadlock.Cut.cutAt_eq_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cutAt_eq_cons

/-- info: 'Minerva.Process.Deadlock.Cut.cutAt_eq_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cutAt_eq_nil

/-- info: 'Minerva.Process.Deadlock.Cut.cutAt_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cutAt_prefix

/-- info: 'Minerva.Process.Deadlock.Cut.wf_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.wf_cut

/-- info: 'Minerva.Process.Deadlock.Cut.trunc_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.trunc_root

/-- info: 'Minerva.Process.Deadlock.Cut.trunc_fire' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.trunc_fire

/-- info: 'Minerva.Process.Deadlock.Cut.fire_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.fire_trunc

/-- info: 'Minerva.Process.Deadlock.Cut.trunc_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.trunc_reach

/-- info: 'Minerva.Process.Deadlock.Cut.reach_of_trunc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.reach_of_trunc

/-- info: 'Minerva.Process.Deadlock.Cut.cut_reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cut_reach_iff

/-- info: 'Minerva.Process.Deadlock.Cut.reach_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.reach_prefix

/-- info: 'Minerva.Process.Deadlock.Cut.cut_unfinished' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cut_unfinished

/-- info: 'Minerva.Process.Deadlock.Cut.trunc_injOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.trunc_injOn

/-- info: 'Minerva.Process.Deadlock.Cut.waitsFor_trunc_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.waitsFor_trunc_iff

/-- info: 'Minerva.Process.Deadlock.Cut.waitCycle_trunc_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.waitCycle_trunc_iff

/-- info: 'Minerva.Process.Deadlock.Cut.final_trunc_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.final_trunc_iff

/-- info: 'Minerva.Process.Deadlock.Cut.terminal_trunc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.terminal_trunc_iff

/-- info: 'Minerva.Process.Deadlock.Cut.stuck_trunc_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.stuck_trunc_iff

/-- info: 'Minerva.Process.Deadlock.Cut.cut_stuck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cut_stuck_iff

/-- info: 'Minerva.Process.Deadlock.Cut.deadlockFree_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.deadlockFree_cut_iff

/-- info: 'Minerva.Process.Deadlock.Cut.cutPoint_selfWait' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.cutPoint_selfWait

/-- info: 'Minerva.Process.Deadlock.Cut.stuck_waitCycle_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.stuck_waitCycle_cut

/-- info: 'Minerva.Process.Deadlock.Cut.deadlockFree_iff_no_waitCycle_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Cut.deadlockFree_iff_no_waitCycle_cut
