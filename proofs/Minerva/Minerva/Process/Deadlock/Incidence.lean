import Minerva.Process.Deadlock.SharingRing

/-!
# Deadlock lives on a cycle of the thread-lock incidence graph

## The question

`SharingRing` shows that a stuck state is reachable iff the restriction to the threads of some
ring of the sharing graph reaches one. Consecutive threads of a ring share some lock, and one
lock can serve several of its edges. In the bipartite incidence graph of threads and locks, where
a thread is joined to every lock its word mentions, does a deadlock live on one cycle, with
distinct threads and distinct locks?

## What the module owns

* `IncCycle P`: a cycle of the incidence graph through at least two threads, given by distinct
  threads `thread k` and distinct locks `lock k`, lock `k` mentioned by the words of threads `k`
  and `k + 1` (indices modulo `len + 2`); `IncCycle.threads`, its set of threads.
* `IncCycle.ring`: the thread list of an incidence cycle is a ring of the sharing graph.
* `mentions_of_waiting`, `mentions_of_holder`: in a tracked state a thread mentions the lock it
  waits at and every lock it holds.
* `self_or_incCycle_of_waitCycle`: a wait-for cycle of a reachable state is a self-wait whose
  thread sticks alone, or it gives an incidence cycle whose threads stick.
* `stuck_iff_incidence_restrict`: for `WF`, `Balanced` programs over a finite thread type, a
  stuck state is reachable iff the restriction to one thread, or to the threads of some
  incidence cycle, reaches one.
* `deadlockFree_of_incidence_acyclic`: with `Reduction.NoReacquire` as well, a program with no
  incidence cycle is deadlock free, with no exploration.
* `stuck_iff_small_incidence`: if every incidence cycle has at most `c ≥ 1` threads, deadlock is
  decided on sets of at most `c` threads.

## Proof

`Locks.stuck_waitCycle` gives a wait-for cycle of a reachable stuck state, and
`exists_period_list` one period `t₀ → t₁ → … → t₀` of it. With `c ≥ 2` threads, `tₖ` waits at a
lock `mₖ` held by `tₖ₊₁`. A lock has one holder and the threads are distinct, so the locks `mₖ`
are distinct, and `t₀ m₀ t₁ m₁ …` is a cycle of length `2c` of the incidence graph. The period is
closed under waiting, so `Projection.stuck_restrict_of_cycle` sticks the restriction to its
threads; the converse is `Projection.stuck_of_restrict`.

## Non-claims

No complexity bound is stated. That an incidence cycle has at most as many threads as there are
locks follows from `lock_inj` but is not stated as a theorem. The predecessors below give
sufficient conditions, or work in a restricted model; this module proves the exact equivalence
for `WF`, `Balanced` words, with re-acquisition allowed. These are model theorems over the
script semantics of `Locks`. They make no claim about a Rust program.

## Citations

A. W. Roscoe, The Theory and Practice of Concurrency, Prentice Hall, 1997, section 13.4, Rule 14
and the paragraph on biconnected components (a sufficient condition for deadlock freedom of CSP
networks). M. Yannakakis, C. H. Papadimitriou, H. T. Kung, Locking policies: safety and freedom
from deadlock, 20th IEEE Symposium on Foundations of Computer Science (FOCS), 1979, Theorem 10;
M. Yannakakis, Freedom from deadlock of safe locking policies, SIAM Journal on Computing 11
(1982), Theorem 5 (safe transactions that lock each entity once).
-/
namespace Minerva.Process.Deadlock.Sharing

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L Θ : Type*}

/-- A cycle of the thread-lock incidence graph through at least two threads: distinct threads
`thread k`, distinct locks `lock k`, and lock `k` occurs in the words of threads `k` and `k + 1`
(indices mod `len + 2`). -/
structure IncCycle (P : Θ → List (Op L)) where
  len : ℕ
  thread : Fin (len + 2) → Θ
  lock : Fin (len + 2) → L
  thread_inj : Function.Injective thread
  lock_inj : Function.Injective lock
  here : ∀ k, Mentions (P (thread k)) (lock k)
  next : ∀ k, Mentions (P (thread (k + 1))) (lock k)

variable [DecidableEq L] [DecidableEq Θ]

/-- The thread set of an incidence cycle. -/
def IncCycle.threads [Fintype Θ] {P : Θ → List (Op L)} (c : IncCycle P) : Finset Θ :=
  Finset.univ.image c.thread

/-! ## Wait-for edges as incidences -/

omit [DecidableEq Θ] in
/-- In a tracked state, a thread mentions the lock it waits at. -/
theorem mentions_of_waiting {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s) {i : Θ}
    {l : L} {rest : List (Op L)} (h : s.program i = .acquire l :: rest) : Mentions (P i) l := by
  obtain ⟨u, hP, -⟩ := hs i
  rw [hP, h]
  exact Or.inl (by simp)

omit [DecidableEq Θ] in
/-- In a tracked state, the holder of a lock mentions it. -/
theorem mentions_of_holder {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s) {j : Θ}
    {l : L} (h : s.holder l = some j) : Mentions (P j) l := by
  obtain ⟨u, hP, hH⟩ := hs j
  rw [hP]
  exact Or.inl (List.mem_append_left _ (acquire_mem_of_mem_alph (held_subset_alph u ((hH l).mp h))))

/-- A wait-for cycle of a reachable state is a self-wait whose thread sticks alone, or it gives an
incidence cycle whose threads stick. -/
theorem self_or_incCycle_of_waitCycle [Fintype Θ] {P : Θ → List (Op L)} {s : State L Θ}
    (hs : system.Reach (root P) s) {j : Θ} (hj : Relation.TransGen (WaitsFor s) j j) :
    (∃ i, WaitsFor s i i ∧ system.closure (Stuck system Final) (root (restrict P {i}))) ∨
      ∃ c : IncCycle P, system.closure (Stuck system Final) (root (restrict P c.threads)) := by
  obtain ⟨l, hjl, hnd, hch, hlast, hcl⟩ :=
    exists_period_list (R := WaitsFor s) (fun _ _ _ => waitsFor_functional) hj
  have hT := tracks_of_reach hs
  have hne : l ≠ [] := List.ne_nil_of_mem hjl
  by_cases h1 : l.length = 1
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain rfl : j = a := List.mem_singleton.mp hjl
    have hself : ∀ y, WaitsFor s j y → y = j := fun y hy =>
      List.mem_singleton.mp (hcl j (List.mem_singleton_self j) y hy)
    obtain ⟨b, hjb, -⟩ := Relation.TransGen.head'_iff.mp hj
    refine .inl ⟨j, hself b hjb ▸ hjb, stuck_restrict_of_cycle hs subset_rfl
      (fun x hx y hxy => ?_) (Finset.mem_singleton_self j) hj⟩
    rw [Finset.mem_singleton] at hx ⊢
    subst hx
    exact hself y hxy
  · obtain ⟨len, hlen⟩ : ∃ len, l.length = len + 2 :=
      ⟨l.length - 2, by have := List.length_pos_of_ne_nil hne; omega⟩
    let thread : Fin (len + 2) → Θ := fun k => l[k.1]'(by rw [hlen]; exact k.2)
    have hwait : ∀ k : Fin (len + 2), WaitsFor s (thread k) (thread (k + 1)) := by
      intro k
      rcases Nat.lt_or_ge (k.1 + 1) (len + 2) with hk | hk
      · have hv : (k + 1).1 = k.1 + 1 := by
          rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hk]
        simp only [thread, hv]
        exact (hch.getElem k.1 (by omega)).1
      · obtain rfl : k = Fin.last _ := Fin.ext (by simp; omega)
        rw [Fin.last_add_one]
        have := (hlast hne h1).1
        rw [List.getLast_eq_getElem, List.head_eq_getElem] at this
        simpa [thread, hlen] using this
    have hwait' : ∀ k : Fin (len + 2), ∃ m rest, s.program (thread k) = .acquire m :: rest ∧
        s.holder m = some (thread (k + 1)) := hwait
    choose lock rest hprog hhold using hwait'
    have hinj : Function.Injective thread := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
    have hlinj : Function.Injective lock := by
      intro a b hab
      have h := hhold a
      rw [hab, hhold b] at h
      exact add_right_cancel (hinj (Option.some.inj h)).symm
    refine .inr ⟨⟨len, thread, lock, hinj, hlinj, fun k => mentions_of_waiting hT (hprog k),
      fun k => mentions_of_holder hT (hhold k)⟩,
      stuck_restrict_of_cycle hs subset_rfl (fun x hx y hxy => ?_) ?_ hj⟩
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
      rw [waitsFor_functional hxy (hwait k)]
      exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_univ _, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hjl
      exact Finset.mem_image.mpr ⟨⟨i, hlen ▸ hi⟩, Finset.mem_univ _, rfl⟩

/-! ## The theorems -/

omit [DecidableEq L] [DecidableEq Θ] in
/-- Every incidence cycle is a ring of the sharing graph (on its thread list). -/
theorem IncCycle.ring {P : Θ → List (Op L)} (c : IncCycle P) :
    Ring P (List.ofFn c.thread) := by
  refine ⟨List.nodup_ofFn.mpr c.thread_inj, List.isChain_iff_getElem.mpr fun i hi => ?_,
    fun h _ => ?_⟩
  · have hi' : i + 1 < c.len + 2 := by simpa using hi
    simp only [List.getElem_ofFn]
    have hv : (⟨i, by omega⟩ : Fin (c.len + 2)) + 1 = ⟨i + 1, hi'⟩ :=
      Fin.ext (by rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt hi'])
    refine ⟨fun h => ?_, c.lock ⟨i, by omega⟩, c.here _, hv ▸ c.next _⟩
    have := congrArg Fin.val (c.thread_inj h)
    simp at this
  · rw [List.getLast_ofFn, List.head_ofFn]
    have hl : (⟨c.len + 2 - 1, by omega⟩ : Fin (c.len + 2)) = Fin.last _ := Fin.ext (by simp)
    have h0 : (⟨0, by omega⟩ : Fin (c.len + 2)) = Fin.last _ + 1 := by
      rw [Fin.last_add_one]; rfl
    rw [hl, h0]
    refine ⟨fun h => ?_, c.lock (Fin.last _), c.here _, c.next _⟩
    have := congrArg Fin.val (c.thread_inj h)
    simp at this

/-- The incidence form: a stuck state is reachable iff the restriction to one thread, or to the
threads of some incidence cycle, reaches one. -/
theorem stuck_iff_incidence_restrict [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔
      (∃ i, system.closure (Stuck system Final) (root (restrict P {i}))) ∨
        ∃ c : IncCycle P, system.closure (Stuck system Final) (root (restrict P c.threads)) := by
  refine ⟨fun ⟨s, hs, hstuck⟩ => ?_, fun h => ?_⟩
  · obtain ⟨j, hj⟩ := stuck_waitCycle wf bal hs hstuck
    rcases self_or_incCycle_of_waitCycle hs hj with ⟨i, -, h⟩ | h
    · exact .inl ⟨i, h⟩
    · exact .inr h
  · rcases h with ⟨i, h⟩ | ⟨c, h⟩
    · exact stuck_of_restrict wf bal _ h
    · exact stuck_of_restrict wf bal _ h

/-- An acyclic incidence graph and no re-acquire of a held lock: deadlock free, with no
exploration. -/
theorem deadlockFree_of_incidence_acyclic [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) (nr : Reduction.NoReacquire P) (hacyc : IsEmpty (IncCycle P)) :
    DeadlockFree system Final (root P) := by
  rw [deadlockFree_iff_not_closure_stuck]
  rintro ⟨s, hs, hstuck⟩
  obtain ⟨j, hj⟩ := stuck_waitCycle wf bal hs hstuck
  rcases self_or_incCycle_of_waitCycle hs hj with ⟨i, hii, -⟩ | ⟨c, -⟩
  · exact not_waitsFor_self nr (tracks_of_reach hs) i hii
  · exact hacyc.false c

/-- If every incidence cycle has at most `c` threads (`c ≥ 1`), deadlock is decided on sets of at
most `c` threads. The incidence circumference is `2c`; `c` is at most the number of locks
(`lock_inj`), which is the mutex case of Fajstrup's cutoff. -/
theorem stuck_iff_small_incidence [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) {c : ℕ} (hc1 : 1 ≤ c) (hc : ∀ x : IncCycle P, x.len + 2 ≤ c) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ S : Finset Θ, S.card ≤ c ∧ system.closure (Stuck system Final) (root (restrict P S)) := by
  refine ⟨fun h => ?_, fun ⟨S, _, h⟩ => stuck_of_restrict wf bal S h⟩
  rcases (stuck_iff_incidence_restrict wf bal).mp h with ⟨i, h⟩ | ⟨x, h⟩
  · exact ⟨{i}, by rw [Finset.card_singleton]; exact hc1, h⟩
  · refine ⟨x.threads, ?_, h⟩
    calc x.threads.card ≤ (Finset.univ : Finset (Fin (x.len + 2))).card := Finset.card_image_le
      _ = x.len + 2 := by rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ c := hc x

end Minerva.Process.Deadlock.Sharing


/-- info: 'Minerva.Process.Deadlock.Sharing.mentions_of_waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.mentions_of_waiting

/-- info: 'Minerva.Process.Deadlock.Sharing.mentions_of_holder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.mentions_of_holder

/-- info: 'Minerva.Process.Deadlock.Sharing.self_or_incCycle_of_waitCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.self_or_incCycle_of_waitCycle

/-- info: 'Minerva.Process.Deadlock.Sharing.IncCycle.ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.IncCycle.ring

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_iff_incidence_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_iff_incidence_restrict

/-- info: 'Minerva.Process.Deadlock.Sharing.deadlockFree_of_incidence_acyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.deadlockFree_of_incidence_acyclic

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_iff_small_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_iff_small_incidence
