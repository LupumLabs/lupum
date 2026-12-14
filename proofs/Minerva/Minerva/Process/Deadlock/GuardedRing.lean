import Minerva.Process.Deadlock.Guarded
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Abel

/-!
# One word that needs every copy: the guarded ring

## The question

`Guarded.stuck_copies_iff` bounds the roles of a deadlock by the number of copies.
Is the bound attained for every size, or do two or three copies of one word already
show every deadlock that more copies can reach?

## What the module owns

* `ring n`: the ring of n + 2 threads over n + 2 locks. Thread i runs
  `+i +(i+1) -(i+1) -i`, with indices modulo n + 2.
* `ring_stuck`: every thread takes its own lock; then each waits for the next.
* `ring_restrict_deadlockFree`: without thread j the ring is ordered. Count the locks
  from j + 1; each remaining thread acquires upwards (`Locks.deadlockFree_of_ordered`).
* `stuck_restrict_ring_iff`: a projection of the ring reaches a stuck state iff it keeps
  every thread.
* `stuck_copies_ring_iff`: the copies of the guarded word of the ring reach a stuck
  state iff there are at least n + 2 of them. `ring_word_length`: the word has
  6 (n + 2) operations, over the 2 (n + 2) locks of `Fin (n + 2) ⊕ Fin (n + 2)`.

## Non-claims

The family shows that no fixed number of copies decides stuck reachability of one
word, and that the population bound of `Guarded.stuck_copies_iff` is exact at every
size. It does not show that the per-word cap `(alph w).card` of the copy theorem is
sharp: the word acquires 2 (n + 2) locks and needs n + 2 copies. It states no
complexity bound. These are model theorems over the script semantics of `Locks`. They
make no claim about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.GuardedRing

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {n : ℕ} {Θ : Type*}

/-- Thread `i` of the ring: its own lock, then the next one. -/
def ring (n : ℕ) (i : Fin (n + 2)) : List (Op (Fin (n + 2))) :=
  [.acquire i, .acquire (i + 1), .release (i + 1), .release i]

theorem succ_ne (i : Fin (n + 2)) : i + 1 ≠ i := fun h => by simp at h

theorem ring_wf : WF (ring n) :=
  (wf_iff _).mpr fun i => by simp [ring, Along, releaseOk, record]

theorem ring_balanced : Balanced (ring n) := fun i => by
  simp [ring, held, record]

/-! ## The whole ring is stuck -/

/-- The threads of `S` hold their own locks. -/
def firsts (S : Finset (Fin (n + 2))) : State (Fin (n + 2)) (Fin (n + 2)) :=
  ⟨fun i => if i ∈ S then [.acquire (i + 1), .release (i + 1), .release i] else ring n i,
    fun a => if a ∈ S then some a else none⟩

theorem reach_firsts (S : Finset (Fin (n + 2))) : system.Reach (root (ring n)) (firsts S) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : firsts (∅ : Finset (Fin (n + 2))) = root (ring n) := by simp [firsts, root]
    rw [h]
    exact .refl _ _
  | insert i S hi ih =>
    refine ih.tail (a := i) (fire_eq_some_iff.mpr (Or.inl ⟨i,
      [.acquire (i + 1), .release (i + 1), .release i], by simp [firsts, hi, ring],
      by simp [firsts, hi], ?_⟩))
    simp only [firsts, State.mk.injEq]
    constructor
    · funext x
      by_cases hx : x = i
      · subst hx
        simp
      · simp [hx]
    · funext a
      by_cases ha : a = i
      · subst ha
        simp
      · simp [ha]

/-- The ring reaches a stuck state: each thread holds its lock and waits for the next. -/
theorem ring_stuck : system.closure (Stuck system Final) (root (ring n)) := by
  have hedge : ∀ i : Fin (n + 2), WaitsFor (firsts Finset.univ) i (i + 1) := fun i =>
    ⟨i + 1, [.release (i + 1), .release i], by simp [firsts], by simp [firsts]⟩
  have hpath : ∀ i : Fin (n + 2),
      Relation.ReflTransGen (WaitsFor (firsts Finset.univ)) 0 i := by
    intro i
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih =>
      rw [← Fin.coeSucc_eq_succ]
      exact ih.tail (hedge _)
  have hcyc : WaitCycle (firsts (Finset.univ : Finset (Fin (n + 2)))) :=
    ⟨0, Relation.TransGen.tail' (hpath (Fin.last (n + 1)))
      (by simpa using hedge (Fin.last (n + 1)))⟩
  obtain ⟨z, hz, hstuck⟩ := hcyc.closure_stuck
  exact ⟨z, (reach_firsts _).trans hz, hstuck⟩

/-! ## A proper part of the ring is ordered -/

/-- The position of a lock, counted from `j + 1`. -/
def key (j a : Fin (n + 2)) : ℕ := (a - (j + 1)).val

/-- The lock order that starts after `j`. -/
def after (j : Fin (n + 2)) (a b : Fin (n + 2)) : Prop := key j a < key j b

instance (j : Fin (n + 2)) : IsStrictOrder (Fin (n + 2)) (after j) where
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans

/-- A thread other than `j` acquires upwards in the order that starts after `j`. -/
theorem after_succ {i j : Fin (n + 2)} (h : i ≠ j) : after j i (i + 1) := by
  have hd : i - j ≠ 0 := sub_ne_zero.mpr h
  have h1 : i - (j + 1) = i - j - 1 := by abel
  have h2 : i + 1 - (j + 1) = i - j := by abel
  have hpos : 0 < (i - j).val := Nat.pos_of_ne_zero fun h0 => hd (Fin.ext h0)
  unfold after key
  rw [h1, h2, Fin.coe_sub_one, if_neg hd]
  omega

/-- Without thread `j` the ring is deadlock free. -/
theorem ring_restrict_deadlockFree {I : Finset (Fin (n + 2))} {j : Fin (n + 2)} (hj : j ∉ I) :
    DeadlockFree system Final (root (restrict (ring n) I)) := by
  refine deadlockFree_of_ordered (after j) (wf_restrict ring_wf I)
    (balanced_restrict ring_balanced I) ((ordered_iff _ _).mpr fun i => ?_)
  by_cases hi : i ∈ I
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    simpa [restrict, hi, ring, Along, acquireOk, record] using after_succ hij
  · simp [restrict, hi, Along]

/-- A projection of the ring reaches a stuck state iff it keeps every thread. -/
theorem stuck_restrict_ring_iff (I : Finset (Fin (n + 2))) :
    system.closure (Stuck system Final) (root (restrict (ring n) I)) ↔ I = Finset.univ := by
  constructor
  · intro h
    by_contra hI
    obtain ⟨j, hj⟩ : ∃ j, j ∉ I := by
      by_contra hall
      exact hI (Finset.eq_univ_iff_forall.mpr fun j => by_contra fun hj => hall ⟨j, hj⟩)
    exact deadlockFree_iff_not_closure_stuck.mp (ring_restrict_deadlockFree hj) h
  · rintro rfl
    have hP : restrict (ring n) Finset.univ = ring n := by
      funext i
      simp [restrict]
    rw [hP]
    exact ring_stuck

/-! ## The guarded ring needs every copy -/

/-- The guarded word of the ring has six operations for each thread. -/
theorem ring_word_length :
    (Guarded.word (ring n) (List.finRange (n + 2))).length = 6 * (n + 2) := by
  rw [Guarded.word_length]
  simp [ring]
  omega

/-- The copies of the guarded word of the ring reach a stuck state iff there are at
least as many copies as threads of the ring. -/
theorem stuck_copies_ring_iff [Fintype Θ] [DecidableEq Θ] :
    system.closure (Stuck system Final)
        (root (Guarded.copies Θ (ring n) (List.finRange (n + 2)))) ↔
      n + 2 ≤ Fintype.card Θ := by
  rw [Guarded.stuck_copies_iff ring_wf ring_balanced (List.nodup_finRange _)
    (fun i => List.mem_finRange i)]
  constructor
  · rintro ⟨I, hI, h⟩
    rw [(stuck_restrict_ring_iff I).mp h] at hI
    simpa using hI
  · intro h
    exact ⟨Finset.univ, by simpa using h, (stuck_restrict_ring_iff _).mpr rfl⟩

end Minerva.Process.Deadlock.GuardedRing

/-- info: 'Minerva.Process.Deadlock.GuardedRing.succ_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.succ_ne

/-- info: 'Minerva.Process.Deadlock.GuardedRing.ring_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.ring_wf

/-- info: 'Minerva.Process.Deadlock.GuardedRing.ring_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.ring_balanced

/-- info: 'Minerva.Process.Deadlock.GuardedRing.reach_firsts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.reach_firsts

/-- info: 'Minerva.Process.Deadlock.GuardedRing.ring_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.ring_stuck

/-- info: 'Minerva.Process.Deadlock.GuardedRing.after_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.after_succ

/-- info: 'Minerva.Process.Deadlock.GuardedRing.ring_restrict_deadlockFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.ring_restrict_deadlockFree

/-- info: 'Minerva.Process.Deadlock.GuardedRing.stuck_restrict_ring_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.stuck_restrict_ring_iff

/-- info: 'Minerva.Process.Deadlock.GuardedRing.ring_word_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.ring_word_length

/-- info: 'Minerva.Process.Deadlock.GuardedRing.stuck_copies_ring_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.GuardedRing.stuck_copies_ring_iff
