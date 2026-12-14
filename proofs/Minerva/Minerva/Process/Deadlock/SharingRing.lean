import Minerva.Process.Deadlock.Sharing

/-!
# Deadlock lives on a ring of the sharing graph

## The question

`Sharing` shows that on a forest sharing graph a stuck state is reachable iff the restriction to
one thread or to one edge reaches one. What replaces the edge when the sharing graph has cycles?
A wait-for cycle visits distinct threads, each sharing a lock with the next and the last with the
first. Is a stuck state reachable iff the restriction to the threads of some such ring reaches
one, for every number of threads?

## What the module owns

* `Ring P l`: the list `l` of threads has no duplicate, consecutive entries share a lock, and if
  it has more than one entry the last shares a lock with the first.
* `exists_period_list`: from a point on a cycle of a functional relation, one period of its orbit
  as a list of distinct points, each related to the next and the last to the first, closed under
  the relation. Generic over the point type.
* `stuck_iff_ring_restrict`: for `WF`, `Balanced` programs over a finite thread type, a stuck
  state is reachable iff `restrict P l.toFinset` reaches one for some nonempty ring `l`.
* `stuck_iff_small_restrict`: if every ring has at most `c` threads, a stuck state is reachable
  iff the restriction to some set of at most `c` threads reaches one.

## Non-claims

No complexity bound is stated. Rings of length one and two are single threads and sharing pairs,
so the forest theorem is the case where no ring is longer. Nothing is claimed about which rings
carry a deadlock. These are model theorems over the script semantics of `Locks`.

## Citations

None. Hand argument: the avenues scout of 15 November 2026, A1, a research note outside the
repository (register O193); its finite check G1 covers 37,400 programs.
-/

namespace Minerva.Process.Deadlock.Sharing

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L Θ : Type*}

/-- A ring of the sharing graph: no duplicate, consecutive threads share a lock, and with more
than one thread the last shares a lock with the first. -/
def Ring (P : Θ → List (Op L)) (l : List Θ) : Prop :=
  l.Nodup ∧ l.IsChain (Shares P) ∧
    ∀ h : l ≠ [], l.length ≠ 1 → Shares P (l.getLast h) (l.head h)

/-! ## One period of a functional orbit -/

/-- From a point on a cycle of a functional relation, one period of its orbit is a list of
distinct points, each related to the next, the last to the first, and closed under the
relation. -/
theorem exists_period_list {V : Type*} {R : V → V → Prop}
    (hfun : ∀ a b c, R a b → R a c → b = c) {j : V} (hj : Relation.TransGen R j j) :
    ∃ l : List V, j ∈ l ∧ l.Nodup ∧ l.IsChain (fun a b => R a b ∧ a ≠ b) ∧
      (∀ h : l ≠ [], l.length ≠ 1 → R (l.getLast h) (l.head h) ∧ l.getLast h ≠ l.head h) ∧
      ∀ x ∈ l, ∀ y, R x y → y ∈ l := by
  classical
  have hex : ∀ a, ∃ b, (∃ c, R a c) → R a b := fun a =>
    if h : ∃ c, R a c then ⟨h.choose, fun _ => h.choose_spec⟩ else ⟨a, fun h' => (h h').elim⟩
  choose f hf using hex
  have hR : ∀ {a b}, R a b → f a = b := fun h => hfun _ _ _ (hf _ ⟨_, h⟩) h
  -- An `R`-path is an `f`-orbit segment.
  have orbit : ∀ {a b}, Relation.TransGen R a b →
      ∃ m, 0 < m ∧ f^[m] a = b ∧ ∀ k < m, R (f^[k] a) (f^[k + 1] a) := by
    intro a b h
    induction h with
    | single h =>
      refine ⟨1, one_pos, hR h, fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      simpa [hR h] using h
    | tail _ hcd ih =>
      obtain ⟨m, hm, hmc, hk⟩ := ih
      refine ⟨m + 1, m.succ_pos, by rw [Function.iterate_succ_apply', hmc, hR hcd],
        fun k hk' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · exact hk k hk'
      · rw [Function.iterate_succ_apply', hmc, hR hcd]
        exact hcd
  obtain ⟨m, hm, hmj, hstep⟩ := orbit hj
  have hper : Function.IsPeriodicPt f m j := hmj
  have hn : 0 < Function.minimalPeriod f j := hper.minimalPeriod_pos hm
  have hnm : Function.minimalPeriod f j ≤ m := hper.minimalPeriod_le hm
  have hfn : f^[Function.minimalPeriod f j] j = j := Function.iterate_minimalPeriod
  have hinj : ∀ {a b}, a < Function.minimalPeriod f j → b < Function.minimalPeriod f j →
      f^[a] j = f^[b] j → a = b := fun ha hb h =>
    (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha hb).mp h
  set n := Function.minimalPeriod f j
  refine ⟨(List.range n).map (f^[·] j), List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩,
    List.nodup_range.map_on fun a ha b hb h =>
      hinj (List.mem_range.mp ha) (List.mem_range.mp hb) h, ?_, fun h h1 => ?_, ?_⟩
  · rw [List.isChain_map, List.isChain_range]
    intro k hk
    refine ⟨hstep k (by omega), fun h => ?_⟩
    have := hinj (by omega) (by omega) h
    omega
  · simp only [List.length_map, List.length_range] at h1
    simp only [List.getLast_map, List.getLast_range, List.head_map, List.head_range,
      Function.iterate_zero, id_eq]
    refine ⟨?_, fun h => ?_⟩
    · have := hstep (n - 1) (by omega)
      rwa [Nat.sub_add_cancel hn, hfn] at this
    · have := hinj (a := n - 1) (b := 0) (by omega) hn (by simpa using h)
      omega
  · simp only [List.mem_map, List.mem_range]
    rintro _ ⟨k, hk, rfl⟩ y hy
    rw [← hR hy, ← Function.iterate_succ_apply' f k j]
    rcases Nat.lt_or_ge (k + 1) n with hk' | hk'
    · exact ⟨k + 1, hk', rfl⟩
    · exact ⟨0, hn, by rw [show k.succ = n by omega, hfn]; rfl⟩

variable [DecidableEq L] [DecidableEq Θ]

/-- A stuck state is reachable iff the restriction to the threads of some ring reaches one. -/
theorem stuck_iff_ring_restrict [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ l : List Θ, l ≠ [] ∧ Ring P l ∧
        system.closure (Stuck system Final) (root (restrict P l.toFinset)) := by
  refine ⟨fun ⟨s, hs, hstuck⟩ => ?_, fun ⟨_, _, _, h⟩ => stuck_of_restrict wf bal _ h⟩
  obtain ⟨j, hj⟩ := stuck_waitCycle wf bal hs hstuck
  obtain ⟨l, hjl, hnd, hch, hlast, hcl⟩ :=
    exists_period_list (R := WaitsFor s) (fun _ _ _ => waitsFor_functional) hj
  have hT := tracks_of_reach hs
  refine ⟨l, List.ne_nil_of_mem hjl,
    ⟨hnd, hch.imp fun _ _ h => shares_of_waitsFor hT h.1 h.2, fun h h1 =>
      shares_of_waitsFor hT (hlast h h1).1 (hlast h h1).2⟩,
    stuck_restrict_of_cycle hs subset_rfl (fun x hx y hxy => ?_) (List.mem_toFinset.mpr hjl) hj⟩
  exact List.mem_toFinset.mpr (hcl x (List.mem_toFinset.mp hx) y hxy)

/-- If every ring has at most `c` threads, deadlock is decided on sets of at most `c`
threads. -/
theorem stuck_iff_small_restrict [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) {c : ℕ} (hc : ∀ l, Ring P l → l.length ≤ c) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ S : Finset Θ, S.card ≤ c ∧
        system.closure (Stuck system Final) (root (restrict P S)) := by
  refine ⟨fun h => ?_, fun ⟨S, _, h⟩ => stuck_of_restrict wf bal S h⟩
  obtain ⟨l, -, hl, h⟩ := (stuck_iff_ring_restrict wf bal).mp h
  exact ⟨l.toFinset, (List.toFinset_card_of_nodup hl.1).trans_le (hc l hl), h⟩

end Minerva.Process.Deadlock.Sharing

/-- info: 'Minerva.Process.Deadlock.Sharing.exists_period_list' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.exists_period_list

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_iff_ring_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_iff_ring_restrict

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_iff_small_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_iff_small_restrict
