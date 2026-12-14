import Minerva.Process.Deadlock.Projection
import Minerva.Process.Deadlock.Reduction
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# The sharing graph and the forest theorem

## The question

Q488 (a): let the sharing graph of a lock program join two threads whose words have a
lock in common. If it is a forest, is a stuck state reachable iff the restriction to
some edge reaches one, for every number of threads?

## What the module owns

* `Mentions w l` (the lock occurs in the word, as an acquire or a release),
  `Shares P i j` (`i ≠ j` and some lock occurs in both words), and the sharing graph
  `sharing P : SimpleGraph Θ`.
* `exists_two_cycle`: in an acyclic simple graph, a functional relation whose steps
  between distinct points are edges has cycles of length one or two only. Generic
  over the vertex type.
* `waitsFor_functional`; `shares_of_waitsFor`: in a tracked state a thread waits only
  for a thread it shares a lock with; `not_waitsFor_self` under
  `Reduction.NoReacquire`. `exists_pair_of_waitCycle` and `stuck_restrict_pair` join
  them to `Projection`.
* `stuck_iff_pair_of_forest`: for `WF` and `Balanced` programs over a finite thread
  type whose sharing graph is acyclic, a stuck state is reachable iff
  `restrict P {i, j}` reaches one for some `i = j` or some sharing pair.
  `stuck_iff_edge_of_forest`: with `NoReacquire` as well, iff some sharing pair does.

## Proof

`Locks.stuck_waitCycle` gives a wait-for cycle in a reachable stuck state. `WaitsFor`
is functional, and a step between distinct threads is a sharing edge: the holder
acquired the awaited lock in its executed prefix. Below the minimal period, the
iterates of the wait-for map are distinct and form a path back to the start. With
three or more threads the closing edge is a second path between its ends, against
`IsAcyclic.path_unique`. So the cycle is `a → b → a`, with `a = b` allowed. Its forward
closure is `{a, b}`, and `Projection.stuck_restrict_of_cycle` gives a stuck state of
`restrict P {a, b}`. The converse is `Projection.stuck_of_restrict`. The case `a = b` is
a re-acquire, which `NoReacquire` excludes.

## Non-claims

The edge form needs `NoReacquire`: a lone thread `+a +a -a` is stuck and its sharing
graph has no edge. Both theorems keep `WF` and `Balanced`, the premises of
`stuck_waitCycle` and `stuck_of_restrict`. The pair form without them is not proved
here; an exact search on small programs, kept outside the repository (register O178),
finds no counterexample. The module states no complexity bound (the L bound of Q488 is
HAND, via Q414), no maze form over `Exclusion.Maze`, and nothing on sharing graphs with
a cycle, where the pair criterion fails (dining philosophers on a triangle); `SharingRing`
treats them. These are model theorems over the script semantics of `Locks`. They make no
claim about a Rust program.

## Citations

None. The hand argument is the avenues scout of 15 November 2026, S2, a research note
outside the repository.
-/

namespace Minerva.Process.Deadlock.Sharing

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L Θ : Type*}

/-- The lock `l` occurs in the word `w`, as an acquire or a release. -/
def Mentions (w : List (Op L)) (l : L) : Prop :=
  .acquire l ∈ w ∨ .release l ∈ w

/-- Distinct threads whose words have a lock in common. -/
def Shares (P : Θ → List (Op L)) (i j : Θ) : Prop :=
  i ≠ j ∧ ∃ l, Mentions (P i) l ∧ Mentions (P j) l

/-- The sharing graph. -/
def sharing (P : Θ → List (Op L)) : SimpleGraph Θ where
  Adj := Shares P
  symm := ⟨fun _ _ ⟨h, l, hi, hj⟩ => ⟨Ne.symm h, l, hj, hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## Cycles of a functional relation in a forest -/

/-- In a forest, a functional relation whose steps between distinct points are edges has
cycles of length one or two only. -/
theorem exists_two_cycle {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {R : V → V → Prop} (hfun : ∀ a b c, R a b → R a c → b = c)
    (hadj : ∀ a b, R a b → a ≠ b → G.Adj a b) {j : V} (hj : Relation.TransGen R j j) :
    ∃ a b, R a b ∧ R b a := by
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
  -- The orbit below the period is a path back to `j`.
  have hpath : ∀ k < n, ∃ p : G.Walk (f^[k] j) j, p.IsPath ∧ p.length = k ∧
      ∀ v ∈ p.support, ∃ i ≤ k, v = f^[i] j := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨.nil, .nil, rfl, fun v hv => ⟨0, le_rfl, by simpa using hv⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, hp, hlen, hsupp⟩ := ih (by omega)
      have hne : f^[k] j ≠ f^[k + 1] j := fun h => by
        have := hinj (by omega) hk h
        omega
      have hadj' : G.Adj (f^[k + 1] j) (f^[k] j) := (hadj _ _ (hstep k (by omega)) hne).symm
      refine ⟨.cons hadj' p, ?_, by simp [hlen], ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨hp, fun hmem => ?_⟩
        obtain ⟨i, hi, hv⟩ := hsupp _ hmem
        have := hinj hk (by omega) hv
        omega
      · intro v hv
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨k + 1, le_rfl, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := hsupp v hv
          exact ⟨i, by omega, rfl⟩
  have h2 : n ≤ 2 := by
    by_contra h3
    obtain ⟨p, hp, hlen, -⟩ := hpath (n - 1) (by omega)
    have hne : f^[n - 1] j ≠ j := fun h => by
      have := hinj (a := n - 1) (b := 0) (by omega) hn (by simpa using h)
      omega
    have hlast : R (f^[n - 1] j) j := by
      have := hstep (n - 1) (by omega)
      rwa [Nat.sub_add_cancel hn, hfn] at this
    have := congrArg (fun q : G.Path _ _ => q.1.length)
      (hG.path_unique ⟨p, hp⟩ (SimpleGraph.Path.singleton (hadj _ _ hlast hne)))
    simp only [SimpleGraph.Path.singleton, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil, hlen] at this
    omega
  rcases (by omega : n = 1 ∨ n = 2) with h1 | h1 <;> rw [h1] at hfn
  · have h1 : f j = j := by simpa using hfn
    refine ⟨j, j, ?_, ?_⟩ <;> simpa [h1] using hstep 0 hm
  · refine ⟨j, f j, by simpa using hstep 0 hm, ?_⟩
    simpa [hfn] using hstep 1 (by omega)

/-! ## Wait-for edges are sharing edges -/

theorem acquire_mem_of_mem_alph [DecidableEq L] {w : List (Op L)} {l : L} (h : l ∈ alph w) :
    .acquire l ∈ w := by
  induction w with
  | nil => simp [alph] at h
  | cons op w ih =>
    cases op with
    | acquire m =>
      rw [alph, Finset.mem_insert] at h
      rcases h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)
    | release m => exact List.mem_cons_of_mem _ (ih h)

/-- A thread waits for at most one thread. -/
theorem waitsFor_functional {s : State L Θ} {i j k : Θ} (hj : WaitsFor s i j)
    (hk : WaitsFor s i k) : j = k := by
  obtain ⟨l, r, hi, hl⟩ := hj
  obtain ⟨l', r', hi', hl'⟩ := hk
  rw [hi, List.cons.injEq, Op.acquire.injEq] at hi'
  rw [← hi'.1, hl] at hl'
  exact Option.some.inj hl'

variable [DecidableEq L]

/-- In a tracked state, a thread waits only for a thread it shares a lock with. -/
theorem shares_of_waitsFor {P : Θ → List (Op L)} {s : State L Θ} (hs : Tracks P s) {i j : Θ}
    (h : WaitsFor s i j) (hij : i ≠ j) : Shares P i j := by
  obtain ⟨l, rest, hprog, hl⟩ := h
  refine ⟨hij, l, Or.inl ?_, Or.inl ?_⟩
  · obtain ⟨u, hP, -⟩ := hs i
    rw [hP, hprog]
    simp
  · obtain ⟨u, hP, hH⟩ := hs j
    rw [hP]
    exact List.mem_append_left _ (acquire_mem_of_mem_alph (held_subset_alph u ((hH l).mp hl)))

/-- Without a re-acquire, no tracked thread waits for itself. -/
theorem not_waitsFor_self {P : Θ → List (Op L)} (nr : Reduction.NoReacquire P)
    {s : State L Θ} (hs : Tracks P s) (i : Θ) : ¬WaitsFor s i i := by
  rintro ⟨l, rest, hprog, hl⟩
  obtain ⟨u, hP, hH⟩ := hs i
  exact nr i u l rest (hprog ▸ hP) ((hH l).mp hl)

variable [DecidableEq Θ]

/-- A wait-for cycle of a reachable state, in a forest sharing graph, has one or two
threads. -/
theorem exists_pair_of_waitCycle {P : Θ → List (Op L)} (hf : (sharing P).IsAcyclic)
    {s : State L Θ} (hs : system.Reach (root P) s) (hc : WaitCycle s) :
    ∃ a b, WaitsFor s a b ∧ WaitsFor s b a := by
  obtain ⟨j, hj⟩ := hc
  exact exists_two_cycle hf (fun _ _ _ => waitsFor_functional)
    (fun _ _ h hne => shares_of_waitsFor (tracks_of_reach hs) h hne) hj

/-- A two-thread wait-for cycle gives a stuck state of the restriction to its threads. -/
theorem stuck_restrict_pair [Fintype Θ] {P : Θ → List (Op L)} {s : State L Θ}
    (hs : system.Reach (root P) s) {a b : Θ} (hab : WaitsFor s a b) (hba : WaitsFor s b a) :
    system.closure (Stuck system Final) (root (restrict P {a, b})) := by
  refine stuck_restrict_of_cycle hs subset_rfl (fun x hx y hxy => ?_)
    (Finset.mem_insert_self a {b}) (.tail (.single hab) hba)
  rcases Finset.mem_insert.mp hx with rfl | hx
  · simp [waitsFor_functional hxy hab]
  · rw [Finset.mem_singleton] at hx
    subst hx
    simp [waitsFor_functional hxy hba]

/-! ## The forest theorem -/

/-- For `WF`, `Balanced` programs with a forest sharing graph, a stuck state is reachable
iff the restriction to one thread or to two sharing threads reaches one. -/
theorem stuck_iff_pair_of_forest [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) (hf : (sharing P).IsAcyclic) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ i j, (i = j ∨ Shares P i j) ∧
        system.closure (Stuck system Final) (root (restrict P {i, j})) := by
  refine ⟨fun ⟨s, hs, hstuck⟩ => ?_, fun ⟨_, _, _, h⟩ => stuck_of_restrict wf bal _ h⟩
  obtain ⟨a, b, hab, hba⟩ := exists_pair_of_waitCycle hf hs (stuck_waitCycle wf bal hs hstuck)
  refine ⟨a, b, ?_, stuck_restrict_pair hs hab hba⟩
  by_cases h : a = b
  · exact .inl h
  · exact .inr (shares_of_waitsFor (tracks_of_reach hs) hab h)

/-- With no re-acquire, the pair is an edge of the sharing graph. -/
theorem stuck_iff_edge_of_forest [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) (nr : Reduction.NoReacquire P) (hf : (sharing P).IsAcyclic) :
    system.closure (Stuck system Final) (root P) ↔
      ∃ i j, Shares P i j ∧ system.closure (Stuck system Final) (root (restrict P {i, j})) := by
  refine ⟨fun ⟨s, hs, hstuck⟩ => ?_, fun ⟨_, _, _, h⟩ => stuck_of_restrict wf bal _ h⟩
  obtain ⟨a, b, hab, hba⟩ := exists_pair_of_waitCycle hf hs (stuck_waitCycle wf bal hs hstuck)
  have hT := tracks_of_reach hs
  have hne : a ≠ b := by
    rintro rfl
    exact not_waitsFor_self nr hT a hab
  exact ⟨a, b, shares_of_waitsFor hT hab hne, stuck_restrict_pair hs hab hba⟩

end Minerva.Process.Deadlock.Sharing

/-- info: 'Minerva.Process.Deadlock.Sharing.exists_two_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.exists_two_cycle

/-- info: 'Minerva.Process.Deadlock.Sharing.acquire_mem_of_mem_alph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.acquire_mem_of_mem_alph

/-- info: 'Minerva.Process.Deadlock.Sharing.waitsFor_functional' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.waitsFor_functional

/-- info: 'Minerva.Process.Deadlock.Sharing.shares_of_waitsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.shares_of_waitsFor

/-- info: 'Minerva.Process.Deadlock.Sharing.not_waitsFor_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.not_waitsFor_self

/-- info: 'Minerva.Process.Deadlock.Sharing.exists_pair_of_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.exists_pair_of_waitCycle

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_restrict_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_restrict_pair

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_iff_pair_of_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_iff_pair_of_forest

/-- info: 'Minerva.Process.Deadlock.Sharing.stuck_iff_edge_of_forest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Sharing.stuck_iff_edge_of_forest
