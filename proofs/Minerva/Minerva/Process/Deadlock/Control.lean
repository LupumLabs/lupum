import Minerva.Process.Deadlock.Reduction

/-!
# Lock programs presented by control states

## The question

A reachable state of `Locks.system` is a tuple of program suffixes with a holder map.
Proofs about one fixed family of scripts need the position of each thread and the
locks it holds there, not the suffix lists. Can a family be given once as a control
automaton, so that reachability, terminal states and the static predicates are read
off the automaton?

## What the module owns

* `Presentation L Θ C`: for each thread a type of control states with a successor
  `next` (one operation and the next control state, or none at the end), the
  remaining program `prog` and the held set `hold`, with the laws that bind them.
* `Presentation.lts`: the configurations `∀ i, C i` with one step per enabled
  operation. An acquire is enabled when no thread holds the lock.
* `Rep`: a state of `Locks.system` shows a configuration. `Rep.step`, `Rep.of_step`:
  the two systems step together. `Rep.reach`, `Rep.of_reach`: so do their runs.
  `Rep.terminal_iff`, `Rep.final_iff`: terminal and final states agree.
* `stuck_reachable_iff`: from a root that shows `c₀`, a reachable stuck state of the
  scripts is a reachable terminal configuration with an unfinished thread.
* `wf_of`, `balanced_of`, `noReacquire_of`: the static predicates of the presented
  scripts.
* `Exclusive`, `Exclusive.reach`: no lock has two holders, along every run.
* `LocalRun`, `LocalRun.reach`: one thread runs alone through locks that the other
  threads leave free. `reach_mix`: threads of a finite set move one after another.
  `reach_all`: every thread runs alone through locks that the others never hold.

## Non-claims

The presentation is supplied by the user of the module; nothing here builds one from
a script. `Rep` is a relation, not a function: the holder map of a state is not
computed from a configuration. These are model theorems over the script semantics of
`Locks`. They make no claim about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.
-/

namespace Minerva.Process.Deadlock.Control

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L Θ : Type*} {C : Θ → Type*}

/-- Control states for the threads of a lock program. `next` gives the operation at a
control state and the state after it. `prog` is the remaining program and `hold` the
held set. A finished thread holds nothing, and a release is of a held lock. -/
structure Presentation (L Θ : Type*) (C : Θ → Type*) [DecidableEq L] where
  next : ∀ i, C i → Option (Op L × C i)
  prog : ∀ i, C i → List (Op L)
  hold : ∀ i, C i → Finset L
  prog_none : ∀ i c, next i c = none → prog i c = []
  prog_some : ∀ i c op d, next i c = some (op, d) → prog i c = op :: prog i d
  hold_none : ∀ i c, next i c = none → hold i c = ∅
  hold_some : ∀ i c op d, next i c = some (op, d) → hold i d = record (hold i c) op
  release_mem : ∀ i c l d, next i c = some (.release l, d) → l ∈ hold i c

namespace Presentation

section Static

variable [DecidableEq L] (𝔭 : Presentation L Θ C)

/-- A state shows a configuration: the programs are the remaining programs and each
thread holds its held set. -/
def Rep (c : ∀ i, C i) (s : State L Θ) : Prop :=
  (∀ i, s.program i = 𝔭.prog i (c i)) ∧ ∀ l i, s.holder l = some i ↔ l ∈ 𝔭.hold i (c i)

/-- No lock is in two held sets. -/
def Exclusive (c : ∀ i, C i) : Prop :=
  ∀ i j l, l ∈ 𝔭.hold i (c i) → l ∈ 𝔭.hold j (c j) → i = j

variable {𝔭}

/-- The root shows a configuration whose programs are the scripts and whose held sets
are empty. -/
theorem rep_root {P : Θ → List (Op L)} {c : ∀ i, C i} (hP : ∀ i, 𝔭.prog i (c i) = P i)
    (hH : ∀ i, 𝔭.hold i (c i) = ∅) : 𝔭.Rep c (root P) :=
  ⟨fun i => (hP i).symm, fun l i => by simp [root, hH i]⟩

/-- A state that shows a configuration has one holder for each lock. -/
theorem Rep.exclusive {c : ∀ i, C i} {s : State L Θ} (h : 𝔭.Rep c s) : 𝔭.Exclusive c :=
  fun i j l hi hj => Option.some.inj (((h.2 l i).mpr hi).symm.trans ((h.2 l j).mpr hj))

/-- A state is final exactly when every thread is at the end of its control. -/
theorem Rep.final_iff {c : ∀ i, C i} {s : State L Θ} (h : 𝔭.Rep c s) :
    Final s ↔ ∀ i, 𝔭.next i (c i) = none := by
  refine forall_congr' fun i => ?_
  rw [h.1 i]
  cases hn : 𝔭.next i (c i) with
  | none => simp [𝔭.prog_none i _ hn]
  | some od => simp [𝔭.prog_some i _ od.1 od.2 hn]

/-- Empty held sets are exclusive. -/
theorem exclusive_of_empty {c : ∀ i, C i} (h : ∀ i, 𝔭.hold i (c i) = ∅) : 𝔭.Exclusive c :=
  fun i _ l hi _ => by simp [h i] at hi

/-! ## Static predicates -/

/-- Each release along a remaining program is of a held lock. -/
theorem along_release (i : Θ) :
    ∀ (n : ℕ) (c : C i), (𝔭.prog i c).length = n → Along releaseOk (𝔭.hold i c) (𝔭.prog i c)
  | n, c, hlen => by
    cases hn : 𝔭.next i c with
    | none => rw [𝔭.prog_none i c hn]; trivial
    | some od =>
      obtain ⟨op, d⟩ := od
      have hp := 𝔭.prog_some i c op d hn
      rw [hp]
      have hlen' : (𝔭.prog i d).length = n - 1 := by rw [hp] at hlen; simp at hlen; omega
      refine ⟨?_, ?_⟩
      · cases op with
        | acquire l => trivial
        | release l => exact 𝔭.release_mem i c l d hn
      · rw [← 𝔭.hold_some i c op d hn]
        have : n - 1 < n := by rw [hp] at hlen; simp at hlen; omega
        exact along_release i (n - 1) d hlen'

/-- A remaining program returns every held lock. -/
theorem foldl_prog (i : Θ) :
    ∀ (n : ℕ) (c : C i), (𝔭.prog i c).length = n →
      (𝔭.prog i c).foldl record (𝔭.hold i c) = ∅
  | n, c, hlen => by
    cases hn : 𝔭.next i c with
    | none => rw [𝔭.prog_none i c hn, List.foldl_nil, 𝔭.hold_none i c hn]
    | some od =>
      obtain ⟨op, d⟩ := od
      have hp := 𝔭.prog_some i c op d hn
      have hlen' : (𝔭.prog i d).length = n - 1 := by rw [hp] at hlen; simp at hlen; omega
      have : n - 1 < n := by rw [hp] at hlen; simp at hlen; omega
      rw [hp, List.foldl_cons, ← 𝔭.hold_some i c op d hn]
      exact foldl_prog i (n - 1) d hlen'

/-- No acquire along a remaining program is of a held lock, when no control state
acquires a lock that it holds. -/
theorem along_acquire (hacq : ∀ i c l d, 𝔭.next i c = some (.acquire l, d) → l ∉ 𝔭.hold i c)
    (i : Θ) :
    ∀ (n : ℕ) (c : C i), (𝔭.prog i c).length = n →
      ∀ u l v, 𝔭.prog i c = u ++ .acquire l :: v → l ∉ u.foldl record (𝔭.hold i c)
  | n, c, hlen, u, l, v, hsplit => by
    cases hn : 𝔭.next i c with
    | none => rw [𝔭.prog_none i c hn] at hsplit; simp at hsplit
    | some od =>
      obtain ⟨op, d⟩ := od
      have hp := 𝔭.prog_some i c op d hn
      rw [hp] at hsplit
      cases u with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj hsplit
        exact hacq i c l d hn
      | cons x u =>
        obtain ⟨rfl, hrest⟩ := List.cons.inj hsplit
        have hlen' : (𝔭.prog i d).length = n - 1 := by rw [hp] at hlen; simp at hlen; omega
        have : n - 1 < n := by rw [hp] at hlen; simp at hlen; omega
        rw [List.foldl_cons, ← 𝔭.hold_some i c _ d hn]
        exact along_acquire hacq i (n - 1) d hlen' u l v hrest

variable {P : Θ → List (Op L)} {c₀ : ∀ i, C i}

/-- The presented scripts release only held locks. -/
theorem wf_of (hP : ∀ i, 𝔭.prog i (c₀ i) = P i) (hH : ∀ i, 𝔭.hold i (c₀ i) = ∅) : WF P := by
  rw [wf_iff]
  intro i
  rw [← hP i, ← hH i]
  exact along_release i _ _ rfl

/-- The presented scripts end with no lock held. -/
theorem balanced_of (hP : ∀ i, 𝔭.prog i (c₀ i) = P i) (hH : ∀ i, 𝔭.hold i (c₀ i) = ∅) :
    Balanced P := by
  intro i
  have h := foldl_prog (𝔭 := 𝔭) i _ (c₀ i) rfl
  rwa [hP i, hH i] at h

/-- The presented scripts never acquire a lock that the thread holds. -/
theorem noReacquire_of (hP : ∀ i, 𝔭.prog i (c₀ i) = P i) (hH : ∀ i, 𝔭.hold i (c₀ i) = ∅)
    (hacq : ∀ i c l d, 𝔭.next i c = some (.acquire l, d) → l ∉ 𝔭.hold i c) :
    Reduction.NoReacquire P := by
  intro i u l v hsplit
  show l ∉ u.foldl record ∅
  rw [← hH i]
  exact along_acquire hacq i _ _ rfl u l v (by rw [hP i, hsplit])

/-! ## Runs of one thread -/

/-- Thread `i` runs alone from one control state to another. Each acquire is of a lock
in `free` that the thread does not hold. -/
inductive LocalRun (𝔭 : Presentation L Θ C) (i : Θ) (free : L → Prop) : C i → C i → Prop
  | refl (a : C i) : LocalRun 𝔭 i free a a
  | head {a b d : C i} {op : Op L} (hn : 𝔭.next i a = some (op, b))
      (hfree : ∀ l, op = .acquire l → free l ∧ l ∉ 𝔭.hold i a)
      (rest : LocalRun 𝔭 i free b d) : LocalRun 𝔭 i free a d

theorem LocalRun.trans {i : Θ} {free : L → Prop} {a b d : C i}
    (h₁ : LocalRun 𝔭 i free a b) (h₂ : LocalRun 𝔭 i free b d) : LocalRun 𝔭 i free a d := by
  induction h₁ with
  | refl => exact h₂
  | head hn hfree _ ih => exact .head hn hfree (ih h₂)

theorem LocalRun.mono {i : Θ} {free free' : L → Prop} {a b : C i}
    (h : LocalRun 𝔭 i free a b) (hff : ∀ l, free l → free' l) : LocalRun 𝔭 i free' a b := by
  induction h with
  | refl => exact .refl _
  | head hn hfree _ ih => exact .head hn (fun l hl => ⟨hff l (hfree l hl).1, (hfree l hl).2⟩) ih

/-- One operation as a run. -/
theorem LocalRun.single {i : Θ} {free : L → Prop} {a b : C i} {op : Op L}
    (hn : 𝔭.next i a = some (op, b)) (hfree : ∀ l, op = .acquire l → free l ∧ l ∉ 𝔭.hold i a) :
    LocalRun 𝔭 i free a b :=
  .head hn hfree (.refl _)

end Static

section Dynamic

variable [DecidableEq L] [DecidableEq Θ] (𝔭 : Presentation L Θ C)

/-- Thread `i` takes its next operation. An acquire needs the lock free. -/
def Step (c : ∀ i, C i) (i : Θ) (c' : ∀ i, C i) : Prop :=
  ∃ op d, 𝔭.next i (c i) = some (op, d) ∧ c' = Function.update c i d ∧
    ∀ l, op = .acquire l → ∀ j, l ∉ 𝔭.hold j (c j)

/-- The configurations as a transition system, labelled by the moving thread. -/
def lts : LTS (∀ i, C i) Θ :=
  ⟨𝔭.Step⟩

variable {𝔭}

/-- A step of the scripts is a step of the configuration. -/
theorem Rep.step {c : ∀ i, C i} {s t : State L Θ} {i : Θ} (h : 𝔭.Rep c s)
    (hst : system.step s i t) : ∃ c', 𝔭.Step c i c' ∧ 𝔭.Rep c' t := by
  obtain ⟨hprog, hhold⟩ := h
  have hp := hprog i
  rcases fire_eq_some_iff.mp hst with ⟨l, rest, hs, hfree, rfl⟩ | ⟨l, rest, hs, hmine, rfl⟩
  · cases hn : 𝔭.next i (c i) with
    | none => rw [hs, 𝔭.prog_none i _ hn] at hp; cases hp
    | some od =>
      obtain ⟨op, d⟩ := od
      rw [hs, 𝔭.prog_some i _ op d hn] at hp
      obtain ⟨rfl, rfl⟩ := List.cons.inj hp
      have hen : ∀ j, l ∉ 𝔭.hold j (c j) := fun j hj => by
        rw [(hhold l j).mpr hj] at hfree
        cases hfree
      refine ⟨Function.update c i d, ⟨_, d, hn, rfl, fun l' hl' j => ?_⟩, fun j => ?_,
        fun l' j => ?_⟩
      · cases hl'
        exact hen j
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hprog j]
      · have hd := 𝔭.hold_some i _ _ d hn
        by_cases hl' : l' = l
        · subst hl'
          by_cases hj : j = i
          · subst hj
            simp [hd, record]
          · simp only [Function.update_self, Option.some.injEq, Function.update_of_ne hj]
            exact ⟨fun h => absurd h.symm hj, fun h => absurd h (hen j)⟩
        · by_cases hj : j = i
          · subst hj
            simp [hd, record, hhold l' j, hl']
          · simp [Function.update_of_ne hl', Function.update_of_ne hj, hhold l' j]
  · cases hn : 𝔭.next i (c i) with
    | none => rw [hs, 𝔭.prog_none i _ hn] at hp; cases hp
    | some od =>
      obtain ⟨op, d⟩ := od
      rw [hs, 𝔭.prog_some i _ op d hn] at hp
      obtain ⟨rfl, rfl⟩ := List.cons.inj hp
      refine ⟨Function.update c i d, ⟨_, d, hn, rfl, fun l' hl' => by cases hl'⟩, fun j => ?_,
        fun l' j => ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp
        · simp [Function.update_of_ne hj, hprog j]
      · have hd := 𝔭.hold_some i _ _ d hn
        by_cases hl' : l' = l
        · subst hl'
          by_cases hj : j = i
          · subst hj
            simp [hd, record]
          · simp only [Function.update_self, reduceCtorEq, Function.update_of_ne hj, false_iff]
            intro hj'
            rw [(hhold l' j).mpr hj'] at hmine
            exact hj (Option.some.inj hmine)
        · by_cases hj : j = i
          · subst hj
            simp [hd, record, hhold l' j, hl']
          · simp [Function.update_of_ne hl', Function.update_of_ne hj, hhold l' j]

/-- A step of the configuration is a step of the scripts. -/
theorem Rep.of_step {c c' : ∀ i, C i} {s : State L Θ} {i : Θ} (h : 𝔭.Rep c s)
    (hst : 𝔭.Step c i c') : ∃ t, system.step s i t ∧ 𝔭.Rep c' t := by
  obtain ⟨op, d, hn, rfl, hen⟩ := hst
  have hp : s.program i = op :: 𝔭.prog i d := by rw [h.1 i, 𝔭.prog_some i _ op d hn]
  have hfire : ∃ t, system.step s i t := by
    cases op with
    | acquire l =>
      have hfree : s.holder l = none := by
        cases hh : s.holder l with
        | none => rfl
        | some j => exact absurd ((h.2 l j).mp hh) (hen l rfl j)
      exact ⟨_, fire_eq_some_iff.mpr (Or.inl ⟨l, _, hp, hfree, rfl⟩)⟩
    | release l =>
      exact ⟨_, fire_eq_some_iff.mpr
        (Or.inr ⟨l, _, hp, (h.2 l i).mpr (𝔭.release_mem i _ l d hn), rfl⟩)⟩
  obtain ⟨t, ht⟩ := hfire
  obtain ⟨c'', ⟨op', d', hn', rfl, -⟩, hrep⟩ := h.step ht
  rw [hn] at hn'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hn')
  exact ⟨t, ht, hrep⟩

/-- A run of the scripts is a run of the configuration. -/
theorem Rep.reach {c : ∀ i, C i} {s t : State L Θ} (h : 𝔭.Rep c s)
    (hst : system.Reach s t) : ∃ c', 𝔭.lts.Reach c c' ∧ 𝔭.Rep c' t := by
  induction hst with
  | refl => exact ⟨c, .refl _ _, h⟩
  | tail _ hstep ih =>
    obtain ⟨c', hreach, hrep⟩ := ih
    obtain ⟨i, hstep⟩ := hstep
    obtain ⟨c'', hs, hrep'⟩ := hrep.step hstep
    exact ⟨c'', hreach.tail (a := i) hs, hrep'⟩

/-- A run of the configuration is a run of the scripts. -/
theorem Rep.of_reach {c c' : ∀ i, C i} {s : State L Θ} (h : 𝔭.Rep c s)
    (hcc : 𝔭.lts.Reach c c') : ∃ t, system.Reach s t ∧ 𝔭.Rep c' t := by
  induction hcc with
  | refl => exact ⟨s, .refl _ _, h⟩
  | tail _ hstep ih =>
    obtain ⟨t, hreach, hrep⟩ := ih
    obtain ⟨i, hstep⟩ := hstep
    obtain ⟨t', hs, hrep'⟩ := hrep.of_step hstep
    exact ⟨t', hreach.tail (a := i) hs, hrep'⟩

/-- Terminal states and terminal configurations agree. -/
theorem Rep.terminal_iff {c : ∀ i, C i} {s : State L Θ} (h : 𝔭.Rep c s) :
    system.Terminal s ↔ 𝔭.lts.Terminal c := by
  constructor
  · intro hs i c' hstep
    obtain ⟨t, ht, -⟩ := h.of_step hstep
    exact hs i t ht
  · intro hc i t hstep
    obtain ⟨c', hc', -⟩ := h.step hstep
    exact hc i c' hc'

/-- Stuck reachability of the scripts is stuck reachability of the configuration: a
reachable terminal configuration with an unfinished thread. -/
theorem stuck_reachable_iff {P : Θ → List (Op L)} {c₀ : ∀ i, C i}
    (h : 𝔭.Rep c₀ (root P)) :
    (∃ s, system.Reach (root P) s ∧ Stuck system Final s) ↔
      ∃ c, 𝔭.lts.Reach c₀ c ∧ 𝔭.lts.Terminal c ∧ ∃ i, 𝔭.next i (c i) ≠ none := by
  constructor
  · rintro ⟨s, hreach, hterm, hfin⟩
    obtain ⟨c, hc, hrep⟩ := h.reach hreach
    refine ⟨c, hc, hrep.terminal_iff.mp hterm, ?_⟩
    by_contra hall
    exact hfin (hrep.final_iff.mpr fun i => by_contra fun hi => hall ⟨i, hi⟩)
  · rintro ⟨c, hreach, hterm, i, hi⟩
    obtain ⟨s, hs, hrep⟩ := h.of_reach hreach
    exact ⟨s, hs, hrep.terminal_iff.mpr hterm, fun hfin => hi (hrep.final_iff.mp hfin i)⟩

/-- A lock has one holder along every run of the configuration. -/
theorem Exclusive.step {c c' : ∀ i, C i} {i : Θ} (h : 𝔭.Exclusive c) (hst : 𝔭.Step c i c') :
    𝔭.Exclusive c' := by
  obtain ⟨op, d, hn, rfl, hen⟩ := hst
  have hd := 𝔭.hold_some i _ _ d hn
  have key : ∀ j l, j ≠ i → l ∈ 𝔭.hold i d → l ∈ 𝔭.hold j (c j) → False := by
    intro j l hj hl hlj
    rw [hd] at hl
    cases op with
    | acquire m =>
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hen l rfl j hlj
      · exact hj (h j i l hlj hl)
    | release m => exact hj (h j i l hlj (Finset.mem_of_mem_erase hl))
  intro j k l hj hk
  by_cases hji : j = i
  · by_cases hki : k = i
    · rw [hji, hki]
    · subst hji
      rw [Function.update_self] at hj
      rw [Function.update_of_ne hki] at hk
      exact (key k l hki hj hk).elim
  · by_cases hki : k = i
    · subst hki
      rw [Function.update_self] at hk
      rw [Function.update_of_ne hji] at hj
      exact (key j l hji hk hj).elim
    · rw [Function.update_of_ne hji] at hj
      rw [Function.update_of_ne hki] at hk
      exact h j k l hj hk

theorem Exclusive.reach {c c' : ∀ i, C i} (h : 𝔭.Exclusive c) (hcc : 𝔭.lts.Reach c c') :
    𝔭.Exclusive c' := by
  induction hcc with
  | refl => exact h
  | tail _ hstep ih =>
    obtain ⟨i, hstep⟩ := hstep
    exact ih.step hstep

/-! ## Runs of the configuration -/

/-- A run of one thread is a run of the configuration when the other threads hold no
lock of `free`. -/
theorem LocalRun.reach {i : Θ} {free : L → Prop} {a b : C i} (h : LocalRun 𝔭 i free a b)
    {c : ∀ i, C i} (hc : c i = a) (hfree : ∀ l, free l → ∀ j, j ≠ i → l ∉ 𝔭.hold j (c j)) :
    𝔭.lts.Reach c (Function.update c i b) := by
  induction h generalizing c with
  | refl =>
    rw [← hc, Function.update_eq_self]
    exact .refl _ _
  | @head a b d op hn hf _ ih =>
    have hstep : 𝔭.lts.step c i (Function.update c i b) := by
      refine ⟨op, b, by rw [hc]; exact hn, rfl, fun l hl j => ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [hc]
        exact (hf l hl).2
      · exact hfree l (hf l hl).1 j hj
    have := ih (c := Function.update c i b) (by simp) fun l hl j hj => by
      rw [Function.update_of_ne hj]
      exact hfree l hl j hj
    rw [Function.update_idem] at this
    exact LTS.Reach.head hstep this

/-- Threads of a finite set move one after another, each from the old configuration to
the new one, whatever part of the set has moved before. -/
theorem reach_mix (c c' : ∀ i, C i) (S : Finset Θ)
    (h : ∀ T : Finset Θ, T ⊆ S → ∀ i ∈ S, i ∉ T →
      𝔭.lts.Reach (fun j => if j ∈ T then c' j else c j)
        (fun j => if j ∈ insert i T then c' j else c j)) :
    𝔭.lts.Reach c (fun j => if j ∈ S then c' j else c j) := by
  suffices key : ∀ T : Finset Θ, T ⊆ S →
      𝔭.lts.Reach c (fun j => if j ∈ T then c' j else c j) from key S subset_rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simpa using LTS.Reach.refl 𝔭.lts c
  | insert i T hi ih =>
    intro hsub
    have hT : T ⊆ S := (Finset.subset_insert i T).trans hsub
    exact (ih hT).trans (h T hT i (hsub (Finset.mem_insert_self i T)) hi)

/-- All threads move, each alone through locks that the other threads leave free
before and after their own moves. -/
theorem reach_all [Fintype Θ] (c c' : ∀ i, C i) (free : Θ → L → Prop)
    (hrun : ∀ i, LocalRun 𝔭 i (free i) (c i) (c' i))
    (hfree : ∀ i l, free i l → ∀ j, j ≠ i → l ∉ 𝔭.hold j (c j) ∧ l ∉ 𝔭.hold j (c' j)) :
    𝔭.lts.Reach c c' := by
  have h := reach_mix (𝔭 := 𝔭) c c' Finset.univ fun T _ i _ hi => ?_
  · simpa using h
  · have hrun' := (hrun i).reach (c := fun j => if j ∈ T then c' j else c j) (by simp [hi])
      fun l hl j hj => by
        by_cases hjT : j ∈ T
        · simp only [hjT, if_true]
          exact (hfree i l hl j hj).2
        · simp only [hjT, if_false]
          exact (hfree i l hl j hj).1
    convert hrun' using 1
    funext j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Finset.mem_insert, hji]

end Dynamic

end Presentation

end Minerva.Process.Deadlock.Control

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.rep_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.rep_root

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.exclusive

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.final_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.final_iff

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.exclusive_of_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.exclusive_of_empty

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.along_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.along_release

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.foldl_prog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.foldl_prog

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.along_acquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.along_acquire

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.wf_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.wf_of

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.balanced_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.balanced_of

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.noReacquire_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.noReacquire_of

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.LocalRun.trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.LocalRun.trans

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.LocalRun.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.LocalRun.mono

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.LocalRun.single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.LocalRun.single

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.step

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.of_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.of_step

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.reach

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.of_reach

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Rep.terminal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Rep.terminal_iff

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.stuck_reachable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.stuck_reachable_iff

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Exclusive.step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Exclusive.step

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.Exclusive.reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.Exclusive.reach

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.LocalRun.reach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.LocalRun.reach

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.reach_mix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.reach_mix

/-- info: 'Minerva.Process.Deadlock.Control.Presentation.reach_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Control.Presentation.reach_all
