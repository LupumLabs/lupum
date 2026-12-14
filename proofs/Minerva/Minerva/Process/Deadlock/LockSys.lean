import Minerva.Process.Deadlock.Grid
import Minerva.Process.Cubes.Count
import Minerva.Process.Cubes.Euler
import Minerva.Process.Cubes.JoinsGrid
import Minerva.Process.Cubes.Least
import Minerva.Process.Cubes.PairSys
import Minerva.Process.Cubes.ReduceSem

/-!
# Lock programs as vector systems

## The question

`Grid.Legal` makes a lock program a set of position vectors, but its steps are the legal unit steps
only for well-formed words with no re-acquire (`Grid.enabled_iff_legal`). Which legality predicate
makes every lock program a vector system, with no side condition on its words, and what does the
theory of `Process.Cubes` then give?

## What the module owns

* `soloOk H op`, `Solo u`: a step that a thread holding `H` can take alone; a word that one thread
  can execute alone (an acquire only of a lock not held, a release only of a lock held).
* `lockSys P`: positions inside the words, each prefix executable alone, held sets pairwise
  disjoint. `semOf P`: one semaphore of value one per lock; acquire waits, release signals.
* The bridge: `lockSys_legal_grid`, `enabled_iff_lockSys`, `gReach_iff_reached`, `stuck_iff_dead`,
  `deadlockFree_iff_dead`, `deadlockFree_iff_selected_locks`, `lockSys_legal_iff_sem`,
  `deadlockFree_iff_closed`.
* The corollaries: `pairDetermined_lockSys`, `forwardCube_lockSys`, `cubeAxiom_lockSys`,
  `I2_lockSys`, `eulerTable_eq_classes_lockSys`, `hasJoins_lockSys`, `hasMeets_lockSys`,
  `I3_lockSys`.

## The answer

`lockSys P`. A thread that would re-acquire, or release a lock it does not hold, stops there in the
grid and in the vector system alike. At every legal vector the grid step is the legal unit step
(`enabled_iff_lockSys`), grid reachability is `Reached` (`gReach_iff_reached`), a reachable stuck
state is a reached dead vector with an unfinished thread (`stuck_iff_dead`), and the reductions
of `Cubes.Reduce` decide deadlock (`deadlockFree_iff_selected_locks`). For well-formed words with
no re-acquire the system is the semaphore program `semOf P` (`lockSys_legal_iff_sem`), so closed
thread sets apply (`deadlockFree_iff_closed`).

Legality of `lockSys P` is a conjunction of conditions on one thread and on two threads
(`pairDetermined_lockSys`), so both of Droste's cube axioms and the top-filling axiom hold
(`Cubes.PairSys`); hence the count (`I2_lockSys`, `eulerTable_eq_classes_lockSys`), least common
extensions (`hasJoins_lockSys`), greatest common prefixes (`hasMeets_lockSys`) and the local
least-run test (`I3_lockSys`), with no hypothesis on the words.

* `enabled_iff_lockSys`: by cases on the next operation. An acquire of `l`: `Solo` of the longer
  prefix adds `l ∉ H i`, disjointness adds `l ∉ H j` for the others; together, the grid rule. A
  release of `l`: `Solo` adds `l ∈ H i`, the grid rule; erasing keeps disjointness.
* `lockSys_legal_iff_sem`: under `WF` and `NoReacquire` every prefix is `Solo`
  (`solo_take_of_wf`), and the effect of a `Solo` word on the semaphore of `l` is minus its
  holding of `l` (`delta_map_semOp`); so the value of `l` is one minus its number of holders
  (`value_semOf`).

## Non-claims

* Counting semaphores are not determined by pairs; nothing here is claimed for them.
* Pair graphs of lock programs need not be chordal: two pairs of threads about to take two locks
  give a chordless four-cycle. So the count for lock programs goes through the forward axiom,
  not through `Chordal`.
* The closed-set test (`deadlockFree_iff_closed`) is proved for well-formed words with no
  re-acquire only.
* That classes are sets of linear extensions (`I1`) is not proved.
* These are model theorems over the script semantics of `Locks`, not claims about a Rust program.

## Imports

This is the first module of `Process.Deadlock` to import `Process.Cubes`. `Process.Cubes` imports
nothing from `Process.Deadlock`, so the edge makes no cycle. The `Process.lean` root does not
import this module; the `Minerva.Process.*` glob builds it, and `module-guard-counts.tsv` enrols
it.
-/

namespace Minerva.Process.Deadlock.Grid

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Cubes

section Program

variable {L Θ : Type*} [DecidableEq L] [DecidableEq Θ]

/-- The step `op` can be taken by a thread holding `H`. -/
def soloOk (H : Finset L) : Op L → Prop
  | .acquire l => l ∉ H
  | .release l => l ∈ H

/-- A word one thread can execute alone. -/
def Solo (u : List (Op L)) : Prop := ∀ v op w, u = v ++ op :: w → soloOk (held v) op

/-- The vector system of a lock program: positions inside the words, each prefix executable
alone, held sets pairwise disjoint. -/
def lockSys (P : Θ → List (Op L)) : VSys Θ :=
  ⟨fun x => (∀ i, x i ≤ (P i).length ∧ Solo ((P i).take (x i))) ∧
    ∀ i j, i ≠ j → Disjoint (H P i (x i)) (H P j (x j))⟩

/-- One semaphore of value one per lock; acquire waits, release signals. -/
def semOf (P : Θ → List (Op L)) : SemProgram Θ L :=
  ⟨fun _ => 1, fun i => (P i).map fun
    | .acquire l => SemOp.P l
    | .release l => SemOp.V l⟩

omit [DecidableEq L] in
/-- One step of `i` is the update at `i`. -/
theorem add_vec_single (k : Θ → ℕ) (i : Θ) :
    k + vec [i] = Function.update k i (k i + 1) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [vec_singleton_self]
  · simp [vec_singleton_ne hj, Function.update_of_ne hj]

omit [DecidableEq Θ] in
theorem solo_nil : Solo ([] : List (Op L)) := fun v op w h => by simp at h

omit [DecidableEq Θ] in
/-- `Solo` of a word with one more step. -/
theorem solo_append_singleton {u : List (Op L)} {op : Op L} :
    Solo (u ++ [op]) ↔ Solo u ∧ soloOk (held u) op := by
  constructor
  · intro h
    exact ⟨fun v o w e => h v o (w ++ [op]) (by rw [e]; simp), h u op [] rfl⟩
  · rintro ⟨hu, hop⟩ v o w e
    rcases List.eq_nil_or_concat w with rfl | ⟨w', a, rfl⟩
    · obtain ⟨rfl, h2⟩ := List.append_inj' e rfl
      simp only [List.cons.injEq, and_true] at h2
      exact h2 ▸ hop
    · have e' : u ++ [op] = (v ++ o :: w') ++ [a] := by rw [e]; simp
      exact hu v o w' (List.append_inj' e' rfl).1

omit [DecidableEq Θ] in
/-- `Solo` of a prefix with one more step. -/
theorem solo_take_succ {u : List (Op L)} {n : ℕ} {op : Op L} (h : u[n]? = some op) :
    Solo (u.take (n + 1)) ↔ Solo (u.take n) ∧ soloOk (held (u.take n)) op := by
  rw [List.take_add_one, h, Option.toList_some]
  exact solo_append_singleton

omit [DecidableEq L] in
theorem legal_of_reached {S : VSys Θ} {k : Θ → ℕ} (h : Reached S k) : S.legal k := by
  obtain ⟨r, hr, rfl⟩ := h
  exact isRun_legal hr

omit [DecidableEq L] [DecidableEq Θ] in
/-- The semaphore step of a lock operation. -/
def semOp : Op L → SemOp L
  | .acquire l => SemOp.P l
  | .release l => SemOp.V l

variable (P : Θ → List (Op L))

omit [DecidableEq Θ] in
theorem lockSys_legal_iff {x : Θ → ℕ} : (lockSys P).legal x ↔
    (∀ i, x i ≤ (P i).length ∧ Solo ((P i).take (x i))) ∧
      ∀ i j, i ≠ j → Disjoint (H P i (x i)) (H P j (x j)) := Iff.rfl

omit [DecidableEq Θ] in
theorem lockSys_legal_zero : (lockSys P).legal (fun _ => 0) :=
  ⟨fun _ => ⟨Nat.zero_le _, by simpa using solo_nil⟩, fun _ _ _ => by simp [H, held]⟩

omit [DecidableEq L] [DecidableEq Θ] in
theorem semOf_word (i : Θ) : (semOf P).word i = (P i).map semOp := rfl

omit [DecidableEq Θ] in
/-- Under `WF` and `NoReacquire` every prefix can be executed alone. -/
theorem solo_take_of_wf (wf : WF P) (nr : Reduction.NoReacquire P) (i : Θ) (n : ℕ) :
    Solo ((P i).take n) := by
  intro v op w e
  have hP : P i = v ++ op :: (w ++ (P i).drop n) := by
    calc P i = (P i).take n ++ (P i).drop n := (List.take_append_drop n (P i)).symm
      _ = v ++ op :: (w ++ (P i).drop n) := by rw [e]; simp
  cases op with
  | acquire l => exact nr i v l _ hP
  | release l => exact wf i v l _ hP

omit [DecidableEq Θ] in
/-- The effect of a `Solo` word on the semaphore of `l` is minus its holding of `l`. -/
theorem delta_map_semOp {u : List (Op L)} (hu : Solo u) (l : L) :
    SemProgram.delta l (u.map semOp) = -(if l ∈ held u then 1 else 0) := by
  induction u using List.reverseRecOn with
  | nil => simp [SemProgram.delta, held]
  | append_singleton u op ih =>
    obtain ⟨hu', hop⟩ := solo_append_singleton.mp hu
    rw [List.map_append, SemProgram.delta_append, ih hu', held_append]
    cases op with
    | acquire m =>
      have hm : m ∉ held u := hop
      by_cases h : m = l
      · subst h
        simp [semOp, SemProgram.delta, record, hm]
      · simp [semOp, SemProgram.delta, record, h, Ne.symm h]
    | release m =>
      have hm : m ∈ held u := hop
      by_cases h : m = l
      · subst h
        simp [semOp, SemProgram.delta, record, hm]
      · simp [semOp, SemProgram.delta, record, h, Ne.symm h]

omit [DecidableEq Θ] in
/-- Under `WF` and `NoReacquire` the value of `l` is one minus the number of its holders. -/
theorem value_semOf [Fintype Θ] (wf : WF P) (nr : Reduction.NoReacquire P) (l : L)
    (x : Θ → ℕ) :
    (semOf P).value l x = 1 - ((Finset.univ.filter fun i => l ∈ H P i (x i)).card : ℤ) := by
  have hd : ∀ i, SemProgram.delta l (((semOf P).word i).take (x i)) =
      -(if l ∈ H P i (x i) then 1 else 0) := by
    intro i
    rw [semOf_word, ← List.map_take]
    exact delta_map_semOp (solo_take_of_wf P wf nr i (x i)) l
  have hinit : (semOf P).init l = 1 := rfl
  rw [SemProgram.value, hinit, Finset.sum_congr rfl fun i _ => hd i, Finset.sum_neg_distrib,
    Finset.sum_boole]
  push_cast
  ring

end Program

/-! ## Statements whose `[DecidableEq Θ]` is unused, with explicit binders -/

/-- A legal vector of the system is a legal grid vector. -/
theorem lockSys_legal_grid {L Θ : Type*} [DecidableEq L] [DecidableEq Θ]
    (P : Θ → List (Op L)) {x : Θ → ℕ} (h : (lockSys P).legal x) : Legal P x :=
  ⟨fun i => (h.1 i).1, h.2⟩

/-- Well-formed words with no re-acquire: the vector system is that of the semaphore
program. -/
theorem lockSys_legal_iff_sem {L Θ : Type*} [DecidableEq L] [DecidableEq Θ]
    (P : Θ → List (Op L)) [Fintype Θ] (wf : WF P) (nr : Reduction.NoReacquire P)
    (x : Θ → ℕ) : (lockSys P).legal x ↔ (semOf P).toVSys.legal x := by
  have hcard : ∀ l, (∀ a, l ∈ H P a (x a) → ∀ b, l ∈ H P b (x b) → a = b) ↔
      0 ≤ (semOf P).value l x := by
    intro l
    have e : (Finset.univ.filter fun i => l ∈ H P i (x i)).card ≤ 1 ↔
        ∀ a, l ∈ H P a (x a) → ∀ b, l ∈ H P b (x b) → a = b := by
      rw [Finset.card_le_one]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e, value_semOf P wf nr]
    constructor <;> intro <;> omega
  rw [lockSys_legal_iff]
  show _ ↔ (∀ i, x i ≤ ((semOf P).word i).length) ∧ ∀ s, 0 ≤ (semOf P).value s x
  simp only [semOf_word, List.length_map, ← hcard]
  constructor
  · rintro ⟨hpos, hdis⟩
    refine ⟨fun i => (hpos i).1, fun l a ha b hb => ?_⟩
    by_contra hab
    exact Finset.disjoint_left.mp (hdis a b hab) ha hb
  · rintro ⟨hpos, hval⟩
    refine ⟨fun i => ⟨hpos i, solo_take_of_wf P wf nr i (x i)⟩, fun a b hab => ?_⟩
    exact Finset.disjoint_left.mpr fun l ha hb => hab (hval l a ha b hb)

/-- Every lock program is determined by pairs. -/
theorem pairDetermined_lockSys {L Θ : Type*} [DecidableEq L] [DecidableEq Θ]
    (P : Θ → List (Op L)) : PairDetermined (lockSys P) :=
  ⟨fun i n => n ≤ (P i).length ∧ Solo ((P i).take n),
    fun i j m n => Disjoint (H P i m) (H P j n), fun _ => Iff.rfl⟩

/-! ## The bridge -/

section Bridge

variable {L Θ : Type*} [DecidableEq L] [DecidableEq Θ] (P : Θ → List (Op L))

/-- At a legal vector the grid rule is the legal unit step. No hypothesis on the words. -/
theorem enabled_iff_lockSys {k : Θ → ℕ} (hk : (lockSys P).legal k) (i : Θ) :
    Enabled P k i ↔ (lockSys P).legal (k + vec [i]) := by
  rw [add_vec_single, lockSys_legal_iff]
  rw [lockSys_legal_iff] at hk
  cases hget : (P i)[k i]? with
  | none =>
    simp only [Enabled, hget, false_iff]
    intro h
    have h1 := (h.1 i).1
    rw [Function.update_self] at h1
    have h2 := List.getElem?_eq_none_iff.mp hget
    omega
  | some op =>
    have hi : k i < (P i).length := (List.getElem?_eq_some_iff.mp hget).1
    have hsolo := solo_take_succ (n := k i) hget
    have hself : H P i (Function.update k i (k i + 1) i) = record (H P i (k i)) op := by
      rw [Function.update_self, H_succ hget]
    have hother : ∀ j, j ≠ i → H P j (Function.update k i (k i + 1) j) = H P j (k j) :=
      fun j hj => by rw [Function.update_of_ne hj]
    have hpos : (∀ j, Function.update k i (k i + 1) j ≤ (P j).length ∧
        Solo ((P j).take (Function.update k i (k i + 1) j))) ↔ soloOk (H P i (k i)) op := by
      constructor
      · intro h
        have h1 := (h i).2
        rw [Function.update_self] at h1
        exact (hsolo.mp h1).2
      · intro h j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          exact ⟨hi, hsolo.mpr ⟨(hk.1 j).2, h⟩⟩
        · rw [Function.update_of_ne hj]
          exact hk.1 j
    simp only [Enabled, hget]
    rw [hpos]
    cases op with
    | acquire l =>
      constructor
      · intro he
        refine ⟨he i, fun a b hab => ?_⟩
        by_cases ha : a = i
        · subst ha
          rw [hself, hother b (Ne.symm hab)]
          exact Finset.disjoint_insert_left.mpr ⟨he b, hk.2 a b hab⟩
        · by_cases hb : b = i
          · subst hb
            rw [hself, hother a ha]
            exact Finset.disjoint_insert_right.mpr ⟨he a, hk.2 a b hab⟩
          · rw [hother a ha, hother b hb]
            exact hk.2 a b hab
      · rintro ⟨hl, hL⟩ j
        by_cases hj : j = i
        · subst hj
          exact hl
        · have := hL i j (Ne.symm hj)
          rw [hself, hother j hj] at this
          exact (Finset.disjoint_insert_left.mp this).1
    | release l =>
      refine ⟨fun he => ⟨he, fun a b hab => ?_⟩, fun h => h.1⟩
      by_cases ha : a = i
      · subst ha
        rw [hself, hother b (Ne.symm hab)]
        exact (hk.2 a b hab).mono_left (Finset.erase_subset _ _)
      · by_cases hb : b = i
        · subst hb
          rw [hself, hother a ha]
          exact (hk.2 a b hab).mono_right (Finset.erase_subset _ _)
        · rw [hother a ha, hother b hb]
          exact hk.2 a b hab

/-- Grid reachability is reachability in the vector system. -/
theorem gReach_iff_reached (k : Θ → ℕ) : GReach P k ↔ Reached (lockSys P) k := by
  constructor
  · intro h
    induction h with
    | refl =>
      refine ⟨[], fun u hu => ?_, vec_nil⟩
      rw [List.prefix_nil.mp ((List.mem_inits u []).mp hu)]
      exact lockSys_legal_zero P
    | tail _ hstep ih =>
      obtain ⟨r, hr, rfl⟩ := ih
      obtain ⟨i, he, rfl⟩ := hstep
      refine ⟨r ++ [i], isRun_append_singleton.mpr ⟨hr, ?_⟩, ?_⟩
      · rw [vec_append]
        exact (enabled_iff_lockSys P (isRun_legal hr) i).mp he
      · rw [vec_append, add_vec_single]
  · rintro ⟨r, hr, rfl⟩
    induction r using List.reverseRecOn with
    | nil => exact Relation.ReflTransGen.refl
    | append_singleton r i ih =>
      obtain ⟨hr', hl⟩ := isRun_append_singleton.mp hr
      rw [vec_append] at hl ⊢
      have he := (enabled_iff_lockSys P (isRun_legal hr') i).mpr hl
      rw [add_vec_single]
      exact (ih hr').tail ⟨i, he, rfl⟩

/-- A stuck state is reachable iff a dead vector with an unfinished thread is reached. -/
theorem stuck_iff_dead :
    system.closure (Stuck system Final) (root P) ↔
      ∃ k, Reached (lockSys P) k ∧ (∃ i, k i < (P i).length) ∧
        ∀ i, ¬ (lockSys P).legal (k + vec [i]) := by
  rw [stuck_iff]
  constructor
  · rintro ⟨k, hk, hi, hno⟩
    have hr := (gReach_iff_reached P k).mp hk
    exact ⟨k, hr, hi, fun i h =>
      hno i ((enabled_iff_lockSys P (legal_of_reached hr) i).mpr h)⟩
  · rintro ⟨k, hk, hi, hno⟩
    exact ⟨k, (gReach_iff_reached P k).mpr hk, hi, fun i h =>
      hno i ((enabled_iff_lockSys P (legal_of_reached hk) i).mp h)⟩

/-- As deadlock freedom: every reached dead vector is the end of every word. -/
theorem deadlockFree_iff_dead :
    DeadlockFree system Final (root P) ↔
      ∀ k, Reached (lockSys P) k → (∀ i, ¬ (lockSys P).legal (k + vec [i])) →
        ∀ i, k i = (P i).length := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_iff_dead]
  constructor
  · intro h k hk hd i
    have hle := ((legal_of_reached hk).1 i).1
    by_contra hne
    exact h ⟨k, hk, ⟨i, lt_of_le_of_ne hle hne⟩, hd⟩
  · rintro h ⟨k, hk, ⟨i, hi⟩, hd⟩
    exact absurd (h k hk hd i) (ne_of_lt hi)

/-- Deadlock freedom of a lock program is decided by any search that selects a source set
after every selected run. -/
theorem deadlockFree_iff_selected_locks (amp : (Θ → ℕ) → Set Θ)
    (h : ∀ z, Selected (lockSys P) amp z →
      Source ((lockSys P).shift (vec z)) (amp (vec z))) :
    DeadlockFree system Final (root P) ↔
      ∀ k, SelectedReached (lockSys P) amp k →
        (∀ i, ¬ (lockSys P).legal (k + vec [i])) → ∀ i, k i = (P i).length := by
  rw [deadlockFree_iff_dead]
  exact deadlockFree_iff_selected (lockSys P) amp h fun k => ∀ i, k i = (P i).length

/-- Well-formed words with no re-acquire: a selection that is closed wherever some thread
can step decides deadlock freedom. -/
theorem deadlockFree_iff_closed [Fintype Θ] (wf : WF P) (nr : Reduction.NoReacquire P)
    (amp : (Θ → ℕ) → Set Θ)
    (h : ∀ x, (semOf P).toVSys.legal x → (∃ i, (semOf P).toVSys.legal (x + vec [i])) →
      (semOf P).Closed x (amp x)) :
    DeadlockFree system Final (root P) ↔
      ∀ k, SelectedReached (lockSys P) amp k →
        (∀ i, ¬ (lockSys P).legal (k + vec [i])) → ∀ i, k i = (P i).length := by
  have hS : lockSys P = (semOf P).toVSys := by
    have e : (lockSys P).legal = (semOf P).toVSys.legal :=
      funext fun x => propext (lockSys_legal_iff_sem P wf nr x)
    calc lockSys P = ⟨(lockSys P).legal⟩ := rfl
      _ = ⟨(semOf P).toVSys.legal⟩ := by rw [e]
      _ = (semOf P).toVSys := rfl
  refine deadlockFree_iff_selected_locks P amp fun z hz => ?_
  rw [hS] at hz ⊢
  by_cases he : ∃ i, (semOf P).toVSys.legal (vec (z ++ [i]))
  · obtain ⟨i, hi⟩ := he
    have hz0 := isRun_legal hz.1
    exact source_of_stubborn _ (SemProgram.stubborn_of_closed (semOf P) hz0
      (h _ hz0 ⟨i, by rw [← vec_append]; exact hi⟩))
  · intro w hne hw
    obtain ⟨i, w', rfl⟩ := List.exists_cons_of_ne_nil hne
    refine absurd ⟨i, ?_⟩ he
    rw [vec_append]
    exact isRun_legal (isRun_of_prefix hw.1 ⟨w', rfl⟩)

/-! ## The cube axioms and their consequences -/

theorem forwardCube_lockSys : ForwardCube (lockSys P) :=
  forwardCube_of_pairDetermined _ (pairDetermined_lockSys P)

theorem cubeAxiom_lockSys : CubeAxiom (lockSys P) :=
  cubeAxiom_of_pairDetermined _ (pairDetermined_lockSys P)

/-- The count recursion over legal cubes counts the run classes of every lock program. -/
theorem I2_lockSys [Fintype Θ] : I2 (lockSys P) :=
  I2_of_forward _ (forwardCube_lockSys P)

/-- A table of the count recursion counts the run classes of every lock program. -/
theorem eulerTable_eq_classes_lockSys [Fintype Θ] {f : (Θ → ℕ) → ℤ}
    (hf : IsEulerTable (lockSys P) f) (t : Θ → ℕ) : f t = classes (lockSys P) t :=
  eulerTable_eq_classes _ (I2_lockSys P) hf t

/-- Two classes of runs of a lock program with a common extension have a least one. -/
theorem hasJoins_lockSys : HasJoins (lockSys P) :=
  hasJoins_of_forward _ (forwardCube_lockSys P)

theorem hasMeets_lockSys : HasMeets (lockSys P) :=
  hasMeets_of_forward _ (forwardCube_lockSys P)

/-- The least run of a class of a lock program is recognized locally. -/
theorem I3_lockSys [LinearOrder Θ] : I3 (lockSys P) :=
  I3_of_forward _ (forwardCube_lockSys P)

end Bridge

end Minerva.Process.Deadlock.Grid

/-- info: 'Minerva.Process.Deadlock.Grid.add_vec_single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.add_vec_single

/-- info: 'Minerva.Process.Deadlock.Grid.solo_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.solo_nil

/-- info: 'Minerva.Process.Deadlock.Grid.solo_append_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.solo_append_singleton

/-- info: 'Minerva.Process.Deadlock.Grid.solo_take_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.solo_take_succ

/-- info: 'Minerva.Process.Deadlock.Grid.legal_of_reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.legal_of_reached

/-- info: 'Minerva.Process.Deadlock.Grid.lockSys_legal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.lockSys_legal_iff

/-- info: 'Minerva.Process.Deadlock.Grid.lockSys_legal_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.lockSys_legal_zero

/-- info: 'Minerva.Process.Deadlock.Grid.semOf_word' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.semOf_word

/-- info: 'Minerva.Process.Deadlock.Grid.solo_take_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.solo_take_of_wf

/-- info: 'Minerva.Process.Deadlock.Grid.delta_map_semOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.delta_map_semOp

/-- info: 'Minerva.Process.Deadlock.Grid.value_semOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.value_semOf

/-- info: 'Minerva.Process.Deadlock.Grid.lockSys_legal_grid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.lockSys_legal_grid

/-- info: 'Minerva.Process.Deadlock.Grid.lockSys_legal_iff_sem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.lockSys_legal_iff_sem

/-- info: 'Minerva.Process.Deadlock.Grid.pairDetermined_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.pairDetermined_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.enabled_iff_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.enabled_iff_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.gReach_iff_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.gReach_iff_reached

/-- info: 'Minerva.Process.Deadlock.Grid.stuck_iff_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.stuck_iff_dead

/-- info: 'Minerva.Process.Deadlock.Grid.deadlockFree_iff_dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.deadlockFree_iff_dead

/-- info: 'Minerva.Process.Deadlock.Grid.deadlockFree_iff_selected_locks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.deadlockFree_iff_selected_locks

/-- info: 'Minerva.Process.Deadlock.Grid.deadlockFree_iff_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.deadlockFree_iff_closed

/-- info: 'Minerva.Process.Deadlock.Grid.forwardCube_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.forwardCube_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.cubeAxiom_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.cubeAxiom_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.I2_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.I2_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.eulerTable_eq_classes_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.eulerTable_eq_classes_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.hasJoins_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.hasJoins_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.hasMeets_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.hasMeets_lockSys

/-- info: 'Minerva.Process.Deadlock.Grid.I3_lockSys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Grid.I3_lockSys
