import Minerva.Process.Deadlock.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Lock systems and the lock order law

Threads run fixed programs of `acquire` and `release` operations over locks. A
lock has at most one holder. `acquire l` needs `l` free, so a re-acquire by the
holder blocks. For `std::sync::Mutex` that case is unspecified, but the second
call does not return. `release l` needs the thread to hold `l`. A state is final
when every program is empty. The label of a step is the moving thread. The
dichotomy, termination, and the lock order law assume finitely many threads.

Program data stays separate from the step rule. `WF` (a thread releases only a
lock it holds at that point) and `Balanced` (a thread ends with no lock held)
are static predicates on the programs. From a root with every lock free, the
holder map is the held sets of the executed prefixes (`tracks_of_reach`).

* Dichotomy: in a reachable terminal state of a `WF` system, every unfinished
  thread waits at an acquire of a held lock (`Tracks.waits`). Holders from an
  unfinished thread lead to a wait-for cycle or to a finished holder, a leaked
  guard (`terminal_cycle_or_leak`). `Balanced` excludes the leak
  (`terminal_cycle`, `stuck_waitCycle`).
* Permanence: a wait-for cycle persists along every step, so no state reachable
  from it is final (`WaitCycle.never_final`). The state can still have steps.
* Termination: every lock system is `MustComplete`. A reachable wait-for cycle
  therefore gives a reachable stuck state. For `WF` and `Balanced` programs,
  deadlock freedom is the absence of a reachable wait-for cycle
  (`deadlockFree_iff_no_waitCycle`).
* The lock order law: when each acquire is above every lock held at that point in
  a strict order, `WF` and `Balanced` programs are deadlock free
  (`deadlockFree_of_ordered`).

These are model-level theorems. They make no claim about a Rust source program.
-/

namespace Minerva.Process.Deadlock.Locks

open MinervaOrder.Spine

variable {L Θ : Type*}

/-- One program operation. -/
inductive Op (L : Type*)
  | acquire (lock : L)
  | release (lock : L)
  deriving DecidableEq

/-- The remaining program of each thread and the holder of each lock. -/
structure State (L Θ : Type*) where
  program : Θ → List (Op L)
  holder : L → Option Θ

/-- The root of a system: the given programs, every lock free. -/
def root (P : Θ → List (Op L)) : State L Θ :=
  ⟨P, fun _ => none⟩

/-- Every program is empty. -/
def Final (s : State L Θ) : Prop :=
  ∀ i, s.program i = []

/-- Thread `i` waits at an acquire of a lock that thread `j` holds. -/
def WaitsFor (s : State L Θ) (i j : Θ) : Prop :=
  ∃ l rest, s.program i = .acquire l :: rest ∧ s.holder l = some j

/-- Some thread lies on a wait-for cycle. A cycle of length one is a re-acquire. -/
def WaitCycle (s : State L Θ) : Prop :=
  ∃ j, Relation.TransGen (WaitsFor s) j j

section Rule

variable [DecidableEq L] [DecidableEq Θ]

/-- The step of one thread, when its first operation is enabled. -/
def fire (s : State L Θ) (i : Θ) : Option (State L Θ) :=
  match s.program i with
  | [] => none
  | .acquire l :: rest =>
      if s.holder l = none then
        some ⟨Function.update s.program i rest, Function.update s.holder l (some i)⟩
      else none
  | .release l :: rest =>
      if s.holder l = some i then
        some ⟨Function.update s.program i rest, Function.update s.holder l none⟩
      else none

/-- Lock systems as one transition system, labelled by the moving thread. -/
def system : LTS (State L Θ) Θ :=
  ⟨fun s i t => fire s i = some t⟩

/-- The state after a schedule, when every step of it is enabled. -/
def run (s : State L Θ) : List Θ → Option (State L Θ)
  | [] => some s
  | i :: w => (fire s i).bind fun t => run t w

/-- The held set after one operation. -/
def record (H : Finset L) : Op L → Finset L
  | .acquire l => insert l H
  | .release l => H.erase l

/-- The locks a thread holds after an executed prefix. The set semantics is exact on
executed prefixes, because execution never passes a re-acquire of a held lock. -/
def held (u : List (Op L)) : Finset L :=
  u.foldl record ∅

/-- A thread releases only a lock it holds at that point. -/
def WF (P : Θ → List (Op L)) : Prop :=
  ∀ i u l v, P i = u ++ .release l :: v → l ∈ held u

/-- A thread ends with no lock held. A forgotten guard breaks this predicate and keeps
`WF`. -/
def Balanced (P : Θ → List (Op L)) : Prop :=
  ∀ i, held (P i) = ∅

/-- A thread acquires a lock only above every lock it holds at that point. -/
def Ordered (lt : L → L → Prop) (P : Θ → List (Op L)) : Prop :=
  ∀ i u l v, P i = u ++ .acquire l :: v → ∀ m ∈ held u, lt m l

/-- Each operation of a program meets `ok` at the held set before it, from `H`. -/
def Along (ok : Finset L → Op L → Prop) : Finset L → List (Op L) → Prop
  | _, [] => True
  | H, op :: rest => ok H op ∧ Along ok (record H op) rest

instance instDecidableAlong (ok : Finset L → Op L → Prop) [∀ H op, Decidable (ok H op)] :
    ∀ H w, Decidable (Along ok H w)
  | _, [] => isTrue trivial
  | H, op :: rest =>
    haveI := instDecidableAlong ok (record H op) rest
    inferInstanceAs (Decidable (ok H op ∧ Along ok (record H op) rest))

/-- The `WF` condition on one operation. -/
def releaseOk (H : Finset L) : Op L → Prop
  | .acquire _ => True
  | .release l => l ∈ H

/-- The `Ordered` condition on one operation. -/
def acquireOk (lt : L → L → Prop) (H : Finset L) : Op L → Prop
  | .acquire l => ∀ m ∈ H, lt m l
  | .release _ => True

instance (H : Finset L) (op : Op L) : Decidable (releaseOk H op) := by
  cases op <;> unfold releaseOk <;> infer_instance

instance (lt : L → L → Prop) [DecidableRel lt] (H : Finset L) (op : Op L) :
    Decidable (acquireOk lt H op) := by
  cases op <;> unfold acquireOk <;> infer_instance

/-- Each remaining program is a suffix of its original program, and each thread holds
exactly the locks of its executed prefix. -/
def Tracks (P : Θ → List (Op L)) (s : State L Θ) : Prop :=
  ∀ i, ∃ u, P i = u ++ s.program i ∧ ∀ l, s.holder l = some i ↔ l ∈ held u

/-- `Along` is the prefix form: each operation meets `ok` at the held set of the prefix
before it. -/
theorem along_iff (ok : Finset L → Op L → Prop) :
    ∀ (H : Finset L) (w : List (Op L)),
      Along ok H w ↔ ∀ u op v, w = u ++ op :: v → ok (u.foldl record H) op
  | H, [] => by simp [Along]
  | H, op :: rest => by
    rw [Along, along_iff ok (record H op) rest]
    constructor
    · rintro ⟨hop, hrest⟩ u op' v h
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact hop
      | cons x u =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact hrest u op' v rfl
    · intro h
      exact ⟨h [] op rest rfl, fun u op' v hr => h (op :: u) op' v (by rw [hr]; rfl)⟩

omit [DecidableEq Θ] in
/-- `WF` as a check along each program. -/
theorem wf_iff (P : Θ → List (Op L)) : WF P ↔ ∀ i, Along releaseOk ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u op v hP
    cases op with
    | acquire l => trivial
    | release l => exact h i u l v hP
  · intro h i u l v hP
    exact h i u (.release l) v hP

omit [DecidableEq Θ] in
/-- `Ordered` as a check along each program. -/
theorem ordered_iff (lt : L → L → Prop) (P : Θ → List (Op L)) :
    Ordered lt P ↔ ∀ i, Along (acquireOk lt) ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u op v hP
    cases op with
    | acquire l => exact h i u l v hP
    | release l => trivial
  · intro h i u l v hP
    exact h i u (.acquire l) v hP

/-- The step relation, operation by operation. -/
theorem fire_eq_some_iff {s t : State L Θ} {i : Θ} :
    fire s i = some t ↔
      (∃ l rest, s.program i = .acquire l :: rest ∧ s.holder l = none ∧
        t = ⟨Function.update s.program i rest, Function.update s.holder l (some i)⟩) ∨
      (∃ l rest, s.program i = .release l :: rest ∧ s.holder l = some i ∧
        t = ⟨Function.update s.program i rest, Function.update s.holder l none⟩) := by
  unfold fire
  split
  · rename_i h
    simp [h]
  · rename_i l rest h
    by_cases hl : s.holder l = none
    · simp only [hl, if_true, Option.some.injEq, h, List.cons.injEq, Op.acquire.injEq,
        reduceCtorEq, false_and, exists_false, or_false]
      constructor
      · rintro rfl
        exact ⟨l, rest, ⟨rfl, rfl⟩, hl, rfl⟩
      · rintro ⟨l', rest', ⟨rfl, rfl⟩, -, rfl⟩
        rfl
    · simp [hl, h]
  · rename_i l rest h
    by_cases hl : s.holder l = some i
    · simp only [hl, if_true, Option.some.injEq, h, List.cons.injEq, Op.release.injEq,
        reduceCtorEq, false_and, exists_false, false_or]
      constructor
      · rintro rfl
        exact ⟨l, rest, ⟨rfl, rfl⟩, hl, rfl⟩
      · rintro ⟨l', rest', ⟨rfl, rfl⟩, -, rfl⟩
        rfl
    · simp [hl, h]

/-- A state is terminal exactly when no thread fires. -/
theorem terminal_iff (s : State L Θ) : system.Terminal s ↔ ∀ i, fire s i = none := by
  simp only [LTS.Terminal, system, Option.eq_none_iff_forall_ne_some]

/-- An enabled schedule is a path. -/
theorem run_path {s t : State L Θ} {w : List Θ} (h : run s w = some t) : system.Path w s t := by
  induction w generalizing s with
  | nil =>
    cases h
    exact .nil _
  | cons i w ih =>
    cases hs : fire s i with
    | none => simp [run, hs] at h
    | some u =>
      simp only [run, hs, Option.bind_some] at h
      exact .cons hs (ih h)

/-- One more executed operation updates the held set by `record`. -/
theorem held_append (u : List (Op L)) (op : Op L) : held (u ++ [op]) = record (held u) op := by
  simp [held]

omit [DecidableEq Θ] in
/-- The root satisfies the invariant. -/
theorem tracks_root (P : Θ → List (Op L)) : Tracks P (root P) := by
  intro i
  refine ⟨[], rfl, fun l => ?_⟩
  simp [root, held]

/-- One step preserves the invariant. No well-formedness premise is needed: a release
fires only for the holder. -/
theorem Tracks.step {P : Θ → List (Op L)} {s t : State L Θ} {i : Θ} (hs : Tracks P s)
    (h : system.step s i t) : Tracks P t := by
  rcases fire_eq_some_iff.mp h with ⟨l, rest, hprog, hfree, rfl⟩ | ⟨l, rest, hprog, hheld, rfl⟩
  · intro j
    obtain ⟨u, hP, hH⟩ := hs j
    by_cases hj : j = i
    · subst hj
      refine ⟨u ++ [.acquire l], by simp [hP, hprog], fun m => ?_⟩
      by_cases hm : m = l
      · subst hm
        simp [held_append, record]
      · simp [held_append, record, hm, hH m]
    · refine ⟨u, by simpa [hj] using hP, fun m => ?_⟩
      by_cases hm : m = l
      · subst hm
        have hnot : m ∉ held u := fun hmem => by simp [(hH m).mpr hmem] at hfree
        simp [Ne.symm hj, hnot]
      · simp [hm, hH m]
  · intro j
    obtain ⟨u, hP, hH⟩ := hs j
    by_cases hj : j = i
    · subst hj
      refine ⟨u ++ [.release l], by simp [hP, hprog], fun m => ?_⟩
      by_cases hm : m = l
      · subst hm
        simp [held_append, record]
      · simp [held_append, record, hm, hH m]
    · refine ⟨u, by simpa [hj] using hP, fun m => ?_⟩
      by_cases hm : m = l
      · subst hm
        have hnot : m ∉ held u := fun hmem => by
          have := (hH m).mpr hmem
          rw [hheld] at this
          exact hj (Option.some.inj this).symm
        simp [hnot]
      · simp [hm, hH m]

/-- From the root, the holder map is the held sets of the executed prefixes. -/
theorem tracks_of_reach {P : Θ → List (Op L)} {s : State L Θ} (h : system.Reach (root P) s) :
    Tracks P s := by
  induction h with
  | refl => exact tracks_root P
  | tail _ hm ih =>
    obtain ⟨i, hi⟩ := hm
    exact ih.step hi

/-! ## The stuck dichotomy -/

/-- In a terminal state of a `WF` system, every unfinished thread waits at an acquire
of a held lock. -/
theorem Tracks.waits {P : Θ → List (Op L)} (wf : WF P) {s : State L Θ} (hs : Tracks P s)
    (hterm : system.Terminal s) {i : Θ} (hi : s.program i ≠ []) : ∃ j, WaitsFor s i j := by
  rw [terminal_iff] at hterm
  obtain ⟨u, hP, hH⟩ := hs i
  cases hprog : s.program i with
  | nil => exact absurd hprog hi
  | cons op rest =>
    cases op with
    | acquire l =>
      cases hl : s.holder l with
      | none =>
        have := hterm i
        rw [fire_eq_some_iff.mpr (Or.inl ⟨l, rest, hprog, hl, rfl⟩)] at this
        cases this
      | some j => exact ⟨j, l, rest, hprog, hl⟩
    | release l =>
      have hmem := wf i u l rest (hprog ▸ hP)
      have hl := (hH l).mpr hmem
      have := hterm i
      rw [fire_eq_some_iff.mpr (Or.inr ⟨l, rest, hprog, hl, rfl⟩)] at this
      cases this

/-- Following holders from an unfinished thread of a reachable terminal `WF` state
reaches a wait-for cycle or a finished holder. -/
theorem terminal_cycle_or_leak [Finite Θ] {P : Θ → List (Op L)} (wf : WF P) {s : State L Θ}
    (hreach : system.Reach (root P) s) (hterm : system.Terminal s) {i : Θ}
    (hi : s.program i ≠ []) :
    (∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧ Relation.TransGen (WaitsFor s) j j) ∨
      ∃ j, Relation.TransGen (WaitsFor s) i j ∧ s.program j = [] := by
  have hs := tracks_of_reach hreach
  by_cases hcyc : ∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧
      Relation.TransGen (WaitsFor s) j j
  · exact Or.inl hcyc
  right
  -- Descent along wait-for edges from `i` is well founded when no cycle is reachable.
  let r : Θ → Θ → Prop := fun a b =>
    Relation.ReflTransGen (WaitsFor s) i b ∧ Relation.TransGen (WaitsFor s) b a
  haveI : IsTrans Θ r := ⟨fun _ _ _ hab hbc => ⟨hbc.1, hbc.2.trans hab.2⟩⟩
  haveI : Std.Irrefl r := ⟨fun a ha => hcyc ⟨a, ha.1, ha.2⟩⟩
  have key : ∀ k, Relation.ReflTransGen (WaitsFor s) i k → s.program k ≠ [] →
      ∃ j, Relation.TransGen (WaitsFor s) k j ∧ s.program j = [] := by
    intro k
    refine (Finite.wellFounded_of_trans_of_irrefl r).induction (C := fun k =>
      Relation.ReflTransGen (WaitsFor s) i k → s.program k ≠ [] →
        ∃ j, Relation.TransGen (WaitsFor s) k j ∧ s.program j = []) k ?_
    intro k ih hik hk
    obtain ⟨j, hkj⟩ := hs.waits wf hterm hk
    by_cases hj : s.program j = []
    · exact ⟨j, .single hkj, hj⟩
    · obtain ⟨j', hjj', hj'⟩ := ih j ⟨hik, .single hkj⟩ (hik.tail hkj) hj
      exact ⟨j', .head hkj hjj', hj'⟩
  exact key i .refl hi

omit [DecidableEq Θ] in
/-- Under `Balanced`, a finished thread of a reachable state holds no lock. -/
theorem Tracks.not_holder_of_finished {P : Θ → List (Op L)} (bal : Balanced P)
    {s : State L Θ} (hs : Tracks P s) {j : Θ} (hj : s.program j = []) (l : L) :
    s.holder l ≠ some j := by
  obtain ⟨u, hP, hH⟩ := hs j
  intro hl
  have hmem := (hH l).mp hl
  rw [hj, List.append_nil] at hP
  rw [← hP, bal j] at hmem
  simp at hmem

/-- Under `Balanced`, holders from an unfinished thread reach a wait-for cycle. -/
theorem terminal_cycle [Finite Θ] {P : Θ → List (Op L)} (wf : WF P) (bal : Balanced P)
    {s : State L Θ} (hreach : system.Reach (root P) s) (hterm : system.Terminal s) {i : Θ}
    (hi : s.program i ≠ []) :
    ∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧ Relation.TransGen (WaitsFor s) j j := by
  rcases terminal_cycle_or_leak wf hreach hterm hi with h | ⟨j, hij, hj⟩
  · exact h
  · obtain ⟨k, -, l, rest, -, hl⟩ := Relation.TransGen.tail'_iff.mp hij
    exact absurd hl ((tracks_of_reach hreach).not_holder_of_finished bal hj l)

/-- A reachable stuck state of a `WF` and `Balanced` system carries a wait-for cycle. -/
theorem stuck_waitCycle [Finite Θ] {P : Θ → List (Op L)} (wf : WF P) (bal : Balanced P)
    {s : State L Θ} (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) :
    WaitCycle s := by
  obtain ⟨i, hi⟩ : ∃ i, s.program i ≠ [] := by
    by_contra h
    exact hstuck.2 fun i => by simpa using (not_exists.mp h) i
  obtain ⟨j, -, hj⟩ := terminal_cycle wf bal hreach hstuck.1 hi
  exact ⟨j, hj⟩

/-! ## Permanence -/

/-- A wait-for edge whose target also waits survives every step. -/
theorem WaitsFor.step {s t : State L Θ} {k x y z : Θ} (hxy : WaitsFor s x y)
    (hyz : WaitsFor s y z) (h : system.step s k t) : WaitsFor t x y := by
  obtain ⟨l, r, hx, hl⟩ := hxy
  obtain ⟨l', r', hy, -⟩ := hyz
  rcases fire_eq_some_iff.mp h with ⟨m, rest, hk, hfree, rfl⟩ | ⟨m, rest, hk, hheld, rfl⟩
  · have hkx : x ≠ k := by
      rintro rfl
      rw [hx, List.cons.injEq, Op.acquire.injEq] at hk
      rw [← hk.1, hl] at hfree
      cases hfree
    have hlm : l ≠ m := by
      rintro rfl
      rw [hl] at hfree
      cases hfree
    exact ⟨l, r, by simp [Function.update_of_ne hkx, hx], by simp [Function.update_of_ne hlm, hl]⟩
  · have hkx : x ≠ k := by
      rintro rfl
      rw [hx] at hk
      cases hk
    have hlm : l ≠ m := by
      rintro rfl
      rw [hl, Option.some.injEq] at hheld
      subst hheld
      rw [hy] at hk
      cases hk
    exact ⟨l, r, by simp [Function.update_of_ne hkx, hx], by simp [Function.update_of_ne hlm, hl]⟩

private theorem transGen_step {s t : State L Θ} {k : Θ} (h : system.step s k t) {x y : Θ}
    (hxy : Relation.TransGen (WaitsFor s) x y) (hy : ∃ z, WaitsFor s y z) :
    Relation.TransGen (WaitsFor t) x y := by
  induction hxy with
  | single hxy =>
    obtain ⟨z, hyz⟩ := hy
    exact .single (hxy.step hyz h)
  | tail _ hmy ih =>
    obtain ⟨z, hyz⟩ := hy
    exact .tail (ih ⟨_, hmy⟩) (hmy.step hyz h)

/-- A wait-for cycle survives every step. -/
theorem WaitCycle.step {s t : State L Θ} {k : Θ} (hc : WaitCycle s) (h : system.step s k t) :
    WaitCycle t := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨z, hjz, -⟩ := Relation.TransGen.head'_iff.mp hj
  exact ⟨j, transGen_step h hj ⟨z, hjz⟩⟩

/-- A wait-for cycle survives every execution. -/
theorem WaitCycle.reach {s t : State L Θ} (hc : WaitCycle s) (h : system.Reach s t) :
    WaitCycle t := by
  induction h with
  | refl => exact hc
  | tail _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    exact ih.step hk

omit [DecidableEq L] [DecidableEq Θ] in
/-- A state with a wait-for cycle is not final. -/
theorem WaitCycle.not_final {s : State L Θ} (hc : WaitCycle s) : ¬Final s := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨z, ⟨l, rest, hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
  intro hfinal
  rw [hfinal j] at hprog
  cases hprog

/-- No state reachable from a wait-for cycle is final: a partial deadlock. -/
theorem WaitCycle.never_final {s : State L Θ} (hc : WaitCycle s) :
    system.interior (fun t => ¬Final t) s :=
  fun _ ht => (hc.reach ht).not_final

/-! ## Termination -/

/-- The total number of remaining operations. -/
def rank [Fintype Θ] (s : State L Θ) : ℕ :=
  ∑ i, (s.program i).length

/-- Every step consumes one operation. -/
theorem rank_lt [Fintype Θ] {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    rank t < rank s := by
  obtain ⟨op, rest, hk, ht⟩ : ∃ op rest, s.program k = op :: rest ∧
      t.program = Function.update s.program k rest := by
    rcases fire_eq_some_iff.mp h with ⟨l, rest, hk, -, rfl⟩ | ⟨l, rest, hk, -, rfl⟩
    · exact ⟨_, rest, hk, rfl⟩
    · exact ⟨_, rest, hk, rfl⟩
  unfold rank
  apply Finset.sum_lt_sum
  · intro i _
    rw [ht]
    by_cases hi : i = k
    · subst hi
      simp [hk]
    · simp [Function.update_of_ne hi]
  · exact ⟨k, Finset.mem_univ k, by simp [ht, hk]⟩

/-- With finitely many threads, every lock system terminates. -/
theorem mustComplete [Fintype Θ] (s : State L Θ) : system.MustComplete s :=
  Subrelation.accessible (fun ⟨_, h⟩ => rank_lt h) ((measure rank).wf.apply s)

/-- A wait-for cycle leads to a stuck state. -/
theorem WaitCycle.closure_stuck [Fintype Θ] {s : State L Θ} (hc : WaitCycle s) :
    system.closure (Stuck system Final) s := by
  obtain ⟨z, hz, hterm⟩ := (mustComplete s).hasCompletion
  exact ⟨z, hz, hterm, (hc.reach hz).not_final⟩

/-- Deadlock freedom excludes a reachable wait-for cycle, with no premise on programs. -/
theorem no_waitCycle_of_deadlockFree [Fintype Θ] {s : State L Θ}
    (h : DeadlockFree system Final s) : system.interior (fun t => ¬WaitCycle t) s := by
  intro t ht hc
  obtain ⟨z, hz, hstuck⟩ := hc.closure_stuck
  exact (deadlockFree_iff_not_closure_stuck.mp h) ⟨z, ht.trans hz, hstuck⟩

/-- For `WF` and `Balanced` programs, deadlock freedom is exactly the absence of a
reachable wait-for cycle. -/
theorem deadlockFree_iff_no_waitCycle [Fintype Θ] {P : Θ → List (Op L)} (wf : WF P)
    (bal : Balanced P) :
    DeadlockFree system Final (root P) ↔ system.interior (fun t => ¬WaitCycle t) (root P) := by
  refine ⟨no_waitCycle_of_deadlockFree, fun h => ?_⟩
  rw [deadlockFree_iff_not_closure_stuck]
  rintro ⟨s, hs, hstuck⟩
  exact h hs (stuck_waitCycle wf bal hs hstuck)

/-! ## The lock order law -/

omit [DecidableEq Θ] in
/-- Along wait-for edges of an `Ordered` system the awaited locks strictly increase. -/
theorem Tracks.lt_of_waitsFor {lt : L → L → Prop} [IsTrans L lt] {P : Θ → List (Op L)}
    (ord : Ordered lt P) {s : State L Θ} (hs : Tracks P s) {x y : Θ}
    (hxy : Relation.TransGen (WaitsFor s) x y) {lx ly : L} {rx ry : List (Op L)}
    (hx : s.program x = .acquire lx :: rx) (hy : s.program y = .acquire ly :: ry) :
    lt lx ly := by
  have edge : ∀ {m n lm ln rm rn}, WaitsFor s m n → s.program m = .acquire lm :: rm →
      s.program n = .acquire ln :: rn → lt lm ln := by
    intro m n lm ln rm rn hmn hm hn
    obtain ⟨l, r, hm', hl⟩ := hmn
    rw [hm, List.cons.injEq, Op.acquire.injEq] at hm'
    obtain ⟨u, hP, hH⟩ := hs n
    rw [hn] at hP
    exact hm'.1 ▸ ord n u ln rn hP l ((hH l).mp hl)
  induction hxy generalizing ly ry with
  | single hxy => exact edge hxy hx hy
  | tail _ hmy ih =>
    obtain ⟨lm, rm, hm, -⟩ := id hmy
    exact _root_.trans (ih hm) (edge hmy hm hy)

omit [DecidableEq Θ] in
/-- An `Ordered` reachable state carries no wait-for cycle. -/
theorem Tracks.no_waitCycle {lt : L → L → Prop} [IsStrictOrder L lt] {P : Θ → List (Op L)}
    (ord : Ordered lt P) {s : State L Θ} (hs : Tracks P s) : ¬WaitCycle s := by
  rintro ⟨j, hj⟩
  obtain ⟨z, ⟨l, rest, hprog, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
  exact irrefl_of lt l (hs.lt_of_waitsFor ord hj hprog hprog)

/-- The lock order law: `WF`, `Balanced`, and `Ordered` programs are deadlock free. -/
theorem deadlockFree_of_ordered [Fintype Θ] (lt : L → L → Prop) [IsStrictOrder L lt]
    {P : Θ → List (Op L)} (wf : WF P) (bal : Balanced P) (ord : Ordered lt P) :
    DeadlockFree system Final (root P) :=
  (deadlockFree_iff_no_waitCycle wf bal).mpr fun _ hs => (tracks_of_reach hs).no_waitCycle ord

end Rule

end Minerva.Process.Deadlock.Locks

/-- info: 'Minerva.Process.Deadlock.Locks.along_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.along_iff

/-- info: 'Minerva.Process.Deadlock.Locks.wf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.wf_iff

/-- info: 'Minerva.Process.Deadlock.Locks.ordered_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.ordered_iff

/-- info: 'Minerva.Process.Deadlock.Locks.fire_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.fire_eq_some_iff

/-- info: 'Minerva.Process.Deadlock.Locks.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.terminal_iff

/-- info: 'Minerva.Process.Deadlock.Locks.run_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.run_path

/-- info: 'Minerva.Process.Deadlock.Locks.held_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.held_append

/-- info: 'Minerva.Process.Deadlock.Locks.tracks_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.tracks_root

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.step

/-- info: 'Minerva.Process.Deadlock.Locks.tracks_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.tracks_of_reach

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.waits

/-- info: 'Minerva.Process.Deadlock.Locks.terminal_cycle_or_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.terminal_cycle_or_leak

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.not_holder_of_finished' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.not_holder_of_finished

/-- info: 'Minerva.Process.Deadlock.Locks.terminal_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.terminal_cycle

/-- info: 'Minerva.Process.Deadlock.Locks.stuck_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.stuck_waitCycle

/-- info: 'Minerva.Process.Deadlock.Locks.WaitsFor.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.WaitsFor.step

/-- info: 'Minerva.Process.Deadlock.Locks.WaitCycle.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.WaitCycle.step

/-- info: 'Minerva.Process.Deadlock.Locks.WaitCycle.reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.WaitCycle.reach

/-- info: 'Minerva.Process.Deadlock.Locks.WaitCycle.not_final' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.WaitCycle.not_final

/-- info: 'Minerva.Process.Deadlock.Locks.WaitCycle.never_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.WaitCycle.never_final

/-- info: 'Minerva.Process.Deadlock.Locks.rank_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.rank_lt

/-- info: 'Minerva.Process.Deadlock.Locks.mustComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.mustComplete

/-- info: 'Minerva.Process.Deadlock.Locks.WaitCycle.closure_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.WaitCycle.closure_stuck

/-- info: 'Minerva.Process.Deadlock.Locks.no_waitCycle_of_deadlockFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.no_waitCycle_of_deadlockFree

/-- info: 'Minerva.Process.Deadlock.Locks.deadlockFree_iff_no_waitCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.deadlockFree_iff_no_waitCycle

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.lt_of_waitsFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.lt_of_waitsFor

/-- info: 'Minerva.Process.Deadlock.Locks.Tracks.no_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.Tracks.no_waitCycle

/-- info: 'Minerva.Process.Deadlock.Locks.deadlockFree_of_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Locks.deadlockFree_of_ordered
