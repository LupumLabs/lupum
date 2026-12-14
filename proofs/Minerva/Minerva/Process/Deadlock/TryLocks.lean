import Minerva.Process.Deadlock.Locks

/-!
# Tree lock scripts with a non-blocking acquire

## The question

`Locks` scripts are lists of blocking operations. `try_lock` branches on the state
of the lock, so a script with it is a finite tree. Which lock theorems survive the
step to trees, and does the try operation add a wait?

## What the module owns

* `Script`: a node is `acquire l`, `release l`, or `tryLock l yes no`; `done` ends
  the script. `acquire` and `release` follow `Locks.fire`: an acquire needs the lock
  free, so a re-acquire by the holder blocks. `tryLock l yes no` on a free lock takes
  it and continues in `yes`. On a held lock, held by any thread including the caller,
  it continues in `no` at once and changes no holder. A try is
  always enabled (`fire_tryLock_isSome`).
* `Path`: the path from the root of a script to a node, with the effect of each
  edge on the held set. A failed try has no effect. `WF`, `Balanced` and `Tracks`
  are the `Locks` predicates along paths. From the root the holder map is the held
  sets of the paths taken (`tracks_of_reach`). `Along` checks a predicate at each
  node from the held set of its path (`along_iff`); `WF` and `Balanced` are
  decidable through it (`wf_iff`, `balanced_iff`).
* Termination: `rank`, the sum of the script depths, strictly decreases on every
  step, both try branches included (`rank_lt`, `mustComplete`).
* No wait at a try: `WaitsFor` reads only acquire heads (`not_waitsFor_of_tryLock`).
  In a reachable terminal `WF` state every unfinished thread waits at an acquire of
  a held lock (`Tracks.waits`). For `WF` and `Balanced` tree programs, deadlock
  freedom is the absence of a reachable wait-for cycle
  (`deadlockFree_iff_no_waitCycle`). So the wait-for cycles of the blocking
  operations decide deadlock freedom also with try nodes present. Deadlock freedom
  of a program does not survive an added try node: a successful try holds a lock
  (`TryLocksExamples.tryLock_creates_deadlock`).
* The list embedding: `ofList` maps a list script to a linear tree. `fire` commutes
  with it (`fire_embed`), so `embed` is a bisimulation with equal labels
  (`bisimulation_embed`). `Final`, `WF`, `Balanced` and `Tracks` agree under it, and
  so does deadlock freedom (`deadlockFree_embed_iff`).

## Non-claims

These are closed model theorems. They make no claim about a Rust source program or
`std::sync::Mutex::try_lock`. The scoped-process encoding of a try is
`TryEncoding`; nothing here depends on it. Owed for Q322: the leak-inclusive verdict
(`Obstruction.deadlockFree_iff_no_obstruction`) along paths; the tree form of the
`Bound` state count (the product of occurrence counts times the holder maps); and
the lock order law with its hypothesis on successful tries along every path. None
of these is claimed here. `WF` checks a successful try branch as if the lock were
taken, also where the caller holds the lock and the branch cannot run. `Balanced`
does the same: `acquire a`, then `try a` with failure branch `release a`, is `WF` but
not `Balanced`, although its success branch never runs, so
`deadlockFree_iff_no_waitCycle` does not apply to it.
-/

namespace Minerva.Process.Deadlock.TryLocks

open MinervaOrder.Spine

variable {L Θ : Type*}

/-- A finite script tree. -/
inductive Script (L : Type*)
  | done
  | acquire (lock : L) (next : Script L)
  | release (lock : L) (next : Script L)
  | tryLock (lock : L) (yes no : Script L)
  deriving DecidableEq

/-- The remaining script of each thread and the holder of each lock. -/
structure State (L Θ : Type*) where
  program : Θ → Script L
  holder : L → Option Θ

/-- The root of a system: the given scripts, every lock free. -/
def root (P : Θ → Script L) : State L Θ :=
  ⟨P, fun _ => none⟩

/-- Every script has ended. -/
def Final (s : State L Θ) : Prop :=
  ∀ i, s.program i = .done

/-- Thread `i` waits at an acquire of a lock that thread `j` holds. -/
def WaitsFor (s : State L Θ) (i j : Θ) : Prop :=
  ∃ l k, s.program i = .acquire l k ∧ s.holder l = some j

/-- Some thread lies on a wait-for cycle. -/
def WaitCycle (s : State L Θ) : Prop :=
  ∃ j, Relation.TransGen (WaitsFor s) j j

/-- One edge from a node to a child, with its effect on the held set. -/
inductive Child : Script L → List (Locks.Op L) → Script L → Prop
  | acquire (l : L) (k : Script L) : Child (.acquire l k) [.acquire l] k
  | release (l : L) (k : Script L) : Child (.release l k) [.release l] k
  | yes (l : L) (y n : Script L) : Child (.tryLock l y n) [.acquire l] y
  | no (l : L) (y n : Script L) : Child (.tryLock l y n) [] n

/-- A path from the root `r` to a node, with the effects of its edges in order. -/
inductive Path (r : Script L) : List (Locks.Op L) → Script L → Prop
  | root : Path r [] r
  | child {u e : List (Locks.Op L)} {t k : Script L} : Path r u t → Child t e k →
      Path r (u ++ e) k

/-- One edge followed by a path is a path. -/
theorem Path.cons {t c k : Script L} {e v : List (Locks.Op L)} (hc : Child t e c)
    (hp : Path c v k) : Path t (e ++ v) k := by
  induction hp with
  | root => simpa using (Path.root (r := t)).child hc
  | child _ hk ih => simpa using ih.child hk

variable [DecidableEq L]

/-- Along every path, a release names a lock held at that point. -/
def WF (P : Θ → Script L) : Prop :=
  ∀ i u l k, Path (P i) u (.release l k) → l ∈ Locks.held u

/-- Every path to an end holds no lock. -/
def Balanced (P : Θ → Script L) : Prop :=
  ∀ i u, Path (P i) u .done → Locks.held u = ∅

/-- Each remaining script is reached by a path from its root, and each thread holds
exactly the locks of that path. -/
def Tracks (P : Θ → Script L) (s : State L Θ) : Prop :=
  ∀ i, ∃ u, Path (P i) u (s.program i) ∧ ∀ l, s.holder l = some i ↔ l ∈ Locks.held u

/-- Each node meets `ok` at the held set before it, from `H`. -/
def Along (ok : Finset L → Script L → Prop) : Finset L → Script L → Prop
  | H, .done => ok H .done
  | H, .acquire l k => ok H (.acquire l k) ∧ Along ok (Locks.record H (.acquire l)) k
  | H, .release l k => ok H (.release l k) ∧ Along ok (Locks.record H (.release l)) k
  | H, .tryLock l y n =>
      ok H (.tryLock l y n) ∧ Along ok (Locks.record H (.acquire l)) y ∧ Along ok H n

instance instDecidableAlong (ok : Finset L → Script L → Prop) [∀ H t, Decidable (ok H t)] :
    ∀ H t, Decidable (Along ok H t)
  | H, .done => inferInstanceAs (Decidable (ok H .done))
  | H, .acquire l k =>
    haveI := instDecidableAlong ok (Locks.record H (.acquire l)) k
    inferInstanceAs (Decidable (_ ∧ _))
  | H, .release l k =>
    haveI := instDecidableAlong ok (Locks.record H (.release l)) k
    inferInstanceAs (Decidable (_ ∧ _))
  | H, .tryLock l y n =>
    haveI := instDecidableAlong ok (Locks.record H (.acquire l)) y
    haveI := instDecidableAlong ok H n
    inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem along_cons (ok : Finset L → Script L → Prop) (H : Finset L) (t : Script L) :
    Along ok H t ↔ ok H t ∧ ∀ e c, Child t e c → Along ok (e.foldl Locks.record H) c := by
  cases t with
  | done => exact ⟨fun h => ⟨h, fun _ _ hc => by cases hc⟩, fun h => h.1⟩
  | acquire l k =>
    exact ⟨fun h => ⟨h.1, fun _ _ hc => by cases hc; exact h.2⟩,
      fun h => ⟨h.1, h.2 _ _ (.acquire l k)⟩⟩
  | release l k =>
    exact ⟨fun h => ⟨h.1, fun _ _ hc => by cases hc; exact h.2⟩,
      fun h => ⟨h.1, h.2 _ _ (.release l k)⟩⟩
  | tryLock l y n =>
    exact ⟨fun h => ⟨h.1, fun _ _ hc => by cases hc; exacts [h.2.1, h.2.2]⟩,
      fun h => ⟨h.1, h.2 _ _ (.yes l y n), h.2 _ _ (.no l y n)⟩⟩

/-- `Along` is the path form: each node meets `ok` at the held set of its path. -/
theorem along_iff (ok : Finset L → Script L → Prop) (H : Finset L) (t : Script L) :
    Along ok H t ↔ ∀ u k, Path t u k → ok (u.foldl Locks.record H) k := by
  constructor
  · intro h u k hp
    suffices Along ok (u.foldl Locks.record H) k from ((along_cons ok _ k).mp this).1
    induction hp with
    | root => exact h
    | child _ hc ih => simpa [List.foldl_append] using ((along_cons ok _ _).mp ih).2 _ _ hc
  · induction t generalizing H with
    | done => exact fun h => h [] _ .root
    | acquire l k ih =>
      exact fun h => ⟨h [] _ .root, ih _ fun v k' hp => by
        simpa using h _ k' (Path.cons (Child.acquire l k) hp)⟩
    | release l k ih =>
      exact fun h => ⟨h [] _ .root, ih _ fun v k' hp => by
        simpa using h _ k' (Path.cons (Child.release l k) hp)⟩
    | tryLock l y n ihy ihn =>
      exact fun h => ⟨h [] _ .root, ihy _ fun v k' hp => by
        simpa using h _ k' (Path.cons (Child.yes l y n) hp), ihn _ fun v k' hp => by
        simpa using h _ k' (Path.cons (Child.no l y n) hp)⟩

/-- The `WF` condition at one node. -/
def releaseOk (H : Finset L) : Script L → Prop
  | .done | .acquire _ _ | .tryLock _ _ _ => True
  | .release l _ => l ∈ H

/-- The `Balanced` condition at one node. -/
def doneOk (H : Finset L) : Script L → Prop
  | .done => H = ∅
  | .acquire _ _ | .release _ _ | .tryLock _ _ _ => True

instance (H : Finset L) (t : Script L) : Decidable (releaseOk H t) := by
  cases t <;> unfold releaseOk <;> infer_instance

instance (H : Finset L) (t : Script L) : Decidable (doneOk H t) := by
  cases t <;> unfold doneOk <;> infer_instance

/-- `WF` as a check along each tree. -/
theorem wf_iff (P : Θ → Script L) : WF P ↔ ∀ i, Along releaseOk ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u k hp
    cases k with
    | release l k => exact h i u l k hp
    | _ => trivial
  · exact fun h i u l k hp => h i u _ hp

/-- `Balanced` as a check along each tree. -/
theorem balanced_iff (P : Θ → Script L) : Balanced P ↔ ∀ i, Along doneOk ∅ (P i) := by
  simp only [along_iff]
  constructor
  · intro h i u k hp
    cases k with
    | done => exact h i u hp
    | _ => trivial
  · exact fun h i u hp => h i u _ hp

/-- The depth of a script: the longest path to an end. -/
def depth : Script L → ℕ
  | .done => 0
  | .acquire _ k | .release _ k => depth k + 1
  | .tryLock _ y n => max (depth y) (depth n) + 1

omit [DecidableEq L] in
theorem Child.depth_lt {t k : Script L} {e : List (Locks.Op L)} (h : Child t e k) :
    depth k < depth t := by
  cases h with
  | acquire | release => exact Nat.lt_succ_self _
  | yes => exact Nat.lt_succ_of_le (le_max_left _ _)
  | no => exact Nat.lt_succ_of_le (le_max_right _ _)

section Rule

variable [DecidableEq Θ]

/-- The step of one thread, when its head is enabled. A try is always enabled. -/
def fire (s : State L Θ) (i : Θ) : Option (State L Θ) :=
  match s.program i with
  | .done => none
  | .acquire l k =>
      if s.holder l = none then
        some ⟨Function.update s.program i k, Function.update s.holder l (some i)⟩
      else none
  | .release l k =>
      if s.holder l = some i then
        some ⟨Function.update s.program i k, Function.update s.holder l none⟩
      else none
  | .tryLock l y n =>
      if s.holder l = none then
        some ⟨Function.update s.program i y, Function.update s.holder l (some i)⟩
      else some ⟨Function.update s.program i n, s.holder⟩

/-- Tree lock systems as one transition system, labelled by the moving thread. -/
def system : LTS (State L Θ) Θ :=
  ⟨fun s i t => fire s i = some t⟩

/-- The state after a schedule, when every step of it is enabled. -/
def run (s : State L Θ) : List Θ → Option (State L Θ)
  | [] => some s
  | i :: w => (fire s i).bind fun t => run t w

/-- The step relation, node by node. -/
theorem fire_eq_some_iff {s t : State L Θ} {i : Θ} :
    fire s i = some t ↔
      (∃ l k, s.program i = .acquire l k ∧ s.holder l = none ∧
        t = ⟨Function.update s.program i k, Function.update s.holder l (some i)⟩) ∨
      (∃ l k, s.program i = .release l k ∧ s.holder l = some i ∧
        t = ⟨Function.update s.program i k, Function.update s.holder l none⟩) ∨
      (∃ l y n, s.program i = .tryLock l y n ∧ s.holder l = none ∧
        t = ⟨Function.update s.program i y, Function.update s.holder l (some i)⟩) ∨
      (∃ l y n, s.program i = .tryLock l y n ∧ s.holder l ≠ none ∧
        t = ⟨Function.update s.program i n, s.holder⟩) := by
  constructor
  · intro h
    unfold fire at h
    split at h <;> rename_i hp
    · cases h
    · split_ifs at h with hl
      cases h
      exact Or.inl ⟨_, _, hp, hl, rfl⟩
    · split_ifs at h with hl
      cases h
      exact Or.inr (Or.inl ⟨_, _, hp, hl, rfl⟩)
    · split_ifs at h with hl
      · cases h
        exact Or.inr (Or.inr (Or.inl ⟨_, _, _, hp, hl, rfl⟩))
      · cases h
        exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hp, hl, rfl⟩))
  · rintro (⟨l, k, hp, hl, rfl⟩ | ⟨l, k, hp, hl, rfl⟩ | ⟨l, y, n, hp, hl, rfl⟩ |
        ⟨l, y, n, hp, hl, rfl⟩) <;> simp [fire, hp, hl]

/-- A try never blocks. -/
theorem fire_tryLock_isSome {s : State L Θ} {i : Θ} {l : L} {y n : Script L}
    (h : s.program i = .tryLock l y n) : (fire s i).isSome := by
  simp only [fire, h]
  split_ifs <;> rfl

/-- A step moves one thread along one edge of its script. -/
theorem fire_child {s t : State L Θ} {i : Θ} (h : fire s i = some t) :
    ∃ e k, Child (s.program i) e k ∧ t.program = Function.update s.program i k := by
  rcases fire_eq_some_iff.mp h with ⟨l, k, hp, -, rfl⟩ | ⟨l, k, hp, -, rfl⟩ |
      ⟨l, y, n, hp, -, rfl⟩ | ⟨l, y, n, hp, -, rfl⟩ <;> rw [hp]
  · exact ⟨_, _, .acquire l k, rfl⟩
  · exact ⟨_, _, .release l k, rfl⟩
  · exact ⟨_, _, .yes l y n, rfl⟩
  · exact ⟨_, _, .no l y n, rfl⟩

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

/-! ## Tracking along paths -/

omit [DecidableEq Θ] in
/-- The root satisfies the invariant. -/
theorem tracks_root (P : Θ → Script L) : Tracks P (root P) :=
  fun _ => ⟨[], .root, fun l => by simp [root, Locks.held]⟩

private theorem Tracks.update {P : Θ → Script L} {s : State L Θ} {i : Θ}
    {u e : List (Locks.Op L)} {k : Script L} {h' : L → Option Θ} (hs : Tracks P s)
    (hu : Path (P i) u (s.program i)) (hc : Child (s.program i) e k)
    (hown : ∀ l, h' l = some i ↔ l ∈ Locks.held (u ++ e))
    (hother : ∀ j, j ≠ i → ∀ l, (h' l = some j ↔ s.holder l = some j)) :
    Tracks P ⟨Function.update s.program i k, h'⟩ := by
  intro j
  by_cases hj : j = i
  · subst hj
    exact ⟨u ++ e, by simpa using hu.child hc, hown⟩
  · obtain ⟨v, hv, hH⟩ := hs j
    exact ⟨v, by simpa [hj] using hv, fun l => (hother j hj l).trans (hH l)⟩

/-- One step preserves the invariant, with no well-formedness premise. -/
theorem Tracks.step {P : Θ → Script L} {s t : State L Θ} {i : Θ} (hs : Tracks P s)
    (h : system.step s i t) : Tracks P t := by
  obtain ⟨u, hu, hH⟩ := hs i
  have acq : ∀ l k, s.program i = .acquire l k ∨ (∃ n, s.program i = .tryLock l k n) →
      s.holder l = none →
      Tracks P ⟨Function.update s.program i k, Function.update s.holder l (some i)⟩ := by
    intro l k hp hfree
    have hc : Child (s.program i) [.acquire l] k := by
      rcases hp with hp | ⟨n, hp⟩ <;> rw [hp]
      · exact .acquire l k
      · exact .yes l k n
    refine hs.update hu hc (fun m => ?_) (fun j hj m => ?_)
    · rw [Locks.held_append]
      by_cases hm : m = l
      · subst hm; simp [Locks.record]
      · simp [Locks.record, hm, hH m]
    · by_cases hm : m = l
      · subst hm; simp [hfree, Ne.symm hj]
      · simp [hm]
  rcases fire_eq_some_iff.mp h with ⟨l, k, hp, hfree, rfl⟩ | ⟨l, k, hp, hheld, rfl⟩ |
      ⟨l, y, n, hp, hfree, rfl⟩ | ⟨l, y, n, hp, -, rfl⟩
  · exact acq l k (.inl hp) hfree
  · have hc : Child (s.program i) [.release l] k := hp ▸ .release l k
    refine hs.update hu hc (fun m => ?_) (fun j hj m => ?_)
    · rw [Locks.held_append]
      by_cases hm : m = l
      · subst hm; simp [Locks.record]
      · simp [Locks.record, hm, hH m]
    · by_cases hm : m = l
      · subst hm; simp [hheld, Ne.symm hj]
      · simp [hm]
  · exact acq l y (.inr ⟨n, hp⟩) hfree
  · have hc : Child (s.program i) [] n := hp ▸ .no l y n
    exact hs.update hu hc (fun m => by simpa using hH m) fun _ _ _ => Iff.rfl

/-- From the root, the holder map is the held sets of the paths taken. -/
theorem tracks_of_reach {P : Θ → Script L} {s : State L Θ} (h : system.Reach (root P) s) :
    Tracks P s := by
  induction h with
  | refl => exact tracks_root P
  | tail _ hm ih =>
    obtain ⟨i, hi⟩ := hm
    exact ih.step hi

/-! ## No wait at a try, and the stuck dichotomy -/

omit [DecidableEq L] [DecidableEq Θ] in
/-- A thread at a try waits for no thread. -/
theorem not_waitsFor_of_tryLock {s : State L Θ} {i j : Θ} {l : L} {y n : Script L}
    (h : s.program i = .tryLock l y n) : ¬WaitsFor s i j := by
  rintro ⟨_, _, hp, -⟩
  rw [h] at hp
  cases hp

/-- In a terminal state of a `WF` system, every unfinished thread waits at an acquire
of a held lock. -/
theorem Tracks.waits {P : Θ → Script L} (wf : WF P) {s : State L Θ} (hs : Tracks P s)
    (hterm : system.Terminal s) {i : Θ} (hi : s.program i ≠ .done) : ∃ j, WaitsFor s i j := by
  rw [terminal_iff] at hterm
  obtain ⟨u, hu, hH⟩ := hs i
  cases hp : s.program i with
  | done => exact absurd hp hi
  | acquire l k =>
    cases hl : s.holder l with
    | none =>
      have := hterm i
      rw [fire_eq_some_iff.mpr (Or.inl ⟨l, k, hp, hl, rfl⟩)] at this
      cases this
    | some j => exact ⟨j, l, k, hp, hl⟩
  | release l k =>
    have hl := (hH l).mpr (wf i u l k (hp ▸ hu))
    have := hterm i
    rw [fire_eq_some_iff.mpr (Or.inr (Or.inl ⟨l, k, hp, hl, rfl⟩))] at this
    cases this
  | tryLock l y n =>
    have := fire_tryLock_isSome hp
    rw [hterm i] at this
    simp at this

/-- Following holders from an unfinished thread of a reachable terminal `WF` state
reaches a wait-for cycle or a finished holder. -/
theorem terminal_cycle_or_leak [Finite Θ] {P : Θ → Script L} (wf : WF P) {s : State L Θ}
    (hreach : system.Reach (root P) s) (hterm : system.Terminal s) {i : Θ}
    (hi : s.program i ≠ .done) :
    (∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧ Relation.TransGen (WaitsFor s) j j) ∨
      ∃ j, Relation.TransGen (WaitsFor s) i j ∧ s.program j = .done := by
  have hs := tracks_of_reach hreach
  by_cases hcyc : ∃ j, Relation.ReflTransGen (WaitsFor s) i j ∧
      Relation.TransGen (WaitsFor s) j j
  · exact Or.inl hcyc
  right
  let r : Θ → Θ → Prop := fun a b =>
    Relation.ReflTransGen (WaitsFor s) i b ∧ Relation.TransGen (WaitsFor s) b a
  haveI : IsTrans Θ r := ⟨fun _ _ _ hab hbc => ⟨hbc.1, hbc.2.trans hab.2⟩⟩
  haveI : Std.Irrefl r := ⟨fun a ha => hcyc ⟨a, ha.1, ha.2⟩⟩
  have key : ∀ k, Relation.ReflTransGen (WaitsFor s) i k → s.program k ≠ .done →
      ∃ j, Relation.TransGen (WaitsFor s) k j ∧ s.program j = .done := by
    intro k
    refine (Finite.wellFounded_of_trans_of_irrefl r).induction (C := fun k =>
      Relation.ReflTransGen (WaitsFor s) i k → s.program k ≠ .done →
        ∃ j, Relation.TransGen (WaitsFor s) k j ∧ s.program j = .done) k ?_
    intro k ih hik hk
    obtain ⟨j, hkj⟩ := hs.waits wf hterm hk
    by_cases hj : s.program j = .done
    · exact ⟨j, .single hkj, hj⟩
    · obtain ⟨j', hjj', hj'⟩ := ih j ⟨hik, .single hkj⟩ (hik.tail hkj) hj
      exact ⟨j', .head hkj hjj', hj'⟩
  exact key i .refl hi

/-- Under `Balanced`, a reachable stuck state of a `WF` system carries a wait-for
cycle. -/
theorem stuck_waitCycle [Finite Θ] {P : Θ → Script L} (wf : WF P) (bal : Balanced P)
    {s : State L Θ} (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) :
    WaitCycle s := by
  obtain ⟨i, hi⟩ : ∃ i, s.program i ≠ .done := by
    by_contra h
    exact hstuck.2 fun i => by simpa using (not_exists.mp h) i
  rcases terminal_cycle_or_leak wf hreach hstuck.1 hi with ⟨j, -, hj⟩ | ⟨j, hij, hj⟩
  · exact ⟨j, hj⟩
  · obtain ⟨k, -, l, r, -, hl⟩ := Relation.TransGen.tail'_iff.mp hij
    obtain ⟨u, hu, hH⟩ := tracks_of_reach hreach j
    have hmem := (hH l).mp hl
    rw [bal j u (hj ▸ hu)] at hmem
    simp at hmem

/-! ## Permanence -/

/-- A wait-for edge whose target also waits survives every step. -/
theorem WaitsFor.step {s t : State L Θ} {k x y z : Θ} (hxy : WaitsFor s x y)
    (hyz : WaitsFor s y z) (h : system.step s k t) : WaitsFor t x y := by
  obtain ⟨l, r, hx, hl⟩ := hxy
  obtain ⟨l', r', hy, -⟩ := hyz
  have hkx (h' : ∀ c, s.program k ≠ .acquire l c) : x ≠ k := by
    rintro rfl
    exact h' r hx
  have keep : ∀ (q : Script L) (h' : L → Option Θ), x ≠ k → h' l = some y →
      WaitsFor ⟨Function.update s.program k q, h'⟩ x y :=
    fun q h' hne hl' => ⟨l, r, by simp [Function.update_of_ne hne, hx], hl'⟩
  rcases fire_eq_some_iff.mp h with ⟨m, c, hk, hfree, rfl⟩ | ⟨m, c, hk, hheld, rfl⟩ |
      ⟨m, c, n, hk, hfree, rfl⟩ | ⟨m, c, n, hk, -, rfl⟩
  · have hlm : l ≠ m := by
      rintro rfl
      rw [hl] at hfree
      cases hfree
    exact keep _ _ (hkx fun c' hc => by
      rw [hk, Script.acquire.injEq] at hc
      rw [hc.1, hl] at hfree
      cases hfree) (by simp [Function.update_of_ne hlm, hl])
  · have hlm : l ≠ m := by
      rintro rfl
      rw [hl, Option.some.injEq] at hheld
      subst hheld
      rw [hy] at hk
      cases hk
    exact keep _ _ (hkx fun c' hc => by rw [hk] at hc; cases hc)
      (by simp [Function.update_of_ne hlm, hl])
  · have hlm : l ≠ m := by
      rintro rfl
      rw [hl] at hfree
      cases hfree
    exact keep _ _ (hkx fun c' hc => by rw [hk] at hc; cases hc)
      (by simp [Function.update_of_ne hlm, hl])
  · exact keep _ _ (hkx fun c' hc => by rw [hk] at hc; cases hc) hl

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

/-- A wait-for cycle survives every execution. -/
theorem WaitCycle.reach {s t : State L Θ} (hc : WaitCycle s) (h : system.Reach s t) :
    WaitCycle t := by
  induction h with
  | refl => exact hc
  | tail _ hm ih =>
    obtain ⟨k, hk⟩ := hm
    obtain ⟨j, hj⟩ := ih
    obtain ⟨z, hjz, -⟩ := Relation.TransGen.head'_iff.mp hj
    exact ⟨j, transGen_step hk hj ⟨z, hjz⟩⟩

omit [DecidableEq L] [DecidableEq Θ] in
/-- A state with a wait-for cycle is not final. -/
theorem WaitCycle.not_final {s : State L Θ} (hc : WaitCycle s) : ¬Final s := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨z, ⟨l, r, hp, -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
  intro hfinal
  rw [hfinal j] at hp
  cases hp

/-! ## Termination -/

/-- The sum of the script depths. -/
def rank [Fintype Θ] (s : State L Θ) : ℕ :=
  ∑ i, depth (s.program i)

/-- Every step strictly decreases the rank, on both branches of a try. -/
theorem rank_lt [Fintype Θ] {s t : State L Θ} {k : Θ} (h : system.step s k t) :
    rank t < rank s := by
  obtain ⟨e, c, hc, ht⟩ := fire_child h
  unfold rank
  apply Finset.sum_lt_sum
  · intro i _
    rw [ht]
    by_cases hi : i = k
    · subst hi
      simpa using hc.depth_lt.le
    · simp [Function.update_of_ne hi]
  · exact ⟨k, Finset.mem_univ k, by simpa [ht] using hc.depth_lt⟩

/-- With finitely many threads, every tree lock system terminates. -/
theorem mustComplete [Fintype Θ] (s : State L Θ) : system.MustComplete s :=
  Subrelation.accessible (fun ⟨_, h⟩ => rank_lt h) ((measure rank).wf.apply s)

/-- For `WF` and `Balanced` tree programs, deadlock freedom is exactly the absence of a
reachable wait-for cycle. -/
theorem deadlockFree_iff_no_waitCycle [Fintype Θ] {P : Θ → Script L} (wf : WF P)
    (bal : Balanced P) :
    DeadlockFree system Final (root P) ↔ system.interior (fun t => ¬WaitCycle t) (root P) := by
  constructor
  · intro h t ht hc
    obtain ⟨z, hz, hterm⟩ := (mustComplete t).hasCompletion
    exact (hc.reach hz).not_final (h (ht.trans hz) hterm)
  · rw [deadlockFree_iff_not_closure_stuck]
    rintro h ⟨s, hs, hstuck⟩
    exact h hs (stuck_waitCycle wf bal hs hstuck)

/-! ## The list embedding -/

/-- A list script as a linear tree. -/
def ofList : List (Locks.Op L) → Script L
  | [] => .done
  | .acquire l :: w => .acquire l (ofList w)
  | .release l :: w => .release l (ofList w)

/-- A list state as a tree state. -/
def embed (s : Locks.State L Θ) : State L Θ :=
  ⟨ofList ∘ s.program, s.holder⟩

omit [DecidableEq L] [DecidableEq Θ] in
theorem ofList_injective : Function.Injective (ofList (L := L)) := by
  intro v w h
  induction v generalizing w with
  | nil => cases w with
    | nil => rfl
    | cons op w => cases op <;> cases h
  | cons op v ih => cases w with
    | nil => cases op <;> cases h
    | cons op' w =>
      cases op <;> cases op' <;> simp only [ofList, Script.acquire.injEq,
        Script.release.injEq, reduceCtorEq] at h <;> rw [h.1, ih h.2]

omit [DecidableEq L] [DecidableEq Θ] in
/-- The paths of a linear tree are the splittings of its list. -/
theorem path_ofList_iff {w u : List (Locks.Op L)} {t : Script L} :
    Path (ofList w) u t ↔ ∃ v, w = u ++ v ∧ t = ofList v := by
  constructor
  · intro hp
    induction hp with
    | root => exact ⟨w, rfl, rfl⟩
    | child _ hc ih =>
      obtain ⟨v, rfl, rfl⟩ := ih
      rcases v with _ | ⟨_ | _, v⟩ <;> simp only [ofList] at hc <;> cases hc <;>
        exact ⟨v, by simp, rfl⟩
  · rintro ⟨v, rfl, rfl⟩
    induction u using List.reverseRecOn generalizing v with
    | nil => exact .root
    | append_singleton u op ih =>
      have hp := ih (op :: v)
      rw [List.append_assoc, List.singleton_append]
      cases op with
      | acquire l => exact hp.child (.acquire l (ofList v))
      | release l => exact hp.child (.release l (ofList v))

omit [DecidableEq L] [DecidableEq Θ] in
theorem final_embed_iff (s : Locks.State L Θ) : Final (embed s) ↔ Locks.Final s :=
  forall_congr' fun _ => ofList_injective.eq_iff (b := [])

omit [DecidableEq Θ] in
theorem wf_ofList_iff (P : Θ → List (Locks.Op L)) : WF (ofList ∘ P) ↔ Locks.WF P := by
  constructor
  · intro h i u l v hP
    exact h i u l (ofList v) (path_ofList_iff.mpr ⟨_, hP, rfl⟩)
  · intro h i u l k hp
    obtain ⟨v, hP, hv⟩ := path_ofList_iff.mp hp
    rcases v with _ | ⟨_ | l', v⟩ <;> simp only [ofList, reduceCtorEq,
      Script.release.injEq] at hv
    exact hv.1 ▸ h i u l' v hP

omit [DecidableEq Θ] in
theorem balanced_ofList_iff (P : Θ → List (Locks.Op L)) :
    Balanced (ofList ∘ P) ↔ Locks.Balanced P := by
  constructor
  · intro h i
    exact h i (P i) (path_ofList_iff.mpr ⟨[], by simp, rfl⟩)
  · intro h i u hp
    obtain ⟨v, hP, hv⟩ := path_ofList_iff.mp hp
    obtain rfl : v = [] := ofList_injective (hv.symm : ofList v = ofList [])
    simpa [hP] using h i

omit [DecidableEq Θ] in
theorem tracks_embed_iff (P : Θ → List (Locks.Op L)) (s : Locks.State L Θ) :
    Tracks (ofList ∘ P) (embed s) ↔ Locks.Tracks P s := by
  refine forall_congr' fun i => exists_congr fun u => and_congr_left fun _ => ?_
  simp only [Function.comp_apply, embed, path_ofList_iff, ofList_injective.eq_iff, exists_eq_right']

/-- `fire` commutes with the embedding. -/
theorem fire_embed (s : Locks.State L Θ) (i : Θ) :
    fire (embed s) i = (Locks.fire s i).map embed := by
  unfold fire Locks.fire
  rcases hp : s.program i with _ | ⟨_ | _, w⟩ <;>
    simp only [embed, Function.comp_apply, hp, ofList, Option.map_none] <;>
    split_ifs <;> simp [embed, Function.comp_update]

/-- The embedding is a bisimulation with equal labels. -/
theorem bisimulation_embed :
    Bisimulation (Locks.system (L := L) (Θ := Θ)) system fun s t => t = embed s := by
  constructor
  · rintro s _ rfl i s' h
    refine ⟨embed s', ?_, rfl⟩
    show fire (embed s) i = some (embed s')
    rw [fire_embed, show Locks.fire s i = some s' from h]
    rfl
  · rintro _ s rfl i t' h
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ((fire_embed s i).symm.trans h)
    exact ⟨t, ht, rfl⟩

/-- Deadlock freedom agrees under the embedding. -/
theorem deadlockFree_embed_iff (s : Locks.State L Θ) :
    DeadlockFree system Final (embed s) ↔ DeadlockFree Locks.system Locks.Final s := by
  refine (bisimulation_deadlockFree_iff (final := Locks.Final) (final' := Final)
    bisimulation_embed ?_ (p := s) (q := embed s) rfl).symm
  intro p q hq _
  rw [hq]
  exact (final_embed_iff p).symm

end Rule

end Minerva.Process.Deadlock.TryLocks

/-- info: 'Minerva.Process.Deadlock.TryLocks.fire_eq_some_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.fire_eq_some_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.fire_tryLock_isSome' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.fire_tryLock_isSome

/-- info: 'Minerva.Process.Deadlock.TryLocks.wf_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.wf_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.tracks_of_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.tracks_of_reach

/-- info: 'Minerva.Process.Deadlock.TryLocks.not_waitsFor_of_tryLock' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.not_waitsFor_of_tryLock

/-- info: 'Minerva.Process.Deadlock.TryLocks.Tracks.waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.Tracks.waits

/-- info: 'Minerva.Process.Deadlock.TryLocks.stuck_waitCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.stuck_waitCycle

/-- info: 'Minerva.Process.Deadlock.TryLocks.WaitsFor.step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.WaitsFor.step

/-- info: 'Minerva.Process.Deadlock.TryLocks.rank_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.rank_lt

/-- info: 'Minerva.Process.Deadlock.TryLocks.mustComplete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.mustComplete

/-- info: 'Minerva.Process.Deadlock.TryLocks.deadlockFree_iff_no_waitCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.deadlockFree_iff_no_waitCycle

/-- info: 'Minerva.Process.Deadlock.TryLocks.path_ofList_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.path_ofList_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.bisimulation_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.bisimulation_embed

/-- info: 'Minerva.Process.Deadlock.TryLocks.deadlockFree_embed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.deadlockFree_embed_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.Child.depth_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.Child.depth_lt

/-- info: 'Minerva.Process.Deadlock.TryLocks.Path.cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.Path.cons

/-- info: 'Minerva.Process.Deadlock.TryLocks.Tracks.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.Tracks.step

/-- info: 'Minerva.Process.Deadlock.TryLocks.WaitCycle.not_final' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.WaitCycle.not_final

/-- info: 'Minerva.Process.Deadlock.TryLocks.WaitCycle.reach' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.WaitCycle.reach

/-- info: 'Minerva.Process.Deadlock.TryLocks.along_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.along_cons

/-- info: 'Minerva.Process.Deadlock.TryLocks.along_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.along_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.balanced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.balanced_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.balanced_ofList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.balanced_ofList_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.final_embed_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.final_embed_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.fire_child' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.fire_child

/-- info: 'Minerva.Process.Deadlock.TryLocks.fire_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.fire_embed

/-- info: 'Minerva.Process.Deadlock.TryLocks.ofList_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.ofList_injective

/-- info: 'Minerva.Process.Deadlock.TryLocks.run_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.run_path

/-- info: 'Minerva.Process.Deadlock.TryLocks.terminal_cycle_or_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.terminal_cycle_or_leak

/-- info: 'Minerva.Process.Deadlock.TryLocks.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.terminal_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.tracks_embed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.tracks_embed_iff

/-- info: 'Minerva.Process.Deadlock.TryLocks.tracks_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.tracks_root

/-- info: 'Minerva.Process.Deadlock.TryLocks.wf_ofList_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.TryLocks.wf_ofList_iff
