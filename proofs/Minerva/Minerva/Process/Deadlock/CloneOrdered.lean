import Minerva.Process.Deadlock.Clone

/-!
# Ordered interval clones: any number of threads reduce to acquire-once words

For lock words with no re-acquire over a finite, linearly ordered type of threads, is stuck
reachability the same question as for words that acquire each lock at most once? It is,
when every acquire block takes its clones in one common order (`stuck_expandWith_iff`,
`stuck_expand_iff`). Each acquire opens a holding interval. The expansion gives every
interval a private clone of its lock, and every pair of intervals of one lock in two
different threads a shared clone. `Clone` proves the two-thread case for every order of
the blocks. For three threads the pairwise blocks in a cyclic order reach a stuck state that
the original program does not reach (`CloneOrderedExamples.pairwise_stuck`). The paper
argument is packet, Theorem R5.

Definitions. A clone (`CL L Θ`) is a lock with the position `(t, n)` of an acquire and
none, the private clone of that acquire, or the position of an acquire in a larger thread,
a shared clone. `sh a x y` is the shared clone of the acquires of `a` at `x` and `y`, the
smaller thread first. `InB P t a n` is the bundle of the acquire of `a` at position `n` of
thread `t`: its private clone, and its shared clone with each acquire of `a` in another
thread. `blk`, `expandWith`, `start`, `lin` and `Proj` are the block layout of `Clone` over
any type of threads. `Layout P r A R` says that the block `A t n` of an acquire lists its
bundle with no repetition and in increasing rank `r`, one rank for all blocks, and that the
block `R t m` of a release lists the bundle of the acquire that it closes, with no
repetition and in any order. `expand P` is the expansion in the canonical order:
`threads Θ` lists the threads in increasing order, `clones P a` lists the clones of `a`,
private clones first, then the shared clones by the positions of their acquires, and
`rank P c` is the index of `c` in that list. This is the order of the transducer of
Theorem R5, with positions in place of input offsets.

Proofs. `inB_same`, `inB_lock`, `sh_mem`: two bundles of one thread are disjoint, a clone
has the lock of its bundle, and the shared clone of two acquires of one lock in different
threads lies in both bundles. `acquire_unique`, `acquire_fresh`, `release_held`,
`holds_of_open`, `held_inv`, `opens_of_held`: as in `Clone`, the expanded word acquires a
clone once, in the block of its acquire, and releases it only in the block of the release
that closes that acquire. `proj_of_gReach`: a reached vector of the expanded program is at a
reached vector of the original program. When a thread ends an acquire block, it holds its
shared clone with each open acquire of that lock in another thread, so the lock is free in
the original program. `sink_proj`: at a reached vector of the expanded program with no
enabled thread, each unfinished thread waits inside the acquire block of its original
position for a clone that another thread holds. The holder holds the lock in the original
program, or waits inside an acquire block of the same lock for a clone of larger rank, since
it took the held clone earlier in that block. The ranks of the held clones are bounded, so
the chain ends at a holder of the lock, and the projected vector has no enabled thread.
`gReach_start`: the expanded program follows the original program block by block.
`sink_expand`: from the image of a stuck vector, no waiting thread can end its block, since
the holder of its lock keeps their shared clone. `stuck_expandWith_iff`: the equivalence for
`WF` programs with no re-acquire and every `Layout`. `layout_canonical`, `not_wf_expand`,
`stuck_expand_iff`: the canonical order is a `Layout`, the expansion of a program that is
not `WF` is not `WF`, and the equivalence in the canonical order needs no `WF` premise.
`expand_class`: the expanded program acquires each clone at most once in each word, never
acquires a clone that it holds, and is `WF` and `Balanced` when the original program is.

Only `sink_proj` uses the order. The completeness step of Theorem R5 takes the earliest
completion of a waiting block; here the same fact is an invariant of every step
(`sink_expand`). `Balanced` is not a premise: a finished thread that keeps a lock keeps its
shared clones too. For `Θ = Bool` the theorem is the two-thread case with ordered blocks;
`Clone.stuck_expandWith_iff` is stronger there, since it holds for every order. Without the
order the equivalence fails for three threads (`CloneOrderedExamples.order_needed`).

Not claimed. The threads are a finite type with a linear order, which names the shared
clones and fixes the canonical order; infinite types of threads are not treated. No size
bound and no complexity class is formalized; the reduction is the map `expand`, and its
logspace reading in Theorem R5 is outside Lean. The chain in `sink_proj` uses that every
visited thread is blocked, so nothing is claimed when some threads are blocked while others
move. `NoReacquire` is needed (`CloneExamples.noReacquire_needed`, for two threads).
-/

namespace Minerva.Process.Deadlock.CloneOrdered

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid
open Minerva.Process.Deadlock.Clone (Opens mem_held_take exists_closing opener opener_eq
  AcquireOnce)

private theorem split_at {α : Type*} {w : List α} {m : ℕ} {x : α} (h : w[m]? = some x) :
    w = w.take m ++ x :: w.drop (m + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]

/-! ## Clones and bundles -/

/-- A clone of a lock: the lock, the position `(t, n)` of an acquire, and none for the
private clone of that acquire, or the position of an acquire in a larger thread for a
shared clone. -/
abbrev CL (L Θ : Type*) : Type _ := L × (Θ × ℕ) × Option (Θ × ℕ)

/-- Equality of clones, as one instance: the instance term of the product grows past the
synthesis bound inside lists of operations. -/
instance {L Θ : Type*} [DecidableEq L] [DecidableEq Θ] : DecidableEq (CL L Θ) :=
  inferInstanceAs (DecidableEq (L × (Θ × ℕ) × Option (Θ × ℕ)))

section Bundles

variable {L Θ : Type*} [LinearOrder Θ]

/-- The shared clone of the acquires of `a` at the positions `x` and `y`, the smaller thread
first. -/
def sh (a : L) (x y : Θ × ℕ) : CL L Θ :=
  if x.1 < y.1 then (a, x, some y) else (a, y, some x)

/-- The bundle of the acquire of `a` at position `n` of thread `t`: its private clone, and
its shared clone with each acquire of `a` in another thread. -/
def InB (P : Θ → List (Op L)) (t : Θ) (a : L) (n : ℕ) : CL L Θ → Prop
  | (b, x, none) => b = a ∧ x = (t, n)
  | (b, x, some y) => b = a ∧ x.1 < y.1 ∧ (P x.1)[x.2]? = some (.acquire a) ∧
      (P y.1)[y.2]? = some (.acquire a) ∧ (x = (t, n) ∨ y = (t, n))

instance [DecidableEq L] (P : Θ → List (Op L)) (t : Θ) (a : L) (n : ℕ) :
    DecidablePred (InB P t a n)
  | (b, x, none) => inferInstanceAs (Decidable (b = a ∧ x = (t, n)))
  | (b, x, some y) => inferInstanceAs (Decidable (b = a ∧ x.1 < y.1 ∧
      (P x.1)[x.2]? = some (.acquire a) ∧ (P y.1)[y.2]? = some (.acquire a) ∧
      (x = (t, n) ∨ y = (t, n))))

variable {P : Θ → List (Op L)} {t t' : Θ} {a a' : L} {n n' : ℕ} {c : CL L Θ}

theorem inB_priv (P : Θ → List (Op L)) (t : Θ) (a : L) (n : ℕ) :
    InB P t a n (a, (t, n), none) :=
  ⟨rfl, rfl⟩

/-- A clone of a bundle is a clone of the lock of that bundle. -/
theorem inB_lock (h : InB P t a n c) : c.1 = a := by
  obtain ⟨b, x, _ | y⟩ := c <;> exact h.1

/-- Two bundles of one thread that share a clone are one bundle. -/
theorem inB_same (h : InB P t a n c) (h' : InB P t a' n' c) : a = a' ∧ n = n' := by
  obtain ⟨b, ⟨s, m⟩, _ | ⟨s', m'⟩⟩ := c
  · obtain ⟨rfl, h2⟩ := h
    obtain ⟨rfl, h2'⟩ := h'
    simp only [Prod.mk.injEq] at h2 h2'
    exact ⟨rfl, h2.2.symm.trans h2'.2⟩
  · obtain ⟨rfl, hlt, -, -, h2⟩ := h
    obtain ⟨rfl, -, -, -, h2'⟩ := h'
    simp only [Prod.mk.injEq] at h2 h2' hlt
    refine ⟨rfl, ?_⟩
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · exact absurd (h3 ▸ hlt) (lt_irrefl _)
    · exact absurd (h3 ▸ hlt) (lt_irrefl _)
    · omega

/-- The shared clone of two acquires of one lock in different threads lies in both
bundles. -/
theorem sh_mem {j : ℕ} (hn : (P t)[n]? = some (.acquire a))
    (hj : (P t')[j]? = some (.acquire a)) (htt : t ≠ t') :
    InB P t a n (sh a (t, n) (t', j)) ∧ InB P t' a j (sh a (t, n) (t', j)) := by
  unfold sh
  split_ifs with hlt
  · exact ⟨⟨rfl, hlt, hn, hj, Or.inl rfl⟩, ⟨rfl, hlt, hn, hj, Or.inr rfl⟩⟩
  · have hlt' : t' < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm htt)
    exact ⟨⟨rfl, hlt', hj, hn, Or.inr rfl⟩, ⟨rfl, hlt', hj, hn, Or.inl rfl⟩⟩

end Bundles

/-! ## The expanded words -/

section Expand

variable {L Θ C : Type*}
variable (P : Θ → List (Op L)) (A R : Θ → ℕ → List C)

/-- The block of the operation at position `n` of thread `t`: the acquires of the clones
`A t n`, or the releases of the clones `R t n`. -/
def blk (t : Θ) (n : ℕ) : List (Op C) :=
  match (P t)[n]? with
  | some (.acquire _) => (A t n).map .acquire
  | some (.release _) => (R t n).map .release
  | none => []

/-- The expanded word of thread `t`: the blocks of its operations, in order. -/
def expandWith (t : Θ) : List (Op C) :=
  (List.range (P t).length).flatMap (blk P A R t)

/-- The position in the expanded word where the block of operation `n` starts. -/
def start (t : Θ) (n : ℕ) : ℕ :=
  ((List.range n).flatMap (blk P A R t)).length

/-- The position after which operation `n` has taken effect: the end of an acquire block,
and the first release of a release block. -/
def lin (t : Θ) (n : ℕ) : ℕ :=
  match (P t)[n]? with
  | some (.acquire _) => start P A R t (n + 1)
  | _ => start P A R t n + 1

/-- The expanded position `p` of thread `t` is at the original position `k`: exactly the
operations before `k` have taken effect. -/
def Proj (t : Θ) (p k : ℕ) : Prop :=
  k ≤ (P t).length ∧ (∀ n, n < k → lin P A R t n ≤ p) ∧ (k < (P t).length → p < lin P A R t k)

variable {P A R}

theorem start_succ (t : Θ) (n : ℕ) :
    start P A R t (n + 1) = start P A R t n + (blk P A R t n).length := by
  simp [start, List.range_succ, List.flatMap_append]

theorem start_mono (t : Θ) {n n' : ℕ} (h : n ≤ n') : start P A R t n ≤ start P A R t n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih =>
    rw [start_succ]
    omega

theorem length_expandWith (t : Θ) :
    (expandWith P A R t).length = start P A R t (P t).length := rfl

/-- The operation at position `q` of block `n`. -/
theorem getElem?_expandWith (t : Θ) {n q : ℕ} (hn : n < (P t).length)
    (hq : q < (blk P A R t n).length) :
    (expandWith P A R t)[start P A R t n + q]? = (blk P A R t n)[q]? := by
  have key : ∀ N, n < N →
      ((List.range N).flatMap (blk P A R t))[start P A R t n + q]? = (blk P A R t n)[q]? := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rw [List.range_succ, List.flatMap_append]
      rcases Nat.lt_or_ge n N with h | h
      · rw [List.getElem?_append_left, ih h]
        have := start_mono (P := P) (A := A) (R := R) t (show n + 1 ≤ N by omega)
        rw [start_succ] at this
        show start P A R t n + q < start P A R t N
        omega
      · obtain rfl : n = N := by omega
        rw [List.getElem?_append_right (by show start P A R t n ≤ _; omega)]
        simp [start]
  exact key _ hn

/-- Each position of the expanded word lies in a block. -/
theorem exists_block (t : Θ) {β : ℕ} (hβ : β < (expandWith P A R t).length) :
    ∃ n, n < (P t).length ∧ ∃ q, q < (blk P A R t n).length ∧ β = start P A R t n + q := by
  rw [length_expandWith] at hβ
  generalize (P t).length = N at hβ ⊢
  induction N with
  | zero => simp [start] at hβ
  | succ N ih =>
    rw [start_succ] at hβ
    rcases Nat.lt_or_ge β (start P A R t N) with h | h
    · obtain ⟨n, hn, q, hq, rfl⟩ := ih h
      exact ⟨n, by omega, q, hq, rfl⟩
    · exact ⟨N, by omega, β - start P A R t N, by omega, by omega⟩

theorem blk_acquire {t : Θ} {n : ℕ} {a : L} (h : (P t)[n]? = some (.acquire a)) :
    blk P A R t n = (A t n).map .acquire := by
  simp [blk, h]

theorem blk_release {t : Θ} {n : ℕ} {a : L} (h : (P t)[n]? = some (.release a)) :
    blk P A R t n = (R t n).map .release := by
  simp [blk, h]

theorem start_succ_acquire {t : Θ} {n : ℕ} {a : L} (hn : (P t)[n]? = some (.acquire a)) :
    start P A R t (n + 1) = start P A R t n + (A t n).length := by
  rw [start_succ, blk_acquire hn, List.length_map]

theorem start_succ_release {t : Θ} {m : ℕ} {a : L} (hm : (P t)[m]? = some (.release a)) :
    start P A R t (m + 1) = start P A R t m + (R t m).length := by
  rw [start_succ, blk_release hm, List.length_map]

/-- An acquire of the expanded word lies in the block of an acquire. -/
theorem acquire_at {t : Θ} {β : ℕ} {c : C}
    (h : (expandWith P A R t)[β]? = some (.acquire c)) :
    ∃ n a q, (P t)[n]? = some (.acquire a) ∧ β = start P A R t n + q ∧
      (A t n)[q]? = some c := by
  obtain ⟨n, hn, q, hq, rfl⟩ := exists_block t (List.getElem?_eq_some_iff.mp h).1
  rw [getElem?_expandWith t hn hq] at h
  rcases hop : (P t)[n]? with _ | (a | a)
  · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
  · refine ⟨n, a, q, hop, rfl, ?_⟩
    rw [blk_acquire hop, List.getElem?_map] at h
    rcases hc : (A t n)[q]? with _ | c'
    · simp [hc] at h
    · simp only [hc, Option.map_some, Option.some.injEq, Op.acquire.injEq] at h
      rw [h]
  · rw [blk_release hop, List.getElem?_map] at h
    rcases hc : (R t n)[q]? with _ | c' <;> simp [hc] at h

/-- A release of the expanded word lies in the block of a release. -/
theorem release_at {t : Θ} {β : ℕ} {c : C}
    (h : (expandWith P A R t)[β]? = some (.release c)) :
    ∃ m a q, (P t)[m]? = some (.release a) ∧ β = start P A R t m + q ∧
      (R t m)[q]? = some c := by
  obtain ⟨n, hn, q, hq, rfl⟩ := exists_block t (List.getElem?_eq_some_iff.mp h).1
  rw [getElem?_expandWith t hn hq] at h
  rcases hop : (P t)[n]? with _ | (a | a)
  · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
  · rw [blk_acquire hop, List.getElem?_map] at h
    rcases hc : (A t n)[q]? with _ | c' <;> simp [hc] at h
  · refine ⟨n, a, q, hop, rfl, ?_⟩
    rw [blk_release hop, List.getElem?_map] at h
    rcases hc : (R t n)[q]? with _ | c'
    · simp [hc] at h
    · simp only [hc, Option.map_some, Option.some.injEq, Op.release.injEq] at h
      rw [h]

/-- The acquire of the clone at position `q` of an acquire block. -/
theorem at_acquire {t : Θ} {n q : ℕ} {a : L} {c : C}
    (hn : (P t)[n]? = some (.acquire a)) (hc : (A t n)[q]? = some c) :
    (expandWith P A R t)[start P A R t n + q]? = some (.acquire c) := by
  have hq : q < (blk P A R t n).length := by
    rw [blk_acquire hn, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hc).1
  rw [getElem?_expandWith t (List.getElem?_eq_some_iff.mp hn).1 hq, blk_acquire hn,
    List.getElem?_map, hc]
  rfl

/-- The release of the clone at position `q` of a release block. -/
theorem at_release {t : Θ} {m q : ℕ} {a : L} {c : C}
    (hm : (P t)[m]? = some (.release a)) (hc : (R t m)[q]? = some c) :
    (expandWith P A R t)[start P A R t m + q]? = some (.release c) := by
  have hq : q < (blk P A R t m).length := by
    rw [blk_release hm, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hc).1
  rw [getElem?_expandWith t (List.getElem?_eq_some_iff.mp hm).1 hq, blk_release hm,
    List.getElem?_map, hc]
  rfl

theorem lin_acquire {t : Θ} {n : ℕ} {a : L} (h : (P t)[n]? = some (.acquire a)) :
    lin P A R t n = start P A R t (n + 1) := by
  simp [lin, h]

theorem lin_release {t : Θ} {n : ℕ} {a : L} (h : (P t)[n]? = some (.release a)) :
    lin P A R t n = start P A R t n + 1 := by
  simp [lin, h]

end Expand

/-! ## One thread of the expanded program -/

section Thread

variable {L Θ : Type*} [DecidableEq L] [LinearOrder Θ]

/-- The block of an acquire lists its bundle with no repetition, in increasing rank `r`, one
rank for all blocks; the block of a release lists, in any order and with no repetition, the
bundle of the acquire that it closes. -/
structure Layout (P : Θ → List (Op L)) (r : CL L Θ → ℕ) (A R : Θ → ℕ → List (CL L Θ)) :
    Prop where
  acq : ∀ t n a, (P t)[n]? = some (.acquire a) →
    (A t n).Nodup ∧ ∀ c, c ∈ A t n ↔ InB P t a n c
  rel : ∀ t m a j, (P t)[m]? = some (.release a) → Opens (P t) j m a →
    (R t m).Nodup ∧ ∀ c, c ∈ R t m ↔ InB P t a j c
  ord : ∀ t n a, (P t)[n]? = some (.acquire a) → (A t n).Pairwise fun c d => r c < r d

variable {P : Θ → List (Op L)} {r : CL L Θ → ℕ} {A R : Θ → ℕ → List (CL L Θ)}

omit [LinearOrder Θ] in
private theorem wf_at (wf : WF P) {t : Θ} {m : ℕ} {a : L}
    (h : (P t)[m]? = some (.release a)) : a ∈ held ((P t).take m) :=
  wf t _ a _ (split_at h)

omit [LinearOrder Θ] in
private theorem nr_at (nr : Reduction.NoReacquire P) {t : Θ} {n : ℕ} {a : L}
    (h : (P t)[n]? = some (.acquire a)) : a ∉ held ((P t).take n) :=
  nr t _ a _ (split_at h)

omit [DecidableEq L] in
private theorem mem_A (hL : Layout P r A R) {t : Θ} {n : ℕ} {a : L} {c : CL L Θ}
    (hn : (P t)[n]? = some (.acquire a)) : c ∈ A t n ↔ InB P t a n c :=
  (hL.acq t n a hn).2 c

omit [DecidableEq L] in
/-- The expanded words acquire each clone at most once. -/
theorem acquire_unique (hL : Layout P r A R) {t : Θ} {β β' : ℕ} {c : CL L Θ}
    (h : (expandWith P A R t)[β]? = some (.acquire c))
    (h' : (expandWith P A R t)[β']? = some (.acquire c)) : β = β' := by
  obtain ⟨n, a, q, hn, rfl, hq⟩ := acquire_at h
  obtain ⟨n', a', q', hn', rfl, hq'⟩ := acquire_at h'
  have hc := (mem_A hL hn).mp (List.mem_of_getElem? hq)
  have hc' := (mem_A hL hn').mp (List.mem_of_getElem? hq')
  obtain ⟨rfl, rfl⟩ := inB_same hc hc'
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1 (hL.acq t n a hn).1).mp
    (hq.trans hq'.symm)
  rw [this]

/-- A clone is not held at its acquire. -/
theorem acquire_fresh (hL : Layout P r A R) {t : Θ} {β : ℕ} {c : CL L Θ}
    (h : (expandWith P A R t)[β]? = some (.acquire c)) :
    c ∉ held ((expandWith P A R t).take β) := by
  intro hmem
  obtain ⟨α, hα, hacq, -⟩ := mem_held_take.mp hmem
  have := acquire_unique hL hacq h
  omega

/-- A release of the expanded word lies in the block of a release that closes an open
acquire, and the clone is in the bundle of that acquire. -/
private theorem release_at' (hL : Layout P r A R) (wf : WF P) {t : Θ} {β : ℕ} {c : CL L Θ}
    (h : (expandWith P A R t)[β]? = some (.release c)) :
    ∃ m a j q, (P t)[m]? = some (.release a) ∧ Opens (P t) j m a ∧
      β = start P A R t m + q ∧ (R t m)[q]? = some c ∧ InB P t a j c := by
  obtain ⟨m, a, q, hm, rfl, hq⟩ := release_at h
  obtain ⟨j, hj⟩ := mem_held_take.mp (wf_at wf hm)
  exact ⟨m, a, j, q, hm, hj, rfl, hq, ((hL.rel t m a j hm hj).2 c).mp (List.mem_of_getElem? hq)⟩

/-- A clone of the bundle of an acquire is held from the end of the acquire block to the
start of every release block of that lock after it. -/
theorem holds_of_open (hL : Layout P r A R) (wf : WF P) {t : Θ} {j p : ℕ} {a : L}
    {c : CL L Θ} (hj : (P t)[j]? = some (.acquire a)) (hc : InB P t a j c)
    (hp : start P A R t (j + 1) ≤ p)
    (hrel : ∀ m, j < m → (P t)[m]? = some (.release a) → p ≤ start P A R t m) :
    c ∈ held ((expandWith P A R t).take p) := by
  obtain ⟨q, hq⟩ := List.getElem?_of_mem ((mem_A hL hj).mpr hc)
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_acquire (A := A) (R := R) hj
  refine mem_held_take.mpr ⟨start P A R t j + q, by omega, at_acquire hj hq,
    fun β h1 h2 h3 => ?_⟩
  obtain ⟨m, a', j', q', hm, hopen, rfl, hq', hc'⟩ := release_at' hL wf h3
  obtain ⟨rfl, rfl⟩ := inB_same hc hc'
  have := hrel m hopen.1 hm
  omega

/-- A clone is held at its release. -/
theorem release_held (hL : Layout P r A R) (wf : WF P) {t : Θ} {β : ℕ} {d : CL L Θ}
    (h : (expandWith P A R t)[β]? = some (.release d)) :
    d ∈ held ((expandWith P A R t).take β) := by
  obtain ⟨m, a, j, q, hm, hopen, rfl, hq, hd⟩ := release_at' hL wf h
  obtain ⟨q₀, hq₀⟩ := List.getElem?_of_mem ((mem_A hL hopen.2.1).mpr hd)
  have hq₀lt := (List.getElem?_eq_some_iff.mp hq₀).1
  have hs := start_succ_acquire (A := A) (R := R) hopen.2.1
  have hmono := start_mono (P := P) (A := A) (R := R) t (show j + 1 ≤ m from hopen.1)
  refine mem_held_take.mpr ⟨start P A R t j + q₀, by omega, at_acquire hopen.2.1 hq₀,
    fun β h1 h2 h3 => ?_⟩
  obtain ⟨m', a', j', q', hm', hopen', rfl, hq', hd'⟩ := release_at' hL wf h3
  obtain ⟨rfl, rfl⟩ := inB_same hd hd'
  obtain rfl := hopen.closing_unique hopen' hm hm'
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1
    (hL.rel t m a j hm hopen).1).mp (hq.trans hq'.symm)
  omega

/-- A held clone of the bundle of the acquire at `j` was acquired in that block, and each
release block that closes the acquire has not released it. -/
theorem held_inv (hL : Layout P r A R) {t : Θ} {p j : ℕ} {a : L} {c : CL L Θ}
    (h : c ∈ held ((expandWith P A R t).take p)) (hc : InB P t a j c) :
    start P A R t j < p ∧ ∀ m, Opens (P t) j m a → (P t)[m]? = some (.release a) →
      ∃ q, (R t m)[q]? = some c ∧ p ≤ start P A R t m + q := by
  obtain ⟨α, hα, hacq, hno⟩ := mem_held_take.mp h
  obtain ⟨n, a', q, hn, rfl, hq⟩ := acquire_at hacq
  obtain ⟨rfl, rfl⟩ := inB_same hc ((mem_A hL hn).mp (List.mem_of_getElem? hq))
  refine ⟨by omega, fun m hopen hm => ?_⟩
  obtain ⟨q', hq'⟩ := List.getElem?_of_mem (((hL.rel t m a j hm hopen).2 c).mpr hc)
  refine ⟨q', hq', ?_⟩
  by_contra hlt
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_acquire (A := A) (R := R) hn
  have hmono := start_mono (P := P) (A := A) (R := R) t (show j + 1 ≤ m from hopen.1)
  exact hno (start P A R t m + q') (by omega) (by omega) (at_release hm hq')

/-- A held clone of the bundle of the acquire at `j` makes that acquire open at each
operation whose block has started. -/
theorem opens_of_held (hL : Layout P r A R) {t : Θ} {p j k : ℕ} {a : L} {c : CL L Θ}
    (h : c ∈ held ((expandWith P A R t).take p)) (hc : InB P t a j c)
    (hj : (P t)[j]? = some (.acquire a)) (hjk : j < k) (hk : start P A R t k ≤ p) :
    Opens (P t) j k a := by
  refine ⟨hjk, hj, ?_⟩
  by_contra hno
  obtain ⟨m, h1, h2, hm, hopen⟩ := exists_closing hj hno
  obtain ⟨q, hq, hle⟩ := (held_inv hL h hc).2 m hopen hm
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_release (A := A) (R := R) hm
  have := start_mono (P := P) (A := A) (R := R) t (show m + 1 ≤ k by omega)
  omega

/-- Each block of a `WF` word is nonempty. -/
theorem blk_length_pos (hL : Layout P r A R) (wf : WF P) {t : Θ} {n : ℕ}
    (hn : n < (P t).length) : 0 < (blk P A R t n).length := by
  rcases hop : (P t)[n]? with _ | (a | a)
  · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
  · rw [blk_acquire hop, List.length_map]
    exact List.length_pos_of_mem ((mem_A hL hop).mpr (inB_priv P t a n))
  · obtain ⟨j, hj⟩ := mem_held_take.mp (wf_at wf hop)
    rw [blk_release hop, List.length_map]
    exact List.length_pos_of_mem (((hL.rel t n a j hop hj).2 _).mpr (inB_priv P t a j))

theorem lin_bounds (hL : Layout P r A R) (wf : WF P) {t : Θ} {n : ℕ}
    (hn : n < (P t).length) :
    start P A R t n < lin P A R t n ∧ lin P A R t n ≤ start P A R t (n + 1) := by
  have hpos := blk_length_pos hL wf hn
  have hs := start_succ (P := P) (A := A) (R := R) t n
  rcases hop : (P t)[n]? with _ | (a | a)
  · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
  · rw [lin_acquire hop]
    omega
  · rw [lin_release hop]
    omega

theorem lin_lt (hL : Layout P r A R) (wf : WF P) {t : Θ} {n n' : ℕ} (h : n < n')
    (hn' : n' < (P t).length) : lin P A R t n < lin P A R t n' := by
  have h1 := (lin_bounds hL wf (show n < (P t).length by omega)).2
  have h2 := (lin_bounds hL wf hn').1
  have := start_mono (P := P) (A := A) (R := R) t (show n + 1 ≤ n' from h)
  omega

theorem lin_le (hL : Layout P r A R) (wf : WF P) {t : Θ} {n n' : ℕ} (h : n ≤ n')
    (hn' : n' < (P t).length) : lin P A R t n ≤ lin P A R t n' := by
  rcases Nat.lt_or_ge n n' with h1 | h1
  · exact (lin_lt hL wf h1 hn').le
  · obtain rfl : n = n' := by omega
    exact le_rfl

end Thread

/-! ## Grid rules -/

section Rules

variable {M Θ : Type*} [DecidableEq M] {Q : Θ → List (Op M)} {k : Θ → ℕ} {i : Θ}

private theorem enabled_acquire {l : M} (h : (Q i)[k i]? = some (.acquire l)) :
    Enabled Q k i ↔ ∀ j, l ∉ H Q j (k j) := by
  unfold Enabled
  rw [h]

private theorem enabled_release {l : M} (h : (Q i)[k i]? = some (.release l)) :
    Enabled Q k i ↔ l ∈ H Q i (k i) := by
  unfold Enabled
  rw [h]

private theorem enabled_lt (h : Enabled Q k i) : k i < (Q i).length := by
  unfold Enabled at h
  rcases hop : (Q i)[k i]? with _ | op
  · rw [hop] at h
    exact h.elim
  · exact (List.getElem?_eq_some_iff.mp hop).1

/-- From a reached vector with an invariant that steps keep, a vector with no enabled
thread is reached, with the invariant. -/
private theorem exists_sink [DecidableEq Θ] [Fintype Θ] (Inv : (Θ → ℕ) → Prop)
    (hstep : ∀ k k', GReach Q k → Inv k → Step Q k k' → Inv k') {k : Θ → ℕ}
    (hk : GReach Q k) (hi : Inv k) : ∃ k', GReach Q k' ∧ Inv k' ∧ ∀ i, ¬Enabled Q k' i := by
  generalize hμ : ∑ t, ((Q t).length - k t) = μ
  induction μ using Nat.strong_induction_on generalizing k with
  | _ μ ih =>
    by_cases hen : ∃ i, Enabled Q k i
    · obtain ⟨i, hi'⟩ := hen
      have hlt := enabled_lt hi'
      refine ih _ ?_ (hk.tail ⟨i, hi', rfl⟩) (hstep _ _ hk hi ⟨i, hi', rfl⟩) rfl
      subst hμ
      refine Finset.sum_lt_sum (fun t _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
      · by_cases ht : t = i
        · subst ht
          rw [Function.update_self]
          omega
        · rw [Function.update_of_ne ht]
      · rw [Function.update_self]
        omega
    · exact ⟨k, hk, hi, fun i h => hen ⟨i, h⟩⟩

end Rules

/-! ## The equivalence -/

section Main

variable {L Θ : Type*} [DecidableEq L] [LinearOrder Θ] {P : Θ → List (Op L)}
  {r : CL L Θ → ℕ} {A R : Θ → ℕ → List (CL L Θ)}

/-- Projection: a reached vector of the expanded program is at a reached vector of the
original program. -/
theorem proj_of_gReach (hL : Layout P r A R) (wf : WF P) (nr : Reduction.NoReacquire P)
    {p : Θ → ℕ} (hp : GReach (expandWith P A R) p) :
    ∃ k, GReach P k ∧ ∀ t, Proj P A R t (p t) (k t) := by
  induction hp with
  | refl =>
    refine ⟨fun _ => 0, .refl, fun t => ⟨Nat.zero_le _, fun n hn => absurd hn (Nat.not_lt_zero n),
      fun h0 => ?_⟩⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (lin_bounds hL wf h0).1
  | @tail p p' hreach hstep ih =>
    obtain ⟨k, hk, hproj⟩ := ih
    obtain ⟨t, hen, rfl⟩ := hstep
    have hp' : GReach (expandWith P A R) (Function.update p t (p t + 1)) :=
      hreach.tail ⟨t, hen, rfl⟩
    have hlegal := legal_of_gReach hp'
    obtain ⟨hkt, hbefore, hafter⟩ := hproj t
    by_cases hA : k t < (P t).length ∧ lin P A R t (k t) = p t + 1
    · obtain ⟨hlt, hlin⟩ := hA
      have hen' : Enabled P k t := by
        rcases hop : (P t)[k t]? with _ | (a | a)
        · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
        · rw [enabled_acquire hop]
          intro j hj
          by_cases hjt : j = t
          · subst hjt
            exact nr_at nr hop hj
          · obtain ⟨j₁, hopen⟩ := mem_held_take.mp hj
            obtain ⟨hc1, hc2⟩ := sh_mem hop hopen.2.1 (Ne.symm hjt)
            obtain ⟨hk', hbefore', hafter'⟩ := hproj j
            have h1 : sh a (t, k t) (j, j₁) ∈
                H (expandWith P A R) t (Function.update p t (p t + 1) t) := by
              rw [Function.update_self]
              refine holds_of_open hL wf hop hc1 (by rw [← hlin, lin_acquire hop])
                fun m hm _ => ?_
              rw [← hlin, lin_acquire hop]
              exact start_mono t (by omega)
            have h2 : sh a (t, k t) (j, j₁) ∈
                H (expandWith P A R) j (Function.update p t (p t + 1) j) := by
              rw [Function.update_of_ne hjt]
              refine holds_of_open hL wf hopen.2.1 hc2 ?_ fun m hm hrel => ?_
              · rw [← lin_acquire hopen.2.1]
                exact hbefore' j₁ hopen.1
              · have hmlen := (List.getElem?_eq_some_iff.mp hrel).1
                have hkm : k j ≤ m := by
                  by_contra hlt'
                  exact hopen.2.2 m hm (by omega) hrel
                have h3 := hafter' (by omega)
                have h4 := lin_le hL wf hkm hmlen
                rw [lin_release hrel] at h4
                omega
            exact Finset.disjoint_left.mp (hlegal.2 t j (Ne.symm hjt)) h1 h2
        · rw [enabled_release hop]
          exact wf_at wf hop
      refine ⟨Function.update k t (k t + 1), hk.tail ⟨t, hen', rfl⟩, fun i => ?_⟩
      by_cases hi : i = t
      · subst hi
        rw [Function.update_self, Function.update_self]
        refine ⟨by omega, fun n hn => ?_, fun hlt' => ?_⟩
        · rcases Nat.lt_or_ge n (k i) with h | h
          · have := hbefore n h
            omega
          · obtain rfl : n = k i := by omega
            omega
        · have := lin_lt hL wf (Nat.lt_add_one (k i)) hlt'
          omega
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact hproj i
    · refine ⟨k, hk, fun i => ?_⟩
      by_cases hi : i = t
      · subst hi
        rw [Function.update_self]
        refine ⟨hkt, fun n hn => by have := hbefore n hn; omega, fun hlt => ?_⟩
        have h1 := hafter hlt
        have h2 : lin P A R i (k i) ≠ p i + 1 := fun h => hA ⟨hlt, h⟩
        omega
      · rw [Function.update_of_ne hi]
        exact hproj i

/-- Soundness: a sink of the expanded program projects to a sink of the original program.
The holder of a clone that a thread waits for holds the lock, or waits in an acquire block
of that lock for a clone of larger rank. -/
theorem sink_proj [Fintype Θ] (hL : Layout P r A R) (wf : WF P) (nr : Reduction.NoReacquire P)
    {p : Θ → ℕ} (hp : GReach (expandWith P A R) p)
    (hunf : ∃ i, p i < (expandWith P A R i).length)
    (hno : ∀ i, ¬Enabled (expandWith P A R) p i) :
    ∃ k, GReach P k ∧ (∃ i, k i < (P i).length) ∧ ∀ i, ¬Enabled P k i := by
  obtain ⟨k, hk, hproj⟩ := proj_of_gReach hL wf nr hp
  -- An unfinished expanded thread waits inside the acquire block of its original position,
  -- for a clone that some thread holds.
  have hX : ∀ t, p t < (expandWith P A R t).length → ∃ n a q c,
      (P t)[n]? = some (.acquire a) ∧ p t = start P A R t n + q ∧ (A t n)[q]? = some c ∧
        k t = n ∧ ∃ j, c ∈ H (expandWith P A R) j (p j) := by
    intro t ht
    obtain ⟨op, hop⟩ : ∃ op, (expandWith P A R t)[p t]? = some op :=
      ⟨_, List.getElem?_eq_getElem ht⟩
    cases op with
    | release d => exact absurd ((enabled_release hop).mpr (release_held hL wf hop)) (hno t)
    | acquire c =>
      have hheld : ∃ j, c ∈ H (expandWith P A R) j (p j) := by
        by_contra hnone
        exact hno t ((enabled_acquire hop).mpr fun j hj => hnone ⟨j, hj⟩)
      obtain ⟨n, a, q, hn, hpq, hq⟩ := acquire_at hop
      refine ⟨n, a, q, c, hn, hpq, hq, ?_, hheld⟩
      obtain ⟨hkt, hbefore, hafter⟩ := hproj t
      have hnlen := (List.getElem?_eq_some_iff.mp hn).1
      have hqlt := (List.getElem?_eq_some_iff.mp hq).1
      have hs := start_succ_acquire (A := A) (R := R) hn
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h1 := hafter (by omega)
        have h2 := (lin_bounds hL wf (show k t < (P t).length by omega)).2
        have h3 := start_mono (P := P) (A := A) (R := R) t (show k t + 1 ≤ n from h)
        omega
      · have h1 := hbefore n h
        rw [lin_acquire hn] at h1
        omega
  have hY : ∀ t, (expandWith P A R t).length ≤ p t → k t = (P t).length := by
    intro t ht
    obtain ⟨hkt, -, hafter⟩ := hproj t
    by_contra hne
    have hlt : k t < (P t).length := by omega
    have h1 := hafter hlt
    have h2 := (lin_bounds hL wf hlt).2
    have h3 := start_mono (P := P) (A := A) (R := R) t (show k t + 1 ≤ (P t).length from hlt)
    rw [length_expandWith] at ht
    omega
  -- A thread that holds a clone of the acquire block of `a` at `n` holds `a` in the
  -- original program, or waits in that block for a clone of larger rank.
  have hnext : ∀ (a : L) (j : Θ) (n : ℕ) (c : CL L Θ), (P j)[n]? = some (.acquire a) →
      c ∈ A j n → c ∈ H (expandWith P A R) j (p j) →
      (∃ j', a ∈ H P j' (k j')) ∨ ∃ j' n' d, r c < r d ∧ (P j')[n']? = some (.acquire a) ∧
        d ∈ A j' n' ∧ d ∈ H (expandWith P A R) j' (p j') := by
    intro a j n c hn hcA hc
    have hcb : InB P j a n c := (mem_A hL hn).mp hcA
    obtain ⟨α, hα, hacq, hnorel⟩ := mem_held_take.mp hc
    obtain ⟨n₁, a₁, q₁, hn₁, rfl, hq₁⟩ := acquire_at hacq
    obtain ⟨-, hn₁n⟩ := inB_same ((mem_A hL hn₁).mp (List.mem_of_getElem? hq₁)) hcb
    subst hn₁n
    have hnlen := (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨hq₁lt, hq₁c⟩ := List.getElem?_eq_some_iff.mp hq₁
    have hs := start_succ_acquire (A := A) (R := R) hn
    obtain ⟨hkj, hbefore, hafter⟩ := hproj j
    rcases Nat.lt_or_ge n₁ (k j) with hlt | hge
    · -- The acquire is open, or the thread is inside a release block and can move.
      left
      refine ⟨j, mem_held_take.mpr ⟨n₁, hlt, hn, ?_⟩⟩
      by_contra hrel
      obtain ⟨m, hm1, hm2, hm, hopen⟩ := exists_closing hn hrel
      obtain ⟨q₃, hq₃⟩ := List.getElem?_of_mem (((hL.rel j m a n₁ hm hopen).2 c).mpr hcb)
      have hq₃lt := (List.getElem?_eq_some_iff.mp hq₃).1
      have hmono := start_mono (P := P) (A := A) (R := R) j (show n₁ + 1 ≤ m from hm1)
      have hle : p j ≤ start P A R j m + q₃ := by
        by_contra hlt'
        exact hnorel _ (by omega) (by omega) (at_release hm hq₃)
      have hlin := hbefore m hm2
      rw [lin_release hm] at hlin
      obtain ⟨q', hq'⟩ : ∃ q', p j = start P A R j m + q' :=
        ⟨p j - start P A R j m, by omega⟩
      have hq'lt : q' < (R j m).length := by omega
      have hrelop := at_release (A := A) hm (List.getElem?_eq_getElem hq'lt)
      rw [← hq'] at hrelop
      exact hno j ((enabled_release hrelop).mpr (release_held hL wf hrelop))
    · -- The thread is inside the acquire block: it waits there for a later clone.
      right
      have hlt : k j < (P j).length := by omega
      have h1 := hafter hlt
      have hkn : k j = n₁ := by
        by_contra hne
        have h2 := (lin_bounds hL wf hlt).2
        have h3 := start_mono (P := P) (A := A) (R := R) j (show k j + 1 ≤ n₁ by omega)
        omega
      rw [hkn, lin_acquire hn] at h1
      have hplt : p j < (expandWith P A R j).length := by
        rw [length_expandWith]
        have := start_mono (P := P) (A := A) (R := R) j
          (show n₁ + 1 ≤ (P j).length from hnlen)
        omega
      obtain ⟨n₂, a₂, q₂, d, hn₂, hpq₂, hq₂, hkn₂, j', hd⟩ := hX j hplt
      have hn₂n : n₂ = n₁ := hkn₂.symm.trans hkn
      subst hn₂n
      obtain ⟨hq₂lt, hq₂d⟩ := List.getElem?_eq_some_iff.mp hq₂
      have hrank : r c < r d := by
        have := List.pairwise_iff_getElem.mp (hL.ord j n₂ a hn) q₁ q₂ hq₁lt hq₂lt (by omega)
        rwa [hq₁c, hq₂d] at this
      have hdb : InB P j a₂ n₂ d := (mem_A hL hn₂).mp (List.mem_of_getElem? hq₂)
      obtain ⟨β, -, hacqd, -⟩ := mem_held_take.mp hd
      obtain ⟨n', a', q', hn', rfl, hq'⟩ := acquire_at hacqd
      have hdA := List.mem_of_getElem? hq'
      have ha' : a' = a := by
        rw [hn] at hn₂
        have ha₂ : a₂ = a := by simpa using hn₂.symm
        rw [← ha₂]
        exact (inB_lock ((mem_A hL hn').mp hdA)).symm.trans (inB_lock hdb)
      subst ha'
      exact ⟨j', n', d, hrank, hn', hdA, hd⟩
  -- The ranks of held clones are bounded, so the chain ends at a holder of the lock.
  obtain ⟨B, hB⟩ : ∃ B, ∀ t c, c ∈ H (expandWith P A R) t (p t) → r c ≤ B :=
    ⟨((Finset.univ : Finset Θ).biUnion fun t => H (expandWith P A R) t (p t)).sup r,
      fun t c hc => Finset.le_sup (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hc⟩)⟩
  have hchain : ∀ (a : L) (N : ℕ) (j : Θ) (n : ℕ) (c : CL L Θ), B - r c ≤ N →
      (P j)[n]? = some (.acquire a) → c ∈ A j n → c ∈ H (expandWith P A R) j (p j) →
      ∃ j', a ∈ H P j' (k j') := by
    intro a N
    induction N with
    | zero =>
      intro j n c hN hn hcA hc
      rcases hnext a j n c hn hcA hc with h | ⟨j', n', d, hrd, -, -, hd⟩
      · exact h
      · have := hB j' d hd
        omega
    | succ N ih =>
      intro j n c hN hn hcA hc
      rcases hnext a j n c hn hcA hc with h | ⟨j', n', d, hrd, hn', hdA, hd⟩
      · exact h
      · have := hB j' d hd
        exact ih j' n' d (by omega) hn' hdA hd
  refine ⟨k, hk, ?_, fun i hen => ?_⟩
  · obtain ⟨i, hi⟩ := hunf
    obtain ⟨n, a, q, c, hn, -, -, hkn, -⟩ := hX i hi
    exact ⟨i, by rw [hkn]; exact (List.getElem?_eq_some_iff.mp hn).1⟩
  · have hklt := enabled_lt hen
    have hplt : p i < (expandWith P A R i).length := by
      by_contra hge
      have := hY i (by omega)
      omega
    obtain ⟨n, a, q, c, hn, -, hq, hkn, j, hc⟩ := hX i hplt
    have hcb : InB P i a n c := (mem_A hL hn).mp (List.mem_of_getElem? hq)
    rw [enabled_acquire (by rw [hkn]; exact hn)] at hen
    obtain ⟨α, -, hacq, -⟩ := mem_held_take.mp hc
    obtain ⟨n₁, a₁, q₁, hn₁, rfl, hq₁⟩ := acquire_at hacq
    have hcA := List.mem_of_getElem? hq₁
    have ha₁ : a₁ = a := (inB_lock ((mem_A hL hn₁).mp hcA)).symm.trans (inB_lock hcb)
    subst ha₁
    obtain ⟨j', hj'⟩ := hchain a₁ _ j n₁ c le_rfl hn₁ hcA hc
    exact hen j' hj'

/-- Block steps: a reached vector of the original program is reached by the expanded
program at the starts of the blocks. -/
theorem gReach_start (hL : Layout P r A R) (wf : WF P) {k : Θ → ℕ} (hk : GReach P k) :
    GReach (expandWith P A R) (fun t => start P A R t (k t)) := by
  induction hk with
  | refl =>
    have : (fun t => start P A R t ((fun _ => 0) t)) = fun _ => 0 := by
      funext t
      simp [start]
    rw [this]
    exact .refl
  | @tail k k' hreach hstep ih =>
    obtain ⟨t, hen, rfl⟩ := hstep
    have hklt := enabled_lt hen
    have hblock : ∀ q, q ≤ (blk P A R t (k t)).length →
        GReach (expandWith P A R)
          (Function.update (fun i => start P A R i (k i)) t (start P A R t (k t) + q)) := by
      intro q
      induction q with
      | zero =>
        intro _
        rw [Nat.add_zero, Function.update_eq_self t (fun i => start P A R i (k i))]
        exact ih
      | succ q ihq =>
        intro hq
        refine (ihq (by omega)).tail ⟨t, ?_, ?_⟩
        · have hvec : Function.update (fun i => start P A R i (k i)) t
              (start P A R t (k t) + q) t = start P A R t (k t) + q := Function.update_self ..
          rcases hop : (P t)[k t]? with _ | (a | a)
          · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
          · rw [blk_acquire hop, List.length_map] at hq
            have hc := List.getElem?_eq_getElem (show q < (A t (k t)).length by omega)
            have hE := at_acquire (R := R) hop hc
            rw [enabled_acquire (by rw [hvec]; exact hE)]
            intro j hj
            by_cases hjt : j = t
            · subst hjt
              rw [hvec] at hj
              exact acquire_fresh hL hE hj
            · rw [Function.update_of_ne hjt] at hj
              have hcb := (mem_A hL hop).mp (List.mem_of_getElem? hc)
              obtain ⟨α, hα, hacq, -⟩ := mem_held_take.mp hj
              obtain ⟨j₁, a₁, q₁, hj₁, rfl, hq₁⟩ := acquire_at hacq
              have hcb' := (mem_A hL hj₁).mp (List.mem_of_getElem? hq₁)
              have ha₁ : a₁ = a := (inB_lock hcb').symm.trans (inB_lock hcb)
              subst ha₁
              have hjk : j₁ < k j := by
                by_contra hge
                have := start_mono (P := P) (A := A) (R := R) j (show k j ≤ j₁ by omega)
                omega
              have hopen := opens_of_held hL hj hcb' hj₁ hjk le_rfl
              rw [enabled_acquire hop] at hen
              exact hen j (mem_held_take.mpr ⟨j₁, hopen⟩)
          · rw [blk_release hop, List.length_map] at hq
            have hc := List.getElem?_eq_getElem (show q < (R t (k t)).length by omega)
            have hE := at_release (A := A) hop hc
            rw [enabled_release (by rw [hvec]; exact hE), hvec]
            exact release_held hL wf hE
        · rw [Function.update_self, Function.update_idem]
          rfl
    have hfull := hblock _ le_rfl
    rw [← start_succ] at hfull
    have hvec : (fun i => start P A R i (Function.update k t (k t + 1) i)) =
        Function.update (fun i => start P A R i (k i)) t (start P A R t (k t + 1)) := by
      funext i
      by_cases hi : i = t
      · subst hi
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
    rw [hvec]
    exact hfull

/-- Completeness: a sink of the original program gives a sink of the expanded program. No
waiting thread can end its block, since the holder of its lock keeps their shared clone. -/
theorem sink_expand [Fintype Θ] (hL : Layout P r A R) (wf : WF P)
    (nr : Reduction.NoReacquire P) {k : Θ → ℕ} (hk : GReach P k)
    (hunf : ∃ i, k i < (P i).length) (hno : ∀ i, ¬Enabled P k i) :
    ∃ p, GReach (expandWith P A R) p ∧ (∃ i, p i < (expandWith P A R i).length) ∧
      ∀ i, ¬Enabled (expandWith P A R) p i := by
  -- An unfinished thread waits at an acquire of a lock that another thread holds.
  have hwait : ∀ t, k t < (P t).length →
      ∃ a, (P t)[k t]? = some (.acquire a) ∧ ∃ j, j ≠ t ∧ a ∈ H P j (k j) := by
    intro t ht
    rcases hop : (P t)[k t]? with _ | (a | a)
    · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
    · refine ⟨a, rfl, ?_⟩
      have hheld : ∃ j, a ∈ H P j (k j) := by
        by_contra hnone
        exact hno t ((enabled_acquire hop).mpr fun j hj => hnone ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := hheld
      refine ⟨j, ?_, hj⟩
      rintro rfl
      exact nr_at nr hop hj
    · exact absurd ((enabled_release hop).mpr (wf_at wf hop)) (hno t)
  let Inv : (Θ → ℕ) → Prop := fun p =>
    ∀ t, start P A R t (k t) ≤ p t ∧ (k t < (P t).length → p t < start P A R t (k t + 1))
  have hInv0 : Inv (fun t => start P A R t (k t)) := fun t => ⟨le_rfl, fun ht => by
    have := blk_length_pos hL wf ht
    show start P A R t (k t) < start P A R t (k t + 1)
    rw [start_succ]
    omega⟩
  have hstep : ∀ p p', GReach (expandWith P A R) p → Inv p →
      Step (expandWith P A R) p p' → Inv p' := by
    rintro p p' hp hinv ⟨t, hen, rfl⟩
    have hlegal := legal_of_gReach (hp.tail ⟨t, hen, rfl⟩)
    intro i
    by_cases hi : i = t
    · subst hi
      rw [Function.update_self]
      obtain ⟨h1, h2⟩ := hinv i
      have hplt := enabled_lt hen
      have hklt : k i < (P i).length := by
        by_contra hge
        have := start_mono (P := P) (A := A) (R := R) i (show (P i).length ≤ k i by omega)
        rw [length_expandWith] at hplt
        omega
      refine ⟨by omega, fun _ => ?_⟩
      have h3 := h2 hklt
      by_contra hge
      have heq : p i + 1 = start P A R i (k i + 1) := by omega
      obtain ⟨a, hop, j, hji, ha⟩ := hwait i hklt
      obtain ⟨j₁, hopen⟩ := mem_held_take.mp ha
      obtain ⟨hc1, hc2⟩ := sh_mem hop hopen.2.1 (Ne.symm hji)
      have hh1 : sh a (i, k i) (j, j₁) ∈
          H (expandWith P A R) i (Function.update p i (p i + 1) i) := by
        rw [Function.update_self, heq]
        exact holds_of_open hL wf hop hc1 le_rfl fun m hm _ => start_mono i (by omega)
      have hh2 : sh a (i, k i) (j, j₁) ∈
          H (expandWith P A R) j (Function.update p i (p i + 1) j) := by
        rw [Function.update_of_ne hji]
        obtain ⟨h1', h2'⟩ := hinv j
        refine holds_of_open hL wf hopen.2.1 hc2 ?_ fun m hm hrel => ?_
        · exact (start_mono j (show j₁ + 1 ≤ k j from hopen.1)).trans h1'
        · have hmlen := (List.getElem?_eq_some_iff.mp hrel).1
          have hkm : k j ≤ m := by
            by_contra hlt
            exact hopen.2.2 m hm (by omega) hrel
          have hklt' : k j < (P j).length := by omega
          have hne : m ≠ k j := by
            rintro rfl
            obtain ⟨b, hb, -⟩ := hwait j hklt'
            rw [hb] at hrel
            simp at hrel
          have := h2' hklt'
          have := start_mono (P := P) (A := A) (R := R) j (show k j + 1 ≤ m by omega)
          omega
      exact Finset.disjoint_left.mp (hlegal.2 i j (Ne.symm hji)) hh1 hh2
    · rw [Function.update_of_ne hi]
      exact hinv i
  obtain ⟨p, hp, hinv, hsink⟩ := exists_sink Inv hstep (gReach_start hL wf hk) hInv0
  refine ⟨p, hp, ?_, hsink⟩
  obtain ⟨i, hi⟩ := hunf
  refine ⟨i, ?_⟩
  have := (hinv i).2 hi
  have := start_mono (P := P) (A := A) (R := R) i (show k i + 1 ≤ (P i).length from hi)
  rw [length_expandWith]
  omega

/-- **The ordered clone equivalence.** For `WF` programs with no re-acquire over a finite
type of threads, and every `Layout`, the expanded program reaches a stuck state exactly when
the original program does. -/
theorem stuck_expandWith_iff [Fintype Θ] (hL : Layout P r A R) (wf : WF P)
    (nr : Reduction.NoReacquire P) :
    system.closure (Stuck system Final) (root (expandWith P A R)) ↔
      system.closure (Stuck system Final) (root P) := by
  rw [stuck_iff, stuck_iff]
  constructor
  · rintro ⟨p, hp, hunf, hno⟩
    exact sink_proj hL wf nr hp hunf hno
  · rintro ⟨k, hk, hunf, hno⟩
    exact sink_expand hL wf nr hk hunf hno

end Main

/-! ## The class of the expanded program -/

section Class

variable {L Θ : Type*} [DecidableEq L] [LinearOrder Θ] {P : Θ → List (Op L)}
  {r : CL L Θ → ℕ} {A R : Θ → ℕ → List (CL L Θ)}

omit [DecidableEq L] in
/-- The expanded program acquires each clone at most once in each word. -/
theorem acquireOnce_expandWith (hL : Layout P r A R) : AcquireOnce (expandWith P A R) :=
  fun _ _ _ _ h h' => acquire_unique hL h h'

/-- The expanded program never acquires a clone that it holds. -/
theorem noReacquire_expandWith (hL : Layout P r A R) :
    Reduction.NoReacquire (expandWith P A R) := by
  intro t u c v h hmem
  have hE : (expandWith P A R t)[u.length]? = some (.acquire c) := by
    rw [h]
    simp
  have := acquire_fresh hL hE
  rw [h] at this
  simp only [List.take_left'] at this
  exact this hmem

/-- The expanded program of a `WF` program is `WF`. -/
theorem wf_expandWith (hL : Layout P r A R) (wf : WF P) : WF (expandWith P A R) := by
  intro t u d v h
  have hE : (expandWith P A R t)[u.length]? = some (.release d) := by
    rw [h]
    simp
  have := release_held hL wf hE
  rw [h] at this
  simpa only [List.take_left'] using this

/-- The expanded program of a `Balanced` program is `Balanced`. -/
theorem balanced_expandWith (hL : Layout P r A R) (bal : Balanced P) :
    Balanced (expandWith P A R) := by
  intro t
  refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
  have hc' : c ∈ held ((expandWith P A R t).take (expandWith P A R t).length) := by
    rwa [List.take_length]
  obtain ⟨α, hα, hacq, -⟩ := mem_held_take.mp hc'
  obtain ⟨n, a, q, hn, rfl, hq⟩ := acquire_at hacq
  have hcb := (mem_A hL hn).mp (List.mem_of_getElem? hq)
  have hopen := opens_of_held hL hc' hcb hn (List.getElem?_eq_some_iff.mp hn).1
    (le_of_eq (length_expandWith t).symm)
  have hmem : a ∈ held ((P t).take (P t).length) := mem_held_take.mpr ⟨n, hopen⟩
  rw [List.take_length, bal t] at hmem
  simp at hmem

end Class

/-! ## The canonical expansion -/

section Canonical

variable {L Θ : Type*} [DecidableEq L] [LinearOrder Θ] [Fintype Θ]

omit [Fintype Θ] in
/-- A multiset of threads as a sorted list. -/
private def sortM (s : Multiset Θ) : List Θ :=
  Quot.liftOn s (fun l => l.insertionSort (· ≤ ·)) fun _ _ (h : List.Perm _ _) =>
    List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
      ((List.perm_insertionSort _ _).trans (h.trans (List.perm_insertionSort _ _).symm))

variable (Θ) in
/-- The threads in increasing order. -/
def threads : List Θ :=
  sortM (Finset.univ : Finset Θ).val

theorem mem_threads (t : Θ) : t ∈ threads Θ := by
  have key : ∀ s : Multiset Θ, t ∈ s → t ∈ sortM s := fun s =>
    Quot.induction_on s fun _ hl => (List.mem_insertionSort _).mpr hl
  exact key _ (Finset.mem_univ t)

/-- Every position of every word. -/
def slots (P : Θ → List (Op L)) : List (Θ × ℕ) :=
  (threads Θ).flatMap fun t => (List.range (P t).length).map (t, ·)

/-- Every clone of `a`, private clones first, with no repetition: the common order. -/
def clones (P : Θ → List (Op L)) (a : L) : List (CL L Θ) :=
  ((slots P).map (fun x => (a, x, none)) ++
    (slots P).flatMap fun x => (slots P).map fun y => (a, x, some y)).dedup

/-- The rank of a clone: its index among the clones of its lock. -/
def rank (P : Θ → List (Op L)) (c : CL L Θ) : ℕ :=
  (clones P c.1).idxOf c

/-- The block of an acquire in the canonical order: its bundle, in increasing rank. -/
def acqOrder (P : Θ → List (Op L)) (t : Θ) (n : ℕ) : List (CL L Θ) :=
  match (P t)[n]? with
  | some (.acquire a) => (clones P a).filter fun c => decide (InB P t a n c)
  | _ => []

/-- The block of a release in the canonical order: the bundle of the last acquire of its
lock, in increasing rank. -/
def relOrder (P : Θ → List (Op L)) (t : Θ) (m : ℕ) : List (CL L Θ) :=
  match (P t)[m]? with
  | some (.release a) => (clones P a).filter fun c => decide (InB P t a (opener (P t) a m) c)
  | _ => []

/-- The expanded program in the canonical order. -/
def expand (P : Θ → List (Op L)) : Θ → List (Op (CL L Θ)) :=
  expandWith P (acqOrder P) (relOrder P)

variable {P : Θ → List (Op L)}

omit [DecidableEq L] in
theorem mem_slots {t : Θ} {n : ℕ} : (t, n) ∈ slots P ↔ n < (P t).length := by
  simp [slots, mem_threads]

/-- Each clone of a bundle is among the clones of its lock. -/
theorem mem_clones {t : Θ} {a : L} {n : ℕ} {c : CL L Θ} (hc : InB P t a n c)
    (hn : n < (P t).length) : c ∈ clones P a := by
  rw [clones, List.mem_dedup, List.mem_append]
  obtain ⟨b, ⟨s, m⟩, _ | ⟨s', m'⟩⟩ := c
  · obtain ⟨rfl, h⟩ := hc
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Or.inl (List.mem_map.mpr ⟨(s, m), mem_slots.mpr hn, rfl⟩)
  · obtain ⟨rfl, -, h1, h2, -⟩ := hc
    exact Or.inr (List.mem_flatMap.mpr ⟨(s, m), mem_slots.mpr (List.getElem?_eq_some_iff.mp h1).1,
      List.mem_map.mpr ⟨(s', m'), mem_slots.mpr (List.getElem?_eq_some_iff.mp h2).1, rfl⟩⟩)

private theorem filter_spec {t : Θ} {a : L} {n : ℕ} (hn : n < (P t).length) :
    ((clones P a).filter fun c => decide (InB P t a n c)).Nodup ∧
      ∀ c, c ∈ (clones P a).filter (fun c => decide (InB P t a n c)) ↔ InB P t a n c :=
  ⟨(List.nodup_dedup _).filter _, fun c => by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨And.right, fun h => ⟨mem_clones h hn, h⟩⟩⟩

omit [DecidableEq L] [LinearOrder Θ] [Fintype Θ] in
private theorem pairwise_idxOf {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup) :
    l.Pairwise fun x y => l.idxOf x < l.idxOf y :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    rwa [List.Nodup.idxOf_getElem h, List.Nodup.idxOf_getElem h]

/-- The canonical order is a layout. -/
theorem layout_canonical (nr : Reduction.NoReacquire P) :
    Layout P (rank P) (acqOrder P) (relOrder P) where
  acq t n a hn := by
    simp only [acqOrder, hn]
    exact filter_spec (List.getElem?_eq_some_iff.mp hn).1
  rel t m a j hm hopen := by
    simp only [relOrder, hm, opener_eq (nr t) hopen hm]
    exact filter_spec (List.getElem?_eq_some_iff.mp hopen.2.1).1
  ord t n a hn := by
    simp only [acqOrder, hn]
    refine (((pairwise_idxOf (List.nodup_dedup _)).sublist List.filter_sublist).imp_of_mem
      fun hc hd h => ?_)
    have hca := inB_lock (of_decide_eq_true (List.mem_filter.mp hc).2)
    have hda := inB_lock (of_decide_eq_true (List.mem_filter.mp hd).2)
    rw [rank, rank, hca, hda]
    exact h

/-- The expansion of a program that is not `WF` is not `WF`: the release of a lock that is
not held becomes the release of a clone that is not held. -/
theorem not_wf_expand (nr : Reduction.NoReacquire P) (h : ¬WF P) : ¬WF (expand P) := by
  intro wfE
  have hL := layout_canonical nr
  simp only [WF, not_forall] at h
  obtain ⟨t, u, a, v, hP, hnot⟩ := h
  have hm : (P t)[u.length]? = some (.release a) := by
    rw [hP]
    simp
  have htake : (P t).take u.length = u := by
    rw [hP]
    simp
  set m := u.length with hmdef
  have hmlen := (List.getElem?_eq_some_iff.mp hm).1
  have hjm : opener (P t) a m ≤ m := Nat.findGreatest_le m
  have hdR : (a, (t, opener (P t) a m), none) ∈ relOrder P t m := by
    simp only [relOrder, hm]
    exact ((filter_spec (by omega)).2 _).mpr (inB_priv P t a _)
  obtain ⟨q₀, hq₀⟩ := List.getElem?_of_mem hdR
  have hq₀lt := (List.getElem?_eq_some_iff.mp hq₀).1
  have hE := at_release (A := acqOrder P) hm hq₀
  have hheld := wfE t _ _ _ (split_at hE)
  obtain ⟨α, hα, hacq, hnorel⟩ := mem_held_take.mp hheld
  obtain ⟨n, a', q, hn, rfl, hq⟩ := acquire_at hacq
  have hdb := (mem_A hL hn).mp (List.mem_of_getElem? hq)
  obtain ⟨ha', -⟩ := inB_same hdb (inB_priv P t a _)
  subst ha'
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_acquire (A := acqOrder P) (R := relOrder P) hn
  have hs₀ := start_succ_release (A := acqOrder P) (R := relOrder P) hm
  have hnm : n < m := by
    by_contra hge
    rcases Nat.lt_or_ge m n with hlt | hle
    · have := start_mono (P := P) (A := acqOrder P) (R := relOrder P) t (show m + 1 ≤ n by omega)
      omega
    · obtain rfl : n = m := by omega
      rw [hm] at hn
      simp at hn
  have hclosed : ¬∀ m', n < m' → m' < m → (P t)[m']? ≠ some (.release a') := by
    intro hall
    exact hnot (by rw [← htake]; exact mem_held_take.mpr ⟨n, hnm, hn, hall⟩)
  obtain ⟨m', h1, h2, hm', hopen⟩ := exists_closing hn hclosed
  obtain ⟨q', hq'⟩ := List.getElem?_of_mem (((hL.rel t m' a' n hm' hopen).2 _).mpr hdb)
  have hq'lt := (List.getElem?_eq_some_iff.mp hq').1
  have hs' := start_succ_release (A := acqOrder P) (R := relOrder P) hm'
  have hmono1 := start_mono (P := P) (A := acqOrder P) (R := relOrder P) t
    (show n + 1 ≤ m' from h1)
  have hmono2 := start_mono (P := P) (A := acqOrder P) (R := relOrder P) t
    (show m' + 1 ≤ m from h2)
  exact hnorel _ (by omega) (by omega) (at_release hm' hq')

/-- **The ordered clone equivalence in the canonical order.** For programs with no
re-acquire over a finite linearly ordered type of threads, the expanded program reaches a
stuck state exactly when the original program does. `WF` is not a premise: a program that is
not `WF` always reaches a stuck state, and so does its expansion. -/
theorem stuck_expand_iff (nr : Reduction.NoReacquire P) :
    system.closure (Stuck system Final) (root (expand P)) ↔
      system.closure (Stuck system Final) (root P) := by
  by_cases wf : WF P
  · exact stuck_expandWith_iff (layout_canonical nr) wf nr
  · exact ⟨fun _ => IllFormed.stuck_of_not_wf wf,
      fun _ => IllFormed.stuck_of_not_wf (not_wf_expand nr wf)⟩

/-- The expanded program in the canonical order acquires each clone at most once in each
word, never acquires a clone that it holds, and is `WF` and `Balanced` when the original
program is. -/
theorem expand_class (nr : Reduction.NoReacquire P) :
    AcquireOnce (expand P) ∧ Reduction.NoReacquire (expand P) ∧ (WF P → WF (expand P)) ∧
      (Balanced P → Balanced (expand P)) :=
  ⟨acquireOnce_expandWith (layout_canonical nr), noReacquire_expandWith (layout_canonical nr),
    wf_expandWith (layout_canonical nr), balanced_expandWith (layout_canonical nr)⟩

end Canonical

end Minerva.Process.Deadlock.CloneOrdered

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.inB_priv' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.inB_priv

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.inB_lock' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.inB_lock

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.inB_same' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.inB_same

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.sh_mem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.sh_mem

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.start_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.start_succ

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.start_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.start_mono

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.length_expandWith' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.length_expandWith

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.getElem?_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.getElem?_expandWith

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.exists_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.exists_block

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.blk_acquire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.blk_acquire

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.blk_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.blk_release

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.start_succ_acquire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.start_succ_acquire

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.start_succ_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.start_succ_release

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.acquire_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.acquire_at

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.release_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.release_at

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.at_acquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.at_acquire

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.at_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.at_release

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.lin_acquire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.lin_acquire

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.lin_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.lin_release

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.acquire_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.acquire_unique

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.acquire_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.acquire_fresh

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.holds_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.holds_of_open

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.release_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.release_held

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.held_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.held_inv

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.opens_of_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.opens_of_held

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.blk_length_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.blk_length_pos

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.lin_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.lin_bounds

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.lin_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.lin_lt

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.lin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.lin_le

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.proj_of_gReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.proj_of_gReach

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.sink_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.sink_proj

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.gReach_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.gReach_start

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.sink_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.sink_expand

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.stuck_expandWith_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.stuck_expandWith_iff

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.acquireOnce_expandWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.acquireOnce_expandWith

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.noReacquire_expandWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.noReacquire_expandWith

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.wf_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.wf_expandWith

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.balanced_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.balanced_expandWith

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.mem_threads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.mem_threads

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.mem_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.mem_slots

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.mem_clones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.mem_clones

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.layout_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.layout_canonical

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.not_wf_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.not_wf_expand

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.stuck_expand_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.stuck_expand_iff

/-- info: 'Minerva.Process.Deadlock.CloneOrdered.expand_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.CloneOrdered.expand_class
