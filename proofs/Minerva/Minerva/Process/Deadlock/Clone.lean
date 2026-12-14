import Minerva.Process.Deadlock.Grid
import Minerva.Process.Deadlock.IllFormed

/-!
# Interval-pair clones: two threads reduce to acquire-once words

For two lock words with no re-acquire, stuck reachability is the same question as for
two words that acquire each lock at most once (`stuck_expand_iff`). A word may acquire and
release one lock many times; each acquire opens a holding interval. The expansion gives
every pair of holding intervals of one lock, one from each word, a lock of its own.

Definitions. `Opens w j n a`: the acquire of `a` at position `j` of `w` is open at
position `n`. A clone (`CL L`) is a lock with an optional acquire position of the first
word and an optional acquire position of the second word. `bundle P t a n` is the bundle
of the acquire of `a` at position `n` of thread `t`: one private clone, and one clone for
each acquire of `a` in the other word. `expandWith P A R` replaces the operation at
position `n` of thread `t` by a block: an acquire by the acquires of the clones `A t n`,
a release by the releases of the clones `R t n`. `Layout P A R` says that these lists are
orders of the bundles: `A t n` lists the bundle of that acquire, and `R t m` lists the
bundle of the acquire that the release closes. `expand P` is the expansion in the
canonical order (`acqOrder`, `relOrder`, with `opener`, the last acquire of the lock before
a release). `start` is the position of a block in the expanded word. `lin` is the position
after which an operation has taken effect: the end of an acquire block, and the first
release of a release block. `Proj P A R t p k` says that exactly the operations before `k`
have taken effect at the expanded position `p`. `AcquireOnce Q`: each word acquires each
lock at most once.

Proofs. `mem_held_take`: a lock is held after `n` operations exactly when one of its
acquires is open there; every held-set fact below is read from the positions of the
acquires and releases of a clone. `bundle_same`, `bundle_cross`, `shared_mem`: two bundles
of one thread are disjoint; two bundles of one lock, one in each thread, meet in exactly
the clone of that pair of acquires; bundles of different locks are disjoint. `acquire_unique`, `acquire_fresh`, `release_held`, `holds_of_open`,
`held_inv`, `opens_of_held`: the expanded word acquires a clone once, in the block of its
acquire, and releases it only in the block of the release that closes that acquire.
`proj_of_gReach`: a reached vector of the expanded program is at a reached vector of the
original program. When a thread ends an acquire block, it holds the clone that it shares
with each open acquire of that lock in the other word, so the lock is free in the original
program. `sink_proj`: at a reached vector of the expanded program with no enabled thread,
each unfinished thread waits inside an acquire block, and the projected vector has no
enabled thread. `gReach_start`: the expanded program follows the original program block by
block. `sink_expand`: from the image of a stuck vector, no waiting thread can end its
block, so some reached vector has no enabled thread. `stuck_expandWith_iff`: the clone
equivalence for `WF` programs with no re-acquire and every `Layout`.
`stuck_expand_iff`: the equivalence in the canonical order, with no `WF` premise: the
expansion of a program that is not `WF` is not `WF` (`not_wf_expand`), and such programs
always reach a stuck state. `expand_class`: the expanded program acquires each clone at
most once in each word, never acquires a clone that it holds, and is `WF` and `Balanced`
when the original program is. `length_expand_le`: each expanded word has at most
`(P t).length * ((P (!t)).length + 1)` operations, with no premise;
`length_expandWith_le` is the same bound for every `Layout` of a `WF` program.

Not claimed. The threads are `Bool`: the construction pairs the intervals of two words.
For three words the pairwise form is not sound for every order of the blocks
(`CloneOrderedExamples.pairwise_stuck`); `CloneOrdered` proves the ordered form for every
finite, linearly ordered type of threads. No complexity class is formalized; the reduction is the map `expand`,
and its logspace reading is outside Lean. Unlike the construction report,
every block holds a private clone, also when the lock occurs in the other word.
`NoReacquire` is needed (`CloneExamples.noReacquire_needed`).
-/

namespace Minerva.Process.Deadlock.Clone

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Grid

/-! ## Open acquires of one word -/

section Word

variable {L : Type*} [DecidableEq L]

/-- The acquire of `a` at position `j` is open at position `n`: no release of `a` lies
between. -/
def Opens (w : List (Op L)) (j n : ℕ) (a : L) : Prop :=
  j < n ∧ w[j]? = some (.acquire a) ∧ ∀ m, j < m → m < n → w[m]? ≠ some (.release a)

private theorem split_at {α : Type*} {w : List α} {m : ℕ} {x : α} (h : w[m]? = some x) :
    w = w.take m ++ x :: w.drop (m + 1) := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]

private theorem held_take_succ {w : List (Op L)} {n : ℕ} {op : Op L} (h : w[n]? = some op) :
    held (w.take (n + 1)) = record (held (w.take n)) op := by
  rw [List.take_add_one, h]
  simp [held, List.foldl_append]

omit [DecidableEq L] in
private theorem opens_succ {w : List (Op L)} {j n : ℕ} {a : L} :
    Opens w j (n + 1) a ↔
      (j = n ∧ w[n]? = some (.acquire a)) ∨ (Opens w j n a ∧ w[n]? ≠ some (.release a)) := by
  constructor
  · rintro ⟨hj, hacq, hno⟩
    rcases Nat.lt_or_ge j n with h | h
    · exact Or.inr ⟨⟨h, hacq, fun m h1 h2 => hno m h1 (by omega)⟩, hno n h (by omega)⟩
    · obtain rfl : j = n := by omega
      exact Or.inl ⟨rfl, hacq⟩
  · rintro (⟨rfl, hacq⟩ | ⟨⟨hj, hacq, hno⟩, hn⟩)
    · exact ⟨by omega, hacq, fun m h1 h2 => by omega⟩
    · refine ⟨by omega, hacq, fun m h1 h2 => ?_⟩
      rcases Nat.lt_or_ge m n with h | h
      · exact hno m h1 h
      · obtain rfl : m = n := by omega
        exact hn

/-- A lock is held after `n` operations exactly when one of its acquires is open there. -/
theorem mem_held_take {w : List (Op L)} {n : ℕ} {a : L} :
    a ∈ held (w.take n) ↔ ∃ j, Opens w j n a := by
  induction n with
  | zero =>
    simp only [List.take_zero]
    constructor
    · intro h
      simp [held] at h
    · rintro ⟨j, hj, -⟩
      omega
  | succ n ih =>
    rcases hop : w[n]? with _ | op
    · have hlen : w.length ≤ n := List.getElem?_eq_none_iff.mp hop
      have htake : w.take (n + 1) = w.take n := by
        rw [List.take_of_length_le (by omega), List.take_of_length_le hlen]
      rw [htake, ih]
      refine exists_congr fun j => ?_
      rw [opens_succ, hop]
      constructor
      · intro h
        exact Or.inr ⟨h, by simp⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · simp at h
        · exact h
    · rw [held_take_succ hop]
      simp only [opens_succ, hop]
      cases op with
      | acquire b =>
        simp only [record, Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨j, hj⟩)
          · exact ⟨n, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨j, Or.inr ⟨hj, by simp⟩⟩
        · rintro ⟨j, ⟨-, h⟩ | ⟨hj, -⟩⟩
          · left
            simpa using h.symm
          · exact Or.inr ⟨j, hj⟩
      | release b =>
        simp only [record, Finset.mem_erase, ih]
        constructor
        · rintro ⟨hne, j, hj⟩
          exact ⟨j, Or.inr ⟨hj, by simpa using fun h => hne h.symm⟩⟩
        · rintro ⟨j, ⟨-, h⟩ | ⟨hj, hne⟩⟩
          · simp at h
          · exact ⟨by simpa using fun h => hne (by rw [h]), j, hj⟩

omit [DecidableEq L] in
/-- An open acquire stays open at an earlier position after it. -/
theorem Opens.mono {w : List (Op L)} {j n n' : ℕ} {a : L} (h : Opens w j n a) (hj : j < n')
    (hn : n' ≤ n) : Opens w j n' a :=
  ⟨hj, h.2.1, fun m h1 h2 => h.2.2 m h1 (by omega)⟩

/-- With no re-acquire, a lock has at most one open acquire. -/
theorem Opens.unique {w : List (Op L)}
    (nr : ∀ u l v, w = u ++ .acquire l :: v → l ∉ held u) {j j' n : ℕ} {a : L}
    (h : Opens w j n a) (h' : Opens w j' n a) : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact nr _ a _ (split_at h'.2.1) (mem_held_take.mpr ⟨j, h.mono h1 (by have := h'.1; omega)⟩)
  · exact nr _ a _ (split_at h.2.1) (mem_held_take.mpr ⟨j', h'.mono h1 (by have := h.1; omega)⟩)

omit [DecidableEq L] in
/-- Two releases that close the same open acquire are one release. -/
theorem Opens.closing_unique {w : List (Op L)} {j m m' : ℕ} {a : L} (h : Opens w j m a)
    (h' : Opens w j m' a) (hm : w[m]? = some (.release a)) (hm' : w[m']? = some (.release a)) :
    m = m' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact h'.2.2 m h.1 h1 hm
  · exact h.2.2 m' h'.1 h1 hm'

/-- The first release of `a` after an acquire of `a` closes that acquire. -/
theorem exists_closing {w : List (Op L)} {j k : ℕ} {a : L} (hj : w[j]? = some (.acquire a))
    (h : ¬∀ m, j < m → m < k → w[m]? ≠ some (.release a)) :
    ∃ m, j < m ∧ m < k ∧ w[m]? = some (.release a) ∧ Opens w j m a := by
  classical
  have hex : ∃ m, j < m ∧ m < k ∧ w[m]? = some (.release a) := by
    by_contra hno
    exact h fun m h1 h2 h3 => hno ⟨m, h1, h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, h1, h2, h3, h1, hj, fun m hm1 hm2 hm3 => ?_⟩
  exact Nat.find_min hex hm2 ⟨hm1, by omega, hm3⟩

end Word

/-! ## Clones and bundles -/

section Bundles

variable {L : Type*} [DecidableEq L]

/-- A clone of a lock: the lock with the position of an acquire in the first word, or
none, and the position of an acquire in the second word, or none. -/
abbrev CL (L : Type*) : Type _ := L × Option ℕ × Option ℕ

/-- The clone of `a` for the acquire at `n` of thread `t`, with the mark `x` on the side of
the other thread. -/
def mk (t : Bool) (a : L) (n : ℕ) (x : Option ℕ) : CL L :=
  if t then (a, x, some n) else (a, some n, x)

/-- The positions of the acquires of `a` in a word. -/
def acqs (w : List (Op L)) (a : L) : List ℕ :=
  (List.range w.length).filter fun j => w[j]? = some (.acquire a)

/-- The bundle of the acquire of `a` at position `n` of thread `t`: one private clone, and
one clone for each acquire of `a` in the other word. -/
def bundle (P : Bool → List (Op L)) (t : Bool) (a : L) (n : ℕ) : List (CL L) :=
  (none :: (acqs (P (!t)) a).map some).map (mk t a n)

omit [DecidableEq L] in
private theorem mk_injective (t : Bool) (a : L) (n : ℕ) : Function.Injective (mk t a n) := by
  intro x y h
  cases t <;> simpa [mk] using h

theorem mem_acqs {w : List (Op L)} {a : L} {j : ℕ} :
    j ∈ acqs w a ↔ w[j]? = some (.acquire a) := by
  simp only [acqs, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨(List.getElem?_eq_some_iff.mp h).1, h⟩⟩

theorem mem_bundle {P : Bool → List (Op L)} {t : Bool} {a : L} {n : ℕ} {c : CL L} :
    c ∈ bundle P t a n ↔
      c = mk t a n none ∨ ∃ j, (P (!t))[j]? = some (.acquire a) ∧ c = mk t a n (some j) := by
  simp only [bundle, List.map_cons, List.map_map, List.mem_cons, List.mem_map, mem_acqs,
    Function.comp_apply]
  constructor
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, rfl⟩
  · rintro (h | ⟨j, hj, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j, hj, rfl⟩

theorem nodup_bundle (P : Bool → List (Op L)) (t : Bool) (a : L) (n : ℕ) :
    (bundle P t a n).Nodup := by
  refine List.Nodup.map (mk_injective t a n) ?_
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  exact List.Nodup.map (fun _ _ h => Option.some.inj h) (List.nodup_range.filter _)

theorem bundle_length_pos (P : Bool → List (Op L)) (t : Bool) (a : L) (n : ℕ) :
    0 < (bundle P t a n).length := by
  simp [bundle]

/-- Two bundles of one thread that share a clone are one bundle. -/
theorem bundle_same {P : Bool → List (Op L)} {t : Bool} {a a' : L} {n n' : ℕ} {c : CL L}
    (h : c ∈ bundle P t a n) (h' : c ∈ bundle P t a' n') : a = a' ∧ n = n' := by
  have key : ∀ {b : L} {m : ℕ}, c ∈ bundle P t b m →
      c.1 = b ∧ (if t then c.2.2 else c.2.1) = some m := by
    intro b m hc
    rcases mem_bundle.mp hc with rfl | ⟨j, -, rfl⟩ <;> cases t <;> simp [mk]
  obtain ⟨h1, h2⟩ := key h
  obtain ⟨h1', h2'⟩ := key h'
  exact ⟨h1.symm.trans h1', Option.some.inj (h2.symm.trans h2')⟩

/-- A clone in bundles of both threads is the clone of that pair of acquires. -/
theorem bundle_cross {P : Bool → List (Op L)} {t : Bool} {a a' : L} {n j : ℕ} {c : CL L}
    (h : c ∈ bundle P t a n) (h' : c ∈ bundle P (!t) a' j) :
    a = a' ∧ c = mk t a n (some j) := by
  rcases mem_bundle.mp h with rfl | ⟨i, -, rfl⟩ <;>
    rcases mem_bundle.mp h' with h2 | ⟨i', -, h2⟩ <;> cases t <;>
    simp_all [mk]

/-- The clone of a pair of acquires of one lock lies in the bundles of both. -/
theorem shared_mem {P : Bool → List (Op L)} {t : Bool} {a : L} {n j : ℕ}
    (hn : (P t)[n]? = some (.acquire a)) (hj : (P (!t))[j]? = some (.acquire a)) :
    mk t a n (some j) ∈ bundle P t a n ∧ mk t a n (some j) ∈ bundle P (!t) a j := by
  refine ⟨mem_bundle.mpr (Or.inr ⟨j, hj, rfl⟩), mem_bundle.mpr (Or.inr ⟨n, ?_, ?_⟩)⟩
  · rwa [Bool.not_not]
  · cases t <;> rfl

end Bundles

/-! ## The expanded words -/

section Expand

variable {L : Type*} [DecidableEq L]
variable (P : Bool → List (Op L)) (A R : Bool → ℕ → List (CL L))

/-- The block of the operation at position `n` of thread `t`: the acquires of the clones
`A t n`, or the releases of the clones `R t n`. -/
def blk (t : Bool) (n : ℕ) : List (Op (CL L)) :=
  match (P t)[n]? with
  | some (.acquire _) => (A t n).map .acquire
  | some (.release _) => (R t n).map .release
  | none => []

/-- The expanded word of thread `t`: the blocks of its operations, in order. -/
def expandWith (t : Bool) : List (Op (CL L)) :=
  (List.range (P t).length).flatMap (blk P A R t)

/-- The position in the expanded word where the block of operation `n` starts. -/
def start (t : Bool) (n : ℕ) : ℕ :=
  ((List.range n).flatMap (blk P A R t)).length

/-- The clone lists are orders of the bundles: the block of an acquire lists the bundle of
that acquire, and the block of a release lists the bundle of the acquire that it closes. -/
structure Layout : Prop where
  acq : ∀ t n a, (P t)[n]? = some (.acquire a) → (A t n).Perm (bundle P t a n)
  rel : ∀ t m a j, (P t)[m]? = some (.release a) → Opens (P t) j m a →
    (R t m).Perm (bundle P t a j)

variable {P A R}

omit [DecidableEq L] in
theorem start_succ (t : Bool) (n : ℕ) :
    start P A R t (n + 1) = start P A R t n + (blk P A R t n).length := by
  simp [start, List.range_succ, List.flatMap_append]

omit [DecidableEq L] in
theorem start_mono (t : Bool) {n n' : ℕ} (h : n ≤ n') : start P A R t n ≤ start P A R t n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih =>
    rw [start_succ]
    omega

omit [DecidableEq L] in
theorem length_expandWith (t : Bool) :
    (expandWith P A R t).length = start P A R t (P t).length := rfl

omit [DecidableEq L] in
/-- The operation at position `q` of block `n`. -/
theorem getElem?_expandWith (t : Bool) {n q : ℕ} (hn : n < (P t).length)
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

omit [DecidableEq L] in
/-- Each position of the expanded word lies in a block. -/
theorem exists_block (t : Bool) {β : ℕ} (hβ : β < (expandWith P A R t).length) :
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

omit [DecidableEq L] in
theorem blk_acquire {t : Bool} {n : ℕ} {a : L} (h : (P t)[n]? = some (.acquire a)) :
    blk P A R t n = (A t n).map .acquire := by
  simp [blk, h]

omit [DecidableEq L] in
theorem blk_release {t : Bool} {n : ℕ} {a : L} (h : (P t)[n]? = some (.release a)) :
    blk P A R t n = (R t n).map .release := by
  simp [blk, h]

omit [DecidableEq L] in
/-- An acquire of the expanded word lies in the block of an acquire. -/
theorem acquire_at {t : Bool} {β : ℕ} {c : CL L}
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

omit [DecidableEq L] in
/-- A release of the expanded word lies in the block of a release. -/
theorem release_at {t : Bool} {β : ℕ} {c : CL L}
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

omit [DecidableEq L] in
/-- The acquire of the clone at position `q` of an acquire block. -/
theorem at_acquire {t : Bool} {n q : ℕ} {a : L} {c : CL L}
    (hn : (P t)[n]? = some (.acquire a)) (hc : (A t n)[q]? = some c) :
    (expandWith P A R t)[start P A R t n + q]? = some (.acquire c) := by
  have hq : q < (blk P A R t n).length := by
    rw [blk_acquire hn, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hc).1
  rw [getElem?_expandWith t (List.getElem?_eq_some_iff.mp hn).1 hq, blk_acquire hn,
    List.getElem?_map, hc]
  rfl

omit [DecidableEq L] in
/-- The release of the clone at position `q` of a release block. -/
theorem at_release {t : Bool} {m q : ℕ} {a : L} {c : CL L}
    (hm : (P t)[m]? = some (.release a)) (hc : (R t m)[q]? = some c) :
    (expandWith P A R t)[start P A R t m + q]? = some (.release c) := by
  have hq : q < (blk P A R t m).length := by
    rw [blk_release hm, List.length_map]
    exact (List.getElem?_eq_some_iff.mp hc).1
  rw [getElem?_expandWith t (List.getElem?_eq_some_iff.mp hm).1 hq, blk_release hm,
    List.getElem?_map, hc]
  rfl

end Expand

/-! ## One thread of the expanded program -/

section Thread

variable {L : Type*} [DecidableEq L] {P : Bool → List (Op L)} {A R : Bool → ℕ → List (CL L)}

private theorem wf_at (wf : WF P) {t : Bool} {m : ℕ} {a : L}
    (h : (P t)[m]? = some (.release a)) : a ∈ held ((P t).take m) :=
  wf t _ a _ (split_at h)

private theorem nr_at (nr : Reduction.NoReacquire P) {t : Bool} {n : ℕ} {a : L}
    (h : (P t)[n]? = some (.acquire a)) : a ∉ held ((P t).take n) :=
  nr t _ a _ (split_at h)

private theorem mem_A (hL : Layout P A R) {t : Bool} {n : ℕ} {a : L} {c : CL L}
    (hn : (P t)[n]? = some (.acquire a)) : c ∈ A t n ↔ c ∈ bundle P t a n :=
  (hL.acq t n a hn).mem_iff

private theorem nodup_A (hL : Layout P A R) {t : Bool} {n : ℕ} {a : L}
    (hn : (P t)[n]? = some (.acquire a)) : (A t n).Nodup :=
  (hL.acq t n a hn).nodup_iff.mpr (nodup_bundle P t a n)

omit [DecidableEq L] in
private theorem start_succ_acquire {t : Bool} {n : ℕ} {a : L}
    (hn : (P t)[n]? = some (.acquire a)) :
    start P A R t (n + 1) = start P A R t n + (A t n).length := by
  rw [start_succ, blk_acquire hn, List.length_map]

omit [DecidableEq L] in
private theorem start_succ_release {t : Bool} {m : ℕ} {a : L}
    (hm : (P t)[m]? = some (.release a)) :
    start P A R t (m + 1) = start P A R t m + (R t m).length := by
  rw [start_succ, blk_release hm, List.length_map]

/-- The expanded words acquire each clone at most once. -/
theorem acquire_unique (hL : Layout P A R) {t : Bool} {β β' : ℕ} {c : CL L}
    (h : (expandWith P A R t)[β]? = some (.acquire c))
    (h' : (expandWith P A R t)[β']? = some (.acquire c)) : β = β' := by
  obtain ⟨n, a, q, hn, rfl, hq⟩ := acquire_at h
  obtain ⟨n', a', q', hn', rfl, hq'⟩ := acquire_at h'
  have hc := (mem_A hL hn).mp (List.mem_of_getElem? hq)
  have hc' := (mem_A hL hn').mp (List.mem_of_getElem? hq')
  obtain ⟨rfl, rfl⟩ := bundle_same hc hc'
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1 (nodup_A hL hn)).mp
    (hq.trans hq'.symm)
  rw [this]

/-- A clone is not held at its acquire. -/
theorem acquire_fresh (hL : Layout P A R) {t : Bool} {β : ℕ} {c : CL L}
    (h : (expandWith P A R t)[β]? = some (.acquire c)) :
    c ∉ held ((expandWith P A R t).take β) := by
  intro hmem
  obtain ⟨α, hα, hacq, -⟩ := mem_held_take.mp hmem
  have := acquire_unique hL hacq h
  omega

/-- A release of the expanded word lies in the block of a release that closes an open
acquire, and the clone is in the bundle of that acquire. -/
private theorem release_at' (hL : Layout P A R) (wf : WF P) {t : Bool} {β : ℕ} {c : CL L}
    (h : (expandWith P A R t)[β]? = some (.release c)) :
    ∃ m a j q, (P t)[m]? = some (.release a) ∧ Opens (P t) j m a ∧
      β = start P A R t m + q ∧ (R t m)[q]? = some c ∧ c ∈ bundle P t a j := by
  obtain ⟨m, a, q, hm, rfl, hq⟩ := release_at h
  obtain ⟨j, hj⟩ := mem_held_take.mp (wf_at wf hm)
  exact ⟨m, a, j, q, hm, hj, rfl, hq,
    (hL.rel t m a j hm hj).mem_iff.mp (List.mem_of_getElem? hq)⟩

/-- A clone of the bundle of an acquire is held from the end of the acquire block to the
start of every release block of that lock after it. -/
theorem holds_of_open (hL : Layout P A R) (wf : WF P) {t : Bool} {j p : ℕ} {a : L}
    {c : CL L} (hj : (P t)[j]? = some (.acquire a)) (hc : c ∈ bundle P t a j)
    (hp : start P A R t (j + 1) ≤ p)
    (hrel : ∀ m, j < m → (P t)[m]? = some (.release a) → p ≤ start P A R t m) :
    c ∈ held ((expandWith P A R t).take p) := by
  obtain ⟨q, hq⟩ := List.getElem?_of_mem ((mem_A hL hj).mpr hc)
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_acquire (A := A) (R := R) hj
  refine mem_held_take.mpr ⟨start P A R t j + q, by omega, at_acquire hj hq,
    fun β h1 h2 h3 => ?_⟩
  obtain ⟨m, a', j', q', hm, hopen, rfl, hq', hc'⟩ := release_at' hL wf h3
  obtain ⟨rfl, rfl⟩ := bundle_same hc hc'
  have := hrel m hopen.1 hm
  omega

/-- A clone is held at its release. -/
theorem release_held (hL : Layout P A R) (wf : WF P) {t : Bool} {β : ℕ} {d : CL L}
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
  obtain ⟨rfl, rfl⟩ := bundle_same hd hd'
  obtain rfl := hopen.closing_unique hopen' hm hm'
  have := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hq).1
    ((hL.rel t m a j hm hopen).nodup_iff.mpr (nodup_bundle P t a j))).mp (hq.trans hq'.symm)
  omega

/-- A held clone of the bundle of the acquire at `j` was acquired in that block, and each
release block that closes the acquire has not released it. -/
theorem held_inv (hL : Layout P A R) {t : Bool} {p j : ℕ} {a : L} {c : CL L}
    (h : c ∈ held ((expandWith P A R t).take p)) (hc : c ∈ bundle P t a j) :
    start P A R t j < p ∧ ∀ m, Opens (P t) j m a → (P t)[m]? = some (.release a) →
      ∃ q, (R t m)[q]? = some c ∧ p ≤ start P A R t m + q := by
  obtain ⟨α, hα, hacq, hno⟩ := mem_held_take.mp h
  obtain ⟨n, a', q, hn, rfl, hq⟩ := acquire_at hacq
  obtain ⟨rfl, rfl⟩ := bundle_same hc ((mem_A hL hn).mp (List.mem_of_getElem? hq))
  refine ⟨by omega, fun m hopen hm => ?_⟩
  obtain ⟨q', hq'⟩ := List.getElem?_of_mem ((hL.rel t m a j hm hopen).mem_iff.mpr hc)
  refine ⟨q', hq', ?_⟩
  by_contra hlt
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_acquire (A := A) (R := R) hn
  have hmono := start_mono (P := P) (A := A) (R := R) t (show j + 1 ≤ m from hopen.1)
  exact hno (start P A R t m + q') (by omega) (by omega) (at_release hm hq')

/-- A held clone of the bundle of the acquire at `j` makes that acquire open at each
operation whose block has started. -/
theorem opens_of_held (hL : Layout P A R) {t : Bool} {p j k : ℕ} {a : L} {c : CL L}
    (h : c ∈ held ((expandWith P A R t).take p)) (hc : c ∈ bundle P t a j)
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
theorem blk_length_pos (hL : Layout P A R) (wf : WF P) {t : Bool} {n : ℕ}
    (hn : n < (P t).length) : 0 < (blk P A R t n).length := by
  rcases hop : (P t)[n]? with _ | (a | a)
  · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
  · rw [blk_acquire hop, List.length_map, (hL.acq t n a hop).length_eq]
    exact bundle_length_pos P t a n
  · obtain ⟨j, hj⟩ := mem_held_take.mp (wf_at wf hop)
    rw [blk_release hop, List.length_map, (hL.rel t n a j hop hj).length_eq]
    exact bundle_length_pos P t a j

variable (P A R) in
/-- The position after which operation `n` has taken effect: the end of an acquire block,
and the first release of a release block. -/
def lin (t : Bool) (n : ℕ) : ℕ :=
  match (P t)[n]? with
  | some (.acquire _) => start P A R t (n + 1)
  | _ => start P A R t n + 1

omit [DecidableEq L] in
theorem lin_acquire {t : Bool} {n : ℕ} {a : L} (h : (P t)[n]? = some (.acquire a)) :
    lin P A R t n = start P A R t (n + 1) := by
  simp [lin, h]

omit [DecidableEq L] in
theorem lin_release {t : Bool} {n : ℕ} {a : L} (h : (P t)[n]? = some (.release a)) :
    lin P A R t n = start P A R t n + 1 := by
  simp [lin, h]

theorem lin_bounds (hL : Layout P A R) (wf : WF P) {t : Bool} {n : ℕ}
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

theorem lin_lt (hL : Layout P A R) (wf : WF P) {t : Bool} {n n' : ℕ} (h : n < n')
    (hn' : n' < (P t).length) : lin P A R t n < lin P A R t n' := by
  have h1 := (lin_bounds hL wf (show n < (P t).length by omega)).2
  have h2 := (lin_bounds hL wf hn').1
  have := start_mono (P := P) (A := A) (R := R) t (show n + 1 ≤ n' from h)
  omega

theorem lin_le (hL : Layout P A R) (wf : WF P) {t : Bool} {n n' : ℕ} (h : n ≤ n')
    (hn' : n' < (P t).length) : lin P A R t n ≤ lin P A R t n' := by
  rcases Nat.lt_or_ge n n' with h1 | h1
  · exact (lin_lt hL wf h1 hn').le
  · obtain rfl : n = n' := by omega
    exact le_rfl

variable (P A R) in
/-- The expanded position `p` of thread `t` is at the original position `k`: exactly the
operations before `k` have taken effect. -/
def Proj (t : Bool) (p k : ℕ) : Prop :=
  k ≤ (P t).length ∧ (∀ n, n < k → lin P A R t n ≤ p) ∧
    (k < (P t).length → p < lin P A R t k)

end Thread

/-! ## Grid rules -/

section Rules

variable {M : Type*} [DecidableEq M] {Q : Bool → List (Op M)} {k : Bool → ℕ} {i : Bool}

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

private theorem eq_not_of_ne {j t : Bool} (h : j ≠ t) : j = !t := by
  cases j <;> cases t <;> simp_all

private theorem not_ne (t : Bool) : (!t) ≠ t := by
  cases t <;> decide

/-- From a reached vector with an invariant that steps keep, a vector with no enabled
thread is reached, with the invariant. -/
private theorem exists_sink (Inv : (Bool → ℕ) → Prop)
    (hstep : ∀ k k', GReach Q k → Inv k → Step Q k k' → Inv k') {k : Bool → ℕ}
    (hk : GReach Q k) (hi : Inv k) : ∃ k', GReach Q k' ∧ Inv k' ∧ ∀ i, ¬Enabled Q k' i := by
  generalize hμ : ((Q false).length - k false) + ((Q true).length - k true) = μ
  induction μ using Nat.strong_induction_on generalizing k with
  | _ μ ih =>
    by_cases hen : ∃ i, Enabled Q k i
    · obtain ⟨i, hi'⟩ := hen
      have hlt := enabled_lt hi'
      refine ih _ ?_ (hk.tail ⟨i, hi', rfl⟩) (hstep _ _ hk hi ⟨i, hi', rfl⟩) rfl
      subst hμ
      cases i
      · rw [Function.update_self, Function.update_of_ne (by decide)]
        omega
      · rw [Function.update_self, Function.update_of_ne (by decide)]
        omega
    · exact ⟨k, hk, hi, fun i h => hen ⟨i, h⟩⟩

end Rules

/-! ## The equivalence -/

section Main

variable {L : Type*} [DecidableEq L] {P : Bool → List (Op L)} {A R : Bool → ℕ → List (CL L)}

/-- Projection: a reached vector of the expanded program is at a reached vector of the
original program. -/
theorem proj_of_gReach (hL : Layout P A R) (wf : WF P) (nr : Reduction.NoReacquire P)
    {p : Bool → ℕ} (hp : GReach (expandWith P A R) p) :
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
          · obtain rfl := eq_not_of_ne hjt
            obtain ⟨j₁, hopen⟩ := mem_held_take.mp hj
            obtain ⟨hc1, hc2⟩ := shared_mem hop hopen.2.1
            obtain ⟨hk', hbefore', hafter'⟩ := hproj (!t)
            have h1 : mk t a (k t) (some j₁) ∈
                H (expandWith P A R) t (Function.update p t (p t + 1) t) := by
              rw [Function.update_self]
              refine holds_of_open hL wf hop hc1 (by rw [← hlin, lin_acquire hop])
                fun m hm _ => ?_
              rw [← hlin, lin_acquire hop]
              exact start_mono t (by omega)
            have h2 : mk t a (k t) (some j₁) ∈
                H (expandWith P A R) (!t) (Function.update p t (p t + 1) (!t)) := by
              rw [Function.update_of_ne (not_ne t)]
              refine holds_of_open hL wf hopen.2.1 hc2 ?_ fun m hm hrel => ?_
              · rw [← lin_acquire hopen.2.1]
                exact hbefore' j₁ hopen.1
              · have hmlen := (List.getElem?_eq_some_iff.mp hrel).1
                have hkm : k (!t) ≤ m := by
                  by_contra hlt'
                  exact hopen.2.2 m hm (by omega) hrel
                have h3 := hafter' (by omega)
                have h4 := lin_le hL wf hkm hmlen
                rw [lin_release hrel] at h4
                omega
            exact Finset.disjoint_left.mp (hlegal.2 t (!t) (not_ne t).symm) h1 h2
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

/-- A sink of the expanded program projects to a sink of the original program. -/
theorem sink_proj (hL : Layout P A R) (wf : WF P) (nr : Reduction.NoReacquire P)
    {p : Bool → ℕ} (hp : GReach (expandWith P A R) p)
    (hunf : ∃ i, p i < (expandWith P A R i).length)
    (hno : ∀ i, ¬Enabled (expandWith P A R) p i) :
    ∃ k, GReach P k ∧ (∃ i, k i < (P i).length) ∧ ∀ i, ¬Enabled P k i := by
  obtain ⟨k, hk, hproj⟩ := proj_of_gReach hL wf nr hp
  -- An unfinished expanded thread waits at a clone acquire for a clone of the other thread.
  have hX : ∀ t, p t < (expandWith P A R t).length → ∃ n a q c,
      (P t)[n]? = some (.acquire a) ∧ p t = start P A R t n + q ∧ (A t n)[q]? = some c ∧
        k t = n ∧ c ∈ H (expandWith P A R) (!t) (p (!t)) := by
    intro t ht
    obtain ⟨op, hop⟩ : ∃ op, (expandWith P A R t)[p t]? = some op :=
      ⟨_, List.getElem?_eq_getElem ht⟩
    cases op with
    | release d => exact absurd ((enabled_release hop).mpr (release_held hL wf hop)) (hno t)
    | acquire c =>
      have hheld : ∃ j, c ∈ H (expandWith P A R) j (p j) := by
        by_contra hnone
        exact hno t ((enabled_acquire hop).mpr fun j hj => hnone ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := hheld
      have hjt : j ≠ t := by
        rintro rfl
        exact acquire_fresh hL hop hj
      obtain rfl := eq_not_of_ne hjt
      obtain ⟨n, a, q, hn, hpq, hq⟩ := acquire_at hop
      refine ⟨n, a, q, c, hn, hpq, hq, ?_, hj⟩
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
  refine ⟨k, hk, ?_, fun i hen => ?_⟩
  · obtain ⟨i, hi⟩ := hunf
    obtain ⟨n, a, q, c, hn, -, -, hkn, -⟩ := hX i hi
    exact ⟨i, by rw [hkn]; exact (List.getElem?_eq_some_iff.mp hn).1⟩
  · have hklt := enabled_lt hen
    have hplt : p i < (expandWith P A R i).length := by
      by_contra hge
      have := hY i (by omega)
      omega
    obtain ⟨n, a, q, c, hn, hpq, hq, hkn, hc⟩ := hX i hplt
    rw [← hkn] at hn hpq hq
    rw [enabled_acquire hn] at hen
    refine hen (!i) ?_
    have hcb : c ∈ bundle P i a (k i) := (mem_A hL hn).mp (List.mem_of_getElem? hq)
    have hqlt := (List.getElem?_eq_some_iff.mp hq).1
    have hs := start_succ_acquire (A := A) (R := R) hn
    obtain ⟨α, hα, hacq, hnorel⟩ := mem_held_take.mp hc
    obtain ⟨j₁, a₁, q₁, hj₁, rfl, hq₁⟩ := acquire_at hacq
    have hcb' : c ∈ bundle P (!i) a₁ j₁ := (mem_A hL hj₁).mp (List.mem_of_getElem? hq₁)
    obtain ⟨rfl, hceq⟩ := bundle_cross hcb hcb'
    have hj₁len := (List.getElem?_eq_some_iff.mp hj₁).1
    have hq₁lt := (List.getElem?_eq_some_iff.mp hq₁).1
    have hs₁ := start_succ_acquire (A := A) (R := R) hj₁
    obtain ⟨hk', hbefore', hafter'⟩ := hproj (!i)
    refine mem_held_take.mpr ⟨j₁, ?_⟩
    rcases Nat.lt_or_ge j₁ (k (!i)) with hjk | hjk
    · -- The acquire is open, or the other thread is inside a release block and can move.
      refine ⟨hjk, hj₁, ?_⟩
      by_contra hrel
      obtain ⟨m, hm1, hm2, hm, hopen⟩ := exists_closing hj₁ hrel
      obtain ⟨q₃, hq₃⟩ :=
        List.getElem?_of_mem ((hL.rel (!i) m a j₁ hm hopen).mem_iff.mpr hcb')
      have hq₃lt := (List.getElem?_eq_some_iff.mp hq₃).1
      have hmono := start_mono (P := P) (A := A) (R := R) (!i) (show j₁ + 1 ≤ m from hm1)
      have hle : p (!i) ≤ start P A R (!i) m + q₃ := by
        by_contra hlt
        exact hnorel _ (by omega) (by omega) (at_release hm hq₃)
      have hlin := hbefore' m hm2
      rw [lin_release hm] at hlin
      obtain ⟨q', hq'⟩ : ∃ q', p (!i) = start P A R (!i) m + q' :=
        ⟨p (!i) - start P A R (!i) m, by omega⟩
      have hq'lt : q' < (R (!i) m).length := by omega
      have hrelop := at_release (A := A) hm (List.getElem?_eq_getElem hq'lt)
      rw [← hq'] at hrelop
      exact hno (!i) ((enabled_release hrelop).mpr (release_held hL wf hrelop))
    · -- The other thread is inside the acquire block of `j₁`: it waits for a clone that
      -- this thread cannot hold.
      exfalso
      have h1 := hafter' (by omega)
      have h2 := lin_le hL wf hjk hj₁len
      rw [lin_acquire hj₁] at h2
      have hplt' : p (!i) < (expandWith P A R (!i)).length := by
        rw [length_expandWith]
        have := start_mono (P := P) (A := A) (R := R) (!i)
          (show j₁ + 1 ≤ (P (!i)).length from hj₁len)
        omega
      obtain ⟨n₂, a₂, q₂, c', hn₂, hpq₂, hq₂, -, hc'⟩ := hX (!i) hplt'
      have hq₂lt := (List.getElem?_eq_some_iff.mp hq₂).1
      have hs₂ := start_succ_acquire (A := A) (R := R) hn₂
      have hn₂j : n₂ = j₁ := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have := start_mono (P := P) (A := A) (R := R) (!i) (show n₂ + 1 ≤ j₁ from h)
          omega
        · have := start_mono (P := P) (A := A) (R := R) (!i) (show j₁ + 1 ≤ n₂ from h)
          omega
      have ha₂ : a₂ = a := by
        rw [hn₂j, hj₁] at hn₂
        simpa using hn₂.symm
      rw [Bool.not_not] at hc'
      have hcb₂ : c' ∈ bundle P (!i) a₂ n₂ := (mem_A hL hn₂).mp (List.mem_of_getElem? hq₂)
      obtain ⟨α₃, hα₃, hacq₃, -⟩ := mem_held_take.mp hc'
      obtain ⟨n₃, a₃, q₃, hn₃, rfl, hq₃⟩ := acquire_at hacq₃
      have hcb₃ : c' ∈ bundle P i a₃ n₃ := (mem_A hL hn₃).mp (List.mem_of_getElem? hq₃)
      obtain ⟨ha₃, hc'eq⟩ := bundle_cross hcb₃ hcb₂
      have ha₃a : a₃ = a := ha₃.trans ha₂
      have hq₃lt := (List.getElem?_eq_some_iff.mp hq₃).1
      have hn₃le : n₃ ≤ k i := by
        by_contra hgt
        have := start_mono (P := P) (A := A) (R := R) i (show k i + 1 ≤ n₃ by omega)
        omega
      rcases Nat.lt_or_ge n₃ (k i) with hlt | hge
      · have hopen := opens_of_held hL hc' hcb₃ hn₃ hlt (by omega)
        rw [ha₃a] at hopen
        exact nr_at nr hn (mem_held_take.mpr ⟨n₃, hopen⟩)
      · have hn₃k : n₃ = k i := by omega
        have hcc : c' = c := by rw [hc'eq, hceq, ha₃a, hn₃k, hn₂j]
        have hE : (expandWith P A R i)[p i]? = some (.acquire c) := by
          rw [hpq]
          exact at_acquire hn hq
        exact acquire_fresh hL hE (hcc ▸ hc')

/-- Block steps: a reached vector of the original program is reached by the expanded
program at the starts of the blocks. -/
theorem gReach_start (hL : Layout P A R) (wf : WF P) {k : Bool → ℕ} (hk : GReach P k) :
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
            · obtain rfl := eq_not_of_ne hjt
              rw [Function.update_of_ne (not_ne t)] at hj
              have hcb := (mem_A hL hop).mp (List.mem_of_getElem? hc)
              obtain ⟨α, hα, hacq, -⟩ := mem_held_take.mp hj
              obtain ⟨j₁, a₁, q₁, hj₁, rfl, hq₁⟩ := acquire_at hacq
              have hcb' := (mem_A hL hj₁).mp (List.mem_of_getElem? hq₁)
              obtain ⟨rfl, -⟩ := bundle_cross hcb hcb'
              have hjk : j₁ < k (!t) := by
                by_contra hge
                have := start_mono (P := P) (A := A) (R := R) (!t) (show k (!t) ≤ j₁ by omega)
                omega
              have hopen := opens_of_held hL hj hcb' hj₁ hjk le_rfl
              rw [enabled_acquire hop] at hen
              exact hen (!t) (mem_held_take.mpr ⟨j₁, hopen⟩)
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

/-- A sink of the original program gives a sink of the expanded program: each waiting
thread stays inside the block of its acquire. -/
theorem sink_expand (hL : Layout P A R) (wf : WF P) (nr : Reduction.NoReacquire P)
    {k : Bool → ℕ} (hk : GReach P k) (hunf : ∃ i, k i < (P i).length)
    (hno : ∀ i, ¬Enabled P k i) :
    ∃ p, GReach (expandWith P A R) p ∧ (∃ i, p i < (expandWith P A R i).length) ∧
      ∀ i, ¬Enabled (expandWith P A R) p i := by
  -- An unfinished thread waits at an acquire of a lock that the other thread holds.
  have hwait : ∀ t, k t < (P t).length →
      ∃ a, (P t)[k t]? = some (.acquire a) ∧ a ∈ H P (!t) (k (!t)) := by
    intro t ht
    rcases hop : (P t)[k t]? with _ | (a | a)
    · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
    · refine ⟨a, rfl, ?_⟩
      have hheld : ∃ j, a ∈ H P j (k j) := by
        by_contra hnone
        exact hno t ((enabled_acquire hop).mpr fun j hj => hnone ⟨j, hj⟩)
      obtain ⟨j, hj⟩ := hheld
      have hjt : j ≠ t := by
        rintro rfl
        exact nr_at nr hop hj
      obtain rfl := eq_not_of_ne hjt
      exact hj
    · exact absurd ((enabled_release hop).mpr (wf_at wf hop)) (hno t)
  let Inv : (Bool → ℕ) → Prop := fun p =>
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
      obtain ⟨a, hop, ha⟩ := hwait i hklt
      obtain ⟨j₁, hopen⟩ := mem_held_take.mp ha
      obtain ⟨hc1, hc2⟩ := shared_mem hop hopen.2.1
      have hh1 : mk i a (k i) (some j₁) ∈
          H (expandWith P A R) i (Function.update p i (p i + 1) i) := by
        rw [Function.update_self, heq]
        exact holds_of_open hL wf hop hc1 le_rfl fun m hm _ => start_mono i (by omega)
      have hh2 : mk i a (k i) (some j₁) ∈
          H (expandWith P A R) (!i) (Function.update p i (p i + 1) (!i)) := by
        rw [Function.update_of_ne (not_ne i)]
        obtain ⟨h1', h2'⟩ := hinv (!i)
        refine holds_of_open hL wf hopen.2.1 hc2 ?_ fun m hm hrel => ?_
        · exact (start_mono (!i) (show j₁ + 1 ≤ k (!i) from hopen.1)).trans h1'
        · have hmlen := (List.getElem?_eq_some_iff.mp hrel).1
          have hkm : k (!i) ≤ m := by
            by_contra hlt
            exact hopen.2.2 m hm (by omega) hrel
          have hklt' : k (!i) < (P (!i)).length := by omega
          have hne : m ≠ k (!i) := by
            rintro rfl
            obtain ⟨b, hb, -⟩ := hwait (!i) hklt'
            rw [hb] at hrel
            simp at hrel
          have := h2' hklt'
          have := start_mono (P := P) (A := A) (R := R) (!i) (show k (!i) + 1 ≤ m by omega)
          omega
      exact Finset.disjoint_left.mp (hlegal.2 i (!i) (not_ne i).symm) hh1 hh2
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

/-- **The clone equivalence.** For two `WF` threads with no re-acquire, and every order of
the clones inside the blocks, the expanded program reaches a stuck state exactly when the
original program does. -/
theorem stuck_expandWith_iff (hL : Layout P A R) (wf : WF P)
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

variable {L : Type*} [DecidableEq L] {P : Bool → List (Op L)} {A R : Bool → ℕ → List (CL L)}

/-- Each word acquires each lock at most once. -/
def AcquireOnce {M Θ : Type*} (Q : Θ → List (Op M)) : Prop :=
  ∀ (i : Θ) (β β' : ℕ) (c : M),
    (Q i)[β]? = some (Op.acquire c) → (Q i)[β']? = some (Op.acquire c) → β = β'

/-- The expanded program acquires each clone at most once in each word. -/
theorem acquireOnce_expandWith (hL : Layout P A R) : AcquireOnce (expandWith P A R) :=
  fun _ _ _ _ h h' => acquire_unique hL h h'

/-- The expanded program never acquires a clone that it holds. -/
theorem noReacquire_expandWith (hL : Layout P A R) :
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
theorem wf_expandWith (hL : Layout P A R) (wf : WF P) : WF (expandWith P A R) := by
  intro t u d v h
  have hE : (expandWith P A R t)[u.length]? = some (.release d) := by
    rw [h]
    simp
  have := release_held hL wf hE
  rw [h] at this
  simpa only [List.take_left'] using this

/-- The expanded program of a `Balanced` program is `Balanced`. -/
theorem balanced_expandWith (hL : Layout P A R) (bal : Balanced P) :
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

omit [DecidableEq L] in
private theorem bundle_length_le (P : Bool → List (Op L)) [DecidableEq L] (t : Bool) (a : L)
    (n : ℕ) : (bundle P t a n).length ≤ (P (!t)).length + 1 := by
  have : (acqs (P (!t)) a).length ≤ (P (!t)).length := by
    unfold acqs
    exact (List.length_filter_le _ _).trans (by simp)
  simp only [bundle, List.length_map, List.length_cons]
  omega

/-- The size of the expanded words: at most one clone for each acquire of the other word,
and one more, for each operation. -/
theorem length_expandWith_le (hL : Layout P A R) (wf : WF P) (t : Bool) :
    (expandWith P A R t).length ≤ (P t).length * ((P (!t)).length + 1) := by
  rw [length_expandWith]
  have key : ∀ n, n ≤ (P t).length → start P A R t n ≤ n * ((P (!t)).length + 1) := by
    intro n
    induction n with
    | zero => intro _; simp [start]
    | succ n ih =>
      intro hn
      have hlen : (blk P A R t n).length ≤ (P (!t)).length + 1 := by
        rcases hop : (P t)[n]? with _ | (a | a)
        · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
        · rw [blk_acquire hop, List.length_map, (hL.acq t n a hop).length_eq]
          exact bundle_length_le P t a n
        · obtain ⟨j, hj⟩ := mem_held_take.mp (wf_at wf hop)
          rw [blk_release hop, List.length_map, (hL.rel t n a j hop hj).length_eq]
          exact bundle_length_le P t a j
      have := ih (by omega)
      rw [start_succ, Nat.succ_mul]
      omega
  exact key _ le_rfl

end Class

/-! ## The canonical expansion -/

section Canonical

variable {L : Type*} [DecidableEq L]

/-- The last acquire of `a` at or before position `m`, or 0. -/
def opener (w : List (Op L)) (a : L) (m : ℕ) : ℕ :=
  Nat.findGreatest (fun j => w[j]? = some (.acquire a)) m

variable (P : Bool → List (Op L))

/-- The block of an acquire in the canonical order: its bundle. -/
def acqOrder (t : Bool) (n : ℕ) : List (CL L) :=
  match (P t)[n]? with
  | some (.acquire a) => bundle P t a n
  | _ => []

/-- The block of a release in the canonical order: the bundle of the last acquire of its
lock. -/
def relOrder (t : Bool) (m : ℕ) : List (CL L) :=
  match (P t)[m]? with
  | some (.release a) => bundle P t a (opener (P t) a m)
  | _ => []

/-- The expanded program in the canonical order. -/
def expand : Bool → List (Op (CL L)) :=
  expandWith P (acqOrder P) (relOrder P)

variable {P}

/-- With no re-acquire, the last acquire before a release that closes an open acquire is
that acquire. -/
theorem opener_eq {w : List (Op L)}
    (nr : ∀ u l v, w = u ++ .acquire l :: v → l ∉ held u) {j m : ℕ} {a : L}
    (h : Opens w j m a) (hm : w[m]? = some (.release a)) : opener w a m = j := by
  have hle : opener w a m ≤ m := Nat.findGreatest_le m
  have hspec : w[opener w a m]? = some (.acquire a) :=
    Nat.findGreatest_spec (P := fun j => w[j]? = some (.acquire a)) (show j ≤ m by
      have := h.1
      omega) h.2.1
  have hge : j ≤ opener w a m :=
    Nat.le_findGreatest (P := fun j => w[j]? = some (.acquire a)) (by have := h.1; omega) h.2.1
  have hne : opener w a m ≠ m := by
    intro heq
    rw [heq, hm] at hspec
    simp at hspec
  by_contra hjne
  exact nr _ a _ (split_at hspec)
    (mem_held_take.mpr ⟨j, h.mono (by omega) (by omega)⟩)

/-- The canonical order is a layout. -/
theorem layout_canonical (nr : Reduction.NoReacquire P) :
    Layout P (acqOrder P) (relOrder P) where
  acq t n a hn := by
    simp [acqOrder, hn]
  rel t m a j hm hopen := by
    simp [relOrder, hm, opener_eq (nr t) hopen hm]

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
  set d : CL L := mk t a (opener (P t) a m) none with hd
  have hdR : (relOrder P t m)[0]? = some d := by
    simp [relOrder, hm, bundle, hd]
  have hE := at_release (A := acqOrder P) hm hdR
  rw [Nat.add_zero] at hE
  have hheld : d ∈ held ((expand P t).take (start P (acqOrder P) (relOrder P) t m)) :=
    wfE t _ d _ (split_at hE)
  obtain ⟨α, hα, hacq, hnorel⟩ := mem_held_take.mp hheld
  obtain ⟨n, a', q, hn, rfl, hq⟩ := acquire_at hacq
  have hdb : d ∈ bundle P t a' n := (mem_A hL hn).mp (List.mem_of_getElem? hq)
  have hdb' : d ∈ bundle P t a (opener (P t) a m) := mem_bundle.mpr (Or.inl rfl)
  obtain ⟨rfl, hnop⟩ := bundle_same hdb hdb'
  have hqlt := (List.getElem?_eq_some_iff.mp hq).1
  have hs := start_succ_acquire (A := acqOrder P) (R := relOrder P) hn
  have hnm : n < m := by
    by_contra hge
    have := start_mono (P := P) (A := acqOrder P) (R := relOrder P) t (show m ≤ n by omega)
    omega
  have hclosed : ¬∀ m', n < m' → m' < m → (P t)[m']? ≠ some (.release a') := by
    intro hall
    exact hnot (by rw [← htake]; exact mem_held_take.mpr ⟨n, hnm, hn, hall⟩)
  obtain ⟨m', h1, h2, hm', hopen⟩ := exists_closing hn hclosed
  obtain ⟨q', hq'⟩ := List.getElem?_of_mem ((hL.rel t m' a' n hm' hopen).mem_iff.mpr hdb)
  have hq'lt := (List.getElem?_eq_some_iff.mp hq').1
  have hs' := start_succ_release (A := acqOrder P) (R := relOrder P) hm'
  have hmono1 := start_mono (P := P) (A := acqOrder P) (R := relOrder P) t
    (show n + 1 ≤ m' from h1)
  have hmono2 := start_mono (P := P) (A := acqOrder P) (R := relOrder P) t
    (show m' + 1 ≤ m from h2)
  exact hnorel _ (by omega) (by omega) (at_release hm' hq')

/-- **The clone equivalence in the canonical order.** For two threads with no re-acquire,
the expanded program reaches a stuck state exactly when the original program does. `WF` is
not a premise: a program that is not `WF` always reaches a stuck state, and so does its
expansion. -/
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

/-- The size of the canonical expansion: every block is a bundle, and a bundle has at
most one clone for each operation of the other word, and one more. No premise. -/
theorem length_expand_le (t : Bool) :
    (expand P t).length ≤ (P t).length * ((P (!t)).length + 1) := by
  show (expandWith P (acqOrder P) (relOrder P) t).length ≤ _
  rw [length_expandWith]
  have key : ∀ n, n ≤ (P t).length →
      start P (acqOrder P) (relOrder P) t n ≤ n * ((P (!t)).length + 1) := by
    intro n
    induction n with
    | zero => intro _; simp [start]
    | succ n ih =>
      intro hn
      have hlen : (blk P (acqOrder P) (relOrder P) t n).length ≤ (P (!t)).length + 1 := by
        rcases hop : (P t)[n]? with _ | (a | a)
        · exact absurd (List.getElem?_eq_none_iff.mp hop) (by omega)
        · rw [blk_acquire hop, List.length_map]
          simp only [acqOrder, hop]
          exact bundle_length_le P t a n
        · rw [blk_release hop, List.length_map]
          simp only [relOrder, hop]
          exact bundle_length_le P t a _
      have := ih (by omega)
      rw [start_succ, Nat.succ_mul]
      omega
  exact key _ le_rfl

end Canonical

end Minerva.Process.Deadlock.Clone

/-- info: 'Minerva.Process.Deadlock.Clone.mem_held_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.mem_held_take

/-- info: 'Minerva.Process.Deadlock.Clone.Opens.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.Opens.mono

/-- info: 'Minerva.Process.Deadlock.Clone.Opens.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.Opens.unique

/-- info: 'Minerva.Process.Deadlock.Clone.Opens.closing_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.Opens.closing_unique

/-- info: 'Minerva.Process.Deadlock.Clone.exists_closing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.exists_closing

/-- info: 'Minerva.Process.Deadlock.Clone.mem_acqs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.mem_acqs

/-- info: 'Minerva.Process.Deadlock.Clone.mem_bundle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.mem_bundle

/-- info: 'Minerva.Process.Deadlock.Clone.nodup_bundle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.nodup_bundle

/-- info: 'Minerva.Process.Deadlock.Clone.bundle_length_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.bundle_length_pos

/-- info: 'Minerva.Process.Deadlock.Clone.bundle_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.bundle_same

/-- info: 'Minerva.Process.Deadlock.Clone.bundle_cross' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.bundle_cross

/-- info: 'Minerva.Process.Deadlock.Clone.shared_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.shared_mem

/-- info: 'Minerva.Process.Deadlock.Clone.start_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.start_succ

/-- info: 'Minerva.Process.Deadlock.Clone.start_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.start_mono

/-- info: 'Minerva.Process.Deadlock.Clone.length_expandWith' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.length_expandWith

/-- info: 'Minerva.Process.Deadlock.Clone.getElem?_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.getElem?_expandWith

/-- info: 'Minerva.Process.Deadlock.Clone.exists_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.exists_block

/-- info: 'Minerva.Process.Deadlock.Clone.blk_acquire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.blk_acquire

/-- info: 'Minerva.Process.Deadlock.Clone.blk_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.blk_release

/-- info: 'Minerva.Process.Deadlock.Clone.acquire_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.acquire_at

/-- info: 'Minerva.Process.Deadlock.Clone.release_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.release_at

/-- info: 'Minerva.Process.Deadlock.Clone.at_acquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.at_acquire

/-- info: 'Minerva.Process.Deadlock.Clone.at_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.at_release

/-- info: 'Minerva.Process.Deadlock.Clone.acquire_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.acquire_unique

/-- info: 'Minerva.Process.Deadlock.Clone.acquire_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.acquire_fresh

/-- info: 'Minerva.Process.Deadlock.Clone.holds_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.holds_of_open

/-- info: 'Minerva.Process.Deadlock.Clone.release_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.release_held

/-- info: 'Minerva.Process.Deadlock.Clone.held_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.held_inv

/-- info: 'Minerva.Process.Deadlock.Clone.opens_of_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.opens_of_held

/-- info: 'Minerva.Process.Deadlock.Clone.blk_length_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.blk_length_pos

/-- info: 'Minerva.Process.Deadlock.Clone.lin_acquire' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.lin_acquire

/-- info: 'Minerva.Process.Deadlock.Clone.lin_release' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.lin_release

/-- info: 'Minerva.Process.Deadlock.Clone.lin_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.lin_bounds

/-- info: 'Minerva.Process.Deadlock.Clone.lin_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.lin_lt

/-- info: 'Minerva.Process.Deadlock.Clone.lin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.lin_le

/-- info: 'Minerva.Process.Deadlock.Clone.proj_of_gReach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.proj_of_gReach

/-- info: 'Minerva.Process.Deadlock.Clone.sink_proj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.sink_proj

/-- info: 'Minerva.Process.Deadlock.Clone.gReach_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.gReach_start

/-- info: 'Minerva.Process.Deadlock.Clone.sink_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.sink_expand

/-- info: 'Minerva.Process.Deadlock.Clone.stuck_expandWith_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.stuck_expandWith_iff

/-- info: 'Minerva.Process.Deadlock.Clone.acquireOnce_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.acquireOnce_expandWith

/-- info: 'Minerva.Process.Deadlock.Clone.noReacquire_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.noReacquire_expandWith

/-- info: 'Minerva.Process.Deadlock.Clone.wf_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.wf_expandWith

/-- info: 'Minerva.Process.Deadlock.Clone.balanced_expandWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.balanced_expandWith

/-- info: 'Minerva.Process.Deadlock.Clone.length_expandWith_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.length_expandWith_le

/-- info: 'Minerva.Process.Deadlock.Clone.opener_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.opener_eq

/-- info: 'Minerva.Process.Deadlock.Clone.layout_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.layout_canonical

/-- info: 'Minerva.Process.Deadlock.Clone.not_wf_expand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.not_wf_expand

/-- info: 'Minerva.Process.Deadlock.Clone.stuck_expand_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.stuck_expand_iff

/-- info: 'Minerva.Process.Deadlock.Clone.expand_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.expand_class

/-- info: 'Minerva.Process.Deadlock.Clone.length_expand_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Clone.length_expand_le
