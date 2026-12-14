import Minerva.Process.Deadlock.Locks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum

/-!
# Independent sets as stuck states of balanced nested lock scripts

## The question

`Locks.deadlockFree_iff_no_waitCycle` reads deadlock freedom of straight-line lock
scripts off reachable wait-for cycles, and `Bound` bounds the reachable states. How
hard is stuck reachability to decide? The audit reduces INDEPENDENT SET to it.
This module gives that reduction and proves it correct.

## What the module owns

* `Graph`: `n` vertices and an edge list over `Fin n`. `Graph.HasIndependentSet G k`:
  an injective choice of `k` vertices, pairwise nonadjacent.
* `scripts G k`: `k` threads over `Lock n m k`, with m the edge count. The locks are a
  marker for each vertex, a lock for each edge and a ring lock for each slot
  (`locks_card`: n + m + k). The guards of vertex `v` are its marker, then the
  locks of its incident edges in index order. Thread `i` runs one block per vertex,
  in vertex order: acquire the guards of `v`, then ring `i`, then ring `i + 1`, then
  release all in reverse order (`block`).
* Shape: `scripts_wf`, `scripts_balanced`, `scripts_nested` (each release is of the
  most recent held lock) and `scripts_noReacquire`, all for 2 ≤ k. Each block holds at
  most deg v + 3 locks (`acq_length`).
* Size: `script_length` is ∑ᵥ 2 (deg v + 3) per thread. For a loopless edge list,
  `total_length` is k (6n + 4m).
* Forward: `independentSet_gives_stuck`. An independent set of size `k` gives a
  reachable stuck state in which thread `i` waits for thread `i + 1`, a wait-for cycle
  through all `k` threads. Each thread runs its blocks before its chosen vertex, then
  takes the guards of that vertex and its own ring lock.
* Reverse: `stuck_gives_independentSet`. Every reachable stuck state gives an
  independent set of size `k`. The thread whose awaited lock is greatest in the lock
  order waits for a ring lock, so some thread holds its own ring lock and waits for
  the next. That property passes to the next slot, so it holds for every thread. The
  held guards are pairwise disjoint: markers make the chosen vertices distinct, edge
  locks make them nonadjacent. The proof reads the stuck state through `Tracks.waits`
  and `Tracks.not_holder_of_finished`; it does not pass through `WaitCycle`.
* `stuck_reachable_iff_independentSet` and `deadlockFree_iff_no_independentSet`: the
  equivalence, for 2 ≤ k.

## Non-claims

The equivalence is the correctness of the many-one reduction. The library has no
complexity classes, so the transfer of NP-hardness (with a polynomial-time
construction and the size above) is a paper statement: T6, not mechanized
(P58). W[1]-hardness in the thread count and the depth-six variant are not treated.
The step that every reachable wait cycle has length exactly k, which the W[1] transfer
needs, is not proved. The whole-thread two-phase variant, with one thread for each
block and k·n threads, is not treated. `Nested` and `NoReacquire` are defined here; a
move into `Locks` is open.
The edge list may repeat edges or hold loops; the equivalence holds for every list,
and `total_length` needs `Graph.Loopless`. A loop does not exclude its vertex from an
independent set, because `IndependentSet` checks adjacency only for i ≠ j. The
construction agrees: a loop edge lock is a guard of one vertex only, so it never
separates two slots. These are model theorems over the script
semantics of `Locks`. They make no claim about a Rust source program or the shipped
explorer.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The audit, 7 November 2026: T6 and the section on the hardness reduction. The
vertex markers repair the edge-guard construction of Theorem 3.1 of TMPV23, where
several slots may choose one isolated vertex. The repair is a deduction of the audit,
not a quotation.
-/

namespace Minerva.Process.Deadlock.Reduction

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks

variable {L Θ : Type*}

/-! ## Blocks -/

/-- Acquire the locks of `A` in order, then release them in reverse order. -/
def block (A : List L) : List (Op L) :=
  A.map .acquire ++ A.reverse.map .release

/-- Each release is of the lock on top of the stack of held locks. -/
def StackOk : List L → List (Op L) → Prop
  | _, [] => True
  | st, .acquire l :: r => StackOk (l :: st) r
  | st, .release l :: r => st.head? = some l ∧ StackOk st.tail r

/-- Every script releases its held locks in reverse order of acquisition. -/
def Nested (P : Θ → List (Op L)) : Prop :=
  ∀ i, StackOk [] (P i)

/-- A thread never acquires a lock that it holds at that point. -/
def NoReacquire [DecidableEq L] (P : Θ → List (Op L)) : Prop :=
  ∀ i u l v, P i = u ++ .acquire l :: v → l ∉ held u

section Blocks

variable [DecidableEq L]

/-- Acquires add their locks to the held set. -/
theorem foldl_acquire (a : List L) (H : Finset L) :
    (a.map Op.acquire).foldl record H = H ∪ a.toFinset := by
  induction a generalizing H with
  | nil => simp
  | cons b a ih =>
    simp only [List.map_cons, List.foldl_cons, record, ih, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

/-- Releases remove their locks from the held set. -/
theorem foldl_release (a : List L) (H : Finset L) :
    (a.map Op.release).foldl record H = H \ a.toFinset := by
  induction a generalizing H with
  | nil => simp
  | cons b a ih =>
    simp only [List.map_cons, List.foldl_cons, record, ih, List.toFinset_cons]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    tauto

/-- A block returns every lock that it takes. -/
theorem foldl_block (A : List L) (H : Finset L) :
    (block A).foldl record H = H \ A.toFinset := by
  rw [block, List.foldl_append, foldl_acquire, foldl_release]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_reverse]
  tauto

/-- A concatenation of blocks ends with no lock held. -/
theorem held_blocks (As : List (List L)) : held (As.flatMap block) = ∅ := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    rw [held, List.flatMap_cons, List.foldl_append, foldl_block, Finset.empty_sdiff]
    exact ih

/-- `Along` splits at a concatenation. -/
theorem along_append (ok : Finset L → Op L → Prop) :
    ∀ (H : Finset L) (x y : List (Op L)),
      Along ok H (x ++ y) ↔ Along ok H x ∧ Along ok (x.foldl record H) y
  | H, [], y => by simp [Along]
  | H, op :: x, y => by
    simp only [List.cons_append, Along, along_append ok (record H op) x y, List.foldl_cons,
      and_assoc]

private theorem along_acquire (H : Finset L) (a : List L) :
    Along releaseOk H (a.map Op.acquire) := by
  induction a generalizing H with
  | nil => trivial
  | cons b a ih => exact ⟨trivial, ih _⟩

private theorem along_release :
    ∀ (H : Finset L) (a : List L), a.Nodup → a.toFinset ⊆ H →
      Along releaseOk H (a.map Op.release)
  | _, [], _, _ => trivial
  | H, b :: a, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    refine ⟨show b ∈ H from hsub (by simp), along_release _ a hnd.2 fun x hx => ?_⟩
    have hxa := List.mem_toFinset.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hnd.1 (h ▸ hxa), hsub (by simp [hxa])⟩

private theorem along_blocks :
    ∀ (H : Finset L) (As : List (List L)), (∀ A ∈ As, A.Nodup) →
      Along releaseOk H (As.flatMap block)
  | _, [], _ => trivial
  | H, A :: As, hAs => by
    rw [List.flatMap_cons, along_append]
    refine ⟨?_, along_blocks _ As fun B hB => hAs B (by simp [hB])⟩
    rw [block, along_append]
    refine ⟨along_acquire H A, along_release _ _ (List.nodup_reverse.mpr (hAs A (by simp))) ?_⟩
    rw [foldl_acquire]
    intro x hx
    simp only [List.mem_toFinset, List.mem_reverse] at hx
    simp [hx]

omit [DecidableEq L] in
private theorem stackOk_acquire (a : List L) (st : List L) (r : List (Op L)) :
    StackOk st (a.map Op.acquire ++ r) ↔ StackOk (a.reverse ++ st) r := by
  induction a generalizing st with
  | nil => simp
  | cons b a ih => simp [StackOk, ih]

omit [DecidableEq L] in
private theorem stackOk_release (a : List L) (st : List L) (r : List (Op L)) :
    StackOk (a ++ st) (a.map Op.release ++ r) ↔ StackOk st r := by
  induction a with
  | nil => simp
  | cons b a ih => simp [StackOk, ih]

omit [DecidableEq L] in
/-- A concatenation of blocks releases in reverse order of acquisition, from any stack. -/
theorem stackOk_blocks (As : List (List L)) (st : List L) : StackOk st (As.flatMap block) := by
  induction As with
  | nil => trivial
  | cons A As ih =>
    rw [List.flatMap_cons, block, List.append_assoc, stackOk_acquire, stackOk_release]
    exact ih

omit [DecidableEq L] in
/-- An acquire inside a block ends a prefix of acquires. -/
theorem block_split {A : List L} {u r : List (Op L)} {l : L}
    (h : block A = u ++ .acquire l :: r) :
    ∃ a₁ a₂, A = a₁ ++ l :: a₂ ∧ u = a₁.map .acquire := by
  unfold block at h
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hR⟩ | ⟨c', hA, hc⟩
  · have : Op.acquire l ∈ A.reverse.map Op.release := by rw [hR]; simp
    simp at this
  · cases c' with
    | nil =>
      rw [List.nil_append] at hc
      have : Op.acquire l ∈ A.reverse.map Op.release := by rw [← hc]; simp
      simp at this
    | cons y c'' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      obtain ⟨a₁, b, rfl, rfl, hb⟩ := List.map_eq_append_iff.mp hA
      obtain ⟨l', a₂, rfl, hl', -⟩ := List.map_eq_cons_iff.mp hb
      cases hl'
      exact ⟨a₁, a₂, rfl, rfl⟩

/-- An acquire in a concatenation of blocks lies inside one block, and the executed
prefix holds the locks taken before it in that block. -/
theorem blocks_split :
    ∀ {As : List (List L)} {u r : List (Op L)} {l : L},
      As.flatMap block = u ++ .acquire l :: r →
        ∃ A ∈ As, ∃ a₁ a₂, A = a₁ ++ l :: a₂ ∧ held u = a₁.toFinset
  | [], u, r, l, h => by simp at h
  | A :: As, u, r, l, h => by
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a', rfl, hR⟩ | ⟨c', hA, hc⟩
    · obtain ⟨B, hB, a₁, a₂, hBeq, hheld⟩ := blocks_split hR
      refine ⟨B, List.mem_cons_of_mem _ hB, a₁, a₂, hBeq, ?_⟩
      rw [← hheld, held, held, List.foldl_append, foldl_block, Finset.empty_sdiff]
    · cases c' with
      | nil =>
        rw [List.append_nil] at hA
        rw [List.nil_append] at hc
        obtain ⟨B, hB, a₁, a₂, hBeq, hheld⟩ :=
          blocks_split (As := As) (u := []) (r := r) (l := l) (by rw [List.nil_append, hc])
        refine ⟨B, List.mem_cons_of_mem _ hB, a₁, a₂, hBeq, ?_⟩
        rw [← hA, ← hheld, held, held, foldl_block, Finset.empty_sdiff]
        rfl
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        obtain ⟨a₁, a₂, hAeq, rfl⟩ := block_split hA
        exact ⟨A, List.mem_cons_self, a₁, a₂, hAeq, by rw [held, foldl_acquire,
          Finset.empty_union]⟩

end Blocks

/-! ## Running blocks -/

section Run

variable [DecidableEq L] [DecidableEq Θ]

omit [DecidableEq L] in
private theorem state_eq_self (s : State L Θ) (i : Θ) {rest : List (Op L)}
    (hp : s.program i = rest) : (⟨Function.update s.program i rest, s.holder⟩ : State L Θ) = s := by
  cases s
  simp [← hp]

/-- A thread takes free distinct locks one after another. -/
theorem reach_acquires :
    ∀ {s : State L Θ} {i : Θ} {A : List L} {rest : List (Op L)}, A.Nodup →
      (∀ x ∈ A, s.holder x = none) → s.program i = A.map .acquire ++ rest →
        system.Reach s ⟨Function.update s.program i rest,
          fun x => if x ∈ A then some i else s.holder x⟩
  | s, i, [], rest, _, _, hp => by
    have : (fun x => if x ∈ ([] : List L) then some i else s.holder x) = s.holder := by
      funext x
      simp
    rw [this, state_eq_self s i (by simpa using hp)]
    exact .refl _ _
  | s, i, b :: A, rest, hnd, hfree, hp => by
    rw [List.nodup_cons] at hnd
    have hstep : system.step s i ⟨Function.update s.program i (A.map .acquire ++ rest),
        Function.update s.holder b (some i)⟩ :=
      fire_eq_some_iff.mpr (Or.inl ⟨b, _, by simpa using hp, hfree b (by simp), rfl⟩)
    have ih := reach_acquires (s := ⟨Function.update s.program i (A.map .acquire ++ rest),
        Function.update s.holder b (some i)⟩) (i := i) (rest := rest) hnd.2
      (fun x hx => by
        have hxb : x ≠ b := fun h => hnd.1 (h ▸ hx)
        simp [Function.update_of_ne hxb, hfree x (by simp [hx])])
      (by simp)
    convert LTS.Reach.head hstep ih using 2
    · simp
    · funext x
      by_cases hxb : x = b
      · subst hxb
        simp [hnd.1]
      · simp [hxb]

/-- A thread returns distinct locks that it holds, one after another. -/
theorem reach_releases :
    ∀ {s : State L Θ} {i : Θ} {A : List L} {rest : List (Op L)}, A.Nodup →
      (∀ x ∈ A, s.holder x = some i) → s.program i = A.map .release ++ rest →
        system.Reach s ⟨Function.update s.program i rest,
          fun x => if x ∈ A then none else s.holder x⟩
  | s, i, [], rest, _, _, hp => by
    have : (fun x => if x ∈ ([] : List L) then none else s.holder x) = s.holder := by
      funext x
      simp
    rw [this, state_eq_self s i (by simpa using hp)]
    exact .refl _ _
  | s, i, b :: A, rest, hnd, hheld, hp => by
    rw [List.nodup_cons] at hnd
    have hstep : system.step s i ⟨Function.update s.program i (A.map .release ++ rest),
        Function.update s.holder b none⟩ :=
      fire_eq_some_iff.mpr (Or.inr ⟨b, _, by simpa using hp, hheld b (by simp), rfl⟩)
    have ih := reach_releases (s := ⟨Function.update s.program i (A.map .release ++ rest),
        Function.update s.holder b none⟩) (i := i) (rest := rest) hnd.2
      (fun x hx => by
        have hxb : x ≠ b := fun h => hnd.1 (h ▸ hx)
        simp [Function.update_of_ne hxb, hheld x (by simp [hx])])
      (by simp)
    convert LTS.Reach.head hstep ih using 2
    · simp
    · funext x
      by_cases hxb : x = b
      · subst hxb
        simp [hnd.1]
      · simp [hxb]

/-- A thread runs a whole block on free locks and returns to the same holder map. -/
theorem reach_block {s : State L Θ} {i : Θ} {A : List L} {rest : List (Op L)} (hA : A.Nodup)
    (hfree : ∀ x ∈ A, s.holder x = none) (hp : s.program i = block A ++ rest) :
    system.Reach s ⟨Function.update s.program i rest, s.holder⟩ := by
  have h1 := reach_acquires (rest := A.reverse.map .release ++ rest) hA hfree
    (by rw [hp, block, List.append_assoc])
  have h2 := reach_releases (s := ⟨Function.update s.program i (A.reverse.map .release ++ rest),
      fun x => if x ∈ A then some i else s.holder x⟩) (i := i) (rest := rest)
    (List.nodup_reverse.mpr hA) (fun x hx => by simp [List.mem_reverse.mp hx]) (by simp)
  convert h1.trans h2 using 2
  · simp
  · funext x
    by_cases hx : x ∈ A
    · simp [hx, hfree x hx]
    · simp [hx]

/-- With every lock free, a thread runs a sequence of whole blocks. -/
theorem reach_blocks :
    ∀ {s : State L Θ} {i : Θ} {Bs : List (List L)} {rest : List (Op L)},
      (∀ B ∈ Bs, B.Nodup) → (∀ x, s.holder x = none) → s.program i = Bs.flatMap block ++ rest →
        system.Reach s ⟨Function.update s.program i rest, s.holder⟩
  | s, i, [], rest, _, _, hp => by
    rw [state_eq_self s i (by simpa using hp)]
    exact .refl _ _
  | s, i, B :: Bs, rest, hBs, hfree, hp => by
    have h1 := reach_block (rest := Bs.flatMap block ++ rest) (hBs B (by simp))
      (fun x _ => hfree x) (by rw [hp, List.flatMap_cons, List.append_assoc])
    have h2 := reach_blocks (s := ⟨Function.update s.program i (Bs.flatMap block ++ rest),
      s.holder⟩) (i := i) (Bs := Bs) (rest := rest) (fun C hC => hBs C (by simp [hC])) hfree
      (by simp)
    convert h1.trans h2 using 2
    simp

/-- From the root, every listed thread runs its prefix of whole blocks. -/
theorem reach_prefixes {P Q : Θ → List (Op L)} {pre : Θ → List (List L)}
    (hpre : ∀ i, ∀ B ∈ pre i, B.Nodup) (hP : ∀ i, P i = (pre i).flatMap block ++ Q i) :
    ∀ ts : List Θ, system.Reach (root P) ⟨fun i => if i ∈ ts then Q i else P i, fun _ => none⟩
  | [] => by
    have : (⟨fun i => if i ∈ ([] : List Θ) then Q i else P i, fun _ => none⟩ : State L Θ) =
        root P := by
      simp [root]
    rw [this]
    exact .refl _ _
  | t :: ts => by
    have ih := reach_prefixes hpre hP ts
    by_cases ht : t ∈ ts
    · convert ih using 3 with i
      by_cases hit : i = t
      · subst hit
        simp [ht]
      · simp [hit]
    · have h := reach_blocks (s := ⟨fun i => if i ∈ ts then Q i else P i, fun _ => none⟩)
        (i := t) (rest := Q t) (hpre t) (fun _ => rfl) (by simp [ht, hP t])
      convert ih.trans h using 2
      funext i
      by_cases hit : i = t
      · subst hit
        simp
      · simp [hit]

/-- Listed threads take pairwise disjoint free lock lists, one thread after another. -/
theorem reach_acquire_all {s₀ : State L Θ} {A : Θ → List L} {R : Θ → List (Op L)}
    (hA : ∀ i, (A i).Nodup) (hdisj : ∀ i j, i ≠ j → ∀ x ∈ A i, x ∉ A j)
    (hfree : ∀ x, s₀.holder x = none) (hprog : ∀ i, s₀.program i = (A i).map .acquire ++ R i) :
    ∀ ts : List Θ, ts.Nodup → ∃ s, system.Reach s₀ s ∧
      (∀ i, s.program i = if i ∈ ts then R i else s₀.program i) ∧
        ∀ x j, s.holder x = some j ↔ j ∈ ts ∧ x ∈ A j
  | [], _ => ⟨s₀, .refl _ _, by simp, by simp [hfree]⟩
  | t :: ts, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨s, hs, hprog', hH⟩ := reach_acquire_all hA hdisj hfree hprog ts hnd.2
    have hfree' : ∀ x ∈ A t, s.holder x = none := by
      intro x hx
      cases hsx : s.holder x with
      | none => rfl
      | some j =>
        obtain ⟨hj, hxj⟩ := (hH x j).mp hsx
        exact absurd hxj (hdisj t j (by rintro rfl; exact hnd.1 hj) x hx)
    have h := reach_acquires (rest := R t) (hA t) hfree' (by rw [hprog', if_neg hnd.1, hprog])
    refine ⟨_, hs.trans h, fun i => ?_, fun x j => ?_⟩
    · by_cases hit : i = t
      · subst hit
        simp
      · simp [hprog' i, hit]
    · by_cases hx : x ∈ A t
      · simp only [hx, if_true, Option.some.injEq, List.mem_cons]
        constructor
        · rintro rfl
          exact ⟨Or.inl rfl, hx⟩
        · rintro ⟨rfl | hj, hxj⟩
          · rfl
          · exact absurd hx (hdisj j t (by rintro rfl; exact hnd.1 hj) x hxj)
      · simp only [hx, if_false, hH, List.mem_cons]
        constructor
        · rintro ⟨hj, hxj⟩
          exact ⟨Or.inr hj, hxj⟩
        · rintro ⟨rfl | hj, hxj⟩
          · exact absurd hxj hx
          · exact ⟨hj, hxj⟩

end Run

/-! ## Graphs and the construction -/

/-- A finite graph: `n` vertices and an edge list. Loops and repeated edges are
allowed. -/
structure Graph where
  n : ℕ
  edges : List (Fin n × Fin n)

namespace Graph

variable (G : Graph)

/-- Two vertices are adjacent when an edge joins them. -/
def Adj (u w : Fin G.n) : Prop :=
  (u, w) ∈ G.edges ∨ (w, u) ∈ G.edges

instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- Edge `e` has `v` as an endpoint. -/
def Incident (e : Fin G.edges.length) (v : Fin G.n) : Prop :=
  (G.edges.get e).1 = v ∨ (G.edges.get e).2 = v

instance (e : Fin G.edges.length) (v : Fin G.n) : Decidable (G.Incident e v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- One vertex for each of `k` slots, pairwise distinct and pairwise nonadjacent. -/
def IndependentSet (k : ℕ) (f : Fin k → Fin G.n) : Prop :=
  Function.Injective f ∧ ∀ i j, i ≠ j → ¬G.Adj (f i) (f j)

/-- The graph has an independent set of size `k`. -/
def HasIndependentSet (k : ℕ) : Prop :=
  ∃ f : Fin k → Fin G.n, G.IndependentSet k f

instance (k : ℕ) : Decidable (G.HasIndependentSet k) := by
  unfold HasIndependentSet IndependentSet
  infer_instance

/-- The number of edges incident to `v`. A loop counts once. -/
def degree (v : Fin G.n) : ℕ :=
  ((List.finRange G.edges.length).filter fun e => decide (G.Incident e v)).length

/-- No edge is a loop. -/
def Loopless : Prop :=
  ∀ p ∈ G.edges, p.1 ≠ p.2

variable {G}

/-- An edge incident to two distinct vertices joins them. -/
theorem adj_of_incident {e : Fin G.edges.length} {u w : Fin G.n} (hu : G.Incident e u)
    (hw : G.Incident e w) (hne : u ≠ w) : G.Adj u w := by
  have hmem := List.get_mem G.edges e
  unfold Incident at hu hw
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · exact absurd (hu.symm.trans hw) hne
  · left
    rw [← hu, ← hw]
    exact hmem
  · right
    rw [← hu, ← hw]
    exact hmem
  · exact absurd (hu.symm.trans hw) hne

/-- Adjacent vertices share an incident edge. -/
theorem incident_of_adj {u w : Fin G.n} (h : G.Adj u w) :
    ∃ e, G.Incident e u ∧ G.Incident e w := by
  rcases h with h | h
  · obtain ⟨e, he⟩ := List.mem_iff_get.mp h
    exact ⟨e, Or.inl (by rw [he]), Or.inr (by rw [he])⟩
  · obtain ⟨e, he⟩ := List.mem_iff_get.mp h
    exact ⟨e, Or.inr (by rw [he]), Or.inl (by rw [he])⟩

end Graph

/-- The locks of the construction: a marker for each vertex, a lock for each edge, a
ring lock for each slot. -/
inductive Lock (n m k : ℕ)
  | marker (v : Fin n)
  | edge (e : Fin m)
  | ring (i : Fin k)
  deriving DecidableEq

namespace Lock

variable {n m k : ℕ}

/-- The locks as a sum of index types. -/
def equivSum : Lock n m k ≃ Fin n ⊕ Fin m ⊕ Fin k where
  toFun
    | marker v => .inl v
    | edge e => .inr (.inl e)
    | ring i => .inr (.inr i)
  invFun
    | .inl v => marker v
    | .inr (.inl e) => edge e
    | .inr (.inr i) => ring i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | e | i <;> rfl

instance : Fintype (Lock n m k) :=
  Fintype.ofEquiv _ equivSum.symm

/-- The lock order: markers, then edge locks, then ring locks. -/
def ord : Lock n m k → ℕ
  | marker v => v
  | edge e => n + e
  | ring i => n + m + i

/-- The lock is a marker or an edge lock. -/
def isGuard : Lock n m k → Bool
  | ring _ => false
  | _ => true

end Lock

/-- There are n + m + k locks. -/
theorem locks_card (n m k : ℕ) : Fintype.card (Lock n m k) = n + m + k := by
  rw [Fintype.card_congr Lock.equivSum]
  simp [add_assoc]

variable {G : Graph} {k : ℕ}

/-- The guards of `v`: its marker, then the locks of its incident edges in index order. -/
def guards (G : Graph) (k : ℕ) (v : Fin G.n) : List (Lock G.n G.edges.length k) :=
  .marker v :: ((List.finRange G.edges.length).filter fun e => decide (G.Incident e v)).map .edge

/-- The acquisitions of the block of slot `i` at vertex `v`. -/
def acq (G : Graph) (k : ℕ) [NeZero k] (i : Fin k) (v : Fin G.n) :
    List (Lock G.n G.edges.length k) :=
  guards G k v ++ [.ring i, .ring (i + 1)]

/-- Thread `i` runs one block for each vertex, in vertex order. -/
def scripts (G : Graph) (k : ℕ) [NeZero k] (i : Fin k) : List (Op (Lock G.n G.edges.length k)) :=
  ((List.finRange G.n).map (acq G k i)).flatMap block

/-- The only marker among the guards of `v` is the marker of `v`. -/
theorem marker_mem_guards {v w : Fin G.n} : Lock.marker w ∈ guards G k v ↔ w = v := by
  simp [guards]

/-- The edge locks among the guards of `v` are those of its incident edges. -/
theorem edge_mem_guards {v : Fin G.n} {e : Fin G.edges.length} :
    Lock.edge e ∈ guards G k v ↔ G.Incident e v := by
  simp [guards]

/-- No ring lock is a guard. -/
theorem ring_not_mem_guards {v : Fin G.n} {r : Fin k} : Lock.ring r ∉ guards G k v := by
  simp [guards]

private theorem guards_nodup (v : Fin G.n) : (guards G k v).Nodup := by
  rw [guards, List.nodup_cons]
  refine ⟨by simp, ((List.nodup_finRange _).filter _).map (fun _ _ h => Lock.edge.inj h)⟩

private theorem val_add_one [NeZero k] (i : Fin k) : (i + 1).val = (i.val + 1) % k := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem add_one_ne [NeZero k] (hk : 2 ≤ k) (i : Fin k) : i + 1 ≠ i := by
  intro h
  have h1 := congrArg Fin.val h
  rw [val_add_one] at h1
  by_cases hi : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hi] at h1
    omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at h1
    omega

/-- Iterated successor from `j` reaches the slot (j + t) mod k. -/
private theorem val_iterate_add_one [NeZero k] (j : Fin k) :
    ∀ t : ℕ, ((fun x : Fin k => x + 1)^[t] j).val = (j.val + t) % k
  | 0 => by simp [Nat.mod_eq_of_lt j.isLt]
  | t + 1 => by
    rw [Function.iterate_succ_apply', val_add_one, val_iterate_add_one j t, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Iterated successor from `j` reaches every slot. -/
private theorem exists_iterate_add_one [NeZero k] (j i : Fin k) :
    ∃ t : ℕ, (fun x : Fin k => x + 1)^[t] j = i := by
  refine ⟨i.val + k - j.val, Fin.ext ?_⟩
  rw [val_iterate_add_one, show j.val + (i.val + k - j.val) = i.val + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- For 2 ≤ k, a block takes each lock at most once. -/
theorem acq_nodup [NeZero k] (hk : 2 ≤ k) (i : Fin k) (v : Fin G.n) : (acq G k i v).Nodup := by
  rw [acq, List.nodup_append]
  refine ⟨guards_nodup v, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, Lock.ring.injEq]
    exact fun h => add_one_ne hk i h.symm
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact ring_not_mem_guards hx

/-- A block holds at most deg v + 3 locks: its nesting depth. -/
theorem acq_length [NeZero k] (i : Fin k) (v : Fin G.n) :
    (acq G k i v).length = G.degree v + 3 := by
  simp [acq, guards, Graph.degree]

private theorem ord_lt_of_mem_guards {v : Fin G.n} {x : Lock G.n G.edges.length k}
    (hx : x ∈ guards G k v) : x.ord < G.n + G.edges.length := by
  simp only [guards, List.mem_cons, List.mem_map, List.mem_filter] at hx
  rcases hx with rfl | ⟨e, -, rfl⟩
  · simp only [Lock.ord]
    omega
  · simp only [Lock.ord]
    omega

private theorem guards_pairwise (v : Fin G.n) :
    (guards G k v).Pairwise fun x y => x.ord < y.ord := by
  rw [guards, List.pairwise_cons]
  refine ⟨fun y hy => ?_, ?_⟩
  · simp only [List.mem_map, List.mem_filter] at hy
    obtain ⟨e, -, rfl⟩ := hy
    simp only [Lock.ord]
    omega
  · rw [List.pairwise_map]
    refine ((List.pairwise_lt_finRange _).filter _).imp fun {a b} h => ?_
    simp only [Lock.ord]
    exact Nat.add_lt_add_left h _

private theorem acq_pairwise [NeZero k] (i : Fin k) (v : Fin G.n) :
    (acq G k i v).Pairwise fun x y => x.isGuard = true → x.ord < y.ord := by
  rw [acq, List.pairwise_append]
  refine ⟨List.Pairwise.imp
    (S := fun (x y : Lock G.n G.edges.length k) => x.isGuard = true → x.ord < y.ord) (fun h _ => h)
    (guards_pairwise v), ?_, ?_⟩
  · simp [Lock.isGuard]
  · intro x hx y hy _
    have := ord_lt_of_mem_guards hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)

/-- In a block, a held guard is below the awaited lock in the lock order. -/
theorem acq_guard_lt [NeZero k] {i : Fin k} {v : Fin G.n} {a₁ a₂ : List (Lock G.n G.edges.length k)}
    {l x : Lock G.n G.edges.length k} (h : acq G k i v = a₁ ++ l :: a₂) (hx : x ∈ a₁)
    (hg : x.isGuard = true) : x.ord < l.ord := by
  have hp := acq_pairwise i v
  rw [h, List.pairwise_append] at hp
  exact hp.2.2 x hx l (by simp) hg

/-- In a block, a held ring lock is the own ring lock, and the thread waits for the next. -/
theorem acq_ring_split [NeZero k] {i r : Fin k} {v : Fin G.n}
    {a₁ a₂ : List (Lock G.n G.edges.length k)} {l : Lock G.n G.edges.length k}
    (h : acq G k i v = a₁ ++ l :: a₂) (hr : Lock.ring r ∈ a₁) :
    r = i ∧ l = .ring (i + 1) ∧ a₁ = guards G k v ++ [.ring i] := by
  rw [acq] at h
  rcases List.append_eq_append_iff.mp h.symm with ⟨a', hg, -⟩ | ⟨c', ha, hc⟩
  · exact absurd (hg ▸ List.mem_append_left _ hr) ring_not_mem_guards
  · subst ha
    match c', hc with
    | [], _ => exact absurd (by simpa using hr) ring_not_mem_guards
    | [y], hc =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl, -⟩ := hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Lock.ring.injEq] at hr
      rcases hr with hr | rfl
      · exact absurd hr ring_not_mem_guards
      · exact ⟨rfl, rfl, rfl⟩
    | y :: z :: c, hc => simp at hc

/-! ## Shape of the scripts -/

/-- The scripts release only held locks. -/
theorem scripts_wf [NeZero k] (hk : 2 ≤ k) : WF (scripts G k) :=
  (wf_iff _).mpr fun i => along_blocks ∅ _ fun A hA => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hA
    exact acq_nodup hk i v

/-- The scripts end with no lock held. -/
theorem scripts_balanced [NeZero k] : Balanced (scripts G k) :=
  fun _ => held_blocks _

/-- The scripts release in reverse order of acquisition. -/
theorem scripts_nested [NeZero k] : Nested (scripts G k) :=
  fun _ => stackOk_blocks _ []

/-- The scripts never acquire a held lock. -/
theorem scripts_noReacquire [NeZero k] (hk : 2 ≤ k) : NoReacquire (scripts G k) := by
  intro i u l r h
  obtain ⟨A, hA, a₁, a₂, rfl, hheld⟩ := blocks_split h
  obtain ⟨v, -, hv⟩ := List.mem_map.mp hA
  have hnd := acq_nodup (G := G) hk i v
  rw [hv] at hnd
  rw [hheld, List.mem_toFinset]
  exact fun hl => List.disjoint_of_nodup_append hnd hl (by simp)

/-! ## Size -/

private theorem length_filter_eq_sum {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = (l.map fun a => if p a then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← length_filter_eq_sum p l]
    cases h : p a <;> simp [Nat.add_comm]

/-- The length of each script: ∑ᵥ 2 (deg v + 3). -/
theorem script_length [NeZero k] (i : Fin k) :
    (scripts G k i).length = ∑ v : Fin G.n, 2 * (G.degree v + 3) := by
  rw [scripts, List.length_flatMap, Fin.sum_univ_def, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, block, List.length_append, List.length_map,
    List.length_reverse, acq_length]
  omega

/-- Without loops, the degrees sum to twice the edge count. -/
theorem sum_degree (hG : G.Loopless) : ∑ v : Fin G.n, G.degree v = 2 * G.edges.length := by
  have hdeg : ∀ v, G.degree v = ∑ e : Fin G.edges.length, if G.Incident e v then 1 else 0 :=
    fun v => by
      rw [Graph.degree, length_filter_eq_sum, Fin.sum_univ_def]
      simp
  simp only [hdeg]
  rw [Finset.sum_comm]
  have hpair : ∀ e : Fin G.edges.length,
      (∑ v : Fin G.n, if G.Incident e v then 1 else 0) = 2 := fun e => by
    rw [Finset.sum_boole]
    have hne : (G.edges.get e).1 ≠ (G.edges.get e).2 := hG _ (List.get_mem _ _)
    have : (Finset.univ.filter fun v => G.Incident e v) =
        {(G.edges.get e).1, (G.edges.get e).2} := by
      ext v
      simp only [Graph.Incident, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
    rw [this, Finset.card_pair hne]
    rfl
  simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Without loops, the total script length is k (6n + 4m). -/
theorem total_length [NeZero k] (hG : G.Loopless) :
    ∑ i : Fin k, (scripts G k i).length = k * (6 * G.n + 4 * G.edges.length) := by
  simp only [script_length, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  congr 1
  have hsum := sum_degree hG
  have h2 : ∀ v : Fin G.n, 2 * (G.degree v + 3) = 2 * G.degree v + 6 := fun v => by omega
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-! ## The reduction -/

section Correctness

variable [NeZero k]

/-- At a tracked state, a thread at an acquire holds exactly the locks taken before it in
one block. -/
theorem position {s : State (Lock G.n G.edges.length k) (Fin k)} (hs : Tracks (scripts G k) s)
    {i : Fin k} {l : Lock G.n G.edges.length k} {r : List (Op _)}
    (hi : s.program i = .acquire l :: r) :
    ∃ v a₁ a₂, acq G k i v = a₁ ++ l :: a₂ ∧ ∀ x, s.holder x = some i ↔ x ∈ a₁ := by
  obtain ⟨u, hP, hH⟩ := hs i
  rw [hi] at hP
  obtain ⟨A, hA, a₁, a₂, hAeq, hheld⟩ := blocks_split (As := (List.finRange G.n).map (acq G k i)) hP
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hA
  exact ⟨v, a₁, a₂, hAeq, fun x => by rw [hH, hheld, List.mem_toFinset]⟩

/-- Thread `j` holds the guards of a vertex and its own ring lock, and waits for the next
ring lock. -/
def RingWait (s : State (Lock G.n G.edges.length k) (Fin k)) (j : Fin k) : Prop :=
  ∃ v r, s.program j = .acquire (.ring (j + 1)) :: r ∧ ∀ x ∈ guards G k v, s.holder x = some j

/-- The order of the lock that a thread awaits, or zero. -/
def awaitedOrd (s : State (Lock G.n G.edges.length k) (Fin k)) (i : Fin k) : ℕ :=
  match s.program i with
  | .acquire l :: _ => l.ord
  | _ => 0

/-- Reverse direction: every reachable stuck state gives an independent set of size
`k`. -/
theorem stuck_gives_independentSet (hk : 2 ≤ k) {s : State (Lock G.n G.edges.length k) (Fin k)}
    (hreach : system.Reach (root (scripts G k)) s) (hstuck : Stuck system Final s) :
    G.HasIndependentSet k := by
  have hs := tracks_of_reach hreach
  have hwait : ∀ i, s.program i ≠ [] → ∃ l r j, s.program i = .acquire l :: r ∧
      s.holder l = some j ∧ s.program j ≠ [] := by
    intro i hi
    obtain ⟨j, l, r, hprog, hl⟩ := hs.waits (scripts_wf hk) hstuck.1 hi
    exact ⟨l, r, j, hprog, hl, fun hj => hs.not_holder_of_finished scripts_balanced hj l hl⟩
  -- A thread that holds a ring lock holds its own and waits for the next.
  have ring_rw : ∀ j r, s.program j ≠ [] → s.holder (.ring r) = some j →
      r = j ∧ RingWait s j := by
    intro j r hj hr
    obtain ⟨l, rest, -, hprog, -, -⟩ := hwait j hj
    obtain ⟨v, a₁, a₂, hacq, hH⟩ := position hs hprog
    obtain ⟨rfl, rfl, rfl⟩ := acq_ring_split hacq ((hH _).mp hr)
    exact ⟨rfl, v, rest, hprog, fun x hx => (hH x).mpr (List.mem_append_left _ hx)⟩
  have step : ∀ j, RingWait s j → RingWait s (j + 1) := by
    rintro j ⟨v, r, hprog, -⟩
    obtain ⟨l, r', j', hprog', hl, hj'⟩ := hwait j (by simp [hprog])
    rw [hprog, List.cons.injEq, Op.acquire.injEq] at hprog'
    obtain ⟨rfl, -⟩ := hprog'
    obtain ⟨rfl, h⟩ := ring_rw j' (j + 1) hj' hl
    exact h
  -- The thread whose awaited lock is greatest waits for a ring lock.
  have base : ∃ j, RingWait s j := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, s.program i ≠ [] := by
      by_contra h
      exact hstuck.2 fun i => by simpa using (not_exists.mp h) i
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun i => s.program i ≠ []) (awaitedOrd s) ⟨i₀, by simp [hi₀]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
    obtain ⟨l, r, j, hprog, hl, hj⟩ := hwait i hi
    obtain ⟨l', r', -, hprog', -, -⟩ := hwait j hj
    obtain ⟨v, a₁, a₂, hacq, hH⟩ := position hs hprog'
    cases hg : l.isGuard
    · obtain ⟨r0, rfl⟩ : ∃ r0, l = .ring r0 := by
        cases l with
        | ring r0 => exact ⟨r0, rfl⟩
        | _ => simp [Lock.isGuard] at hg
      exact ⟨j, (ring_rw j r0 hj hl).2⟩
    · have hlt := acq_guard_lt hacq ((hH l).mp hl) hg
      have hle := hmax j hj
      simp only [awaitedOrd, hprog, hprog'] at hle
      omega
  obtain ⟨j₀, hj₀⟩ := base
  have hall : ∀ t : ℕ, RingWait s ((fun x : Fin k => x + 1)^[t] j₀) := by
    intro t
    induction t with
    | zero => exact hj₀
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  have hRW : ∀ j, RingWait s j := fun j => by
    obtain ⟨t, rfl⟩ := exists_iterate_add_one j₀ j
    exact hall t
  choose f r _ hguard using hRW
  refine ⟨f, fun a b hab => ?_, fun a b hab hadj => ?_⟩
  · have ha := hguard a (.marker (f a)) (marker_mem_guards.mpr rfl)
    have hb := hguard b (.marker (f a)) (marker_mem_guards.mpr hab)
    exact Option.some.inj (ha.symm.trans hb)
  · obtain ⟨e, hea, heb⟩ := Graph.incident_of_adj hadj
    have ha := hguard a (.edge e) (edge_mem_guards.mpr hea)
    have hb := hguard b (.edge e) (edge_mem_guards.mpr heb)
    exact hab (Option.some.inj (ha.symm.trans hb))

/-- Forward direction: an independent set of size `k` gives a reachable stuck state in
which each thread `i` waits for thread `i + 1`. -/
theorem independentSet_gives_stuck (hk : 2 ≤ k) {f : Fin k → Fin G.n}
    (hf : G.IndependentSet k f) :
    ∃ s, system.Reach (root (scripts G k)) s ∧ Stuck system Final s ∧
      ∀ i, WaitsFor s i (i + 1) := by
  have hmem : ∀ i, acq G k i (f i) ∈ (List.finRange G.n).map (acq G k i) :=
    fun i => List.mem_map.mpr ⟨f i, List.mem_finRange _, rfl⟩
  choose pre post hsplit using fun i => List.append_of_mem (hmem i)
  have hpre : ∀ i, ∀ B ∈ pre i, B.Nodup := fun i B hB => by
    have : B ∈ (List.finRange G.n).map (acq G k i) := by
      rw [hsplit i]
      simp [hB]
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp this
    exact acq_nodup hk i v
  have h1 := reach_prefixes (P := scripts G k) (Q := fun i => block (acq G k i (f i)) ++ (post i).flatMap block)
    hpre (fun i => by simp [scripts, hsplit i]) (List.finRange k)
  have hdisj : ∀ i j : Fin k, i ≠ j → ∀ x ∈ guards G k (f i) ++ [.ring i],
      x ∉ guards G k (f j) ++ [.ring j] := by
    intro i j hij x hxi hxj
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
    cases x with
    | marker w =>
      simp only [marker_mem_guards, reduceCtorEq, or_false] at hxi hxj
      exact hij (hf.1 (hxi.symm.trans hxj))
    | edge e =>
      simp only [edge_mem_guards, reduceCtorEq, or_false] at hxi hxj
      exact hf.2 i j hij (Graph.adj_of_incident hxi hxj fun h => hij (hf.1 h))
    | ring r =>
      simp only [ring_not_mem_guards, Lock.ring.injEq, false_or] at hxi hxj
      exact hij (hxi.symm.trans hxj)
  obtain ⟨s, hs, hprog, hH⟩ := reach_acquire_all
    (s₀ := ⟨fun i => if i ∈ List.finRange k then
      block (acq G k i (f i)) ++ (post i).flatMap block else scripts G k i, fun _ => none⟩)
    (A := fun i => guards G k (f i) ++ [.ring i])
    (R := fun i => .acquire (.ring (i + 1)) ::
      ((acq G k i (f i)).reverse.map .release ++ (post i).flatMap block))
    (fun i => (List.nodup_append.mpr ⟨guards_nodup _, List.nodup_singleton _,
      fun x hx y hy hxy => by
        simp only [List.mem_singleton] at hy
        subst hy hxy
        exact ring_not_mem_guards hx⟩))
    hdisj (fun _ => rfl) (fun i => by simp [block, acq]) (List.finRange k)
    (List.nodup_finRange k)
  simp only [List.mem_finRange, if_true] at hprog hH
  have hwait : ∀ i, WaitsFor s i (i + 1) :=
    fun i => ⟨_, _, hprog i, (hH _ _).mpr (by simp)⟩
  refine ⟨s, h1.trans hs, ⟨?_, fun hfin => ?_⟩, hwait⟩
  · rw [terminal_iff]
    intro i
    refine Option.eq_none_iff_forall_ne_some.mpr fun t ht => ?_
    rcases fire_eq_some_iff.mp ht with ⟨l, rest, hp, hfree, -⟩ | ⟨l, rest, hp, -, -⟩
    · rw [hprog i, List.cons.injEq, Op.acquire.injEq] at hp
      rw [← hp.1, (hH (.ring (i + 1)) (i + 1)).mpr (by simp)] at hfree
      cases hfree
    · rw [hprog i] at hp
      cases hp
  · have := hfin 0
    rw [hprog 0] at this
    cases this

/-- The reduction is correct: for 2 ≤ k, the scripts reach a stuck state exactly when the
graph has an independent set of size `k`. -/
theorem stuck_reachable_iff_independentSet (hk : 2 ≤ k) :
    system.closure (Stuck system Final) (root (scripts G k)) ↔ G.HasIndependentSet k := by
  constructor
  · rintro ⟨s, hs, hstuck⟩
    exact stuck_gives_independentSet hk hs hstuck
  · rintro ⟨f, hf⟩
    obtain ⟨s, hs, hstuck, -⟩ := independentSet_gives_stuck hk hf
    exact ⟨s, hs, hstuck⟩

/-- The scripts are deadlock free exactly when the graph has no independent set of size
`k`. -/
theorem deadlockFree_iff_no_independentSet (hk : 2 ≤ k) :
    DeadlockFree system Final (root (scripts G k)) ↔ ¬G.HasIndependentSet k := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_reachable_iff_independentSet hk]

end Correctness

end Minerva.Process.Deadlock.Reduction

/-- info: 'Minerva.Process.Deadlock.Reduction.foldl_acquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.foldl_acquire

/-- info: 'Minerva.Process.Deadlock.Reduction.foldl_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.foldl_release

/-- info: 'Minerva.Process.Deadlock.Reduction.foldl_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.foldl_block

/-- info: 'Minerva.Process.Deadlock.Reduction.held_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.held_blocks

/-- info: 'Minerva.Process.Deadlock.Reduction.along_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.along_append

/-- info: 'Minerva.Process.Deadlock.Reduction.stackOk_blocks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.stackOk_blocks

/-- info: 'Minerva.Process.Deadlock.Reduction.block_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.block_split

/-- info: 'Minerva.Process.Deadlock.Reduction.blocks_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.blocks_split

/-- info: 'Minerva.Process.Deadlock.Reduction.reach_acquires' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.reach_acquires

/-- info: 'Minerva.Process.Deadlock.Reduction.reach_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.reach_releases

/-- info: 'Minerva.Process.Deadlock.Reduction.reach_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.reach_block

/-- info: 'Minerva.Process.Deadlock.Reduction.reach_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.reach_blocks

/-- info: 'Minerva.Process.Deadlock.Reduction.reach_prefixes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.reach_prefixes

/-- info: 'Minerva.Process.Deadlock.Reduction.reach_acquire_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.reach_acquire_all

/-- info: 'Minerva.Process.Deadlock.Reduction.Graph.adj_of_incident' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.Graph.adj_of_incident

/-- info: 'Minerva.Process.Deadlock.Reduction.Graph.incident_of_adj' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.Graph.incident_of_adj

/-- info: 'Minerva.Process.Deadlock.Reduction.locks_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.locks_card

/-- info: 'Minerva.Process.Deadlock.Reduction.marker_mem_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.marker_mem_guards

/-- info: 'Minerva.Process.Deadlock.Reduction.edge_mem_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.edge_mem_guards

/-- info: 'Minerva.Process.Deadlock.Reduction.ring_not_mem_guards' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.ring_not_mem_guards

/-- info: 'Minerva.Process.Deadlock.Reduction.acq_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.acq_nodup

/-- info: 'Minerva.Process.Deadlock.Reduction.acq_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.acq_length

/-- info: 'Minerva.Process.Deadlock.Reduction.acq_guard_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.acq_guard_lt

/-- info: 'Minerva.Process.Deadlock.Reduction.acq_ring_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.acq_ring_split

/-- info: 'Minerva.Process.Deadlock.Reduction.scripts_wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.scripts_wf

/-- info: 'Minerva.Process.Deadlock.Reduction.scripts_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.scripts_balanced

/-- info: 'Minerva.Process.Deadlock.Reduction.scripts_nested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.scripts_nested

/-- info: 'Minerva.Process.Deadlock.Reduction.scripts_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.scripts_noReacquire

/-- info: 'Minerva.Process.Deadlock.Reduction.script_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.script_length

/-- info: 'Minerva.Process.Deadlock.Reduction.sum_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.sum_degree

/-- info: 'Minerva.Process.Deadlock.Reduction.total_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.total_length

/-- info: 'Minerva.Process.Deadlock.Reduction.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.position

/-- info: 'Minerva.Process.Deadlock.Reduction.stuck_gives_independentSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.stuck_gives_independentSet

/-- info: 'Minerva.Process.Deadlock.Reduction.independentSet_gives_stuck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.independentSet_gives_stuck

/-- info: 'Minerva.Process.Deadlock.Reduction.stuck_reachable_iff_independentSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.stuck_reachable_iff_independentSet

/-- info: 'Minerva.Process.Deadlock.Reduction.deadlockFree_iff_no_independentSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Reduction.deadlockFree_iff_no_independentSet
