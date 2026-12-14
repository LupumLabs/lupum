import Minerva.Process.Deadlock.Reduction
import Minerva.Process.Deadlock.Splice

/-!
# Guarded concatenation: one word for a whole lock program

## The question

Does a bound on the number of distinct words bound the behaviour of a lock program?
Threads that run one literal word start at the same position with no private data.
Can copies of one word still play the threads of an arbitrary program?

## What the module owns

* `block P i`: the word of role `i` between an acquire and a release of its guard
  `inr i`. The source locks are `inl`. `word P order`: the blocks in the given
  order. `copies Θ P order`: every thread of `Θ` runs that one word.
* `cut_word`: a position of the word is a block boundary or lies inside one block.
  `held_word`, `held_inside`: under `Balanced`, the held set is empty at a boundary
  and is the guard with the held set of the source prefix inside a block.
* `wf_copies`, `balanced_copies`, `noReacquire_copies`: the static predicates.
  `word_length`: the word has two operations more than the source for each role.
  `nested_copies`: the word of `Nested`, `Balanced` words with no re-acquire is
  `Nested`. The stack after a word (`stackAfter`) is empty for such a word.
* `reach_staged`: the threads reach distinct blocks by legal moves. Roles are staged
  from the last block to the first; a thread on its way passes only guards of
  earlier blocks. A word with a re-acquire stops the way at a wait-for cycle of
  length one, which is a stuck state of the copies as well.
* `stuck_copies_of_roles`: if the program of the roles `r k`, one thread each, reaches
  a stuck state, so do the copies, for injective `r` into the order and an injective
  choice `c` of threads.
* `roles_of_stuck_copies`: a stuck state of the copies has a wait-for cycle. Each of
  its threads is inside a block at an acquire of a source lock and holds the guard,
  so the blocks are distinct. `Splice.reach_window` pulls the current blocks back to
  a reachable state of `P` with the same cycle.
* `stuck_copies_iff` (packet Theorem G): for `WF` and `Balanced` `P` and an order
  that lists every role once, the copies over `Θ` reach a stuck state iff some
  projection of `P` to at most `card Θ` roles does.
  `stuck_copies_iff_of_card_le`: with at least as many threads as roles, iff `P`
  does. `stuck_copies_iff_of_min_le`: min (roles, locks) threads suffice.

## Non-claims

The theorem is about stuck reachability from the all-free root. It does not carry
schedules, endpoints or the set of completed runs. The lock type grows by one guard
for each role: the construction trades distinct words for locks and is no reduction
at a fixed lock count. No FPT, W[1] or NP statement is made here; the composition
with the supersequence reduction is in `OneWord`. `NoReacquire` is not a premise:
the packet assumes it, and the staging lemma shows that it is not needed. Both
`WF` and `Balanced` stay. `Balanced` is needed for `WF` roles
(`GuardedExamples.unbalanced_needed`). `WF` is not needed for the equivalence itself:
`IllFormed.stuck_copies_iff` drops it, because a program that is not `WF` always
reaches a stuck state. `stuck_copies_iff` needs the order to list every role
once; the two directions need less (`stuck_copies_of_roles`, `roles_of_stuck_copies`).
These are model theorems over the script semantics of `Locks`. They make no claim
about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The report, 9 November 2026, Theorem G (guarded concatenation, exact
population), with its staging and current-block arguments. The statement without
`NoReacquire` and the window form of the reverse direction are deductions over our
semantics, not quotations.
-/

namespace Minerva.Process.Deadlock.Guarded

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Splice

variable {L ι κ Θ : Type*}

/-- The block of role `i`: its word, over the `inl` locks, under its guard `inr i`. -/
def block (P : ι → List (Op L)) (i : ι) : List (Op (L ⊕ ι)) :=
  .acquire (.inr i) :: (P i).map (Op.map .inl) ++ [.release (.inr i)]

/-- The guarded word: the blocks in the given order. -/
def word (P : ι → List (Op L)) (order : List ι) : List (Op (L ⊕ ι)) :=
  order.flatMap (block P)

/-- Every thread runs the guarded word. -/
def copies (Θ : Type*) (P : ι → List (Op L)) (order : List ι) : Θ → List (Op (L ⊕ ι)) :=
  fun _ => word P order

/-! ## The shape of the word -/

theorem word_nil (P : ι → List (Op L)) : word P [] = [] := rfl

theorem word_cons (P : ι → List (Op L)) (i : ι) (order : List ι) :
    word P (i :: order) = block P i ++ word P order := by
  simp [word]

theorem word_append (P : ι → List (Op L)) (pre post : List ι) :
    word P (pre ++ post) = word P pre ++ word P post := by
  simp [word]

/-- The word has two operations more than the source for each role. -/
theorem word_length (P : ι → List (Op L)) (order : List ι) :
    (word P order).length = (order.map fun i => (P i).length + 2).sum := by
  induction order with
  | nil => rfl
  | cons i order ih =>
    rw [word_cons, List.length_append, ih]
    simp [block]

/-- A position of the word is a block boundary or lies inside one block. -/
theorem cut_word (P : ι → List (Op L)) :
    ∀ (order : List ι) (x y : List (Op (L ⊕ ι))), word P order = x ++ y →
      (∃ pre post, order = pre ++ post ∧ x = word P pre ∧ y = word P post) ∨
        ∃ pre i post w v, order = pre ++ i :: post ∧ P i = w ++ v ∧
          x = word P pre ++ .acquire (.inr i) :: w.map (Op.map .inl) ∧
          y = v.map (Op.map .inl) ++ .release (.inr i) :: word P post
  | [], x, y, h => by
    rw [word_nil, eq_comm, List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨[], [], rfl, rfl, rfl⟩
  | i :: order, x, y, h => by
    rw [word_cons, List.append_eq_append_iff] at h
    rcases h with ⟨a', rfl, hy⟩ | ⟨c', hb, rfl⟩
    · -- The cut is after the first block.
      rcases cut_word P order a' y hy with ⟨pre, post, rfl, rfl, rfl⟩ |
        ⟨pre, j, post, w, v, rfl, hP, rfl, rfl⟩
      · exact .inl ⟨i :: pre, post, rfl, by rw [word_cons], rfl⟩
      · exact .inr ⟨i :: pre, j, post, w, v, rfl, hP, by rw [word_cons, List.append_assoc],
          rfl⟩
    · -- The cut is in the first block.
      cases x with
      | nil =>
        rw [List.nil_append] at hb
        subst hb
        exact .inl ⟨[], i :: order, rfl, rfl, by rw [word_cons]⟩
      | cons op x =>
        rw [block, List.cons_append, List.cons_append, List.cons.injEq,
          List.append_eq_append_iff] at hb
        obtain ⟨rfl, hb⟩ := hb
        rcases hb with ⟨a'', rfl, hrel⟩ | ⟨c'', hmap, rfl⟩
        · cases a'' with
          | nil =>
            rw [List.nil_append] at hrel
            subst hrel
            exact .inr ⟨[], i, order, P i, [], rfl, by simp, by simp [word_nil], by simp⟩
          | cons op' a'' =>
            rw [List.cons_append, List.cons.injEq, eq_comm (a := []),
              List.append_eq_nil_iff] at hrel
            obtain ⟨rfl, rfl, rfl⟩ := hrel
            exact .inl ⟨[i], order, rfl, by simp [word_cons, word_nil, block], by simp⟩
        · obtain ⟨w, v, hP, rfl, rfl⟩ := List.map_eq_append_iff.mp hmap
          exact .inr ⟨[], i, order, w, v, rfl, hP, by simp [word_nil], by simp⟩

/-! ## Held sets along the word -/

section Held

variable [DecidableEq L] [DecidableEq ι]

/-- Inside a block: the guard stays and the source locks follow the source word. -/
theorem foldl_inside (i : ι) :
    ∀ (w : List (Op L)) (H : Finset L),
      (w.map (Op.map (Sum.inl : L → L ⊕ ι))).foldl record
          (insert (Sum.inr i) (H.image Sum.inl)) =
        insert (Sum.inr i) ((w.foldl record H).image Sum.inl)
  | [], _ => rfl
  | op :: w, H => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← foldl_inside i w (record H op)]
    congr 1
    cases op with
    | acquire a =>
      simp [Op.map, record, Finset.image_insert, Finset.insert_comm (Sum.inl a) (Sum.inr i)]
    | release a =>
      simp [Op.map, record, Finset.image_erase Sum.inl_injective,
        Finset.erase_insert_of_ne]

/-- A block of a balanced word returns every lock. -/
theorem foldl_block {P : ι → List (Op L)} (bal : Balanced P) (i : ι) :
    (block P i).foldl record ∅ = ∅ := by
  have h : ((P i).map (Op.map Sum.inl)).foldl record ({Sum.inr i} : Finset (L ⊕ ι)) =
      {Sum.inr i} := by
    have h := foldl_inside i (P i) ∅
    have hb : (P i).foldl record ∅ = ∅ := bal i
    rw [hb] at h
    simpa using h
  simp [block, List.foldl_append, record, h]

/-- At a block boundary no lock is held. -/
theorem held_word {P : ι → List (Op L)} (bal : Balanced P) :
    ∀ pre : List ι, held (word P pre) = ∅
  | [] => rfl
  | i :: pre => by
    rw [word_cons, held_cat]
    have h : held (block P i) = ∅ := foldl_block bal i
    rw [h]
    exact held_word bal pre

/-- Inside a block the thread holds the guard and the held set of the source prefix. -/
theorem held_inside {P : ι → List (Op L)} (bal : Balanced P) (pre : List ι) (i : ι)
    (w : List (Op L)) :
    held (word P pre ++ .acquire (.inr i) :: w.map (Op.map .inl)) =
      insert (.inr i) ((held w).image .inl) := by
  rw [held_cat, held_word bal, List.foldl_cons]
  have h := foldl_inside i w ∅
  rw [Finset.image_empty] at h
  simpa [record, held] using h

/-- The locks that a prefix of blocks acquires: source locks and the guards of its
blocks. -/
theorem mem_alph_word {P : ι → List (Op L)} :
    ∀ {pre : List ι} {m : L ⊕ ι}, m ∈ alph (word P pre) →
      (∃ a, m = .inl a) ∨ ∃ j ∈ pre, m = .inr j
  | [], _, h => by simp [word_nil, alph] at h
  | i :: pre, m, h => by
    rw [word_cons, alph_append, Finset.mem_union] at h
    rcases h with h | h
    · rw [block, List.cons_append, alph, Finset.mem_insert, alph_append,
        Finset.mem_union] at h
      rcases h with rfl | h | h
      · exact .inr ⟨i, List.mem_cons_self, rfl⟩
      · obtain ⟨a, rfl⟩ := exists_of_mem_alph_map h
        exact .inl ⟨a, rfl⟩
      · simp [alph] at h
    · rcases mem_alph_word h with h | ⟨j, hj, rfl⟩
      · exact .inl h
      · exact .inr ⟨j, List.mem_cons_of_mem _ hj, rfl⟩

/-! ## The static predicates -/

/-- Each release of the word is of a held lock. -/
theorem word_release_mem {P : ι → List (Op L)} (wf : WF P) (bal : Balanced P)
    (order : List ι) (u : List (Op (L ⊕ ι))) (l : L ⊕ ι) (v : List (Op (L ⊕ ι)))
    (h : word P order = u ++ .release l :: v) : l ∈ held u := by
  rcases cut_word P order u _ h with ⟨pre, post, -, -, hy⟩ |
    ⟨pre, i, post, w, v', -, hP, rfl, hy⟩
  · cases post with
    | nil => simp [word_nil] at hy
    | cons j post => simp [word_cons, block] at hy
  · rw [held_inside bal]
    cases v' with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.cons.injEq, Op.release.injEq] at hy
      simp [hy.1]
    | cons op v' =>
      cases op with
      | acquire a => simp [Op.map] at hy
      | release a =>
        simp only [List.map_cons, Op.map, List.cons_append, List.cons.injEq,
          Op.release.injEq] at hy
        rw [hy.1]
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (wf i w a v' hP))

/-- No acquire of the word is of a held lock, when no source word has one. -/
theorem word_acquire_notMem {P : ι → List (Op L)} (nr : Reduction.NoReacquire P)
    (bal : Balanced P) (order : List ι) (u : List (Op (L ⊕ ι))) (l : L ⊕ ι)
    (v : List (Op (L ⊕ ι))) (h : word P order = u ++ .acquire l :: v) : l ∉ held u := by
  rcases cut_word P order u _ h with ⟨pre, post, -, rfl, -⟩ |
    ⟨pre, i, post, w, v', -, hP, rfl, hy⟩
  · simp [held_word bal]
  · rw [held_inside bal]
    cases v' with
    | nil => simp at hy
    | cons op v' =>
      cases op with
      | release a => simp [Op.map] at hy
      | acquire a =>
        simp only [List.map_cons, Op.map, List.cons_append, List.cons.injEq,
          Op.acquire.injEq] at hy
        rw [hy.1]
        simpa using nr i w a v' hP

theorem wf_copies {P : ι → List (Op L)} (wf : WF P) (bal : Balanced P) (order : List ι) :
    WF (copies Θ P order) :=
  fun _ u l v h => word_release_mem wf bal order u l v h

theorem balanced_copies {P : ι → List (Op L)} (bal : Balanced P) (order : List ι) :
    Balanced (copies Θ P order) :=
  fun _ => held_word bal order

theorem noReacquire_copies {P : ι → List (Op L)} (nr : Reduction.NoReacquire P)
    (bal : Balanced P) (order : List ι) : Reduction.NoReacquire (copies Θ P order) :=
  fun _ u l v h => word_acquire_notMem nr bal order u l v h

end Held

/-! ## Nesting -/

/-- The stack of held locks after a word, from the stack `st`. -/
def stackAfter : List L → List (Op L) → List L
  | st, [] => st
  | st, .acquire l :: r => stackAfter (l :: st) r
  | st, .release _ :: r => stackAfter st.tail r

theorem stackOk_append :
    ∀ (u v : List (Op L)) (st : List L),
      Reduction.StackOk st (u ++ v) ↔
        Reduction.StackOk st u ∧ Reduction.StackOk (stackAfter st u) v
  | [], v, st => by simp [Reduction.StackOk, stackAfter]
  | .acquire l :: u, v, st => by
    simpa [Reduction.StackOk, stackAfter] using stackOk_append u v (l :: st)
  | .release l :: u, v, st => by
    simp only [List.cons_append, Reduction.StackOk, stackAfter, and_assoc]
    rw [stackOk_append u v st.tail]

theorem stackAfter_append :
    ∀ (u v : List (Op L)) (st : List L),
      stackAfter st (u ++ v) = stackAfter (stackAfter st u) v
  | [], _, _ => rfl
  | .acquire l :: u, v, st => stackAfter_append u v (l :: st)
  | .release _ :: u, v, st => stackAfter_append u v st.tail

/-- A nested word runs over any stack below its own and leaves that stack below. -/
theorem stackOk_below (t : List L) :
    ∀ (w : List (Op L)) (st : List L), Reduction.StackOk st w →
      Reduction.StackOk (st ++ t) w ∧ stackAfter (st ++ t) w = stackAfter st w ++ t
  | [], _, _ => ⟨trivial, rfl⟩
  | .acquire l :: w, st, h => stackOk_below t w (l :: st) h
  | .release l :: w, st, h => by
    obtain ⟨hhead, hrest⟩ := h
    cases st with
    | nil => simp at hhead
    | cons a st =>
      have ih := stackOk_below t w st hrest
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact ⟨⟨by simp [hhead], ih.1⟩, ih.2⟩

/-- A nested word stays nested under a map of the locks. -/
theorem stackOk_map {M : Type*} (e : L → M) :
    ∀ (w : List (Op L)) (st : List L), Reduction.StackOk st w →
      Reduction.StackOk (st.map e) (w.map (Op.map e)) ∧
        stackAfter (st.map e) (w.map (Op.map e)) = (stackAfter st w).map e
  | [], _, _ => ⟨trivial, rfl⟩
  | .acquire l :: w, st, h => stackOk_map e w (l :: st) h
  | .release l :: w, st, h => by
    obtain ⟨hhead, hrest⟩ := h
    have ih := stackOk_map e w st.tail hrest
    rw [List.map_tail] at ih
    exact ⟨⟨by simp [hhead], ih.1⟩, ih.2⟩

/-- Along a nested word with no re-acquire, the stack lists the held set once. -/
theorem stackAfter_held [DecidableEq L] (w : List (Op L)) :
    Reduction.StackOk [] w → (∀ u l v, w = u ++ .acquire l :: v → l ∉ held u) →
      (stackAfter [] w).Nodup ∧ (stackAfter [] w).toFinset = held w := by
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ => ⟨List.nodup_nil, rfl⟩
  | append_singleton w op ih =>
    intro hst hnr
    obtain ⟨hw, hop⟩ := (stackOk_append w [op] []).mp hst
    obtain ⟨hnd, hset⟩ := ih hw fun u l v hu => hnr u l (v ++ [op]) (by rw [hu]; simp)
    rw [stackAfter_append, held_append]
    cases op with
    | acquire l =>
      have hl : l ∉ stackAfter [] w := fun hmem =>
        hnr w l [] rfl (hset ▸ List.mem_toFinset.mpr hmem)
      exact ⟨List.nodup_cons.mpr ⟨hl, hnd⟩, by simp [stackAfter, record, hset]⟩
    | release l =>
      obtain ⟨hhead, -⟩ := hop
      cases hS : stackAfter [] w with
      | nil => simp [hS] at hhead
      | cons a S =>
        rw [hS] at hhead hnd hset
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
        refine ⟨hnd', ?_⟩
        simp only [stackAfter, List.tail_cons, record, ← hset, List.toFinset_cons]
        rw [Finset.erase_insert (fun h => ha (List.mem_toFinset.mp h))]

/-- The guarded word of `Nested`, `Balanced` words with no re-acquire is `Nested`. -/
theorem nested_copies [DecidableEq L] {P : ι → List (Op L)} (hn : Reduction.Nested P)
    (bal : Balanced P) (nr : Reduction.NoReacquire P) (order : List ι) :
    Reduction.Nested (copies Θ P order) := by
  have hblock : ∀ i, Reduction.StackOk [] (block P i) ∧ stackAfter [] (block P i) = [] := by
    intro i
    have hempty : stackAfter [] (P i) = [] := by
      have h := (stackAfter_held (P i) (hn i) (nr i)).2
      rw [bal i] at h
      exact (List.toFinset_eq_empty_iff _).mp h
    obtain ⟨hmap, hafter⟩ := stackOk_map (Sum.inl : L → L ⊕ ι) (P i) [] (hn i)
    rw [hempty] at hafter
    obtain ⟨hbelow, hafter'⟩ := stackOk_below [Sum.inr i] _ _ hmap
    rw [hafter] at hafter'
    have hstack : stackAfter [Sum.inr i] ((P i).map (Op.map Sum.inl)) = [Sum.inr i] := hafter'
    refine ⟨(stackOk_append _ _ _).mpr ⟨hbelow, ?_⟩, ?_⟩
    · show Reduction.StackOk (stackAfter [Sum.inr i] ((P i).map (Op.map Sum.inl))) _
      rw [hstack]
      exact ⟨rfl, trivial⟩
    · rw [block, List.cons_append]
      show stackAfter [Sum.inr i] _ = []
      rw [stackAfter_append, hstack]
      rfl
  have hword : ∀ pre : List ι,
      Reduction.StackOk [] (word P pre) ∧ stackAfter [] (word P pre) = [] := by
    intro pre
    induction pre with
    | nil => exact ⟨trivial, rfl⟩
    | cons i pre ih =>
      rw [word_cons]
      refine ⟨(stackOk_append _ _ _).mpr ⟨(hblock i).1, by rw [(hblock i).2]; exact ih.1⟩, ?_⟩
      rw [stackAfter_append, (hblock i).2]
      exact ih.2
  exact fun _ => (hword order).1

/-! ## Staging: distinct blocks by legal moves -/

/-- Stage the roles of a suffix of the order, from the last block to the first. Each
staged thread is at the start of its source word and holds its guard; the source locks
and the guards outside the suffix are free; the other threads are at the root. A
re-acquire on the way gives a wait-for cycle instead. -/
theorem reach_staged [DecidableEq L] [DecidableEq ι] [DecidableEq Θ] {P : ι → List (Op L)}
    (wf : WF P) (bal : Balanced P) {order : List ι} (hnd : order.Nodup) {r : κ → ι}
    (hr : Function.Injective r) {c : κ → Θ} (hc : Function.Injective c) :
    ∀ post pre : List ι, order = pre ++ post →
      ∃ s, system.Reach (root (copies Θ P order)) s ∧ (WaitCycle s ∨
        ((∀ k, r k ∈ post →
            ∃ tl, s.program (c k) = (P (r k)).map (Op.map .inl) ++ tl) ∧
          (∀ x, (∀ k, r k ∈ post → c k ≠ x) → s.program x = word P order) ∧
          (∀ a, s.holder (.inl a) = none) ∧ ∀ j, j ∉ post → s.holder (.inr j) = none))
  | [], _, _ => ⟨_, .refl _ _, .inr ⟨fun _ h => by simp at h, fun _ _ => rfl, fun _ => rfl,
      fun _ _ => rfl⟩⟩
  | i :: post, pre, ho => by
    obtain ⟨s', hs', h⟩ := reach_staged wf bal hnd hr hc post (pre ++ [i]) (by simp [ho])
    rcases h with hw | ⟨hprog, hroot, hfree, hguard⟩
    · exact ⟨s', hs', .inl hw⟩
    by_cases hi : ∃ k₀, r k₀ = i
    swap
    · -- No role for this block.
      refine ⟨s', hs', .inr ⟨fun k hk => hprog k ?_, fun x hx => hroot x fun k hk =>
        hx k (List.mem_cons_of_mem _ hk), hfree, fun j hj => hguard j fun h =>
        hj (List.mem_cons_of_mem _ h)⟩⟩
      rcases List.mem_cons.mp hk with h | h
      · exact absurd h fun h => hi ⟨k, h⟩
      · exact h
    obtain ⟨k₀, rfl⟩ := hi
    rw [ho, List.nodup_append] at hnd
    obtain ⟨-, hnd', hdisj⟩ := hnd
    have hnotin : r k₀ ∉ post := (List.nodup_cons.mp hnd').1
    have hpre : ∀ j ∈ pre, j ∉ post := fun j hj hjp =>
      hdisj j hj j (List.mem_cons_of_mem _ hjp) rfl
    have hpre' : r k₀ ∉ pre := fun h => hdisj _ h _ List.mem_cons_self rfl
    have hothers : ∀ k, r k ∈ post → c k ≠ c k₀ := fun k hk h => hnotin (hc h ▸ hk)
    -- The thread runs the blocks before its own and takes its guard.
    have hsplit : word P order = (word P pre ++ [.acquire (.inr (r k₀))]) ++
        ((P (r k₀)).map (Op.map .inl) ++ .release (.inr (r k₀)) :: word P post) := by
      rw [ho, word_append, word_cons, block]
      simp
    obtain ⟨t, ht, h⟩ := reach_solo (k := c k₀) (word P pre ++ [.acquire (.inr (r k₀))]) _
      (s := s') (by rw [hroot _ hothers, hsplit])
      (fun m hm => by
        rw [alph_append, Finset.mem_union] at hm
        rcases hm with hm | hm
        · rcases mem_alph_word hm with ⟨a, rfl⟩ | ⟨j, hj, rfl⟩
          · exact hfree a
          · exact hguard j (hpre j hj)
        · simp only [alph, Finset.mem_insert, Finset.notMem_empty, or_false] at hm
          rw [hm]
          exact hguard _ hnotin)
      (fun u l v hx => word_release_mem wf bal order u l
        (v ++ ((P (r k₀)).map (Op.map .inl) ++ .release (.inr (r k₀)) :: word P post))
        (by rw [hsplit, hx]; simp))
    rcases h with hself | ⟨htprog, hthold⟩
    · exact ⟨t, hs'.trans ht, .inl ⟨c k₀, .single hself⟩⟩
    have hheld : held (word P pre ++ [.acquire (.inr (r k₀))]) =
        ({.inr (r k₀)} : Finset (L ⊕ ι)) := by
      have h := held_inside bal pre (r k₀) ([] : List (Op L))
      simpa [held] using h
    refine ⟨t, hs'.trans ht, .inr ⟨fun k hk => ?_, fun x hx => ?_, fun a => ?_, fun j hj => ?_⟩⟩
    · by_cases hkk : k = k₀
      · subst hkk
        exact ⟨_, by rw [htprog, Function.update_self]⟩
      · have hkp : r k ∈ post := by
          rcases List.mem_cons.mp hk with h | h
          · exact absurd (hr h) hkk
          · exact h
        rw [htprog, Function.update_of_ne (hothers k hkp)]
        exact hprog k hkp
    · rw [htprog, Function.update_of_ne (fun h => hx k₀ List.mem_cons_self h.symm)]
      exact hroot x fun k hk => hx k (List.mem_cons_of_mem _ hk)
    · rw [hthold, hheld]
      simpa using hfree a
    · rw [hthold, hheld]
      have hne : j ≠ r k₀ := fun h => hj (h ▸ List.mem_cons_self)
      simpa [hne] using hguard j fun h => hj (List.mem_cons_of_mem _ h)

/-! ## From the roles to the copies -/

/-- If the program of the roles `r k` reaches a stuck state, so do the copies: stage the
roles, then run the source schedule inside the blocks. -/
theorem stuck_copies_of_roles [DecidableEq L] [DecidableEq ι] [DecidableEq κ] [Fintype κ]
    [Fintype Θ] [DecidableEq Θ] {P : ι → List (Op L)} (wf : WF P) (bal : Balanced P)
    {order : List ι} (hnd : order.Nodup) {r : κ → ι} (hr : Function.Injective r)
    (hmem : ∀ k, r k ∈ order) {c : κ → Θ} (hc : Function.Injective c)
    (h : system.closure (Stuck system Final) (root fun k => P (r k))) :
    system.closure (Stuck system Final) (root (copies Θ P order)) := by
  obtain ⟨s, hs, hstaged⟩ := reach_staged wf bal hnd hr hc order [] rfl
  rcases hstaged with hw | ⟨hprog, -, hfree, -⟩
  · obtain ⟨z, hz, hstuck⟩ := hw.closure_stuck
    exact ⟨z, hs.trans hz, hstuck⟩
  choose tl htl using fun k => hprog k (hmem k)
  obtain ⟨σ, hσ, hstuck⟩ := h
  obtain ⟨j, hj⟩ := stuck_waitCycle (P := fun k => P (r k))
    (fun k u l v h => wf (r k) u l v h) (fun k => bal (r k)) hσ hstuck
  obtain ⟨t, ht, htprog, hthold, -, -⟩ :=
    reach_embed (P := fun k => P (r k)) Sum.inl_injective hc tl htl hfree hσ
  have hcyc : WaitCycle t := ⟨c j, hj.lift c fun _ _ h => waitsFor_embed tl htprog hthold h⟩
  obtain ⟨z, hz, hstuck⟩ := hcyc.closure_stuck
  exact ⟨z, (hs.trans ht).trans hz, hstuck⟩

/-! ## From the copies to the roles -/

/-- A thread that waits and holds a lock is inside a block, at an acquire of a source
lock. It holds the guard of the block and the held set of its source prefix. -/
theorem inside_of_waits [DecidableEq L] [DecidableEq ι] {P : ι → List (Op L)}
    (bal : Balanced P) {order : List ι} {s : State (L ⊕ ι) Θ}
    (hT : Tracks (copies Θ P order) s) {x : Θ} {l m : L ⊕ ι} {rest : List (Op (L ⊕ ι))}
    (hprog : s.program x = .acquire l :: rest) (hheld : s.holder m = some x) :
    ∃ pre i w a v, P i = w ++ .acquire a :: v ∧ l = .inl a ∧
      word P order = (word P pre ++ [.acquire (.inr i)]) ++ w.map (Op.map .inl) ++
        s.program x ∧
      ∀ m', s.holder m' = some x ↔ m' ∈ insert (Sum.inr i) ((held w).image Sum.inl) := by
  obtain ⟨u, hu, hH⟩ := hT x
  have hu' : word P order = u ++ s.program x := hu
  rw [hprog] at hu'
  rcases cut_word P order u _ hu' with ⟨pre, post, -, rfl, -⟩ |
    ⟨pre, i, post, w, v, -, hP, rfl, hy⟩
  · have := (hH m).mp hheld
    simp [held_word bal] at this
  · cases v with
    | nil => simp at hy
    | cons op v =>
      cases op with
      | release a => simp [Op.map] at hy
      | acquire a =>
        simp only [List.map_cons, Op.map, List.cons_append, List.cons.injEq,
          Op.acquire.injEq] at hy
        refine ⟨pre, i, w, a, v, hP, hy.1, ?_, fun m' => ?_⟩
        · rw [hprog, hu']
          simp
        · rw [hH m', held_inside bal]

/-- A stuck state of the copies gives a stuck state of a projection of `P` to at most
as many roles as there are threads. -/
theorem roles_of_stuck_copies [DecidableEq L] [DecidableEq ι] [Fintype ι] [Fintype Θ]
    [DecidableEq Θ] {P : ι → List (Op L)} (wf : WF P) (bal : Balanced P) (order : List ι)
    (h : system.closure (Stuck system Final) (root (copies Θ P order))) :
    ∃ I : Finset ι, I.card ≤ Fintype.card Θ ∧
      system.closure (Stuck system Final) (root (restrict P I)) := by
  classical
  obtain ⟨s, hs, hstuck⟩ := h
  have hT := tracks_of_reach hs
  have wfc : WF (copies Θ P order) := wf_copies wf bal order
  have balc : Balanced (copies Θ P order) := balanced_copies bal order
  obtain ⟨j, hj⟩ := stuck_waitCycle wfc balc hs hstuck
  obtain ⟨C, hjC, hC, hhold⟩ := exists_cycle_support hj
  -- Each thread of the support waits for a thread of the support, inside a block.
  have hin : ∀ x : C, ∃ (y : C) (pre : List ι) (i : ι) (w : List (Op L)) (a : L)
      (v : List (Op L)) (rest : List (Op (L ⊕ ι))), P i = w ++ .acquire a :: v ∧
        s.program x = .acquire (.inl a) :: rest ∧ s.holder (.inl a) = some y.1 ∧
        word P order = (word P pre ++ [.acquire (.inr i)]) ++ w.map (Op.map .inl) ++
          s.program x ∧
        ∀ m', s.holder m' = some x.1 ↔ m' ∈ insert (Sum.inr i) ((held w).image Sum.inl) := by
    rintro ⟨x, hx⟩
    obtain ⟨m, hm⟩ := hhold x hx
    have hne : s.program x ≠ [] := fun hnil => hT.not_holder_of_finished balc hnil m hm
    obtain ⟨y, l, rest, hprog, hl⟩ := hT.waits wfc hstuck.1 hne
    obtain ⟨pre, i, w, a, v, hP, rfl, hword, hown⟩ := inside_of_waits bal hT hprog hm
    exact ⟨⟨y, hC x hx y ⟨_, rest, hprog, hl⟩⟩, pre, i, w, a, v, rest, hP, hprog, hl, hword,
      hown⟩
  choose nxt pre role w a v rest hP hprog hnext hword hown using hin
  -- Guards are exclusive, so the blocks are distinct.
  have hrole : Function.Injective role := by
    intro x y hxy
    have hx : s.holder (.inr (role x)) = some x.1 := (hown x _).mpr (by simp)
    have hy : s.holder (.inr (role x)) = some y.1 := (hown y _).mpr (by simp [hxy])
    exact Subtype.ext (Option.some.inj (hx.symm.trans hy))
  obtain ⟨σ, hσ, hpos, -⟩ := reach_window (Q := copies Θ P order) (e := Sum.inl)
    Sum.inl_injective wf hrole Subtype.val_injective hs w fun x =>
      ⟨word P (pre x) ++ [Op.acquire (Sum.inr (role x))], Op.acquire (a x) :: v x, hword x, hP x⟩
  have hTσ := tracks_of_reach hσ
  have hσprog : ∀ x, σ.program (role x) = .acquire (a x) :: v x := fun x =>
    List.append_cancel_left ((hpos x).symm.trans (hP x))
  have hσhold : ∀ x, σ.holder (a x) = some (role (nxt x)) := fun x => by
    refine (holder_iff_of_prefix hTσ (hpos (nxt x)) (a x)).mpr ?_
    have := (hown (nxt x) _).mp (hnext x)
    simpa using this
  have hedge : ∀ x, WaitsFor σ (role x) (role (nxt x)) := fun x =>
    ⟨a x, v x, hσprog x, hσhold x⟩
  -- A wait-for edge of the copies from the support is the chosen edge.
  have hfun : ∀ (x : C) (y : Θ), WaitsFor s x y → y = (nxt x).1 := by
    rintro x y ⟨l, rest', hx, hl⟩
    rw [hprog x, List.cons.injEq, Op.acquire.injEq] at hx
    rw [← hx.1, hnext x] at hl
    exact (Option.some.inj hl).symm
  have key : ∀ {b}, Relation.TransGen (WaitsFor s) j b → ∃ hb : b ∈ C,
      Relation.TransGen (WaitsFor σ) (role ⟨j, hjC⟩) (role ⟨b, hb⟩) := by
    intro b hb
    induction hb with
    | single h =>
      obtain rfl := hfun ⟨j, hjC⟩ _ h
      exact ⟨(nxt ⟨j, hjC⟩).2, .single (hedge ⟨j, hjC⟩)⟩
    | tail _ h ih =>
      obtain ⟨hb, ih⟩ := ih
      obtain rfl := hfun ⟨_, hb⟩ _ h
      exact ⟨(nxt ⟨_, hb⟩).2, ih.tail (hedge ⟨_, hb⟩)⟩
  obtain ⟨_, hcyc⟩ := key hj
  refine ⟨Finset.univ.image role, ?_, stuck_restrict_of_cycle hσ subset_rfl ?_
    (Finset.mem_image_of_mem role (Finset.mem_univ ⟨j, hjC⟩)) hcyc⟩
  · calc (Finset.univ.image role).card ≤ (Finset.univ : Finset C).card := Finset.card_image_le
      _ = C.card := by simp
      _ ≤ Fintype.card Θ := Finset.card_le_univ C
  · intro i hi i' hw
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨l, rest', hx, hl⟩ := hw
    rw [hσprog x, List.cons.injEq, Op.acquire.injEq] at hx
    rw [← hx.1, hσhold x] at hl
    exact Finset.mem_image.mpr ⟨nxt x, Finset.mem_univ _, Option.some.inj hl⟩

/-! ## The theorem -/

section Main

variable [DecidableEq L] [DecidableEq ι] [Fintype ι] [Fintype Θ] [DecidableEq Θ]

/-- Guarded concatenation, exact population: the copies of the one word over `Θ` reach
a stuck state iff some projection of `P` to at most `card Θ` roles does. -/
theorem stuck_copies_iff {P : ι → List (Op L)} (wf : WF P) (bal : Balanced P)
    {order : List ι} (hnd : order.Nodup) (hall : ∀ i, i ∈ order) :
    system.closure (Stuck system Final) (root (copies Θ P order)) ↔
      ∃ I : Finset ι, I.card ≤ Fintype.card Θ ∧
        system.closure (Stuck system Final) (root (restrict P I)) := by
  refine ⟨roles_of_stuck_copies wf bal order, ?_⟩
  rintro ⟨I, hI, h⟩
  obtain ⟨f⟩ : Nonempty (I ↪ Θ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hI)
  exact stuck_copies_of_roles wf bal hnd Subtype.val_injective (fun k => hall k.1)
    f.injective ((stuck_reachable_restrict_iff_subtype wf bal I).mpr h)

/-- With at least as many threads as roles, the copies of the one word reach a stuck
state iff `P` does. -/
theorem stuck_copies_iff_of_card_le {P : ι → List (Op L)} (wf : WF P) (bal : Balanced P)
    {order : List ι} (hnd : order.Nodup) (hall : ∀ i, i ∈ order)
    (hcard : Fintype.card ι ≤ Fintype.card Θ) :
    system.closure (Stuck system Final) (root (copies Θ P order)) ↔
      system.closure (Stuck system Final) (root P) := by
  rw [stuck_copies_iff wf bal hnd hall]
  constructor
  · rintro ⟨I, -, h⟩
    exact stuck_of_restrict wf bal I h
  · intro h
    refine ⟨Finset.univ, by simpa using hcard, ?_⟩
    have hP : restrict P Finset.univ = P := by
      funext i
      simp [restrict]
    rwa [hP]

/-- The lock-count cutoff: min (roles, locks) threads suffice. -/
theorem stuck_copies_iff_of_min_le [Fintype L] {P : ι → List (Op L)} (wf : WF P)
    (bal : Balanced P) {order : List ι} (hnd : order.Nodup) (hall : ∀ i, i ∈ order)
    (hcard : min (Fintype.card ι) (Fintype.card L) ≤ Fintype.card Θ) :
    system.closure (Stuck system Final) (root (copies Θ P order)) ↔
      system.closure (Stuck system Final) (root P) := by
  rw [stuck_copies_iff wf bal hnd hall]
  constructor
  · rintro ⟨I, -, h⟩
    exact stuck_of_restrict wf bal I h
  · intro h
    obtain ⟨S, hS, hstuck⟩ := (stuck_reachable_iff_exists_projection wf bal).mp h
    exact ⟨S, hS.trans hcard, hstuck⟩

end Main

end Minerva.Process.Deadlock.Guarded

/-- info: 'Minerva.Process.Deadlock.Guarded.word_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.word_nil

/-- info: 'Minerva.Process.Deadlock.Guarded.word_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.word_cons

/-- info: 'Minerva.Process.Deadlock.Guarded.word_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.word_append

/-- info: 'Minerva.Process.Deadlock.Guarded.word_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.word_length

/-- info: 'Minerva.Process.Deadlock.Guarded.cut_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.cut_word

/-- info: 'Minerva.Process.Deadlock.Guarded.foldl_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.foldl_inside

/-- info: 'Minerva.Process.Deadlock.Guarded.foldl_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.foldl_block

/-- info: 'Minerva.Process.Deadlock.Guarded.held_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.held_word

/-- info: 'Minerva.Process.Deadlock.Guarded.held_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.held_inside

/-- info: 'Minerva.Process.Deadlock.Guarded.mem_alph_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.mem_alph_word

/-- info: 'Minerva.Process.Deadlock.Guarded.word_release_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.word_release_mem

/-- info: 'Minerva.Process.Deadlock.Guarded.word_acquire_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.word_acquire_notMem

/-- info: 'Minerva.Process.Deadlock.Guarded.wf_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.wf_copies

/-- info: 'Minerva.Process.Deadlock.Guarded.balanced_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.balanced_copies

/-- info: 'Minerva.Process.Deadlock.Guarded.noReacquire_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.noReacquire_copies

/-- info: 'Minerva.Process.Deadlock.Guarded.stackOk_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stackOk_append

/-- info: 'Minerva.Process.Deadlock.Guarded.stackAfter_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stackAfter_append

/-- info: 'Minerva.Process.Deadlock.Guarded.stackOk_below' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stackOk_below

/-- info: 'Minerva.Process.Deadlock.Guarded.stackOk_map' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stackOk_map

/-- info: 'Minerva.Process.Deadlock.Guarded.stackAfter_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stackAfter_held

/-- info: 'Minerva.Process.Deadlock.Guarded.nested_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.nested_copies

/-- info: 'Minerva.Process.Deadlock.Guarded.reach_staged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.reach_staged

/-- info: 'Minerva.Process.Deadlock.Guarded.stuck_copies_of_roles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stuck_copies_of_roles

/-- info: 'Minerva.Process.Deadlock.Guarded.inside_of_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.inside_of_waits

/-- info: 'Minerva.Process.Deadlock.Guarded.roles_of_stuck_copies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.roles_of_stuck_copies

/-- info: 'Minerva.Process.Deadlock.Guarded.stuck_copies_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stuck_copies_iff

/-- info: 'Minerva.Process.Deadlock.Guarded.stuck_copies_iff_of_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stuck_copies_iff_of_card_le

/-- info: 'Minerva.Process.Deadlock.Guarded.stuck_copies_iff_of_min_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Guarded.stuck_copies_iff_of_min_le
