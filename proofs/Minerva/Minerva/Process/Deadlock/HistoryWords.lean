import Minerva.Process.Deadlock.Reduction

/-!
# Lock words: stacks, final acquisitions, and acquisition histories

THEOREM. Under `StackOk` and `Fresh`, the stack of outstanding acquires is duplicate
free and holds the held set (`stack_inv`), and below a lock that stays held no lock is
released (`persist`). A lock is held exactly at a last acquire with no release after
(`mem_held_iff`).

## Setting

One script, a word of `Op L`. `held` and `record` are those of `Locks`; `StackOk`,
`Nested` and `NoReacquire` are those of `Reduction`. `Fresh w`: the word never
acquires a lock that it holds at that point (`NoReacquire` for one script).

## What the module owns

* Finite cycles: `exists_cycle_of_succ` (each element of a finite set has a successor
  in the set, so some element lies on a cycle), `exists_sink`, and `transGen_of_sink`
  (edges into a lock with no outgoing edge add no cycle).
* Stacks: `push`, `stack`, `stackOk_append`, `stack_inv`, `wf_of_nested` (a
  release is of a held lock) and `persist`. Decidable `StackOk`, `Fresh`, `Nested`
  and `NoReacquire`.
* Final acquisitions: `mem_held_iff`; the split at a last occurrence is unique
  (`last_unique`, `exists_last`).
* Histories: `Hist w a b`, `b` acquired after the last acquire of `a` with no
  release of `a` after it. Sources are held (`Hist.src_mem`), no loop
  (`hist_irrefl`), the edges at a last acquire (`hist_iff_of_last`), one more
  operation (`hist_snoc`), an extension that keeps the held prefix
  (`hist_append`). `hist_iff_exists` makes `Hist` decidable.

## Non-claims

`StackOk` alone does not give `stack_inv`: `+A +A -A` pushes A twice. The prefix
decomposition of `R:103-105` is not stated as a theorem; `persist` and `mem_held_iff`
carry its content. Nothing here is
about joint reachability; `History` owns Theorem AH. These are statements about words;
they make no claim about a Rust source program.

## Placement

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it. `History` consumes it.

## Citations

The report, the prefix decomposition (`R:103-105`). The statements are
deductions over our semantics, not quotations.
-/

namespace Minerva.Process.Deadlock.History

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction

variable {L Θ : Type*}


/-! ## Generic finite cycles -/

/-- In a finite set where each element has a successor, some element lies on a cycle. -/
theorem exists_cycle_of_succ {α : Type*} {R : α → α → Prop} (U : Finset α)
    (hne : U.Nonempty) (h : ∀ a ∈ U, ∃ b ∈ U, R a b) :
    ∃ a ∈ U, Relation.TransGen R a a := by
  by_contra hno
  push Not at hno
  let r : U → U → Prop := fun x y => Relation.TransGen R y.1 x.1
  haveI : IsTrans U r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  haveI : Std.Irrefl r := ⟨fun a ha => hno a.1 a.2 ha⟩
  obtain ⟨⟨a, ha⟩, -, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ
    ⟨⟨_, hne.choose_spec⟩, trivial⟩
  obtain ⟨b, hb, hab⟩ := h a ha
  exact hmin ⟨b, hb⟩ trivial (.single hab)

/-- In a finite set with no cycle, some element has no successor in the set. -/
theorem exists_sink {α : Type*} {R : α → α → Prop} (U : Finset α) (hne : U.Nonempty)
    (hacyc : ∀ a, ¬Relation.TransGen R a a) : ∃ c ∈ U, ∀ b ∈ U, ¬R c b := by
  by_contra hno
  push Not at hno
  obtain ⟨a, -, ha⟩ := exists_cycle_of_succ U hne hno
  exact hacyc a ha

/-- Edges into `l` only add no cycle when `l` has no outgoing edge. -/
theorem transGen_of_sink {α : Type*} {R R₀ : α → α → Prop} {l : α}
    (hR : ∀ x y, R x y → R₀ x y ∨ y = l) (hl : ∀ y, ¬R l y) {x y : α}
    (h : Relation.TransGen R x y) (hy : y ≠ l) : Relation.TransGen R₀ x y := by
  induction h using Relation.TransGen.head_induction_on with
  | single hxy =>
    rcases hR _ _ hxy with h | h
    · exact .single h
    · exact absurd h hy
  | head hxz hzy ih =>
    rename_i x z
    have hz : z ≠ l := by
      rintro rfl
      obtain ⟨w, hw, -⟩ := Relation.TransGen.head'_iff.mp hzy
      exact hl _ hw
    rcases hR _ _ hxz with h | h
    · exact .head h ih
    · exact absurd h hz

/-! ## Words: stacks and final acquisitions -/

/-- One operation on the stack of outstanding acquires. -/
def push : List L → Op L → List L
  | st, .acquire l => l :: st
  | st, .release _ => st.tail

/-- The stack of outstanding acquires after a word. -/
def stack (w : List (Op L)) : List L :=
  w.foldl push []

/-- `StackOk` splits at a concatenation. -/
theorem stackOk_append : ∀ (st : List L) (x y : List (Op L)),
    StackOk st (x ++ y) ↔ StackOk st x ∧ StackOk (x.foldl push st) y
  | st, [], y => by simp [StackOk]
  | st, .acquire l :: x, y => by
    simp only [List.cons_append, StackOk, List.foldl_cons, push]
    exact stackOk_append _ x y
  | st, .release l :: x, y => by
    simp only [List.cons_append, StackOk, List.foldl_cons, push, stackOk_append st.tail x y,
      and_assoc]

section Words

variable [DecidableEq L]

instance instDecidableStackOk : ∀ (st : List L) (w : List (Op L)), Decidable (StackOk st w)
  | _, [] => isTrue trivial
  | st, .acquire l :: r =>
    haveI := instDecidableStackOk (l :: st) r
    inferInstanceAs (Decidable (StackOk (l :: st) r))
  | st, .release l :: r =>
    haveI := instDecidableStackOk st.tail r
    inferInstanceAs (Decidable (st.head? = some l ∧ StackOk st.tail r))

/-- A word never acquires a lock that it holds at that point. -/
def Fresh (w : List (Op L)) : Prop :=
  ∀ u l v, w = u ++ .acquire l :: v → l ∉ held u

/-- The `Fresh` condition on one operation. -/
def freshOk (H : Finset L) : Op L → Prop
  | .acquire l => l ∉ H
  | .release _ => True

instance (H : Finset L) (op : Op L) : Decidable (freshOk H op) := by
  cases op <;> unfold freshOk <;> infer_instance

/-- `Fresh` as a check along the word. -/
theorem fresh_iff (w : List (Op L)) : Fresh w ↔ Along freshOk ∅ w := by
  rw [along_iff]
  constructor
  · intro h u op v hw
    cases op with
    | acquire l => exact h u l v hw
    | release l => trivial
  · intro h u l v hw
    exact h u (.acquire l) v hw

instance (w : List (Op L)) : Decidable (Fresh w) :=
  decidable_of_iff _ (fresh_iff w).symm

/-- `NoReacquire` is `Fresh` for each script. -/
theorem noReacquire_iff (P : Θ → List (Op L)) : NoReacquire P ↔ ∀ i, Fresh (P i) :=
  Iff.rfl

instance [Fintype Θ] (P : Θ → List (Op L)) : Decidable (NoReacquire P) :=
  decidable_of_iff _ (noReacquire_iff P).symm

instance [Fintype Θ] (P : Θ → List (Op L)) : Decidable (Nested P) :=
  inferInstanceAs (Decidable (∀ i, StackOk [] (P i)))

theorem Fresh.prefix {x y : List (Op L)} (h : Fresh (x ++ y)) : Fresh x :=
  fun u l v hx => h u l (v ++ y) (by rw [hx]; simp)

omit [DecidableEq L] in
theorem stackOk_prefix {x y : List (Op L)} (h : StackOk [] (x ++ y)) : StackOk [] x :=
  ((stackOk_append [] x y).mp h).1

omit [DecidableEq L] in
theorem stack_append (x : List (Op L)) (op : Op L) : stack (x ++ [op]) = push (stack x) op := by
  simp [stack]

/-- Under `StackOk` and `Fresh`, the stack is duplicate free and holds the held set. -/
theorem stack_inv : ∀ {w : List (Op L)}, StackOk [] w → Fresh w →
    (stack w).Nodup ∧ ∀ l, l ∈ stack w ↔ l ∈ held w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ _; simp [stack, held]
  | append_singleton v op ih =>
    intro hs hf
    obtain ⟨hnd, hmem⟩ := ih (stackOk_prefix hs) hf.prefix
    rw [stack_append, held_append]
    cases op with
    | acquire l =>
      have hl : l ∉ held v := hf v l [] rfl
      refine ⟨List.nodup_cons.mpr ⟨fun h => hl ((hmem l).mp h), hnd⟩, fun x => ?_⟩
      simp only [push, record, List.mem_cons, Finset.mem_insert, hmem]
    | release l =>
      have hst := ((stackOk_append [] v [.release l]).mp hs).2
      have hhead : (stack v).head? = some l := hst.1
      obtain ⟨t, ht⟩ : ∃ t, stack v = l :: t := by
        cases hsv : stack v with
        | nil => rw [hsv] at hhead; cases hhead
        | cons a t =>
          rw [hsv] at hhead
          cases hhead
          exact ⟨t, rfl⟩
      rw [ht] at hnd hmem
      rw [List.nodup_cons] at hnd
      refine ⟨by simpa [push, ht] using hnd.2, fun x => ?_⟩
      simp only [push, ht, List.tail_cons, record, Finset.mem_erase, ← hmem, List.mem_cons]
      constructor
      · intro hx
        exact ⟨fun h => hnd.1 (h ▸ hx), Or.inr hx⟩
      · rintro ⟨hne, rfl | hx⟩
        · exact absurd rfl hne
        · exact hx

/-- A `StackOk` and `Fresh` word releases only a lock it holds. -/
theorem wf_of_nested {w : List (Op L)} (hs : StackOk [] w) (hf : Fresh w) :
    ∀ u l v, w = u ++ .release l :: v → l ∈ held u := by
  intro u l v hw
  rw [hw] at hs hf
  have hst := ((stackOk_append [] u _).mp hs).2
  have hhead : (stack u).head? = some l := hst.1
  obtain ⟨-, hmem⟩ := stack_inv (stackOk_prefix hs) hf.prefix
  rw [← hmem]
  exact List.mem_of_mem_head? hhead

/-- `Nested` and `NoReacquire` give `WF`. -/
theorem wf_of_nested_noReacquire {P : Θ → List (Op L)} (hn : Nested P) (hr : NoReacquire P) :
    WF P :=
  fun i => wf_of_nested (hn i) (hr i)

/-- A lock in `H` stays when the word releases no copy of it. -/
theorem mem_foldl_of_not_release {a : L} :
    ∀ {H : Finset L} {y : List (Op L)}, a ∈ H → .release a ∉ y → a ∈ y.foldl record H
  | _, [], h, _ => h
  | H, op :: y, h, hy => by
    rw [List.mem_cons, not_or] at hy
    show a ∈ y.foldl record (record H op)
    refine mem_foldl_of_not_release ?_ hy.2
    cases op with
    | acquire l => exact Finset.mem_insert_of_mem h
    | release l =>
      have : l ≠ a := fun e => hy.1 (e ▸ rfl)
      exact Finset.mem_erase.mpr ⟨Ne.symm this, h⟩

/-- A lock that the word does not acquire is held after it only if it was before. -/
theorem mem_of_mem_foldl {a : L} :
    ∀ {H : Finset L} {y : List (Op L)}, a ∈ y.foldl record H → .acquire a ∉ y → a ∈ H
  | _, [], h, _ => h
  | H, op :: y, h, hy => by
    rw [List.mem_cons, not_or] at hy
    have h' := mem_of_mem_foldl (H := record H op) (y := y) h hy.2
    cases op with
    | acquire l =>
      have : l ≠ a := fun e => hy.1 (e ▸ rfl)
      exact (Finset.mem_insert.mp h').resolve_left (Ne.symm this)
    | release l => exact (Finset.mem_erase.mp h').2

theorem held_split (x y : List (Op L)) (op : Op L) :
    held (x ++ op :: y) = y.foldl record (record (held x) op) := by
  simp [held, List.foldl_append]

/-- A lock is held exactly when the word has a last acquire of it and no release after. -/
theorem mem_held_iff {w : List (Op L)} {a : L} :
    a ∈ held w ↔ ∃ x y, w = x ++ .acquire a :: y ∧ .acquire a ∉ y ∧ .release a ∉ y := by
  constructor
  · induction w using List.reverseRecOn with
    | nil => simp [held]
    | append_singleton v op ih =>
      intro h
      rw [held_append] at h
      cases op with
      | acquire l =>
        by_cases hl : l = a
        · subst hl
          exact ⟨v, [], rfl, by simp, by simp⟩
        · obtain ⟨x, y, rfl, h1, h2⟩ := ih ((Finset.mem_insert.mp h).resolve_left (Ne.symm hl))
          refine ⟨x, y ++ [.acquire l], by simp, ?_, by simp [h2]⟩
          simp [h1, Ne.symm hl]
      | release l =>
        obtain ⟨hla, hv⟩ := Finset.mem_erase.mp h
        obtain ⟨x, y, rfl, h1, h2⟩ := ih hv
        refine ⟨x, y ++ [.release l], by simp, by simp [h1], ?_⟩
        simp [h2, hla]
  · rintro ⟨x, y, rfl, -, h2⟩
    rw [held_split]
    exact mem_foldl_of_not_release (Finset.mem_insert_self a _) h2

omit [DecidableEq L] in
/-- The split at a last occurrence is unique. -/
theorem last_unique {α : Type*} {a : α} :
    ∀ {x x' y y' : List α}, x ++ a :: y = x' ++ a :: y' → a ∉ y → a ∉ y' → x = x' ∧ y = y'
  | [], [], y, y', h, _, _ => by simpa using h
  | [], b :: x', y, y', h, hy, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ List.mem_append_right x' List.mem_cons_self) hy
  | b :: x, [], y, y', h, _, hy' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ List.mem_append_right x List.mem_cons_self) hy'
  | b :: x, b' :: x', y, y', h, hy, hy' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := last_unique h hy hy'
    exact ⟨rfl, rfl⟩

omit [DecidableEq L] in
/-- A member of a list has a last occurrence. -/
theorem exists_last {α : Type*} {a : α} :
    ∀ {y : List α}, a ∈ y → ∃ y₁ y₂, y = y₁ ++ a :: y₂ ∧ a ∉ y₂
  | [], h => by simp at h
  | b :: y, h => by
    classical
    by_cases hy : a ∈ y
    · obtain ⟨y₁, y₂, rfl, h₂⟩ := exists_last hy
      exact ⟨b :: y₁, y₂, rfl, h₂⟩
    · have hb : a = b := by simpa [hy] using h
      exact ⟨[], y, by rw [hb]; rfl, hy⟩

/-! ## Acquisition histories -/

/-- `b` is acquired after the last acquire of `a`, and `a` is not released after it. -/
def Hist (w : List (Op L)) (a b : L) : Prop :=
  ∃ x y, w = x ++ .acquire a :: y ∧ .acquire a ∉ y ∧ .release a ∉ y ∧ .acquire b ∈ y

/-- A history source is held at the endpoint. -/
theorem Hist.src_mem {w : List (Op L)} {a b : L} (h : Hist w a b) : a ∈ held w :=
  mem_held_iff.mpr (by obtain ⟨x, y, hw, h1, h2, -⟩ := h; exact ⟨x, y, hw, h1, h2⟩)

omit [DecidableEq L] in
/-- No history edge is a loop. -/
theorem hist_irrefl (w : List (Op L)) (a : L) : ¬Hist w a a := by
  rintro ⟨x, y, -, h1, -, h3⟩
  exact h1 h3

omit [DecidableEq L] in
/-- At the last acquire of a held lock, the history edges from it are its later
acquires. -/
theorem hist_iff_of_last {w x y : List (Op L)} {a b : L} (hw : w = x ++ .acquire a :: y)
    (h1 : .acquire a ∉ y) (h2 : .release a ∉ y) : Hist w a b ↔ .acquire b ∈ y := by
  constructor
  · rintro ⟨x', y', hw', h1', -, h3'⟩
    rw [hw] at hw'
    obtain ⟨-, rfl⟩ := last_unique hw' h1 h1'
    exact h3'
  · exact fun h => ⟨x, y, hw, h1, h2, h⟩

/-- One more operation adds only edges into the lock it acquires, from held locks. -/
theorem hist_snoc {w : List (Op L)} {op : Op L} {a b : L} (h : Hist (w ++ [op]) a b) :
    Hist w a b ∨ (op = .acquire b ∧ a ∈ held w) := by
  obtain ⟨x, y, hw, h1, h2, h3⟩ := h
  rcases List.eq_nil_or_concat y with rfl | ⟨y', z, rfl⟩
  · simp at h3
  · have hw' : w ++ [op] = (x ++ .acquire a :: y') ++ [z] := by rw [hw]; simp
    obtain ⟨rfl, hz⟩ := List.append_inj' hw' rfl
    cases hz
    simp only [List.concat_eq_append, List.mem_append, List.mem_singleton, not_or] at h1 h2 h3
    rcases h3 with h3 | rfl
    · exact Or.inl ⟨x, y', rfl, h1.1, h2.1, h3⟩
    · exact Or.inr ⟨rfl, mem_held_iff.mpr ⟨x, y', rfl, h1.1, h2.1⟩⟩

/-- Edges of a prefix stay when the extension releases no held lock of the prefix. -/
theorem hist_append {w z : List (Op L)} (hf : Fresh (w ++ z))
    (hz : ∀ a ∈ held w, .release a ∉ z) {a b : L} (h : Hist w a b) : Hist (w ++ z) a b := by
  obtain ⟨x, y, rfl, h1, h2, h3⟩ := h
  have ha : a ∈ held (x ++ .acquire a :: y) := mem_held_iff.mpr ⟨x, y, rfl, h1, h2⟩
  have hnz := hz a ha
  refine ⟨x, y ++ z, by simp, ?_, ?_, List.mem_append_left _ h3⟩
  · simp only [List.mem_append, h1, false_or]
    intro hmem
    obtain ⟨z₁, z₂, rfl⟩ := List.append_of_mem hmem
    apply hf (x ++ .acquire a :: y ++ z₁) a z₂ (by simp)
    rw [held, List.foldl_append]
    exact mem_foldl_of_not_release ha fun h => hnz (List.mem_append_left _ h)
  · simp [h2, hnz]

/-- Below a lock that stays held, a nested word releases nothing it held before. -/
theorem persist {w x B r : List (Op L)} {c : L} (hs : StackOk [] w) (hf : Fresh w)
    (hw : w = x ++ .acquire c :: B ++ r) (hc : .release c ∉ B) :
    ∀ a ∈ held x, .release a ∉ B := by
  intro a ha hmem
  obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hmem
  have hw' : w = (x ++ .acquire c :: B₁) ++ .release a :: (B₂ ++ r) := by rw [hw]; simp
  rw [hw'] at hs hf
  have hst := ((stackOk_append [] _ _).mp hs).2
  have hhead : (stack (x ++ .acquire c :: B₁)).head? = some a := hst.1
  have hpre := stackOk_prefix hs
  obtain ⟨hnd, -⟩ := stack_inv hpre hf.prefix
  have hx := stackOk_prefix (y := .acquire c :: B₁) hpre
  have hfx : Fresh x := (hf.prefix (x := x ++ .acquire c :: B₁)).prefix
  obtain ⟨-, hmx⟩ := stack_inv hx hfx
  have hcx : c ∉ held x := hf x c (B₁ ++ .release a :: (B₂ ++ r)) (by simp)
  -- The stack above `x` keeps `c` and the stack of `x` underneath it.
  have suff : ∀ (B' : List (Op L)) (T : List L), StackOk (T ++ c :: stack x) B' →
      .release c ∉ B' → ∃ T', B'.foldl push (T ++ c :: stack x) = T' ++ c :: stack x := by
    intro B'
    induction B' with
    | nil => intro T _ _; exact ⟨T, rfl⟩
    | cons op B' ih =>
      intro T hok hrel
      rw [List.mem_cons, not_or] at hrel
      cases op with
      | acquire l => exact ih (l :: T) hok hrel.2
      | release l =>
        cases T with
        | nil =>
          have : l = c := by simpa using hok.1.symm
          exact absurd (this ▸ rfl) hrel.1
        | cons t T => exact ih T hok.2 hrel.2
  have hokB : StackOk (stack (x ++ [.acquire c])) B₁ := by
    have := (stackOk_append [] (x ++ [.acquire c]) B₁).mp (by simpa using hpre)
    exact this.2
  rw [stack_append] at hokB
  obtain ⟨T', hT'⟩ := suff B₁ [] hokB (fun h => hc (List.mem_append_left _ h))
  have hstk : stack (x ++ .acquire c :: B₁) = T' ++ c :: stack x := by
    have : stack (x ++ .acquire c :: B₁) = B₁.foldl push (push (stack x) (.acquire c)) := by
      simp [stack, List.foldl_append]
    rw [this]
    exact hT'
  rw [hstk] at hhead hnd
  cases T' with
  | nil =>
    have : c = a := by simpa using hhead
    exact hcx (this ▸ ha)
  | cons t T' =>
    have : t = a := by simpa using hhead
    subst this
    rw [List.cons_append, List.nodup_cons] at hnd
    exact hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ ((hmx t).mpr ha)))

end Words

/-! ## Decidable histories -/

section Decide

variable [DecidableEq L]

omit [DecidableEq L] in
/-- A history edge as a check at one position. -/
theorem hist_iff_exists (w : List (Op L)) (a b : L) :
    Hist w a b ↔ ∃ n, n < w.length ∧ w[n]? = some (.acquire a) ∧
      .acquire a ∉ w.drop (n + 1) ∧ .release a ∉ w.drop (n + 1) ∧
        .acquire b ∈ w.drop (n + 1) := by
  constructor
  · rintro ⟨x, y, rfl, h1, h2, h3⟩
    refine ⟨x.length, by simp, by simp, ?_⟩
    have : (x ++ .acquire a :: y).drop (x.length + 1) = y := by
      rw [← List.drop_drop, List.drop_left]
      rfl
    rw [this]
    exact ⟨h1, h2, h3⟩
  · rintro ⟨n, hn, hget, h1, h2, h3⟩
    refine ⟨w.take n, w.drop (n + 1), ?_, h1, h2, h3⟩
    have hw : w[n] = .acquire a := by
      rw [List.getElem?_eq_getElem hn] at hget
      exact Option.some.inj hget
    rw [← hw, ← List.drop_eq_getElem_cons hn, List.take_append_drop]

instance (w : List (Op L)) (a b : L) : Decidable (Hist w a b) :=
  decidable_of_iff _ (hist_iff_exists w a b).symm

end Decide

end Minerva.Process.Deadlock.History

/-- info: 'Minerva.Process.Deadlock.History.exists_cycle_of_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.exists_cycle_of_succ

/-- info: 'Minerva.Process.Deadlock.History.exists_sink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.exists_sink

/-- info: 'Minerva.Process.Deadlock.History.transGen_of_sink' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.transGen_of_sink

/-- info: 'Minerva.Process.Deadlock.History.stackOk_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.stackOk_append

/-- info: 'Minerva.Process.Deadlock.History.fresh_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.fresh_iff

/-- info: 'Minerva.Process.Deadlock.History.noReacquire_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.noReacquire_iff

/-- info: 'Minerva.Process.Deadlock.History.Fresh.prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.Fresh.prefix

/-- info: 'Minerva.Process.Deadlock.History.stackOk_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.stackOk_prefix

/-- info: 'Minerva.Process.Deadlock.History.stack_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.stack_append

/-- info: 'Minerva.Process.Deadlock.History.stack_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.stack_inv

/-- info: 'Minerva.Process.Deadlock.History.wf_of_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.wf_of_nested

/-- info: 'Minerva.Process.Deadlock.History.wf_of_nested_noReacquire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.wf_of_nested_noReacquire

/-- info: 'Minerva.Process.Deadlock.History.mem_foldl_of_not_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.mem_foldl_of_not_release

/-- info: 'Minerva.Process.Deadlock.History.mem_of_mem_foldl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.mem_of_mem_foldl

/-- info: 'Minerva.Process.Deadlock.History.held_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.held_split

/-- info: 'Minerva.Process.Deadlock.History.mem_held_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.mem_held_iff

/-- info: 'Minerva.Process.Deadlock.History.last_unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.last_unique

/-- info: 'Minerva.Process.Deadlock.History.exists_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.exists_last

/-- info: 'Minerva.Process.Deadlock.History.Hist.src_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.Hist.src_mem

/-- info: 'Minerva.Process.Deadlock.History.hist_irrefl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.hist_irrefl

/-- info: 'Minerva.Process.Deadlock.History.hist_iff_of_last' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.hist_iff_of_last

/-- info: 'Minerva.Process.Deadlock.History.hist_snoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.hist_snoc

/-- info: 'Minerva.Process.Deadlock.History.hist_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.hist_append

/-- info: 'Minerva.Process.Deadlock.History.persist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.persist

/-- info: 'Minerva.Process.Deadlock.History.hist_iff_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.History.hist_iff_exists
