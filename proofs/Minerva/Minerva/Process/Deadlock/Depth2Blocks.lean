import Minerva.Process.Deadlock.Depth2

/-!
# General depth-two blocks: deadlocks are rainbow cycles of the held-before graph

## The question

`Depth2` decides stuck reachability for blocks of at most two locks. A general
depth-two block holds one outer lock and runs several inner pairs under it:
`+a (+b₁ -b₁) ... (+bᵣ -bᵣ) -a`, with r ≥ 0. Its adjacent-acquire graph `lockGraph`
misses edges `a → bⱼ` for j ≥ 2, and the `Depth2` equivalence fails on it. Which graph
gives the exact verdict?

## What the module owns

* `gblock (a, bs)`: the block `+a`, then `+b -b` for each `b ∈ bs` in order, then `-a`.
  `Depth2Blocks P`: each script is a sequence of such blocks with `a ∉ bs`. It gives
  `WF`, `Balanced`, `Nested` and `NoReacquire`. `Depth2 P → Depth2Blocks P`
  (`depth2Blocks_of_depth2`).
* `heldBefore P a b t`: thread `t` acquires `b` at a prefix that holds `a`. For a
  `Depth2Blocks` script these are the pairs (outer lock, inner lock) of its blocks
  (`heldBefore_iff`). On `Depth2` it is `lockGraph` (`heldBefore_eq_lockGraph`).
* `lockGraph_subset_heldBefore`: every adjacent-acquire edge is a held-before edge, for
  every program. On `Depth2Blocks` the adjacent-acquire graph is sound but can be
  incomplete (`Depth2BlocksExamples.miss_pin`).
* Recognizer: `isDepth2Blocks`, one stack scan per thread (`scan`), with
  `isDepth2Blocks_iff`.
* Four-property form: `depth2Blocks_iff`. `Depth2Blocks P` holds exactly when `P` is
  `Nested`, `Balanced`, `NoReacquire` and `HeldDepthLe 2` (every prefix holds at most
  two locks). Both directions are proved, so the recognizer decides the four-property
  form too.
* Structure: `Depth2Blocks.holds_one`. A waiting thread that holds a lock holds exactly
  its outer lock, and (held, requested) is a `heldBefore` edge of its colour.
  `Depth2Blocks.holds_le_one`: a waiting thread holds no lock or exactly its outer lock.
* Forward: `rainbowCycle_of_stuck'`, as in `Depth2`. The private `Live`,
  `walk_of_transGen` and `transGen_of_walk` are copies of the private lemmas of the
  same names in `Depth2.lean`.
* Backward: `waitCycle_of_rainbowCycle'`, by a shortest rainbow cycle. On it, each
  cycle thread has no edge of its colour from its source into another cycle lock,
  except the successor (`shortest_chordless`). Phase one: each cycle thread runs the
  blocks before its cycle block, with every lock free. Phase two: each cycle thread
  takes its outer lock and runs the inner pairs before the first acquire of its
  successor. These pairs use no cycle lock, so they are free. The general runner is
  `reach_all`; `Reduction.reach_prefixes` and `Reduction.reach_acquire_all` run only
  `Reduction.block` words, so they do not apply to `gblock` words.
* Main: `stuck_reachable_iff_rainbowCycle'`, `deadlockFree_iff_no_rainbowCycle'`, and
  the checker bridge `stuck_iff_check'` by `toCGraph'` (`heldBefore_toCGraph'`, for
  every program).

## Non-claims

Nothing is claimed for depth three or more, for scripts that are not nested, for a Rust
source program, or for cost bounds. No NP-hardness, fixed-parameter or treewidth
statement is made. A block `(a, bs)` with `a ∈ bs` is outside the class. The recognizer
decides the block grammar and, by `depth2Blocks_iff`, its four-property form; it says
nothing about other programs. The checker and the recognizer take `Fin n` thread types
only. `heldBefore_toCGraph'` is exact for every program, but `stuck_iff_check'` needs
the `Depth2Blocks` premise. `RainbowCycle` keeps distinct sources; the walk form is
equivalent by `closedRainbowWalk_iff`. These are model theorems over the script
semantics of `Locks`.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The O62 slice, after the intake, 8 November 2026, Audit 1 (Q361). The
shortest-cycle route is the intake's second backward route, a deduction over our
semantics.
-/

namespace Minerva.Process.Deadlock.DepthTwoBlocks

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.DepthTwo

variable {L Θ : Type*}

/-! ## The block grammar -/

/-- The inner pairs `+b -b`, in order. -/
def inner (bs : List L) : List (Op L) :=
  bs.flatMap fun b => [.acquire b, .release b]

/-- A general depth-two block `+a (+b₁ -b₁) ... (+bᵣ -bᵣ) -a`. -/
def gblock (g : L × List L) : List (Op L) :=
  .acquire g.1 :: (inner g.2 ++ [.release g.1])

/-- Each script is a sequence of general depth-two blocks; no inner lock is the outer
lock. -/
def Depth2Blocks (P : Θ → List (Op L)) : Prop :=
  ∀ t, ∃ Gs : List (L × List L), P t = Gs.flatMap gblock ∧ ∀ g ∈ Gs, g.1 ∉ g.2

/-- The lock of an operation. -/
def lockOf : Op L → L
  | .acquire l => l
  | .release l => l

/-- One operation runs from the held set `H`: acquire a lock not held, release a held
lock. -/
def runOk (H : Finset L) : Op L → Prop
  | .acquire l => l ∉ H
  | .release l => l ∈ H

/-- Thread `t` acquires `b` at a prefix that holds `a`. -/
def heldBefore [DecidableEq L] (P : Θ → List (Op L)) (a b : L) (t : Θ) : Prop :=
  ∃ u v, P t = u ++ .acquire b :: v ∧ a ∈ held u

theorem inner_cons (b : L) (bs : List L) :
    inner (b :: bs) = .acquire b :: .release b :: inner bs := by
  simp [inner]

theorem gblock_append (a : L) (bs : List L) (r : List (Op L)) :
    gblock (a, bs) ++ r = .acquire a :: (inner bs ++ .release a :: r) := by
  simp [gblock]

theorem lockOf_mem_inner {bs : List L} {op : Op L} (h : op ∈ inner bs) : lockOf op ∈ bs := by
  simp only [inner, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨b, hb, rfl | rfl⟩ := h <;> exact hb

/-- The first occurrence of a member. -/
theorem first_split {b : L} : ∀ {l : List L}, b ∈ l → ∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ b ∉ l₁
  | x :: l, h => by
    by_cases hx : x = b
    · exact ⟨[], l, by simp [hx], by simp⟩
    · obtain ⟨l₁, l₂, rfl, hb⟩ := first_split (List.mem_of_ne_of_mem (Ne.symm hx) h)
      exact ⟨x :: l₁, l₂, rfl, by simp [Ne.symm hx, hb]⟩

section Shape

variable [DecidableEq L]

theorem along_mono {ok₁ ok₂ : Finset L → Op L → Prop} (h : ∀ H op, ok₁ H op → ok₂ H op) :
    ∀ (H : Finset L) (w : List (Op L)), Along ok₁ H w → Along ok₂ H w
  | _, [], _ => trivial
  | H, op :: w, ⟨h1, h2⟩ => ⟨h H op h1, along_mono h _ w h2⟩

/-- Inner pairs on locks outside `H` run from `H` and return to `H`. -/
theorem along_inner : ∀ {bs : List L} {H : Finset L}, (∀ b ∈ bs, b ∉ H) →
    Along runOk H (inner bs) ∧ (inner bs).foldl record H = H
  | [], H, _ => by simp [inner, Along]
  | b :: bs, H, h => by
    have hb : b ∉ H := h b (by simp)
    have ih := along_inner (bs := bs) (H := H) fun c hc => h c (by simp [hc])
    rw [inner_cons]
    simp only [Along, runOk, record, List.foldl_cons, Finset.mem_insert_self, true_and,
      Finset.erase_insert hb]
    exact ⟨⟨hb, ih.1⟩, ih.2⟩

/-- The outer acquire and the first inner pairs run from the empty set to `{a}`. -/
theorem along_open {a : L} {bs : List L} (ha : a ∉ bs) :
    Along runOk ∅ (.acquire a :: inner bs) ∧ (.acquire a :: inner bs).foldl record ∅ = {a} := by
  have hi := along_inner (bs := bs) (H := {a}) fun b hb hba => ha (by simp at hba; exact hba ▸ hb)
  simp only [Along, runOk, record, List.foldl_cons, Finset.notMem_empty, not_false_eq_true,
    true_and, insert_empty_eq]
  exact hi

/-- A block runs from the empty set and returns to it. -/
theorem along_gblock {g : L × List L} (hg : g.1 ∉ g.2) :
    Along runOk ∅ (gblock g) ∧ (gblock g).foldl record ∅ = ∅ := by
  obtain ⟨a, bs⟩ := g
  have ho := along_open hg
  have e : gblock (a, bs) = (.acquire a :: inner bs) ++ [.release a] := by simp [gblock]
  rw [e, along_append, List.foldl_append, ho.2]
  refine ⟨⟨ho.1, ?_⟩, ?_⟩ <;> simp [Along, runOk, record]

/-- A sequence of blocks runs from the empty set and returns to it. -/
theorem along_gblocks : ∀ {Gs : List (L × List L)}, (∀ g ∈ Gs, g.1 ∉ g.2) →
    Along runOk ∅ (Gs.flatMap gblock) ∧ (Gs.flatMap gblock).foldl record ∅ = ∅
  | [], _ => by simp [Along]
  | g :: Gs, h => by
    have hg := along_gblock (h g (by simp))
    have ih := along_gblocks (Gs := Gs) fun g' hg' => h g' (by simp [hg'])
    rw [List.flatMap_cons, along_append, List.foldl_append, hg.2]
    exact ⟨⟨hg.1, ih.1⟩, ih.2⟩

theorem Depth2Blocks.along {P : Θ → List (Op L)} (h : Depth2Blocks P) (t : Θ) :
    Along runOk ∅ (P t) := by
  obtain ⟨Gs, hP, hG⟩ := h t
  rw [hP]
  exact (along_gblocks hG).1

/-- A general depth-two program releases only held locks. -/
theorem Depth2Blocks.wf {P : Θ → List (Op L)} (h : Depth2Blocks P) : WF P := by
  rw [wf_iff]
  intro t
  refine along_mono (fun H op hop => ?_) ∅ _ (h.along t)
  cases op <;> simp_all [runOk, releaseOk]

/-- A general depth-two program ends with no lock held. -/
theorem Depth2Blocks.balanced {P : Θ → List (Op L)} (h : Depth2Blocks P) : Balanced P := by
  intro t
  obtain ⟨Gs, hP, hG⟩ := h t
  rw [hP]
  exact (along_gblocks hG).2

/-- A general depth-two program never acquires a lock that it holds. -/
theorem Depth2Blocks.noReacquire {P : Θ → List (Op L)} (h : Depth2Blocks P) :
    NoReacquire P := by
  intro i u l v hP
  have := (along_iff runOk ∅ (P i)).mp (h.along i) u (.acquire l) v hP
  simpa [runOk, held] using this

omit [DecidableEq L] in
theorem stackOk_inner (st : List L) (rest : List (Op L)) :
    ∀ bs : List L, StackOk st (inner bs ++ rest) ↔ StackOk st rest
  | [] => by simp [inner]
  | b :: bs => by
    rw [inner_cons]
    simp [StackOk, stackOk_inner st rest bs]

omit [DecidableEq L] in
theorem stackOk_gblocks : ∀ (Gs : List (L × List L)) (st : List L),
    StackOk st (Gs.flatMap gblock)
  | [], _ => trivial
  | (a, bs) :: Gs, st => by
    rw [List.flatMap_cons, gblock_append]
    simp only [StackOk]
    rw [stackOk_inner]
    simp only [StackOk, List.head?_cons, List.tail_cons, true_and]
    exact stackOk_gblocks Gs st

omit [DecidableEq L] in
/-- A general depth-two program releases in reverse order of acquisition. -/
theorem Depth2Blocks.nested {P : Θ → List (Op L)} (h : Depth2Blocks P) : Nested P := by
  intro t
  obtain ⟨Gs, hP, -⟩ := h t
  rw [hP]
  exact stackOk_gblocks Gs []

omit [DecidableEq L] in
theorem inner_split {a l : L} :
    ∀ {bs : List L} {rest u r : List (Op L)},
      inner bs ++ .release a :: rest = u ++ .acquire l :: r →
        (∃ bs₁ bs₂, bs = bs₁ ++ l :: bs₂ ∧ u = inner bs₁) ∨
          (∃ u', u = inner bs ++ .release a :: u' ∧ rest = u' ++ .acquire l :: r)
  | [], rest, u, r, h => by
    simp only [inner, List.flatMap_nil, List.nil_append] at h ⊢
    match u, h with
    | [], h => simp at h
    | x :: u', h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      exact Or.inr ⟨u', rfl, h⟩
  | b :: bs, rest, u, r, h => by
    rw [inner_cons] at h ⊢
    match u, h with
    | [], h =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq, Op.acquire.injEq] at h
      exact Or.inl ⟨[], bs, by simp [h.1], by simp [inner]⟩
    | [x], h => simp at h
    | x :: y :: u'', h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      rcases inner_split h with ⟨bs₁, bs₂, rfl, rfl⟩ | ⟨u', rfl, hr⟩
      · exact Or.inl ⟨b :: bs₁, bs₂, rfl, by simp [inner_cons]⟩
      · exact Or.inr ⟨u', by simp, hr⟩

omit [DecidableEq L] in
/-- An acquire in a sequence of blocks is an outer acquire or an inner acquire. -/
theorem gblocks_split {l : L} :
    ∀ {Gs : List (L × List L)} {u r : List (Op L)},
      Gs.flatMap gblock = u ++ .acquire l :: r →
        (∃ pre bs post, Gs = pre ++ (l, bs) :: post ∧ u = pre.flatMap gblock) ∨
        (∃ pre a bs₁ bs₂ post, Gs = pre ++ (a, bs₁ ++ l :: bs₂) :: post ∧
          u = pre.flatMap gblock ++ .acquire a :: inner bs₁)
  | [], u, r, h => by simp at h
  | (a, bs) :: Gs, u, r, h => by
    rw [List.flatMap_cons, gblock_append] at h
    match u, h with
    | [], h =>
      simp only [List.nil_append, List.cons.injEq, Op.acquire.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact Or.inl ⟨[], bs, Gs, rfl, by simp⟩
    | x :: u', h =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rcases inner_split h with ⟨bs₁, bs₂, rfl, rfl⟩ | ⟨u'', rfl, hr⟩
      · exact Or.inr ⟨[], a, bs₁, bs₂, Gs, rfl, by simp⟩
      · rcases gblocks_split hr with ⟨pre, bs', post, rfl, rfl⟩ |
          ⟨pre, a', bs₁, bs₂, post, rfl, rfl⟩
        · exact Or.inl ⟨(a, bs) :: pre, bs', post, rfl, by simp [gblock]⟩
        · exact Or.inr ⟨(a, bs) :: pre, a', bs₁, bs₂, post, rfl, by simp [gblock]⟩

theorem held_inside {pre : List (L × List L)} {a : L} {bs₁ : List L}
    (hpre : ∀ g ∈ pre, g.1 ∉ g.2) (ha : a ∉ bs₁) :
    held (pre.flatMap gblock ++ .acquire a :: inner bs₁) = {a} := by
  rw [held, List.foldl_append, (along_gblocks hpre).2]
  exact (along_open ha).2

/-- The held-before edges of a sequence of blocks are its (outer, inner) pairs. -/
theorem heldBefore_iff {P : Θ → List (Op L)} {t : Θ} {Gs : List (L × List L)}
    (hP : P t = Gs.flatMap gblock) (hG : ∀ g ∈ Gs, g.1 ∉ g.2) {a b : L} :
    heldBefore P a b t ↔ ∃ bs, (a, bs) ∈ Gs ∧ b ∈ bs := by
  constructor
  · rintro ⟨u, v, hu, ha⟩
    rw [hP] at hu
    rcases gblocks_split hu with ⟨pre, bs, post, rfl, rfl⟩ |
      ⟨pre, a', bs₁, bs₂, post, rfl, rfl⟩
    · rw [held, (along_gblocks fun g hg => hG g (by simp [hg])).2] at ha
      simp at ha
    · have hg := hG (a', bs₁ ++ b :: bs₂) (by simp)
      have hpre : ∀ g ∈ pre, g.1 ∉ g.2 := fun g hg => hG g (by simp [hg])
      have ha' : a' ∉ bs₁ := fun h => hg (by simp [h])
      rw [held_inside hpre ha'] at ha
      rw [Finset.mem_singleton] at ha
      subst ha
      exact ⟨bs₁ ++ b :: bs₂, by simp, by simp⟩
  · rintro ⟨bs, hmem, hb⟩
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    obtain ⟨bs₁, bs₂, rfl⟩ := List.append_of_mem hb
    have hg := hG (a, bs₁ ++ b :: bs₂) (by simp)
    have hpre : ∀ g ∈ pre, g.1 ∉ g.2 := fun g hg => hG g (by simp [hg])
    have ha' : a ∉ bs₁ := fun h => hg (by simp [h])
    refine ⟨pre.flatMap gblock ++ .acquire a :: inner bs₁,
      .release b :: (inner bs₂ ++ .release a :: post.flatMap gblock), ?_, ?_⟩
    · rw [hP]
      simp [gblock, inner]
    · rw [held_inside hpre ha']
      simp

/-- General depth-two structure: a thread that waits at an acquire of `l` and holds `a`
holds exactly `a`, and `a → l` is a held-before edge of its colour. -/
theorem Depth2Blocks.holds_one {P : Θ → List (Op L)} (h : Depth2Blocks P) {s : State L Θ}
    (hs : Tracks P s) {i : Θ} {l a : L} {r : List (Op L)}
    (hi : s.program i = .acquire l :: r) (ha : s.holder a = some i) :
    (∀ x, s.holder x = some i ↔ x = a) ∧ heldBefore P a l i := by
  obtain ⟨u, hu, hH⟩ := hs i
  rw [hi] at hu
  refine ⟨?_, ⟨u, r, hu, (hH a).mp ha⟩⟩
  obtain ⟨Gs, hP, hG⟩ := h i
  rw [hP] at hu
  have hmem := (hH a).mp ha
  rcases gblocks_split hu with ⟨pre, bs, post, rfl, rfl⟩ |
    ⟨pre, a', bs₁, bs₂, post, rfl, rfl⟩
  · rw [held, (along_gblocks fun g hg => hG g (by simp [hg])).2] at hmem
    simp at hmem
  · have hg := hG (a', bs₁ ++ l :: bs₂) (by simp)
    have hpre : ∀ g ∈ pre, g.1 ∉ g.2 := fun g hg => hG g (by simp [hg])
    have ha' : a' ∉ bs₁ := fun h => hg (by simp [h])
    have hheld := held_inside hpre ha'
    rw [hheld, Finset.mem_singleton] at hmem
    subst hmem
    intro x
    rw [hH x, hheld, Finset.mem_singleton]

/-- A waiting thread holds no lock or exactly one, its outer lock. -/
theorem Depth2Blocks.holds_le_one {P : Θ → List (Op L)} (h : Depth2Blocks P) {s : State L Θ}
    (hs : Tracks P s) {i : Θ} {l : L} {r : List (Op L)}
    (hi : s.program i = .acquire l :: r) :
    (∀ x, s.holder x ≠ some i) ∨
      ∃ a, (∀ x, s.holder x = some i ↔ x = a) ∧ heldBefore P a l i := by
  by_cases hx : ∃ a, s.holder a = some i
  · obtain ⟨a, ha⟩ := hx
    exact Or.inr ⟨a, h.holds_one hs hi ha⟩
  · exact Or.inl fun x hx' => hx ⟨x, hx'⟩

/-! ## Short blocks are general blocks -/

/-- A short block as a general block. -/
def toGBlock : List L → Option (L × List L)
  | [] => none
  | a :: bs => some (a, bs)

omit [DecidableEq L] in
theorem flatMap_short : ∀ {Bs : List (List L)}, (∀ B ∈ Bs, ShortBlock B) →
    Bs.flatMap block = (Bs.filterMap toGBlock).flatMap gblock ∧
      ∀ g ∈ Bs.filterMap toGBlock, g.1 ∉ g.2
  | [], _ => by simp
  | B :: Bs, h => by
    obtain ⟨ih1, ih2⟩ := flatMap_short (Bs := Bs) fun C hC => h C (by simp [hC])
    match B, h B (by simp) with
    | [], _ => exact ⟨by simp [block, toGBlock, ih1], by simpa [toGBlock] using ih2⟩
    | [x], _ =>
      refine ⟨by simp [block, toGBlock, gblock, inner, ih1], ?_⟩
      simpa [toGBlock] using ih2
    | [x, y], ⟨hnd, _⟩ =>
      refine ⟨by simp [block, toGBlock, gblock, inner, ih1], ?_⟩
      simp only [List.filterMap_cons, toGBlock, List.mem_cons, forall_eq_or_imp]
      exact ⟨by simpa using hnd, ih2⟩
    | _ :: _ :: _ :: _, ⟨_, hlen⟩ => simp at hlen

omit [DecidableEq L] in
/-- Every `Depth2` program is a general depth-two program. -/
theorem depth2Blocks_of_depth2 {P : Θ → List (Op L)} (h : Depth2 P) : Depth2Blocks P := by
  intro t
  obtain ⟨Bs, hP, hBs⟩ := h t
  obtain ⟨h1, h2⟩ := flatMap_short hBs
  exact ⟨_, hP.trans h1, h2⟩

/-- On `Depth2`, the held-before graph is the adjacent-acquire graph. -/
theorem heldBefore_eq_lockGraph {P : Θ → List (Op L)} (h : Depth2 P) :
    heldBefore P = lockGraph P := by
  funext a b t
  apply propext
  obtain ⟨Bs, hP, hBs⟩ := h t
  obtain ⟨h1, h2⟩ := flatMap_short hBs
  rw [heldBefore_iff (hP.trans h1) h2]
  unfold lockGraph
  rw [hP, mem_pairs_blocks fun B hB => (hBs B hB).2]
  constructor
  · rintro ⟨bs, hmem, hb⟩
    obtain ⟨B, hB, hBeq⟩ := List.mem_filterMap.mp hmem
    match B, hBeq, (hBs B hB).2 with
    | x :: bs', hx, hlen =>
      simp only [toGBlock, Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨h1, h2⟩ := hx
      subst h1 h2
      match bs', hb, hlen with
      | [y], hy, _ =>
        rw [List.mem_singleton] at hy
        subst hy
        exact hB
      | _ :: _ :: _, _, hlen => simp at hlen
  · intro hB
    exact ⟨[b], List.mem_filterMap.mpr ⟨[a, b], hB, rfl⟩, by simp⟩

/-! ## The recognizer -/

/-- One stack scan. The state is the outer lock held, if any. -/
def scan : Option L → List (Op L) → Bool
  | none, [] => true
  | none, .acquire a :: r => scan (some a) r
  | none, .release _ :: _ => false
  | some _, [] => false
  | some a, .acquire b :: .release c :: r => (c == b && b != a) && scan (some a) r
  | some _, [.acquire _] => false
  | some _, .acquire _ :: .acquire _ :: _ => false
  | some a, .release c :: r => c == a && scan none r

/-- What `scan` accepts: a sequence of blocks, or the rest of an open block. -/
def Shape : Option L → List (Op L) → Prop
  | none, w => ∃ Gs : List (L × List L), w = Gs.flatMap gblock ∧ ∀ g ∈ Gs, g.1 ∉ g.2
  | some a, w => ∃ (bs : List L) (Gs : List (L × List L)), a ∉ bs ∧
      w = inner bs ++ .release a :: Gs.flatMap gblock ∧
      ∀ g ∈ Gs, g.1 ∉ g.2

theorem scan_iff : ∀ (o : Option L) (w : List (Op L)), scan o w = true ↔ Shape o w
  | none, [] => ⟨fun _ => ⟨[], rfl, by simp⟩, fun _ => rfl⟩
  | none, .acquire a :: r => by
    rw [show scan none (.acquire a :: r) = scan (some a) r from rfl, scan_iff (some a) r]
    constructor
    · rintro ⟨bs, Gs, ha, rfl, hG⟩
      exact ⟨(a, bs) :: Gs, by simp [gblock], List.forall_mem_cons.mpr ⟨ha, hG⟩⟩
    · rintro ⟨Gs, hw, hG⟩
      match Gs, hw, hG with
      | (a', bs) :: Gs, hw, hG =>
        rw [List.flatMap_cons, gblock_append, List.cons.injEq, Op.acquire.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨bs, Gs, (List.forall_mem_cons.mp hG).1, rfl, (List.forall_mem_cons.mp hG).2⟩
  | none, .release c :: r => by
    refine ⟨fun h => absurd h (by simp [scan]), ?_⟩
    rintro ⟨Gs, hw, -⟩
    match Gs, hw with
    | (a', bs) :: Gs, hw =>
      rw [List.flatMap_cons, gblock_append] at hw
      simp at hw
  | some a, [] => by
    refine ⟨fun h => absurd h (by simp [scan]), ?_⟩
    rintro ⟨bs, Gs, -, hw, -⟩
    simp at hw
  | some a, .acquire b :: .release c :: r => by
    rw [show scan (some a) (.acquire b :: .release c :: r) =
      ((c == b && b != a) && scan (some a) r) from rfl, Bool.and_eq_true, Bool.and_eq_true,
      scan_iff (some a) r, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨⟨rfl, hba⟩, bs, Gs, ha, rfl, hG⟩
      exact ⟨c :: bs, Gs, by simp [ha, Ne.symm hba], by simp [inner_cons], hG⟩
    · rintro ⟨bs, Gs, ha, hw, hG⟩
      match bs, ha, hw with
      | [], _, hw => simp [inner] at hw
      | b' :: bs, ha, hw =>
        rw [inner_cons] at hw
        simp only [List.cons_append, List.cons.injEq, Op.acquire.injEq, Op.release.injEq] at hw
        obtain ⟨rfl, rfl, rfl⟩ := hw
        simp only [List.mem_cons, not_or] at ha
        exact ⟨⟨rfl, Ne.symm ha.1⟩, bs, Gs, ha.2, rfl, hG⟩
  | some a, [.acquire b] => by
    refine ⟨fun h => absurd h (by simp [scan]), ?_⟩
    rintro ⟨bs, Gs, -, hw, -⟩
    match bs, hw with
    | [], hw => simp [inner] at hw
    | b' :: bs, hw =>
      rw [inner_cons] at hw
      simp at hw
  | some a, .acquire b :: .acquire d :: r => by
    refine ⟨fun h => absurd h (by simp [scan]), ?_⟩
    rintro ⟨bs, Gs, -, hw, -⟩
    match bs, hw with
    | [], hw => simp [inner] at hw
    | b' :: bs, hw =>
      rw [inner_cons] at hw
      simp at hw
  | some a, .release c :: r => by
    rw [show scan (some a) (.release c :: r) = (c == a && scan none r) from rfl,
      Bool.and_eq_true, scan_iff none r, beq_iff_eq]
    constructor
    · rintro ⟨rfl, Gs, rfl, hG⟩
      exact ⟨[], Gs, by simp, by simp [inner], hG⟩
    · rintro ⟨bs, Gs, -, hw, hG⟩
      match bs, hw with
      | [], hw =>
        simp only [inner, List.flatMap_nil, List.nil_append, List.cons.injEq,
          Op.release.injEq] at hw
        exact ⟨hw.1, Gs, hw.2, hG⟩
      | b' :: bs, hw =>
        rw [inner_cons] at hw
        simp at hw

/-- The recognizer: one stack scan per thread. -/
def isDepth2Blocks {n : ℕ} (P : Fin n → List (Op L)) : Bool :=
  (List.finRange n).all fun t => scan none (P t)

/-- The recognizer decides `Depth2Blocks`. -/
theorem isDepth2Blocks_iff {n : ℕ} (P : Fin n → List (Op L)) :
    isDepth2Blocks P = true ↔ Depth2Blocks P := by
  simp only [isDepth2Blocks, List.all_eq_true, List.mem_finRange, true_implies, scan_iff]
  rfl

/-! ## The four-property form -/

/-- Every prefix of every script holds at most `k` locks. -/
def HeldDepthLe (k : ℕ) (P : Θ → List (Op L)) : Prop :=
  ∀ t u v, P t = u ++ v → (held u).card ≤ k

/-- The held set at a `scan` state. -/
def initHeld : Option L → Finset L
  | none => ∅
  | some a => {a}

/-- The lock stack at a `scan` state. -/
def initStack : Option L → List L
  | none => []
  | some a => [a]

omit [DecidableEq L] in
theorem stackOk_cons_cons {st : List L} {b c : L} {r : List (Op L)} :
    StackOk st (.acquire b :: .release c :: r) ↔ b = c ∧ StackOk st r := by
  simp [StackOk]

/-- An accepted word never holds more than two locks. -/
theorem scan_depth : ∀ (o : Option L) (w : List (Op L)), scan o w = true →
    ∀ u v, w = u ++ v → (u.foldl record (initHeld o)).card ≤ 2
  | none, [], _, u, v, hw => by
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hw.symm
    simp [initHeld]
  | none, .acquire a :: r, h, u, v, hw => by
    match u, hw with
    | [], _ => simp [initHeld]
    | x :: u', hw =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      have := scan_depth (some a) r h u' v hw
      simpa [initHeld, record] using this
  | none, .release _ :: _, h, _, _, _ => by simp [scan] at h
  | some _, [], h, _, _, _ => by simp [scan] at h
  | some a, .acquire b :: .release c :: r, h, u, v, hw => by
    rw [show scan (some a) (.acquire b :: .release c :: r) =
      ((c == b && b != a) && scan (some a) r) from rfl, Bool.and_eq_true, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨rfl, hba⟩, h⟩ := h
    have e : (insert c ({a} : Finset L)).erase c = {a} :=
      Finset.erase_insert (by simpa using hba)
    match u, hw with
    | [], _ => simp [initHeld]
    | [x], hw =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hw
      obtain ⟨rfl, -⟩ := hw
      simp only [initHeld, List.foldl_cons, List.foldl_nil, record]
      exact (Finset.card_insert_le _ _).trans (by simp)
    | x :: y :: u'', hw =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, rfl, hw⟩ := hw
      have := scan_depth (some a) r h u'' v hw
      simp only [initHeld, List.foldl_cons, record, e] at this ⊢
      exact this
  | some _, [.acquire _], h, _, _, _ => by simp [scan] at h
  | some _, .acquire _ :: .acquire _ :: _, h, _, _, _ => by simp [scan] at h
  | some a, .release c :: r, h, u, v, hw => by
    rw [show scan (some a) (.release c :: r) = (c == a && scan none r) from rfl,
      Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    match u, hw with
    | [], _ => simp [initHeld]
    | x :: u', hw =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl, hw⟩ := hw
      have := scan_depth none r h u' v hw
      simpa [initHeld, record] using this

/-- A nested, balanced, re-acquire-free word of held depth at most two is accepted. -/
theorem scan_of_props : ∀ (o : Option L) (w : List (Op L)), StackOk (initStack o) w →
    w.foldl record (initHeld o) = ∅ →
    (∀ u l v, w = u ++ .acquire l :: v → l ∉ u.foldl record (initHeld o)) →
    (∀ u v, w = u ++ v → (u.foldl record (initHeld o)).card ≤ 2) → scan o w = true
  | none, [], _, _, _, _ => rfl
  | none, .acquire a :: r, hs, hb, hn, hd => by
    show scan (some a) r = true
    have e : ∀ x : List (Op L), (.acquire a :: x).foldl record (initHeld none) =
        x.foldl record (initHeld (some a)) := fun x => by simp [initHeld, record]
    refine scan_of_props (some a) r (by simpa [StackOk, initStack] using hs)
      (by rw [← e]; exact hb) (fun u l v hw => ?_) (fun u v hw => ?_)
    · rw [← e]
      exact hn (.acquire a :: u) l v (by simp [hw])
    · rw [← e]
      exact hd (.acquire a :: u) v (by simp [hw])
  | none, .release _ :: _, hs, _, _, _ => by simp [StackOk, initStack] at hs
  | some _, [], _, hb, _, _ => by simp [initHeld] at hb
  | some a, .acquire b :: .release c :: r, hs, hb, hn, hd => by
    have hba : b ≠ a := by simpa [initHeld] using hn [] b (.release c :: r) rfl
    obtain ⟨rfl, hs'⟩ := stackOk_cons_cons.mp hs
    have e : ∀ x : List (Op L), (.acquire b :: .release b :: x).foldl record (initHeld (some a)) =
        x.foldl record (initHeld (some a)) := fun x => by
      simp only [initHeld, List.foldl_cons, record]
      rw [Finset.erase_insert (by simpa using hba)]
    rw [show scan (some a) (.acquire b :: .release b :: r) =
      ((b == b && b != a) && scan (some a) r) from rfl, Bool.and_eq_true, Bool.and_eq_true,
      beq_iff_eq, bne_iff_ne]
    refine ⟨⟨rfl, hba⟩, scan_of_props (some a) r hs' (by rw [← e]; exact hb)
      (fun u l v hw => ?_) (fun u v hw => ?_)⟩
    · rw [← e]
      exact hn (.acquire b :: .release b :: u) l v (by simp [hw])
    · rw [← e]
      exact hd (.acquire b :: .release b :: u) v (by simp [hw])
  | some _, [.acquire _], _, hb, _, _ => by simp [initHeld, record] at hb
  | some a, .acquire b :: .acquire d :: r, _, _, hn, hd => by
    have h1 : b ∉ ({a} : Finset L) := by simpa [initHeld] using hn [] b _ rfl
    have h2 : d ∉ insert b ({a} : Finset L) := by
      simpa [initHeld, record] using hn [.acquire b] d r rfl
    have h3 := hd [.acquire b, .acquire d] r rfl
    simp only [initHeld, List.foldl_cons, List.foldl_nil, record] at h3
    rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1,
      Finset.card_singleton] at h3
    omega
  | some a, .release c :: r, hs, hb, hn, hd => by
    have hca : c = a := by simpa [StackOk, initStack] using hs.1.symm
    subst hca
    have e : ∀ x : List (Op L), (.release c :: x).foldl record (initHeld (some c)) =
        x.foldl record (initHeld none) := fun x => by simp [initHeld, record]
    rw [show scan (some c) (.release c :: r) = (c == c && scan none r) from rfl,
      Bool.and_eq_true, beq_iff_eq]
    refine ⟨rfl, scan_of_props none r hs.2 (by rw [← e]; exact hb)
      (fun u l v hw => ?_) (fun u v hw => ?_)⟩
    · rw [← e]
      exact hn (.release c :: u) l v (by simp [hw])
    · rw [← e]
      exact hd (.release c :: u) v (by simp [hw])

/-- A general depth-two program holds at most two locks at each prefix. -/
theorem Depth2Blocks.heldDepthLe {P : Θ → List (Op L)} (h : Depth2Blocks P) :
    HeldDepthLe 2 P := fun t u v hw =>
  scan_depth none (P t) ((scan_iff none (P t)).mpr (h t)) u v hw

/-- The four-property form: `Depth2Blocks` is exactly nested, balanced, re-acquire-free
scripts of held depth at most two. -/
theorem depth2Blocks_iff {P : Θ → List (Op L)} :
    Depth2Blocks P ↔ Nested P ∧ Balanced P ∧ NoReacquire P ∧ HeldDepthLe 2 P := by
  constructor
  · intro h
    exact ⟨h.nested, h.balanced, h.noReacquire, h.heldDepthLe⟩
  · rintro ⟨hn, hb, hr, hd⟩ t
    exact (scan_iff none (P t)).mp (scan_of_props none (P t) (hn t) (hb t)
      (fun u l v hw => hr t u l v hw) (fun u v hw => hd t u v hw))

/-! ## The adjacent-acquire graph is sound -/

omit [DecidableEq L] in
theorem mem_pairs_split {a b : L} : ∀ {w : List (Op L)}, (a, b) ∈ pairs w →
    ∃ u v, w = u ++ .acquire a :: .acquire b :: v
  | [], h => by simp [pairs] at h
  | .release c :: r, h => by
    obtain ⟨u, v, rfl⟩ := mem_pairs_split (w := r) (by simpa [pairs] using h)
    exact ⟨.release c :: u, v, rfl⟩
  | [.acquire c], h => by simp [pairs] at h
  | .acquire c :: .release d :: r, h => by
    obtain ⟨u, v, hw⟩ := mem_pairs_split (w := .release d :: r) (by simpa [pairs] using h)
    exact ⟨.acquire c :: u, v, by rw [hw]; rfl⟩
  | .acquire c :: .acquire d :: r, h => by
    simp only [pairs, List.singleton_append, List.mem_cons] at h
    rcases h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨[], r, rfl⟩
    · obtain ⟨u, v, hw⟩ := mem_pairs_split (w := .acquire d :: r) (by simpa [pairs] using h)
      exact ⟨.acquire c :: u, v, by rw [hw]; rfl⟩

/-- Every adjacent-acquire edge is a held-before edge, for every program. On
`Depth2Blocks` the adjacent-acquire graph is sound and can be incomplete (`miss_pin`). -/
theorem lockGraph_subset_heldBefore (P : Θ → List (Op L)) :
    ∀ a b t, lockGraph P a b t → heldBefore P a b t := by
  intro a b t h
  obtain ⟨u, v, hw⟩ := mem_pairs_split h
  refine ⟨u ++ [.acquire a], v, by rw [hw]; simp, ?_⟩
  rw [held_append]
  exact Finset.mem_insert_self _ _

end Shape

/-! ## Shortest rainbow cycles -/

section Shortest

variable {E : L → L → Θ → Prop}

theorem walk_concat : ∀ {a m b : L} {xs ys : List (L × L × Θ)},
    Walk E a m xs → Walk E m b ys → Walk E a b (xs ++ ys)
  | a, m, _, [], _, h1, h2 => by
    obtain rfl : a = m := h1
    exact h2
  | _, _, _, _ :: _, _, ⟨h1, h2, h3⟩, h4 => ⟨h1, h2, walk_concat h3 h4⟩

/-- A rainbow cycle at `a` with edge list `es`. -/
def RC (E : L → L → Θ → Prop) (a : L) (es : List (L × L × Θ)) : Prop :=
  es ≠ [] ∧ Walk E a a es ∧ (es.map (·.1)).Nodup ∧ (es.map (·.2.2)).Nodup

/-- A rainbow cycle of least length. -/
theorem shortest (hc : RainbowCycle E) :
    ∃ a es, RC E a es ∧ ∀ a' es', RC E a' es' → es.length ≤ es'.length := by
  classical
  have hex : ∃ k a es, RC E a es ∧ es.length = k := by
    obtain ⟨a, es, h⟩ := hc
    exact ⟨_, a, es, h, rfl⟩
  obtain ⟨a, es, hrc, hlen⟩ := Nat.find_spec hex
  refine ⟨a, es, hrc, fun a' es' h' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨a', es', h', rfl⟩

/-- On a shortest rainbow cycle, an edge of the colour of `e` from its source to a cycle
lock ends at the source or at the successor. -/
theorem shortest_chordless {a : L} {es : List (L × L × Θ)} (hrc : RC E a es)
    (hmin : ∀ a' es', RC E a' es' → es.length ≤ es'.length) {e : L × L × Θ} (he : e ∈ es)
    {c : L} (hE : E e.1 c e.2.2) (hc : c ∈ es.map (·.1)) : c = e.1 ∨ c = e.2.1 := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨hne1, hne2⟩ := hne
  obtain ⟨-, hw, hsrc, hcol⟩ := hrc
  obtain ⟨A, B, rfl⟩ := List.append_of_mem he
  have hperm : (A ++ e :: B).Perm (e :: (B ++ A)) :=
    List.perm_middle.trans (List.perm_append_comm.cons e)
  obtain ⟨m, hA, hB⟩ := walk_append hw
  obtain ⟨hm, -, hB'⟩ := hB
  subst hm
  have hrest : Walk E e.2.1 e.1 (B ++ A) := walk_concat hB' hA
  have hc' : c ∈ (B ++ A).map (·.1) := by
    have := (hperm.map (·.1)).subset hc
    simp only [List.map_cons, List.mem_cons] at this
    exact this.resolve_left hne1
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc'
  obtain ⟨R₁, R₂, hR⟩ := List.append_of_mem hf
  rw [hR] at hrest
  obtain ⟨m, hR₁, hfR⟩ := walk_append hrest
  have hfm : f.1 = m := hfR.1
  subst hfm
  cases R₁ with
  | nil => exact hne2 hR₁.symm
  | cons g R₁ =>
    have hsub : (f :: R₂).Sublist (B ++ A) := by
      rw [hR]
      exact List.sublist_append_right _ _
    have hsrc' := (hperm.map (·.1)).nodup_iff.mp hsrc
    have hcol' := (hperm.map (·.2.2)).nodup_iff.mp hcol
    have hnew : RC E e.1 ((e.1, f.1, e.2.2) :: f :: R₂) := by
      refine ⟨List.cons_ne_nil _ _, ⟨rfl, hE, hfR⟩, ?_, ?_⟩
      · exact hsrc'.sublist ((hsub.map _).cons_cons _)
      · exact hcol'.sublist ((hsub.map _).cons_cons _)
    have := hmin _ _ hnew
    have hl := congrArg List.length hR
    simp only [List.length_append, List.length_cons] at hl this
    omega

end Shortest

/-! ## Running segments -/

section Run

variable [DecidableEq L] [DecidableEq Θ]

/-- A thread runs a segment whose locks no other thread holds. -/
theorem reach_seq {i : Θ} :
    ∀ {s : State L Θ} {H : Finset L} {w rest : List (Op L)},
      s.program i = w ++ rest → Along runOk H w → (∀ x, s.holder x = some i ↔ x ∈ H) →
      (∀ op ∈ w, ∀ j, j ≠ i → s.holder (lockOf op) ≠ some j) →
      ∃ t, system.Reach s t ∧ t.program = Function.update s.program i rest ∧
        (∀ x, t.holder x = some i ↔ x ∈ w.foldl record H) ∧
        ∀ x j, j ≠ i → (t.holder x = some j ↔ s.holder x = some j)
  | s, H, [], rest, hp, _, hH, _ => by
    refine ⟨s, .refl _ _, ?_, hH, fun _ _ _ => Iff.rfl⟩
    rw [List.nil_append] at hp
    rw [← hp, Function.update_eq_self]
  | s, H, .acquire l :: w, rest, hp, ⟨hok, hw⟩, hH, hfree => by
    have hl : s.holder l = none := by
      cases hsl : s.holder l with
      | none => rfl
      | some j =>
        by_cases hj : j = i
        · subst hj
          exact absurd ((hH l).mp hsl) hok
        · exact absurd hsl (hfree (.acquire l) (by simp) j hj)
    have hstep : system.step s i ⟨Function.update s.program i (w ++ rest),
        Function.update s.holder l (some i)⟩ :=
      fire_eq_some_iff.mpr (Or.inl ⟨l, _, by simpa using hp, hl, rfl⟩)
    obtain ⟨t, ht, hp', hHi, hHo⟩ := reach_seq (i := i)
      (s := ⟨Function.update s.program i (w ++ rest), Function.update s.holder l (some i)⟩)
      (H := insert l H) (w := w) (rest := rest) (by simp) hw
      (fun x => by
        by_cases hx : x = l
        · subst hx
          simp
        · simp [hx, hH x])
      (fun op hop j hj => by
        by_cases hx : lockOf op = l
        · simp [hx, Ne.symm hj]
        · simpa [hx] using hfree op (by simp [hop]) j hj)
    refine ⟨t, LTS.Reach.head hstep ht, by simp [hp'], hHi, fun x j hj => ?_⟩
    rw [hHo x j hj]
    by_cases hx : x = l
    · subst hx
      simp [hl, Ne.symm hj]
    · simp [hx]
  | s, H, .release l :: w, rest, hp, ⟨hok, hw⟩, hH, hfree => by
    have hl : s.holder l = some i := (hH l).mpr hok
    have hstep : system.step s i ⟨Function.update s.program i (w ++ rest),
        Function.update s.holder l none⟩ :=
      fire_eq_some_iff.mpr (Or.inr ⟨l, _, by simpa using hp, hl, rfl⟩)
    obtain ⟨t, ht, hp', hHi, hHo⟩ := reach_seq (i := i)
      (s := ⟨Function.update s.program i (w ++ rest), Function.update s.holder l none⟩)
      (H := H.erase l) (w := w) (rest := rest) (by simp) hw
      (fun x => by
        by_cases hx : x = l
        · subst hx
          simp
        · simp [hx, hH x])
      (fun op hop j hj => by
        by_cases hx : lockOf op = l
        · simp [hx]
        · simpa [hx] using hfree op (by simp [hop]) j hj)
    refine ⟨t, LTS.Reach.head hstep ht, by simp [hp'], hHi, fun x j hj => ?_⟩
    rw [hHo x j hj]
    by_cases hx : x = l
    · subst hx
      simp [hl, Ne.symm hj]
    · simp [hx]

/-- From a state with every lock free, listed threads run segments one after another.
A segment touches no lock that another segment keeps. -/
theorem reach_all {s₀ : State L Θ} {w R : Θ → List (Op L)} {F : Θ → Finset L}
    (hprog : ∀ i, s₀.program i = w i ++ R i) (hfree : ∀ x, s₀.holder x = none)
    (hw : ∀ i, Along runOk ∅ (w i)) (hF : ∀ i, (w i).foldl record ∅ = F i)
    (hdisj : ∀ i j, i ≠ j → ∀ op ∈ w i, lockOf op ∉ F j) :
    ∀ ts : List Θ, ts.Nodup → ∃ s, system.Reach s₀ s ∧
      (∀ i, s.program i = if i ∈ ts then R i else s₀.program i) ∧
        ∀ x j, s.holder x = some j ↔ j ∈ ts ∧ x ∈ F j
  | [], _ => ⟨s₀, .refl _ _, by simp, by simp [hfree]⟩
  | t :: ts, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨s, hs, hprog', hH⟩ := reach_all hprog hfree hw hF hdisj ts hnd.2
    obtain ⟨s', hs', hp', hHi, hHo⟩ := reach_seq (i := t) (s := s) (H := ∅) (w := w t)
      (rest := R t) (by rw [hprog', if_neg hnd.1, hprog]) (hw t)
      (fun x => by
        rw [hH]
        simp only [Finset.notMem_empty, iff_false, not_and]
        exact fun hj => absurd hj hnd.1)
      (fun op hop j hj hsj => hdisj t j (Ne.symm hj) op hop ((hH _ j).mp hsj).2)
    refine ⟨s', hs.trans hs', fun i => ?_, fun x j => ?_⟩
    · rw [hp']
      by_cases hit : i = t
      · subst hit
        simp
      · simp [hprog' i, hit]
    · by_cases hjt : j = t
      · subst hjt
        rw [hHi, hF]
        simp
      · rw [hHo x j hjt, hH]
        simp [hjt]

end Run

/-! ## Stuck states are rainbow cycles of the held-before graph -/

section Main

variable [DecidableEq L] [DecidableEq Θ]

/-- A waiting thread that holds a lock, as an edge `(held, awaited, thread)`. -/
private def Live (s : State L Θ) (e : L × L × Θ) : Prop :=
  s.holder e.1 = some e.2.2 ∧ ∃ r, s.program e.2.2 = .acquire e.2.1 :: r

omit [DecidableEq Θ] in
private theorem walk_of_transGen {P : Θ → List (Op L)} (h : Depth2Blocks P) {s : State L Θ}
    (hs : Tracks P s) {i k : Θ} (hik : Relation.TransGen (WaitsFor s) i k) :
    ∀ a, s.holder a = some i → ∃ b es, s.holder b = some k ∧ es ≠ [] ∧
      Walk (heldBefore P) a b es ∧ ∀ e ∈ es, Live s e := by
  induction hik using Relation.TransGen.head_induction_on with
  | single hik =>
    intro a ha
    obtain ⟨l, r, hi, hl⟩ := hik
    exact ⟨l, [(a, l, _)], hl, List.cons_ne_nil _ _, ⟨rfl, (h.holds_one hs hi ha).2, rfl⟩,
      by simp only [List.mem_singleton]; rintro e rfl; exact ⟨ha, r, hi⟩⟩
  | head him _ ih =>
    intro a ha
    obtain ⟨l, r, hi, hl⟩ := him
    obtain ⟨b, es, hb, -, hw, hlive⟩ := ih l hl
    refine ⟨b, (a, l, _) :: es, hb, List.cons_ne_nil _ _,
      ⟨rfl, (h.holds_one hs hi ha).2, hw⟩, ?_⟩
    simp only [List.mem_cons]
    rintro e (rfl | he)
    · exact ⟨ha, r, hi⟩
    · exact hlive e he

/-- Forward direction: a reachable stuck state gives a rainbow cycle of the held-before
graph. -/
theorem rainbowCycle_of_stuck' [Finite Θ] {P : Θ → List (Op L)} (h : Depth2Blocks P)
    {s : State L Θ} (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) :
    RainbowCycle (heldBefore P) := by
  have hs := tracks_of_reach hreach
  obtain ⟨j, hj⟩ := stuck_waitCycle h.wf h.balanced hreach hstuck
  obtain ⟨m, -, l, r, -, hl⟩ := Relation.TransGen.tail'_iff.mp hj
  obtain ⟨b, es, hb, hne, hw, hlive⟩ := walk_of_transGen h hs hj l hl
  obtain ⟨_, ⟨l', r', hj', -⟩, -⟩ := Relation.TransGen.head'_iff.mp hj
  have hbl : b = l := ((h.holds_one hs hj' hl).1 b).mp hb
  subst hbl
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨es', hne', hsub, hw', hnd⟩ := hw.toCycle
  refine ⟨b, es', hne', hw', hnd, ?_⟩
  have hl' : ∀ x ∈ es', Live s x := fun x hx => hlive x (hsub.subset hx)
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hnd.of_map _)
  obtain ⟨hx1, rx, hx2⟩ := hl' x hx
  obtain ⟨hy1, ry, hy2⟩ := hl' y hy
  have h1 : x.1 = y.1 := ((h.holds_one hs hy2 hy1).1 x.1).mp (hxy ▸ hx1)
  have h2 : x.2.1 = y.2.1 := by
    rw [hxy, hy2, List.cons.injEq, Op.acquire.injEq] at hx2
    exact hx2.1.symm
  exact Prod.ext h1 (Prod.ext h2 hxy)

omit [DecidableEq L] [DecidableEq Θ] in
private theorem transGen_of_walk {s : State L Θ} {a : L} {t₀ : Θ} {E : L → L → Θ → Prop}
    (ha : s.holder a = some t₀) :
    ∀ {x : L} {e : L × L × Θ} {es : List (L × L × Θ)}, Walk E x a (e :: es) →
      (∀ f ∈ e :: es, (∃ r, s.program f.2.2 = .acquire f.2.1 :: r)) →
      (∀ f ∈ es, s.holder f.1 = some f.2.2) →
      Relation.TransGen (WaitsFor s) e.2.2 t₀
  | _, e, [], ⟨_, _, hend⟩, hw, _ => by
    obtain ⟨r, hr⟩ := hw e (by simp)
    exact .single ⟨_, r, hr, hend ▸ ha⟩
  | _, e, f :: es, ⟨_, _, hrest⟩, hw, hh => by
    obtain ⟨r, hr⟩ := hw e (by simp)
    have hf : f.1 = e.2.1 := hrest.1
    refine .head ⟨_, r, hr, ?_⟩ (transGen_of_walk ha hrest
      (fun g hg => hw g (List.mem_cons_of_mem _ hg)) fun g hg => hh g (List.mem_cons_of_mem _ hg))
    rw [← hf]
    exact hh f (by simp)

/-- The cut of one cycle thread: the blocks before its cycle block, then the outer
acquire and the inner pairs before the first acquire of its successor. -/
private theorem slot {P : Θ → List (Op L)} (h : Depth2Blocks P) {a₀ : L}
    {es : List (L × L × Θ)} (hrc : RC (heldBefore P) a₀ es)
    (hmin : ∀ a' es', RC (heldBefore P) a' es' → es.length ≤ es'.length) (t : Θ) :
    ∃ (W1 W2 R : List (Op L)) (F : Finset L), P t = W1 ++ (W2 ++ R) ∧
      Along runOk ∅ W1 ∧ W1.foldl record ∅ = ∅ ∧ Along runOk ∅ W2 ∧ W2.foldl record ∅ = F ∧
      (t ∉ es.map (·.2.2) → W1 = [] ∧ W2 = [] ∧ F = ∅) ∧
      (t ∈ es.map (·.2.2) → ∃ e ∈ es, e.2.2 = t ∧ F = {e.1} ∧
        (∃ r', R = .acquire e.2.1 :: r') ∧
        ∀ op ∈ W2, lockOf op = e.1 ∨ lockOf op ∉ es.map (·.1)) := by
  by_cases ht : t ∈ es.map (·.2.2)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    obtain ⟨Gs, hP, hG⟩ := h e.2.2
    have hE : heldBefore P e.1 e.2.1 e.2.2 := hrc.2.1.edges e he
    obtain ⟨bs, hmem, hb⟩ := (heldBefore_iff hP hG).mp hE
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
    obtain ⟨bs₁, bs₂, rfl, hy⟩ := first_split hb
    have hg : e.1 ∉ bs₁ ++ e.2.1 :: bs₂ := hG (e.1, bs₁ ++ e.2.1 :: bs₂) (by simp)
    have hpre : ∀ g ∈ pre, g.1 ∉ g.2 := fun g hg => hG g (by simp [hg])
    have ho := along_open (a := e.1) (bs := bs₁) fun h => hg (by simp [h])
    refine ⟨pre.flatMap gblock, .acquire e.1 :: inner bs₁,
      .acquire e.2.1 :: .release e.2.1 :: (inner bs₂ ++ .release e.1 :: post.flatMap gblock),
      {e.1}, ?_, (along_gblocks hpre).1, (along_gblocks hpre).2, ho.1, ho.2,
      fun h => absurd ht h, fun _ => ⟨e, he, rfl, rfl, ⟨_, rfl⟩, ?_⟩⟩
    · rw [hP]
      simp [gblock, inner]
    · intro op hop
      rcases List.mem_cons.mp hop with rfl | hop
      · exact Or.inl rfl
      · right
        intro hc
        have hcb := lockOf_mem_inner hop
        have hEc : heldBefore P e.1 (lockOf op) e.2.2 :=
          (heldBefore_iff hP hG).mpr ⟨_, hmem, by simp [hcb]⟩
        rcases shortest_chordless hrc hmin he hEc hc with h1 | h2
        · exact hg (by simp [← h1, hcb])
        · exact hy (h2 ▸ hcb)
  · exact ⟨[], [], P t, ∅, by simp, trivial, rfl, trivial, rfl, fun _ => ⟨rfl, rfl, rfl⟩,
      fun h => absurd h ht⟩

/-- Backward direction: a rainbow cycle of the held-before graph gives a reachable state
with a wait-for cycle. The proof runs a shortest rainbow cycle. -/
theorem waitCycle_of_rainbowCycle' {P : Θ → List (Op L)} (h : Depth2Blocks P)
    (hc : RainbowCycle (heldBefore P)) :
    ∃ s, system.Reach (root P) s ∧ WaitCycle s := by
  obtain ⟨a₀, es, hrc, hmin⟩ := shortest hc
  obtain ⟨hne, hw, hsrc, hcol⟩ := id hrc
  let ts := es.map (·.2.2)
  choose W1 W2 R F hP hW1 hF1 hW2 hF2 hoff hon using slot h hrc hmin
  have hfix : ∀ t, P t = W2 t ++ R t ∨ t ∈ ts := fun t => by
    by_cases ht : t ∈ ts
    · exact Or.inr ht
    · obtain ⟨h1, -, -⟩ := hoff t ht
      exact Or.inl (by rw [hP t, h1, List.nil_append])
  obtain ⟨s₁, hs₁, hprog₁, hH₁⟩ := reach_all (s₀ := root P) (w := W1)
    (R := fun t => W2 t ++ R t) (F := fun _ => ∅) hP (fun _ => rfl) hW1 hF1
    (fun _ _ _ _ _ => Finset.notMem_empty _) ts hcol
  have hprog₁' : ∀ t, s₁.program t = W2 t ++ R t := fun t => by
    rw [hprog₁]
    by_cases ht : t ∈ ts
    · rw [if_pos ht]
    · rw [if_neg ht]
      exact (hfix t).resolve_right ht
  have hfree₁ : ∀ x, s₁.holder x = none := fun x =>
    Option.eq_none_iff_forall_ne_some.mpr fun j hj => by simpa using (hH₁ x j).mp hj
  have huniq : ∀ e ∈ es, ∀ f ∈ es, e.2.2 = f.2.2 → e = f :=
    fun e he f hf hef => List.inj_on_of_nodup_map hcol he hf hef
  obtain ⟨s, hs, hprog, hH⟩ := reach_all (s₀ := s₁) (w := W2) (R := R) (F := F) hprog₁' hfree₁
    hW2 hF2 (fun t t' htt' op hop hx => by
      by_cases ht' : t' ∈ ts
      · obtain ⟨e', he', rfl, hF', -, -⟩ := hon t' ht'
        rw [hF', Finset.mem_singleton] at hx
        by_cases ht : t ∈ ts
        · obtain ⟨e, he, rfl, -, -, hops⟩ := hon t ht
          rcases hops op hop with h1 | h1
          · exact htt' (congrArg (·.2.2)
              (List.inj_on_of_nodup_map hsrc he he' (h1.symm.trans hx)))
          · exact h1 (hx ▸ List.mem_map_of_mem he')
        · rw [(hoff t ht).2.1] at hop
          simp at hop
      · rw [(hoff t' ht').2.2] at hx
        simp at hx) ts hcol
  refine ⟨s, hs₁.trans hs, ?_⟩
  have hmemts : ∀ f ∈ es, f.2.2 ∈ ts := fun f hf => List.mem_map_of_mem hf
  have hheld : ∀ f ∈ es, s.holder f.1 = some f.2.2 := fun f hf => by
    rw [hH]
    obtain ⟨e, he, hef, hF', -, -⟩ := hon _ (hmemts f hf)
    have := huniq e he f hf hef
    subst this
    exact ⟨hmemts e hf, by rw [hF']; simp⟩
  have hwait : ∀ f ∈ es, ∃ r, s.program f.2.2 = .acquire f.2.1 :: r := fun f hf => by
    obtain ⟨e, he, hef, -, ⟨r', hr'⟩, -⟩ := hon _ (hmemts f hf)
    have := huniq e he f hf hef
    subst this
    exact ⟨r', by rw [hprog, if_pos (hmemts e hf), hr']⟩
  obtain ⟨e₀, es₀, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨e₀.2.2, transGen_of_walk (E := heldBefore P) (a := a₀)
    (by rw [← hw.1]; exact hheld e₀ (by simp)) hw hwait
    (fun f hf => hheld f (List.mem_cons_of_mem _ hf))⟩

/-- Main theorem: a `Depth2Blocks` program reaches a stuck state exactly when its
held-before graph has a rainbow cycle. -/
theorem stuck_reachable_iff_rainbowCycle' [Fintype Θ] {P : Θ → List (Op L)}
    (h : Depth2Blocks P) :
    system.closure (Stuck system Final) (root P) ↔ RainbowCycle (heldBefore P) := by
  constructor
  · rintro ⟨s, hs, hstuck⟩
    exact rainbowCycle_of_stuck' h hs hstuck
  · intro hc
    obtain ⟨s, hs, hcyc⟩ := waitCycle_of_rainbowCycle' h hc
    obtain ⟨z, hz, hstuck⟩ := hcyc.closure_stuck
    exact ⟨z, hs.trans hz, hstuck⟩

/-- A `Depth2Blocks` program is deadlock free exactly when its held-before graph has no
rainbow cycle. -/
theorem deadlockFree_iff_no_rainbowCycle' [Fintype Θ] {P : Θ → List (Op L)}
    (h : Depth2Blocks P) :
    DeadlockFree system Final (root P) ↔ ¬RainbowCycle (heldBefore P) := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_reachable_iff_rainbowCycle' h]

end Main

/-! ## The checker -/

section Checker

variable [DecidableEq L]

/-- The held-before pairs of a script, from a held list `H`. -/
def hbScan : List L → List (Op L) → List (L × L)
  | _, [] => []
  | H, .acquire b :: r => H.map (fun a => (a, b)) ++ hbScan (H.insert b) r
  | H, .release c :: r => hbScan (H.erase c) r

theorem mem_hbScan {a b : L} :
    ∀ (w : List (Op L)) (H : List L) (Hf : Finset L), H.Nodup → (∀ x, x ∈ H ↔ x ∈ Hf) →
      ((a, b) ∈ hbScan H w ↔ ∃ u v, w = u ++ .acquire b :: v ∧ a ∈ u.foldl record Hf)
  | [], _, _, _, _ => by simp [hbScan]
  | .acquire c :: r, H, Hf, hnd, hH => by
    rw [hbScan, List.mem_append, mem_hbScan r (H.insert c) (insert c Hf) (hnd.insert)
      (fun x => by simp [List.mem_insert_iff, hH x])]
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro (⟨x, hx, rfl, rfl⟩ | ⟨u, v, rfl, hu⟩)
      · exact ⟨[], r, rfl, by simpa using (hH _).mp hx⟩
      · exact ⟨.acquire c :: u, v, rfl, hu⟩
    · rintro ⟨u, v, hw, hu⟩
      match u, hw with
      | [], hw =>
        simp only [List.nil_append, List.cons.injEq, Op.acquire.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact Or.inl ⟨a, (hH a).mpr hu, rfl, rfl⟩
      | x :: u, hw =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact Or.inr ⟨u, v, rfl, hu⟩
  | .release c :: r, H, Hf, hnd, hH => by
    rw [hbScan, mem_hbScan r (H.erase c) (Hf.erase c) (hnd.erase c)
      (fun x => by rw [hnd.mem_erase_iff, Finset.mem_erase, hH x])]
    constructor
    · rintro ⟨u, v, rfl, hu⟩
      exact ⟨.release c :: u, v, rfl, hu⟩
    · rintro ⟨u, v, hw, hu⟩
      match u, hw with
      | [], hw => simp at hw
      | x :: u, hw =>
        simp only [List.cons_append, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        exact ⟨u, v, rfl, hu⟩

variable {V : Type*} {n : ℕ} [DecidableEq V]

/-- The held-before graph of a program over `Fin n` threads, as an edge list. -/
def toCGraph' (P : Fin n → List (Op V)) : CGraph V n :=
  ⟨(List.finRange n).flatMap fun t => (hbScan [] (P t)).map fun p => (p.1, p.2, t)⟩

omit [DecidableEq L] in
/-- `toCGraph'` lists exactly the held-before graph, for every program. -/
theorem heldBefore_toCGraph' (P : Fin n → List (Op V)) : heldBefore P = (toCGraph' P).Adj := by
  funext a b t
  apply propext
  have := mem_hbScan (a := a) (b := b) (P t) [] ∅ List.nodup_nil (by simp)
  simp only [toCGraph', CGraph.Adj, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨t, (a, b), this.mpr h, rfl, rfl, rfl⟩
  · rintro ⟨t', ⟨a', b'⟩, hp, rfl, rfl, rfl⟩
    exact (mem_hbScan (P t') [] ∅ List.nodup_nil (by simp)).mp hp

omit [DecidableEq L] in
/-- The checker decides stuck reachability of every `Depth2Blocks` program. -/
theorem stuck_iff_check' {P : Fin n → List (Op V)} (h : Depth2Blocks P) :
    system.closure (Stuck system Final) (root P) ↔ rainbowCheck (toCGraph' P) = true := by
  rw [stuck_reachable_iff_rainbowCycle' h, rainbowCheck_iff, heldBefore_toCGraph']

end Checker

end Minerva.Process.Deadlock.DepthTwoBlocks

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.wf

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.balanced

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.nested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.nested

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.noReacquire' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.noReacquire

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.holds_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.holds_one

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.depth2Blocks_of_depth2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.depth2Blocks_of_depth2

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.heldBefore_eq_lockGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.heldBefore_eq_lockGraph

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.heldBefore_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.heldBefore_iff

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.lockGraph_subset_heldBefore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.lockGraph_subset_heldBefore

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.isDepth2Blocks_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.isDepth2Blocks_iff

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.heldDepthLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.heldDepthLe

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.depth2Blocks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.depth2Blocks_iff

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.shortest_chordless' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.shortest_chordless

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.reach_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.reach_all

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.rainbowCycle_of_stuck'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.rainbowCycle_of_stuck'

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.waitCycle_of_rainbowCycle'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.waitCycle_of_rainbowCycle'

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.stuck_reachable_iff_rainbowCycle'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.stuck_reachable_iff_rainbowCycle'

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.deadlockFree_iff_no_rainbowCycle'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.deadlockFree_iff_no_rainbowCycle'

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.heldBefore_toCGraph'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.heldBefore_toCGraph'

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.stuck_iff_check'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.stuck_iff_check'

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.along

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.holds_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.Depth2Blocks.holds_le_one

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.along_gblock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.along_gblock

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.along_gblocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.along_gblocks

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.along_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.along_inner

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.along_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.along_mono

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.along_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.along_open

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.first_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.first_split

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.flatMap_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.flatMap_short

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.gblock_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.gblock_append

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.gblocks_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.gblocks_split

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.held_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.held_inside

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.inner_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.inner_cons

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.inner_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.inner_split

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.lockOf_mem_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.lockOf_mem_inner

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.mem_hbScan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.mem_hbScan

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.mem_pairs_split' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.mem_pairs_split

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.reach_seq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.reach_seq

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.scan_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.scan_depth

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.scan_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.scan_iff

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.scan_of_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.scan_of_props

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.shortest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.shortest

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.stackOk_cons_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.stackOk_cons_cons

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.stackOk_gblocks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.stackOk_gblocks

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.stackOk_inner' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.stackOk_inner

/-- info: 'Minerva.Process.Deadlock.DepthTwoBlocks.walk_concat' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwoBlocks.walk_concat
