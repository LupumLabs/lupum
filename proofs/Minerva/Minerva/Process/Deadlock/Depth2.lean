import Minerva.Process.Deadlock.Reduction

/-!
# Depth-two lock scripts: deadlocks are rainbow cycles

## The question

`Reduction` makes stuck reachability of balanced nested lock scripts NP-hard. The
construction nests deg v + 3 locks per block. What is the exact verdict when the
nesting depth is at most two?

## What the module owns

* `Depth2 P`: each script is a sequence of blocks `block B` with `B` duplicate free
  and of length at most two: a single pair `acquire a, release a` or a nested pair
  `acquire a, acquire b, release b, release a`. `Depth2` gives `WF`, `Balanced`
  and `Reduction.Nested` (`Depth2.wf`, `Depth2.balanced`, `Depth2.nested`).
* `lockGraph P`: the edge-coloured lock graph. An edge `a → b` of colour `t` is two
  adjacent acquires `a`, `b` in the script of thread `t` (`pairs`). For a `Depth2`
  script these are exactly the nested blocks (`mem_pairs_blocks`).
* `Walk`, `RainbowCycle`: a rainbow cycle is a closed walk, not empty, with pairwise
  distinct sources (a simple cycle) and pairwise distinct colours. A closed walk
  with a repeated lock is not realizable, because one lock has one holder; a closed
  rainbow walk always contains a rainbow cycle (`closedRainbowWalk_iff`).
* Structure: `Depth2.holds_one`. In a reachable state, a thread that waits at an
  acquire of `l` and holds some lock `a` holds exactly `a`, and `a → l` is an edge of
  its colour. A waiting thread can also hold no lock (at the outer acquire of a
  block); such a thread is never waited for, so it is never on a wait-for cycle.
* Main: `stuck_reachable_iff_rainbowCycle` and `deadlockFree_iff_no_rainbowCycle`,
  for `Depth2` programs over finitely many threads. Forward: a reachable stuck state
  has a wait-for cycle (`stuck_waitCycle`); each thread on it holds one lock, so the
  cycle is a closed walk of the lock graph, and its simple part is rainbow because a
  thread holds one lock and waits at one acquire. Backward: each cycle thread runs
  the blocks before its cycle block from a state with every lock free
  (`reach_prefixes`), then all cycle threads take their outer locks
  (`reach_acquire_all`; the sources are distinct). The result has a wait-for cycle,
  so a stuck state is reachable (`WaitCycle.closure_stuck`). The threads off the
  cycle need no schedule.
* Universality: `lockGraph_ofGraph`. Every coloured digraph `G` with colours in
  `Fin n` is the lock graph of `ofGraph G`, with one thread per colour and its edges
  as consecutive nested blocks. For loopless `G`, `ofGraph G` is `Depth2`
  (`depth2_ofGraph`).
* Checker: `rainbowCheck`, a dynamic programme over states (vertex, colour subset),
  with `rainbowCheck_iff` and `stuck_reachable_iff_rainbowCheck`. `toCGraph` reads
  the lock graph of any program over `Fin n` threads, so the checker decides every
  `Depth2` program (`stuck_iff_check`). Each layer has at most |V| · 2ⁿ states; the
  checker runs n rounds once per edge. The successor equation names `layer s m`
  twice, so an evaluation without sharing doubles the work per round. The cost is
  exponential only in the number of colours. No cost bound is mechanized.

## Non-claims

Nothing is claimed for depth three or more. `Depth2Examples.depth3_boundary` pins the
boundary: a thread that holds two locks makes the equivalence fail. A general depth-two
block with several inner pairs under one outer lock is not treated. The library has no
complexity classes. The NP-hardness of rainbow cycle existence, by rainbow s-t paths
(Gabow, Maheshwari and Osterweil, IEEE TSE 1976), is a paper remark, not mechanized.
The register remark that NP-completeness holds already at treewidth 3 is prose only. These are model theorems over the
script semantics of `Locks`; they make no claim about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Open questions

Register Q350, open: (i) fixed-parameter tractability in n + d for general depth d;
(ii) tractability or W[1]-hardness in the lock count m for balanced scripts that are
not nested; (iii) joint reachability of an endpoint tuple for scripts that are not
nested. This module settles only the depth-two case, where the checker is
fixed-parameter tractable in the thread count. The general depth-two block (several
inner pairs under one outer lock) is not treated.

## Citations

The O59 slice, 8 November 2026, after the scout proof by hand (3,000 random programs,
0 mismatches). The colour-subset programme is the standard colour-coding table; the
statement here is a deduction over our semantics, not a quotation.
-/

namespace Minerva.Process.Deadlock.DepthTwo

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction

variable {L Θ : Type*}

/-! ## Depth-two scripts and the lock graph -/

/-- A block of depth at most two: duplicate free, at most two locks. -/
def ShortBlock (B : List L) : Prop :=
  B.Nodup ∧ B.length ≤ 2

instance [DecidableEq L] (B : List L) : Decidable (ShortBlock B) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Each script is a sequence of blocks of depth at most two. -/
def Depth2 (P : Θ → List (Op L)) : Prop :=
  ∀ t, ∃ Bs : List (List L), P t = Bs.flatMap block ∧ ∀ B ∈ Bs, ShortBlock B

/-- The pairs of adjacent acquires of a script. -/
def pairs : List (Op L) → List (L × L)
  | [] => []
  | .release _ :: r => pairs r
  | .acquire a :: r => (match r with
      | .acquire b :: _ => [(a, b)]
      | _ => []) ++ pairs r

/-- The edge-coloured lock graph: `a → b` of colour `t` when thread `t` acquires `b`
directly after `a`. -/
def lockGraph (P : Θ → List (Op L)) (a b : L) (t : Θ) : Prop :=
  (a, b) ∈ pairs (P t)

/-- A walk from `a` to `b`: each edge starts where the previous one ends. -/
def Walk (E : L → L → Θ → Prop) : L → L → List (L × L × Θ) → Prop
  | a, b, [] => a = b
  | a, b, e :: es => e.1 = a ∧ E e.1 e.2.1 e.2.2 ∧ Walk E e.2.1 b es

/-- A rainbow cycle: a closed walk, not empty, with distinct sources and distinct
colours. -/
def RainbowCycle (E : L → L → Θ → Prop) : Prop :=
  ∃ a es, es ≠ [] ∧ Walk E a a es ∧ (es.map (·.1)).Nodup ∧ (es.map (·.2.2)).Nodup

/-- A closed walk, not empty, with distinct colours. -/
def ClosedRainbowWalk (E : L → L → Θ → Prop) : Prop :=
  ∃ a es, es ≠ [] ∧ Walk E a a es ∧ (es.map (·.2.2)).Nodup

section Shape

variable [DecidableEq L]

omit [DecidableEq L] in
/-- The adjacent acquires of depth-two blocks are the nested blocks. -/
theorem mem_pairs_blocks {a b : L} :
    ∀ {Bs : List (List L)}, (∀ B ∈ Bs, B.length ≤ 2) →
      ((a, b) ∈ pairs (Bs.flatMap block) ↔ [a, b] ∈ Bs)
  | [], _ => by simp [pairs]
  | B :: Bs, h => by
    have ih := mem_pairs_blocks (a := a) (b := b) (Bs := Bs) fun C hC => h C (by simp [hC])
    rw [List.flatMap_cons]
    match B, h B (by simp) with
    | [], _ => simp [block, ih]
    | [x], _ => simp [block, pairs, ih]
    | [x, y], _ => simp [block, pairs, ih]

private theorem along_short (H : Finset L) {B : List L} (hB : ShortBlock B) :
    Along releaseOk H (block B) := by
  obtain ⟨hnd, hlen⟩ := hB
  match B, hnd, hlen with
  | [], _, _ => trivial
  | [x], _, _ => simp [block, Along, releaseOk, record]
  | [x, y], hnd, _ =>
    have hxy : x ≠ y := by simpa using hnd
    simp [block, Along, releaseOk, record, hxy]

private theorem along_shorts :
    ∀ (H : Finset L) (Bs : List (List L)), (∀ B ∈ Bs, ShortBlock B) →
      Along releaseOk H (Bs.flatMap block)
  | _, [], _ => trivial
  | H, B :: Bs, h => by
    rw [List.flatMap_cons, along_append]
    exact ⟨along_short H (h B (by simp)), along_shorts _ Bs fun C hC => h C (by simp [hC])⟩

/-- A depth-two program releases only held locks. -/
theorem Depth2.wf {P : Θ → List (Op L)} (h : Depth2 P) : WF P := by
  rw [wf_iff]
  intro t
  obtain ⟨Bs, hP, hBs⟩ := h t
  rw [hP]
  exact along_shorts ∅ Bs hBs

/-- A depth-two program ends with no lock held. -/
theorem Depth2.balanced {P : Θ → List (Op L)} (h : Depth2 P) : Balanced P := by
  intro t
  obtain ⟨Bs, hP, -⟩ := h t
  rw [hP]
  exact held_blocks Bs

omit [DecidableEq L] in
/-- A depth-two program releases in reverse order of acquisition. -/
theorem Depth2.nested {P : Θ → List (Op L)} (h : Depth2 P) : Nested P := by
  intro t
  obtain ⟨Bs, hP, -⟩ := h t
  rw [hP]
  exact stackOk_blocks Bs []

/-- Depth-two structure: a thread that waits at an acquire of `l` and holds `a` holds
exactly `a`, and `a → l` is an edge of its colour. -/
theorem Depth2.holds_one {P : Θ → List (Op L)} (h : Depth2 P) {s : State L Θ}
    (hs : Tracks P s) {i : Θ} {l a : L} {r : List (Op L)}
    (hi : s.program i = .acquire l :: r) (ha : s.holder a = some i) :
    (∀ x, s.holder x = some i ↔ x = a) ∧ lockGraph P a l i := by
  obtain ⟨u, hu, hH⟩ := hs i
  obtain ⟨Bs, hP, hBs⟩ := h i
  rw [hi, hP] at hu
  obtain ⟨A, hA, a₁, a₂, rfl, hheld⟩ := blocks_split hu
  have hmem : a ∈ a₁ := by simpa [hheld] using (hH a).mp ha
  have hlen := (hBs _ hA).2
  match a₁, a₂, hmem, hlen with
  | [x], [], hx, _ =>
    have hx : a = x := by simpa using hx
    subst hx
    refine ⟨fun x => by rw [hH x, hheld]; simp, ?_⟩
    unfold lockGraph
    rw [hP, mem_pairs_blocks fun B hB => (hBs B hB).2]
    exact hA
  | x :: y :: z, _, _, hlen => simp at hlen
  | [x], _ :: _, _, hlen => simp at hlen

end Shape

/-! ## Walks and cycles -/

section Walks

variable {E : L → L → Θ → Prop}

/-- A walk through a concatenation passes a middle vertex. -/
theorem walk_append :
    ∀ {a b : L} {xs ys : List (L × L × Θ)}, Walk E a b (xs ++ ys) →
      ∃ m, Walk E a m xs ∧ Walk E m b ys
  | a, _, [], _, h => ⟨a, rfl, h⟩
  | _, _, x :: xs, _, ⟨h1, h2, h3⟩ => by
    obtain ⟨m, hm, hmb⟩ := walk_append h3
    exact ⟨m, ⟨h1, h2, hm⟩, hmb⟩

/-- Every edge of a walk is an edge of the graph. -/
theorem Walk.edges : ∀ {a b : L} {es : List (L × L × Θ)}, Walk E a b es →
    ∀ e ∈ es, E e.1 e.2.1 e.2.2
  | _, _, [], _ => by simp
  | _, _, f :: es, ⟨_, hf, hrest⟩ => by
    simp only [List.mem_cons]
    rintro e (rfl | he)
    · exact hf
    · exact hrest.edges e he

/-- Every walk contains a path: a sub-walk with distinct sources that does not leave
its target. -/
theorem Walk.toPath :
    ∀ {x b : L} {es : List (L × L × Θ)}, Walk E x b es →
      ∃ es', es'.Sublist es ∧ Walk E x b es' ∧ (es'.map (·.1)).Nodup ∧ b ∉ es'.map (·.1)
  | _, _, [], h => ⟨[], .refl _, h, List.nodup_nil, by simp⟩
  | x, b, e :: rest, ⟨h1, h2, h3⟩ => by
    obtain ⟨r, hr, hw, hnd, hb⟩ := Walk.toPath h3
    by_cases hxb : x = b
    · subst hxb
      exact ⟨[], List.nil_sublist _, rfl, List.nodup_nil, by simp⟩
    by_cases hx : x ∈ r.map (·.1)
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      obtain ⟨r₁, r₂, rfl⟩ := List.append_of_mem hf
      obtain ⟨m, -, hm⟩ := walk_append hw
      have hm' : Walk E f.1 b (f :: r₂) := ⟨rfl, hm.2⟩
      refine ⟨f :: r₂, ((List.sublist_append_right r₁ _).trans hr).cons e, hm', ?_, ?_⟩
      · exact hnd.sublist (List.sublist_append_right _ _ |>.map _)
      · exact fun h => hb (by simp only [List.map_append, List.mem_append]; exact Or.inr h)
    · refine ⟨e :: r, hr.cons_cons e, ⟨h1, h2, hw⟩, ?_, ?_⟩
      · rw [List.map_cons, h1]
        exact List.nodup_cons.mpr ⟨hx, hnd⟩
      · rw [List.map_cons, h1]
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm hxb, hb⟩

/-- A closed walk, not empty, contains a simple closed walk, not empty. -/
theorem Walk.toCycle {a : L} {e : L × L × Θ} {es : List (L × L × Θ)}
    (h : Walk E a a (e :: es)) :
    ∃ es', es' ≠ [] ∧ es'.Sublist (e :: es) ∧ Walk E a a es' ∧ (es'.map (·.1)).Nodup := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r, hr, hw, hnd, ha⟩ := Walk.toPath h3
  refine ⟨e :: r, List.cons_ne_nil _ _, hr.cons_cons e, ⟨h1, h2, hw⟩, ?_⟩
  rw [List.map_cons, h1]
  exact List.nodup_cons.mpr ⟨ha, hnd⟩

/-- A closed rainbow walk exists exactly when a rainbow cycle exists. -/
theorem closedRainbowWalk_iff : ClosedRainbowWalk E ↔ RainbowCycle E := by
  constructor
  · rintro ⟨a, es, hne, hw, hc⟩
    obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨es', hne', hsub, hw', hnd⟩ := hw.toCycle
    exact ⟨a, es', hne', hw', hnd, hc.sublist (hsub.map _)⟩
  · rintro ⟨a, es, hne, hw, -, hc⟩
    exact ⟨a, es, hne, hw, hc⟩

end Walks

/-! ## Stuck states are rainbow cycles -/

section Main

variable [DecidableEq L] [DecidableEq Θ]

/-- A waiting thread that holds a lock, as an edge `(held, awaited, thread)`. -/
private def Live (s : State L Θ) (e : L × L × Θ) : Prop :=
  s.holder e.1 = some e.2.2 ∧ ∃ r, s.program e.2.2 = .acquire e.2.1 :: r

omit [DecidableEq Θ] in
private theorem walk_of_transGen {P : Θ → List (Op L)} (h : Depth2 P) {s : State L Θ}
    (hs : Tracks P s) {i k : Θ} (hik : Relation.TransGen (WaitsFor s) i k) :
    ∀ a, s.holder a = some i → ∃ b es, s.holder b = some k ∧ es ≠ [] ∧
      Walk (lockGraph P) a b es ∧ ∀ e ∈ es, Live s e := by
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

/-- Forward direction: a reachable stuck state gives a rainbow cycle. -/
theorem rainbowCycle_of_stuck [Finite Θ] {P : Θ → List (Op L)} (h : Depth2 P)
    {s : State L Θ} (hreach : system.Reach (root P) s) (hstuck : Stuck system Final s) :
    RainbowCycle (lockGraph P) := by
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

/-- Backward direction: a rainbow cycle gives a reachable state with a wait-for
cycle. -/
theorem waitCycle_of_rainbowCycle {P : Θ → List (Op L)} (h : Depth2 P)
    (hc : RainbowCycle (lockGraph P)) :
    ∃ s, system.Reach (root P) s ∧ WaitCycle s := by
  obtain ⟨a₀, es, hne, hw, hsrc, hcol⟩ := hc
  choose Bs hP hBs using h
  have hedge := hw.edges
  let ts := es.map (·.2.2)
  have hslot : ∀ t, ∃ (pre : List (List L)) (a b : L) (post : List (List L)),
      t ∈ ts → Bs t = pre ++ [a, b] :: post ∧ ∀ e ∈ es, e.2.2 = t → e.1 = a ∧ e.2.1 = b := by
    intro t
    by_cases ht : t ∈ ts
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      have hmem : [e.1, e.2.1] ∈ Bs e.2.2 := by
        have := hedge e he
        unfold lockGraph at this
        rwa [hP, mem_pairs_blocks fun B hB => (hBs _ B hB).2] at this
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
      refine ⟨pre, e.1, e.2.1, post, fun _ => ⟨hsplit, fun f hf hft => ?_⟩⟩
      rw [List.inj_on_of_nodup_map hcol hf he hft]
      exact ⟨rfl, rfl⟩
    · exact ⟨[], a₀, a₀, [], fun h => absurd h ht⟩
  choose pre sa sb post hspec using hslot
  classical
  have h1 := reach_prefixes (P := P) (pre := fun t => if t ∈ ts then pre t else [])
    (Q := fun t => if t ∈ ts then block [sa t, sb t] ++ (post t).flatMap block else P t)
    (fun t B hB => by
      by_cases ht : t ∈ ts
      · simp only [ht, if_true] at hB
        exact (hBs t B (by rw [(hspec t ht).1]; simp [hB])).1
      · simp [ht] at hB)
    (fun t => by
      by_cases ht : t ∈ ts
      · simp [ht, hP t, (hspec t ht).1]
      · simp [ht]) ts
  have hA : ∀ t, ((if t ∈ ts then [sa t] else []) : List L).Nodup := fun t => by
    split <;> simp
  have hsa : ∀ e ∈ es, sa e.2.2 = e.1 ∧ sb e.2.2 = e.2.1 := fun e he => by
    obtain ⟨h1, h2⟩ := (hspec e.2.2 (List.mem_map_of_mem he)).2 e he rfl
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨s, hs, hprog, hH⟩ := reach_acquire_all
    (s₀ := ⟨fun t => if t ∈ ts then
      block [sa t, sb t] ++ (post t).flatMap block else P t, fun _ => none⟩)
    (A := fun t => if t ∈ ts then [sa t] else [])
    (R := fun t => if t ∈ ts then .acquire (sb t) ::
      ([.release (sb t), .release (sa t)] ++ (post t).flatMap block) else P t)
    hA
    (fun t t' htt' x hx hx' => by
      by_cases ht : t ∈ ts
      · by_cases ht' : t' ∈ ts
        · simp only [ht, ht', if_true, List.mem_singleton] at hx hx'
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp ht'
          rw [(hsa e he).1] at hx
          rw [(hsa e' he').1] at hx'
          exact htt' (congrArg (·.2.2) (List.inj_on_of_nodup_map hsrc he he' (hx.symm.trans hx')))
        · simp [ht'] at hx'
      · simp [ht] at hx)
    (fun _ => rfl)
    (fun t => by by_cases ht : t ∈ ts <;> simp [ht, block])
    ts (by exact hcol)
  have h1' : system.Reach (root P) ⟨fun t => if t ∈ ts then
      block [sa t, sb t] ++ (post t).flatMap block else P t, fun _ => none⟩ := by
    convert h1 using 3 with t
    by_cases ht : t ∈ ts <;> simp [ht]
  refine ⟨s, h1'.trans hs, ?_⟩
  obtain ⟨e₀, es₀, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hmem : ∀ e ∈ e₀ :: es₀, e.2.2 ∈ ts := fun e he => List.mem_map_of_mem he
  have hheld : ∀ f ∈ e₀ :: es₀, s.holder f.1 = some f.2.2 := fun f hf => by
    rw [hH]
    simp [hmem f hf, (hsa f hf).1]
  refine ⟨e₀.2.2, transGen_of_walk (E := lockGraph P) (a := a₀)
    (by rw [← hw.1]; exact hheld e₀ (by simp)) hw
    (fun f hf => ⟨_, by rw [hprog, if_pos (hmem f hf), if_pos (hmem f hf), (hsa f hf).2]⟩)
    (fun f hf => hheld f (List.mem_cons_of_mem _ hf))⟩

/-- Main theorem: a `Depth2` program reaches a stuck state exactly when its lock graph
has a rainbow cycle. -/
theorem stuck_reachable_iff_rainbowCycle [Fintype Θ] {P : Θ → List (Op L)} (h : Depth2 P) :
    system.closure (Stuck system Final) (root P) ↔ RainbowCycle (lockGraph P) := by
  constructor
  · rintro ⟨s, hs, hstuck⟩
    exact rainbowCycle_of_stuck h hs hstuck
  · intro hc
    obtain ⟨s, hs, hcyc⟩ := waitCycle_of_rainbowCycle h hc
    obtain ⟨z, hz, hstuck⟩ := hcyc.closure_stuck
    exact ⟨z, hs.trans hz, hstuck⟩

/-- A `Depth2` program is deadlock free exactly when its lock graph has no rainbow
cycle. -/
theorem deadlockFree_iff_no_rainbowCycle [Fintype Θ] {P : Θ → List (Op L)} (h : Depth2 P) :
    DeadlockFree system Final (root P) ↔ ¬RainbowCycle (lockGraph P) := by
  rw [deadlockFree_iff_not_closure_stuck, stuck_reachable_iff_rainbowCycle h]

end Main

/-! ## Universality -/

/-- A finite coloured digraph: an edge list with colours in `Fin n`. -/
structure CGraph (V : Type*) (n : ℕ) where
  edges : List (V × V × Fin n)

namespace CGraph

variable {V : Type*} {n : ℕ} (G : CGraph V n)

/-- The edge relation. -/
def Adj (a b : V) (c : Fin n) : Prop :=
  (a, b, c) ∈ G.edges

/-- No edge is a loop. -/
def Loopless : Prop :=
  ∀ e ∈ G.edges, e.1 ≠ e.2.1

instance [DecidableEq V] : Decidable G.Loopless :=
  inferInstanceAs (Decidable (∀ e ∈ G.edges, _))

end CGraph

/-- One thread per colour; its edges, in list order, as consecutive nested blocks. -/
def ofGraph {V : Type*} {n : ℕ} (G : CGraph V n) (t : Fin n) : List (Op V) :=
  ((G.edges.filter (·.2.2 = t)).map fun e => [e.1, e.2.1]).flatMap block

variable {V : Type*} {n : ℕ}

/-- Universality: every coloured digraph is the lock graph of `ofGraph`. -/
theorem lockGraph_ofGraph [DecidableEq V] (G : CGraph V n) : lockGraph (ofGraph G) = G.Adj := by
  funext a b t
  apply propext
  unfold lockGraph ofGraph CGraph.Adj
  rw [mem_pairs_blocks (fun B hB => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hB
    simp)]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, List.cons.injEq, and_true]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl, rfl⟩
    exact he
  · intro h
    exact ⟨(a, b, t), ⟨h, rfl⟩, rfl, rfl⟩

/-- For a loopless graph, `ofGraph` is a depth-two program. -/
theorem depth2_ofGraph [DecidableEq V] {G : CGraph V n} (hG : G.Loopless) : Depth2 (ofGraph G) :=
  fun t => ⟨_, rfl, fun B hB => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hB
    exact ⟨by simpa using hG e (List.mem_filter.mp he).1, by simp⟩⟩

/-! ## The colour-subset checker -/

section Checker

variable [DecidableEq V] (G : CGraph V n)

/-- States `(x, S)` with a rainbow walk from `x` to `s` of colour set `S`, at most `m`
edges long. Each round prepends one edge of a new colour. -/
def layer (s : V) : ℕ → Finset (V × Finset (Fin n))
  | 0 => {(s, ∅)}
  | m + 1 => layer s m ∪ (layer s m).biUnion fun q =>
      ((G.edges.filter fun e => e.2.1 = q.1 ∧ e.2.2 ∉ q.2).map
        fun e => (e.1, insert e.2.2 q.2)).toFinset

/-- The checker: some edge source `x` has a state `(x, S)` with `S` not empty after `n`
rounds. -/
def rainbowCheck : Bool :=
  G.edges.any fun e => decide (∃ q ∈ layer G e.1 n, q.1 = e.1 ∧ q.2.Nonempty)

/-- The layers are exactly the short rainbow walks into `s`. -/
theorem mem_layer (s : V) :
    ∀ (m : ℕ) (q : V × Finset (Fin n)), q ∈ layer G s m ↔
      ∃ es : List (V × V × Fin n), es.length ≤ m ∧ Walk G.Adj q.1 s es ∧
        (es.map (·.2.2)).Nodup ∧ q.2 = (es.map (·.2.2)).toFinset
  | 0, q => by
    constructor
    · intro hq
      rw [layer, Finset.mem_singleton] at hq
      subst hq
      exact ⟨[], le_rfl, rfl, List.nodup_nil, rfl⟩
    · rintro ⟨es, hl, hw, -, hS⟩
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)] at hw hS
      simp only [layer, Finset.mem_singleton]
      exact Prod.ext hw hS
  | m + 1, q => by
    rw [layer, Finset.mem_union, mem_layer s m, Finset.mem_biUnion]
    constructor
    · rintro (⟨es, hl, hw, hnd, hS⟩ | ⟨p, hp, hq⟩)
      · exact ⟨es, by omega, hw, hnd, hS⟩
      · obtain ⟨es, hl, hw, hnd, hS⟩ := (mem_layer s m p).mp hp
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
        obtain ⟨e, ⟨he, he1, he2⟩, rfl⟩ := hq
        refine ⟨e :: es, by simp; omega, ⟨rfl, he, he1 ▸ hw⟩, ?_, ?_⟩
        · exact List.nodup_cons.mpr ⟨by simpa [hS] using he2, hnd⟩
        · simp [hS]
    · rintro ⟨es, hl, hw, hnd, hS⟩
      by_cases hm : es.length ≤ m
      · exact Or.inl ⟨es, hm, hw, hnd, hS⟩
      obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (l := es) (by omega))
      obtain ⟨he1, he, hrest⟩ := hw
      rw [List.map_cons, List.nodup_cons] at hnd
      refine Or.inr ⟨(e.2.1, (es.map (·.2.2)).toFinset),
        (mem_layer s m _).mpr ⟨es, by simp at hl; omega, hrest, hnd.2, rfl⟩, ?_⟩
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨e, ⟨he, rfl, by simpa using hnd.1⟩, ?_⟩
      ext1
      · exact he1
      · simp [hS]

omit [DecidableEq V] in
/-- A rainbow walk has at most `n` edges. -/
theorem length_le {es : List (V × V × Fin n)} (h : (es.map (·.2.2)).Nodup) : es.length ≤ n := by
  simpa using h.length_le_card

/-- The checker decides closed rainbow walks. -/
theorem rainbowCheck_iff' : rainbowCheck G = true ↔ ClosedRainbowWalk G.Adj := by
  simp only [rainbowCheck, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, -, q, hq, hq1, hq2⟩
    obtain ⟨es, -, hw, hnd, hS⟩ := (mem_layer G _ n q).mp hq
    refine ⟨e.1, es, ?_, hq1 ▸ hw, hnd⟩
    rintro rfl
    simp [hS] at hq2
  · rintro ⟨a, es, hne, hw, hnd⟩
    obtain ⟨e, es', rfl⟩ := List.exists_cons_of_ne_nil hne
    have he : e ∈ G.edges := hw.2.1
    refine ⟨e, he, (a, ((e :: es').map (·.2.2)).toFinset),
      (mem_layer G _ n _).mpr ⟨_, length_le hnd, hw.1 ▸ hw, hnd, rfl⟩, hw.1.symm, ?_⟩
    exact ⟨e.2.2, by simp⟩

/-- The checker decides rainbow cycles. -/
theorem rainbowCheck_iff : rainbowCheck G = true ↔ RainbowCycle G.Adj := by
  rw [rainbowCheck_iff', closedRainbowWalk_iff]

/-- For a loopless graph, the checker decides stuck reachability of `ofGraph G`. -/
theorem stuck_reachable_iff_rainbowCheck {G : CGraph V n} (hG : G.Loopless) :
    system.closure (Stuck system Final) (root (ofGraph G)) ↔ rainbowCheck G = true := by
  rw [stuck_reachable_iff_rainbowCycle (depth2_ofGraph hG), lockGraph_ofGraph,
    rainbowCheck_iff]

end Checker

/-! ## The checker for every program -/

/-- The lock graph of a program over `Fin n` threads, as an edge list. -/
def toCGraph (P : Fin n → List (Op V)) : CGraph V n :=
  ⟨(List.finRange n).flatMap fun t => (pairs (P t)).map fun p => (p.1, p.2, t)⟩

/-- `toCGraph` lists exactly the lock graph. -/
theorem lockGraph_toCGraph (P : Fin n → List (Op V)) : lockGraph P = (toCGraph P).Adj := by
  funext a b t
  apply propext
  simp [lockGraph, toCGraph, CGraph.Adj]

/-- The checker decides stuck reachability of every `Depth2` program. -/
theorem stuck_iff_check [DecidableEq V] {P : Fin n → List (Op V)} (h : Depth2 P) :
    system.closure (Stuck system Final) (root P) ↔ rainbowCheck (toCGraph P) = true := by
  rw [stuck_reachable_iff_rainbowCycle h, rainbowCheck_iff, lockGraph_toCGraph]

end Minerva.Process.Deadlock.DepthTwo

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Depth2.wf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Depth2.wf

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Depth2.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Depth2.balanced

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Depth2.holds_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Depth2.holds_one

/-- info: 'Minerva.Process.Deadlock.DepthTwo.closedRainbowWalk_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.closedRainbowWalk_iff

/-- info: 'Minerva.Process.Deadlock.DepthTwo.rainbowCycle_of_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.rainbowCycle_of_stuck

/-- info: 'Minerva.Process.Deadlock.DepthTwo.waitCycle_of_rainbowCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.waitCycle_of_rainbowCycle

/-- info: 'Minerva.Process.Deadlock.DepthTwo.stuck_reachable_iff_rainbowCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.stuck_reachable_iff_rainbowCycle

/-- info: 'Minerva.Process.Deadlock.DepthTwo.deadlockFree_iff_no_rainbowCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.deadlockFree_iff_no_rainbowCycle

/-- info: 'Minerva.Process.Deadlock.DepthTwo.lockGraph_ofGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.lockGraph_ofGraph

/-- info: 'Minerva.Process.Deadlock.DepthTwo.depth2_ofGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.depth2_ofGraph

/-- info: 'Minerva.Process.Deadlock.DepthTwo.rainbowCheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.rainbowCheck_iff

/-- info: 'Minerva.Process.Deadlock.DepthTwo.stuck_reachable_iff_rainbowCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.stuck_reachable_iff_rainbowCheck

/-- info: 'Minerva.Process.Deadlock.DepthTwo.stuck_iff_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.stuck_iff_check

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Depth2.nested' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Depth2.nested

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Walk.edges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Walk.edges

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Walk.toCycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Walk.toCycle

/-- info: 'Minerva.Process.Deadlock.DepthTwo.Walk.toPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.Walk.toPath

/-- info: 'Minerva.Process.Deadlock.DepthTwo.length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.length_le

/-- info: 'Minerva.Process.Deadlock.DepthTwo.lockGraph_toCGraph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.lockGraph_toCGraph

/-- info: 'Minerva.Process.Deadlock.DepthTwo.mem_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.mem_layer

/-- info: 'Minerva.Process.Deadlock.DepthTwo.mem_pairs_blocks' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.mem_pairs_blocks

/-- info: 'Minerva.Process.Deadlock.DepthTwo.rainbowCheck_iff'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.rainbowCheck_iff'

/-- info: 'Minerva.Process.Deadlock.DepthTwo.walk_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.DepthTwo.walk_append
