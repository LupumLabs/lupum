import Minerva.Process.Deadlock.EntrySelection.Main

/-!
# Entry selection from an arbitrary digraph

## The question

`stuck_iff_reaches` (in `Main`) reads a strictly sorted DAG from node `0` to its last node. Does
the reduction read on plain reachability, from `s` to `t` in an arbitrary digraph on `m` nodes,
so that the cited hardness is GAP itself? Statements fixed by Fable, 15 November 2026 (RQ617a
intake).

Yes. The digraph is copied once per time step, so that every edge goes up: the expansion
`expand m E s t` is a legal input (`expand_sorted`) that reaches its last node iff `t` is
reachable from `s` (`expand_reaches`), so the three lock words of its table reach a stuck state
exactly then (`stuck_iff_path`).

## What the module owns

* `expandSize`, `link`, `expand`: the time expansion, `m * m + 2` nodes. Node `u` of layer
  `l < m` is `1 + l * m + u`; the first node `0` links to `s` in layer `0`, node `u` of a layer
  to node `v` of the next when `u = v` or `(u, v) ∈ E`, and `t` in layer `m - 1` to the last node
  `m * m + 1`.
* `expand_sorted`, `expand_reaches`, `stuck_iff_path`.

## Proof

* Sorted: `expand` lists the links `(p, q)` by `p`, then by `q`, and every link goes up.
* Forward: a node of a layer reached from the first node has a residue reached from `s`, since a
  link between layers is a stay or an edge of `E`; the last node is linked only from `t` in the
  last layer.
* Backward: a walk from `s` that visits a node twice shortens, and its nodes lie below `m`, so by
  pigeonhole `t` is reached by a walk of fewer than `m` edges (`walk_short`, proved here: Mathlib
  bounds the length of a path only in a `SimpleGraph`). Padded with stays, the walk climbs the
  `m` layers one by one.
* `stuck_iff_path` is `stuck_iff_reaches` with `expand_sorted` and `expand_reaches`.

## Non-claims

That `expand m E s t` is computable in logspace is on paper only (two counters below
`m * m + 2`, one scan of `E` per pair); so are the logspace computability of `table` and the
membership of the deadlock problem in NL (see `Main`). The theorems take `s`, `t` and the ends
of every edge of `E` below `m`. The expansion has `m * m + 2` nodes whatever the digraph; no
size bound on its table is stated here.

## Citations

GAP, reachability in a digraph, is logspace complete for NL (N. Immerman, SIAM J. Comput. 16(4)
(1987), Theorem 1.1, credited to Savitch 1973; read in the author's manuscript). The expansion is
the time-stamp construction (Bourke, Tewari and Vinodchandran, TOCT 1(1) (2009), proof of
Theorem 4.4; van Melkebeek and Prakriya, ECCC TR17-052, Appendix B), bridge G of the RQ617a
intake, with a first and a last node so that `s` and `t` are free. Register Q449, the GAP
corollary row proposed by that intake.
-/

namespace Minerva.Process.Deadlock.EntrySelection

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Exclusion

variable (m : ℕ) (E : List (ℕ × ℕ)) (s t : ℕ)

/-- Nodes of the expansion: a first node, `m` layers of `m` nodes, a last node. -/
def expandSize : ℕ := m * m + 2

/-- Node `p` is linked to node `q`: the first node to `s` in layer `0`; node `u` of a layer to
node `v` of the next when `u = v` or `(u, v)` is an edge; `t` in the last layer to the last
node. Node `u` of layer `l` has index `1 + l * m + u`. -/
def link (p q : ℕ) : Bool :=
  decide (p = 0 ∧ q = 1 + s) ||
    decide (1 ≤ p ∧ p ≤ m * m ∧ 1 ≤ q ∧ q ≤ m * m ∧ (q - 1) / m = (p - 1) / m + 1 ∧
      ((p - 1) % m = (q - 1) % m ∨ ((p - 1) % m, (q - 1) % m) ∈ E)) ||
    decide (p = 1 + (m - 1) * m + t ∧ q = m * m + 1)

/-- The edge list of the expansion, in lexicographic order. -/
def expand : List (ℕ × ℕ) :=
  (List.range (expandSize m)).flatMap fun p =>
    ((List.range (expandSize m)).filter fun q => link m E s t p q).map fun q => (p, q)

/-! ## Links -/

/-- Node `u` of layer `l` has layer `l` and residue `u`. -/
private theorem idx_div_mod {l u : ℕ} (hu : u < m) :
    (l * m + u) / m = l ∧ (l * m + u) % m = u := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  exact ⟨rfl, rfl⟩

/-- Node `u` of layer `l` lies inside the layers. -/
private theorem idx_lt {l u : ℕ} (hl : l < m) (hu : u < m) : l * m + u < m * m := by
  have : (l + 1) * m ≤ m * m := Nat.mul_le_mul_right m hl
  rw [Nat.succ_mul] at this
  omega

/-- The pairs of the expansion are the links between its nodes. -/
private theorem mem_expand {p q : ℕ} :
    (p, q) ∈ expand m E s t ↔ p < expandSize m ∧ q < expandSize m ∧ link m E s t p q = true := by
  simp only [expand, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hl⟩, rfl, rfl⟩
    exact ⟨ha, hb, hl⟩
  · rintro ⟨hp, hq, hl⟩
    exact ⟨p, hp, q, ⟨hq, hl⟩, rfl, rfl⟩

/-- The three kinds of link. -/
private theorem link_iff {p q : ℕ} :
    link m E s t p q = true ↔ (p = 0 ∧ q = 1 + s) ∨
      (1 ≤ p ∧ p ≤ m * m ∧ 1 ≤ q ∧ q ≤ m * m ∧ (q - 1) / m = (p - 1) / m + 1 ∧
        ((p - 1) % m = (q - 1) % m ∨ ((p - 1) % m, (q - 1) % m) ∈ E)) ∨
      (p = 1 + (m - 1) * m + t ∧ q = m * m + 1) := by
  simp only [link, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- The expansion is a legal input of the reduction. -/
theorem expand_sorted (hs : s < m) (ht : t < m) :
    Sorted (expandSize m) (expand m E s t) := by
  refine ⟨?_, ?_⟩
  · unfold expand
    rw [List.pairwise_flatMap]
    refine ⟨fun p _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range.filter _).imp fun h => Or.inr ⟨rfl, h⟩
    · refine List.pairwise_lt_range.imp fun {a b} h x hx y hy => ?_
      simp only [List.mem_map, List.mem_filter] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact Or.inl h
  · rintro ⟨p, q⟩ he
    obtain ⟨_, hq, hl⟩ := (mem_expand m E s t).1 he
    refine ⟨?_, hq⟩
    rcases (link_iff m E s t).1 hl with ⟨rfl, rfl⟩ | ⟨hp1, -, hq1, -, hpq, -⟩ | ⟨rfl, rfl⟩
    · show 0 < 1 + s
      omega
    · by_contra hc
      have := Nat.div_le_div_right (c := m) (show q - 1 ≤ p - 1 by omega)
      omega
    · have := idx_lt m (Nat.sub_lt (Nat.zero_lt_of_lt hs) Nat.one_pos) ht
      show 1 + (m - 1) * m + t < m * m + 1
      omega

/-! ## Short walks -/

/-- A walk of `k` edges of `E` from `u` to `v`, as its sequence of nodes. -/
private def Walk (k u v : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = u ∧ f k = v ∧ ∀ i < k, (f i, f (i + 1)) ∈ E

/-- A reachable node is reached by a walk. -/
private theorem walk_of_reach {u v : ℕ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ E) u v) : ∃ k, Walk E k u v := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, f, h0, hk, hf⟩ := ih
    refine ⟨k + 1, fun i => if i ≤ k then f i else c, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases h : i + 1 ≤ k
    · simp only [h, show i ≤ k by omega, if_true]
      exact hf i (by omega)
    · obtain rfl : i = k := by omega
      simp only [le_refl, if_true, h, if_false]
      rw [hk]
      exact hbc

/-- A walk that visits a node twice, at steps `i < j`, shortens by `j - i` edges. -/
private theorem walk_cut {k u v i j : ℕ} {f : ℕ → ℕ} (h0 : f 0 = u) (hk : f k = v)
    (hf : ∀ n < k, (f n, f (n + 1)) ∈ E) (hij : i < j) (hjk : j ≤ k) (he : f i = f j) :
    Walk E (k - (j - i)) u v := by
  refine ⟨fun n => if n ≤ i then f n else f (n + (j - i)), by simp [h0], ?_, fun n hn => ?_⟩
  · by_cases h : k - (j - i) ≤ i
    · obtain rfl : k = j := by omega
      simp only [h, if_true]
      rw [show k - (k - i) = i by omega, he, hk]
    · simp only [h, if_false]
      rw [show k - (j - i) + (j - i) = k by omega, hk]
  · by_cases h1 : n + 1 ≤ i
    · simp only [h1, show n ≤ i by omega, if_true]
      exact hf n (by omega)
    · by_cases h2 : n = i
      · subst h2
        simp only [le_refl, if_true, h1, if_false]
        rw [he, show n + 1 + (j - n) = j + 1 by omega]
        exact hf j (by omega)
      · simp only [show ¬n ≤ i by omega, h1, if_false]
        rw [show n + 1 + (j - i) = n + (j - i) + 1 by omega]
        exact hf _ (by omega)

/-- Among the nodes below `m`, a walk can be taken with fewer than `m` edges: a longer one
visits some node twice (pigeonhole) and shortens. -/
private theorem walk_short (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) {u v : ℕ} (hu : u < m) :
    ∀ k, Walk E k u v → ∃ k < m, Walk E k u v := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro ⟨f, h0, hk, hf⟩
    by_cases hkm : k < m
    · exact ⟨k, hkm, f, h0, hk, hf⟩
    have hmaps : Set.MapsTo f (Finset.range (k + 1) : Set ℕ) (Finset.range m : Set ℕ) := by
      intro a ha
      simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢
      cases a with
      | zero => rw [h0]; exact hu
      | succ a => exact (hE _ (hf a (by omega))).2
    obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp; omega) hmaps
    rw [Finset.mem_range] at hx hy
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · exact ih _ (by omega) (walk_cut E h0 hk hf h (by omega) hfxy)
    · exact ih _ (by omega) (walk_cut E h0 hk hf h (by omega) hfxy.symm)

/-! ## Reachability -/

/-- What the first node reaches: itself, a node of a layer whose residue is reachable from `s`,
or the last node when `t` is. -/
private theorem reach_proj (hs : s < m) (ht : t < m) {p : ℕ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ expand m E s t) 0 p) :
    p = 0 ∨
      (1 ≤ p ∧ p ≤ m * m ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ E) s ((p - 1) % m)) ∨
      (p = m * m + 1 ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ E) s t) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail p q _ hpq ih =>
    obtain ⟨_, _, hl⟩ := (mem_expand m E s t).1 hpq
    rcases (link_iff m E s t).1 hl with ⟨rfl, rfl⟩ | ⟨hp1, hpm, hq1, hqm, -, he⟩ | ⟨rfl, rfl⟩
    · have := Nat.le_mul_self m
      refine Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hs]
    · have hr : Relation.ReflTransGen (fun a b => (a, b) ∈ E) s ((p - 1) % m) := by
        rcases ih with h | h | h
        · omega
        · exact h.2.2
        · omega
      refine Or.inr (Or.inl ⟨hq1, hqm, ?_⟩)
      rcases he with he | he
      · rwa [← he]
      · exact hr.tail he
    · have hlt := idx_lt m (l := m - 1) (by omega) ht
      refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      rcases ih with h | h | h
      · omega
      · rw [show 1 + (m - 1) * m + t - 1 = (m - 1) * m + t by omega,
          (idx_div_mod m (l := m - 1) ht).2] at h
        exact h.2.2
      · omega

/-- A walk from `s` with `k` edges climbs the layers and waits at its end: node `f (min l k)` of
layer `l` is reachable for every layer `l`. -/
private theorem reach_layer (hs : s < m) {k : ℕ} {f : ℕ → ℕ} (h0 : f 0 = s)
    (hf : ∀ i < k, (f i, f (i + 1)) ∈ E) (hlt : ∀ i ≤ k, f i < m) :
    ∀ l < m, Relation.ReflTransGen (fun a b => (a, b) ∈ expand m E s t) 0
      (1 + l * m + f (min l k)) := by
  intro l
  induction l with
  | zero =>
    intro _
    simp only [Nat.zero_min, Nat.zero_mul, Nat.add_zero, h0]
    have := Nat.le_mul_self m
    refine Relation.ReflTransGen.single ((mem_expand m E s t).2 ⟨?_, ?_, ?_⟩)
    · unfold expandSize; omega
    · unfold expandSize; omega
    · exact (link_iff m E s t).2 (Or.inl ⟨rfl, rfl⟩)
  | succ l ih =>
    intro hl
    have hu := hlt _ (Nat.min_le_right l k)
    have hv := hlt _ (Nat.min_le_right (l + 1) k)
    have h1 := idx_lt m (by omega : l < m) hu
    have h2 := idx_lt m hl hv
    obtain ⟨d1, r1⟩ := idx_div_mod m (l := l) hu
    obtain ⟨d2, r2⟩ := idx_div_mod m (l := l + 1) hv
    refine (ih (by omega)).tail ((mem_expand m E s t).2 ⟨?_, ?_, ?_⟩)
    · unfold expandSize; omega
    · unfold expandSize; omega
    refine (link_iff m E s t).2 (Or.inr (Or.inl ?_))
    rw [show 1 + l * m + f (min l k) - 1 = l * m + f (min l k) by omega,
      show 1 + (l + 1) * m + f (min (l + 1) k) - 1 = (l + 1) * m + f (min (l + 1) k) by omega,
      d1, d2, r1, r2]
    refine ⟨by omega, by omega, by omega, by omega, rfl, ?_⟩
    by_cases hlk : l < k
    · right
      rw [Nat.min_eq_left hlk.le, Nat.min_eq_left hlk]
      exact hf l hlk
    · left
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- The expansion reaches its last node exactly when `t` is reachable from `s`. -/
theorem expand_reaches (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
    Reaches (expandSize m) (expand m E s t) ↔
      Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t := by
  unfold Reaches
  rw [show expandSize m - 1 = m * m + 1 by unfold expandSize; omega]
  constructor
  · intro h
    rcases reach_proj m E s t hs ht h with h | h | h
    · omega
    · omega
    · exact h.2
  · intro h
    obtain ⟨k0, hk0⟩ := walk_of_reach E h
    obtain ⟨k, hk, f, h0, hkt, hf⟩ := walk_short m E hE hs k0 hk0
    have hlt : ∀ i ≤ k, f i < m := by
      intro i hi
      cases i with
      | zero => rw [h0]; exact hs
      | succ i => exact (hE _ (hf i (by omega))).2
    have hr := reach_layer m E s t hs h0 hf hlt (m - 1) (by omega)
    rw [Nat.min_eq_right (by omega), hkt] at hr
    have := idx_lt m (l := m - 1) (by omega) ht
    refine hr.tail ((mem_expand m E s t).2 ⟨?_, ?_, ?_⟩)
    · unfold expandSize; omega
    · unfold expandSize; omega
    · exact (link_iff m E s t).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- **Plain reachability.** For a digraph on `m` nodes, the three lock words of the table of
its expansion reach a stuck state exactly when `t` is reachable from `s`. -/
theorem stuck_iff_path (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
    system.closure (Stuck system Final)
        (root (realize (table (expandSize m) (expand m E s t)))) ↔
      Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t := by
  rw [stuck_iff_reaches (expandSize m) (expand m E s t) (by unfold expandSize; omega)
    (expand_sorted m E s t hs ht)]
  exact expand_reaches m E s t hs ht hE

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expand_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expand_sorted

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expand_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expand_reaches

/-- info: 'Minerva.Process.Deadlock.EntrySelection.stuck_iff_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.stuck_iff_path
