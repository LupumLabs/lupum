import Minerva.Process.Deadlock.EntrySelection.Layering

/-!
# Entry selection from a padded expansion

## The question

In the table of `expand m E s t` (in `Layering`) the slot of an edge is its position in the edge
list, and `expand` lists only the links that exist: the position of a link counts the links
before it, a counting step judged by hand not to be first-order ( intake, Part A; avenues
grounding, A3). Can the expansion be listed so that its `k`-th pair is a fixed arithmetic
function of `k` that reads the digraph by one literal? Register O166, 15 November 2026.

Yes. The padded expansion `expandP m E s t` lists every potential link `(p, q)` of the expansion
once, in a fixed order, as `(2 * p, 2 * q)` when it is a link and as `(2 * p, 2 * q - 1)`
otherwise, where `2 * q - 1` is a sink twin of `q`. It is a legal input (`expandP_sorted`) that
reaches its last node exactly when the expansion does (`expandP_reaches_iff`), so exactly when
`t` is reachable from `s` (`expandP_reaches`, `stuck_iff_pathP`). Its length `padLength m` is a
polynomial in `m` (`expandP_length`) and its `k`-th pair is `padPair m E s t k`
(`expandP_eq_map`, `expandP_getElem`).

## What the module owns

* `expandSizeP`: `2 * (m * m) + 3` nodes; node `q` of the expansion is `2 * q`, its twin
  `2 * q - 1`.
* `padLink`, `expandP`: the potential links are the first node to each node of layer `0`, each
  node of layer `l` to each node of layer `l + 1` for `l < m - 1`, and each node of layer `m - 1`
  to the last node; a stay is the potential link from node `u` to node `u` of the next layer.
* `padLength`, `padPair`: the length and the `k`-th pair, by arithmetic.
* `expandP_sorted`, `expandP_reaches_iff`, `expandP_reaches`, `stuck_iff_pathP`,
  `expandP_eq_map`, `expandP_length`, `expandP_getElem`.

`layer_div_mod`, `layer_lt`, `link_cases` and `mem_expand_iff` repeat the private `idx_div_mod`,
`idx_lt`, `link_iff` and `mem_expand` of `Layering`.

## Proof

* Sorted: the blocks list their pairs by source, then by target; `padLink m E s t p q` is
  `(2 * p, 2 * q)` or `(2 * p, 2 * q - 1)`, and `p < q`.
* Reaches: every source is even, so the twins (odd) are sinks, and the pairs into even nodes are
  the doubled links of the expansion (`s` and `t` below `m`). A walk from the first node to the
  last node (even) is a doubled walk of the expansion; `expand_reaches` does the rest.
* The pairs: `range a` of blocks `range b` is `range (a * b)` read in two digits `j / b` and
  `j % b`; at its digits, the link test of a potential link is `k = s`, `u = v ∨ (u, v) ∈ E`, or
  `u = t`.

## Non-claims

No definability or complexity statement is made here. That the cells of the table of
`expandP m E s t` are fixed formulas over `(E, s, t)`, and anything first-order, logspace or NL,
stays on paper (grounding note, A3;). `padPair` is a Lean function built from natural
subtraction, division and remainder by `m` and `m * m`, comparisons, and one membership test in
`E`; that it is a first-order formula with `+` and `×` is read off by hand. The theorems on
reachability take `s`, `t` and the ends of every edge of `E` below `m`; the others take nothing.

## Citations

Register O166; avenues grounding, A3 (`docs/miscellany/2026-11-15-avenues-grounding-a2-a3-a4.adoc`);
the intake, Part A (the position of an edge counts the edges before it) and section 7 (the
GAP corollary of `Layering`).
-/

namespace Minerva.Process.Deadlock.EntrySelection

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock
open Exclusion

variable (m : ℕ) (E : List (ℕ × ℕ)) (s t : ℕ)

/-- Nodes of the padded expansion: node `q` of the expansion is `2 * q`, and `2 * q - 1` is the
sink twin of `q`, for `1 ≤ q ≤ m * m + 1`. -/
def expandSizeP : ℕ := 2 * (m * m) + 3

/-- A potential link `(p, q)` of the expansion, padded: into node `q` when `(p, q)` is a link,
into the twin of `q` otherwise. -/
def padLink (p q : ℕ) : ℕ × ℕ := (2 * p, if link m E s t p q then 2 * q else 2 * q - 1)

/-- The padded expansion: every potential link of the expansion once, in lexicographic order.
The first node to each node `v` of layer `0`; for each layer `l < m - 1`, each node `u` of layer
`l` to each node `v` of layer `l + 1`; each node `u` of layer `m - 1` to the last node. -/
def expandP : List (ℕ × ℕ) :=
  ((List.range m).map fun v => padLink m E s t 0 (1 + v)) ++
    ((List.range (m - 1)).flatMap fun l => (List.range m).flatMap fun u =>
      (List.range m).map fun v => padLink m E s t (1 + l * m + u) (1 + (l + 1) * m + v)) ++
    (List.range m).map fun u => padLink m E s t (1 + (m - 1) * m + u) (m * m + 1)

/-- The length of the padded expansion, `m ^ 3 - m ^ 2 + 2 * m` whatever the digraph: `m` from
the first node, `m * m` between each of the `m - 1` pairs of consecutive layers, `m` into the
last node. -/
def padLength : ℕ := m + (m - 1) * (m * m) + m

/-- The `k`-th pair of the padded expansion, by arithmetic in `k` and `m` and one test. For
`k < m`: the first node to node `k` of layer `0`, a link iff `k = s`. For `j = k - m` below
`(m - 1) * (m * m)`, with digits `j = l * (m * m) + u * m + v`: node `u` of layer `l` to node `v`
of layer `l + 1`, a link iff `u = v` or `(u, v) ∈ E`. Then, for `u = k - m - (m - 1) * (m * m)`:
node `u` of layer `m - 1` to the last node, a link iff `u = t`. A link goes to the double of its
target, a non-link to the twin, one below. -/
def padPair (k : ℕ) : ℕ × ℕ :=
  if k < m then (0, if k = s then 2 * k + 2 else 2 * k + 1)
  else if k < m + (m - 1) * (m * m) then
    let j := k - m
    let l := j / (m * m)
    let u := j / m % m
    let v := j % m
    (2 * (1 + l * m + u),
      if u = v ∨ (u, v) ∈ E then 2 * ((l + 1) * m + v) + 2 else 2 * ((l + 1) * m + v) + 1)
  else
    let u := k - m - (m - 1) * (m * m)
    (2 * (1 + (m - 1) * m + u), if u = t then 2 * (m * m) + 2 else 2 * (m * m) + 1)

/-! ## Arithmetic and links -/

/-- Node `u` of layer `l` has layer `l` and residue `u`. -/
private theorem layer_div_mod {l u : ℕ} (hu : u < m) :
    (l * m + u) / m = l ∧ (l * m + u) % m = u := by
  have hm : 0 < m := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hu, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  exact ⟨rfl, rfl⟩

/-- Node `u` of layer `l` lies inside the layers. -/
private theorem layer_lt {l u : ℕ} (hl : l < m) (hu : u < m) : l * m + u < m * m := by
  have : (l + 1) * m ≤ m * m := Nat.mul_le_mul_right m hl
  rw [Nat.add_one_mul] at this
  omega

/-- The last layer starts at `(m - 1) * m`. -/
private theorem pred_mul_add : (m - 1) * m + m = m * m := by
  cases m with
  | zero => rfl
  | succ n => rw [Nat.add_sub_cancel, Nat.succ_mul]

/-- The three kinds of link. -/
private theorem link_cases {p q : ℕ} :
    link m E s t p q = true ↔ (p = 0 ∧ q = 1 + s) ∨
      (1 ≤ p ∧ p ≤ m * m ∧ 1 ≤ q ∧ q ≤ m * m ∧ (q - 1) / m = (p - 1) / m + 1 ∧
        ((p - 1) % m = (q - 1) % m ∨ ((p - 1) % m, (q - 1) % m) ∈ E)) ∨
      (p = 1 + (m - 1) * m + t ∧ q = m * m + 1) := by
  simp only [link, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-- The pairs of the expansion are the links between its nodes. -/
private theorem mem_expand_iff {p q : ℕ} :
    (p, q) ∈ expand m E s t ↔ p < expandSize m ∧ q < expandSize m ∧ link m E s t p q = true := by
  simp only [expand, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hl⟩, rfl, rfl⟩
    exact ⟨ha, hb, hl⟩
  · rintro ⟨hp, hq, hl⟩
    exact ⟨p, hp, q, ⟨hq, hl⟩, rfl, rfl⟩

/-- From the first node: a link to node `v` of layer `0` iff `v = s`. -/
private theorem link_first (v : ℕ) : link m E s t 0 (1 + v) = true ↔ v = s := by
  rw [link_cases]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> omega
  · intro h
    exact Or.inl ⟨rfl, by omega⟩

/-- Between layers: a link from node `u` to node `v` iff `u = v` or `(u, v) ∈ E`. -/
private theorem link_mid {l u v : ℕ} (hl : l < m - 1) (hu : u < m) (hv : v < m) :
    link m E s t (1 + l * m + u) (1 + (l + 1) * m + v) = true ↔ u = v ∨ (u, v) ∈ E := by
  have h1 := layer_lt m (by omega : l < m) hu
  have h2 := layer_lt m (by omega : l + 1 < m) hv
  obtain ⟨d1, r1⟩ := layer_div_mod m (l := l) hu
  obtain ⟨d2, r2⟩ := layer_div_mod m (l := l + 1) hv
  rw [link_cases, show 1 + l * m + u - 1 = l * m + u by omega,
    show 1 + (l + 1) * m + v - 1 = (l + 1) * m + v by omega, d1, d2, r1, r2]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, h⟩)
    · omega
    · exact h
    · omega
  · intro h
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, rfl, h⟩)

/-- Into the last node: a link from node `u` of layer `m - 1` iff `u = t`. -/
private theorem link_last (u : ℕ) :
    link m E s t (1 + (m - 1) * m + u) (m * m + 1) = true ↔ u = t := by
  rw [link_cases]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨h, -⟩) <;> omega
  · intro h
    exact Or.inr (Or.inr ⟨by omega, rfl⟩)

/-! ## Padded links -/

/-- A padded link leaves the double of its source. -/
private theorem padLink_fst (p q : ℕ) : (padLink m E s t p q).1 = 2 * p := rfl

/-- A padded link goes to `2 * q` or to the twin `2 * q - 1`. -/
private theorem padLink_snd (p q : ℕ) :
    2 * q - 1 ≤ (padLink m E s t p q).2 ∧ (padLink m E s t p q).2 ≤ 2 * q := by
  dsimp only [padLink]
  split <;> omega

/-- A padded link with its link test read off. -/
private theorem padLink_eq {p q : ℕ} {P : Prop} [Decidable P] (h : link m E s t p q = true ↔ P) :
    padLink m E s t p q = (2 * p, if P then 2 * q else 2 * q - 1) := by
  unfold padLink
  by_cases hP : P
  · rw [if_pos (h.2 hP), if_pos hP]
  · rw [if_neg (mt h.1 hP), if_neg hP]

/-- A link is padded into its own target. -/
private theorem padLink_of_link {p q : ℕ} (h : link m E s t p q = true) :
    padLink m E s t p q = (2 * p, 2 * q) := by
  simp [padLink, h]

/-- A padded link into an even node is a link. -/
private theorem link_of_padLink {p q p1 q1 : ℕ} (hq : 1 ≤ q1)
    (h : padLink m E s t p1 q1 = (2 * p, 2 * q)) :
    p1 = p ∧ q1 = q ∧ link m E s t p1 q1 = true := by
  unfold padLink at h
  split at h
  · rename_i hl
    simp only [Prod.mk.injEq] at h
    exact ⟨by omega, by omega, hl⟩
  · simp only [Prod.mk.injEq] at h
    omega

/-- Padded links are compared by source, then by target. -/
private theorem lex_padLink {p q p1 q1 : ℕ} (h : p < p1 ∨ p = p1 ∧ q < q1) :
    (padLink m E s t p q).1 < (padLink m E s t p1 q1).1 ∨
      (padLink m E s t p q).1 = (padLink m E s t p1 q1).1 ∧
        (padLink m E s t p q).2 < (padLink m E s t p1 q1).2 := by
  have h1 := padLink_snd m E s t p q
  have h2 := padLink_snd m E s t p1 q1
  simp only [padLink_fst]
  omega

/-- A padded link goes up, into a node of the padded expansion. -/
private theorem padLink_up {p q : ℕ} (hpq : p < q) (hq : q ≤ m * m + 1) :
    (padLink m E s t p q).1 < (padLink m E s t p q).2 ∧
      (padLink m E s t p q).2 < expandSizeP m := by
  have := padLink_snd m E s t p q
  simp only [padLink_fst, expandSizeP]
  omega

/-- Every pair of the padded expansion is a padded potential link. -/
private theorem mem_expandP {e : ℕ × ℕ} (he : e ∈ expandP m E s t) :
    ∃ p q, 1 ≤ q ∧ padLink m E s t p q = e := by
  unfold expandP at he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
  rcases he with (⟨v, -, rfl⟩ | ⟨l, -, u, -, v, -, rfl⟩) | ⟨u, -, rfl⟩
  · exact ⟨_, _, by omega, rfl⟩
  · exact ⟨_, _, by omega, rfl⟩
  · exact ⟨_, _, by omega, rfl⟩

/-! ## Sorted -/

/-- The padded expansion is a legal input of the reduction. -/
theorem expandP_sorted : Sorted (expandSizeP m) (expandP m E s t) := by
  have hmm := Nat.le_mul_self m
  have hlast := pred_mul_add m
  refine ⟨?_, ?_⟩
  · unfold expandP
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_map, List.pairwise_map,
      List.pairwise_flatMap]
    refine ⟨⟨?_, ⟨fun l _ => ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · exact List.pairwise_lt_range.imp fun h => lex_padLink m E s t (Or.inr ⟨rfl, by omega⟩)
    · rw [List.pairwise_flatMap]
      refine ⟨fun u _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact List.pairwise_lt_range.imp fun h => lex_padLink m E s t (Or.inr ⟨rfl, by omega⟩)
      · refine List.pairwise_lt_range.imp fun {u u1} h x hx y hy => ?_
        simp only [List.mem_map, List.mem_range] at hx hy
        obtain ⟨v, -, rfl⟩ := hx
        obtain ⟨v1, -, rfl⟩ := hy
        exact lex_padLink m E s t (Or.inl (by omega))
    · refine List.pairwise_lt_range.imp fun {l l1} h x hx y hy => ?_
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
      obtain ⟨u, hu, v, -, rfl⟩ := hx
      obtain ⟨u1, -, v1, -, rfl⟩ := hy
      have : (l + 1) * m ≤ l1 * m := Nat.mul_le_mul_right m h
      rw [Nat.add_one_mul] at this
      exact lex_padLink m E s t (Or.inl (by omega))
    · intro x hx y hy
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
      obtain ⟨v, -, rfl⟩ := hx
      obtain ⟨l, -, u, -, v1, -, rfl⟩ := hy
      exact lex_padLink m E s t (Or.inl (by omega))
    · exact List.pairwise_lt_range.imp fun h => lex_padLink m E s t (Or.inl (by omega))
    · intro x hx y hy
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
      obtain ⟨u1, -, rfl⟩ := hy
      rcases hx with ⟨v, -, rfl⟩ | ⟨l, hl, u, hu, v, -, rfl⟩
      · exact lex_padLink m E s t (Or.inl (by omega))
      · have : (l + 1) * m ≤ (m - 1) * m := Nat.mul_le_mul_right m (by omega)
        rw [Nat.add_one_mul] at this
        exact lex_padLink m E s t (Or.inl (by omega))
  · intro e he
    unfold expandP at he
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at he
    rcases he with (⟨v, hv, rfl⟩ | ⟨l, hl, u, hu, v, hv, rfl⟩) | ⟨u, hu, rfl⟩
    · exact padLink_up m E s t (by omega) (by omega)
    · have := Nat.add_one_mul l m
      have := layer_lt m (by omega : l + 1 < m) hv
      exact padLink_up m E s t (by omega) (by omega)
    · exact padLink_up m E s t (by omega) (by omega)

/-! ## Reachability -/

/-- The pairs into even nodes are the doubled links of the expansion. -/
private theorem mem_expandP_double (hs : s < m) (ht : t < m) {p q : ℕ} :
    (2 * p, 2 * q) ∈ expandP m E s t ↔ (p, q) ∈ expand m E s t := by
  constructor
  · intro h
    have hb := (expandP_sorted m E s t).2 _ h
    obtain ⟨p1, q1, hq1, he⟩ := mem_expandP m E s t h
    obtain ⟨rfl, rfl, hl⟩ := link_of_padLink m E s t hq1 he
    simp only [expandSizeP] at hb
    exact (mem_expand_iff m E s t).2 ⟨by unfold expandSize; omega, by unfold expandSize; omega, hl⟩
  · intro h
    obtain ⟨-, -, hl⟩ := (mem_expand_iff m E s t).1 h
    rw [← padLink_of_link m E s t hl]
    unfold expandP
    simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
    rcases (link_cases m E s t).1 hl with ⟨rfl, rfl⟩ | ⟨hp1, -, hq1, hqm, hpq, -⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨s, hs, rfl⟩)
    · have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
      have hq : (q - 1) / m < m := (Nat.div_lt_iff_lt_mul hm).2 (by omega)
      have e1 := Nat.div_add_mod' (p - 1) m
      have e2 := Nat.div_add_mod' (q - 1) m
      rw [hpq] at e2
      refine Or.inl (Or.inr ⟨(p - 1) / m, by omega, (p - 1) % m, Nat.mod_lt _ hm,
        (q - 1) % m, Nat.mod_lt _ hm, ?_⟩)
      congr 1 <;> omega
    · exact Or.inr ⟨t, ht, rfl⟩

/-- What the first node reaches in the padded expansion: the double of a node it reaches in the
expansion, or a twin. -/
private theorem reach_double (hs : s < m) (ht : t < m) {x : ℕ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ expandP m E s t) 0 x) :
    (∃ y, x = 2 * y ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ expand m E s t) 0 y) ∨
      x % 2 = 1 := by
  induction h with
  | refl => exact Or.inl ⟨0, rfl, Relation.ReflTransGen.refl⟩
  | @tail a b _ hab ih =>
    obtain ⟨p, q, -, he⟩ := mem_expandP m E s t hab
    have ha : 2 * p = a := congrArg Prod.fst he
    rcases ih with ⟨y, rfl, hy⟩ | hodd
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · refine Or.inl ⟨b / 2, by omega, hy.tail ?_⟩
        rw [← mem_expandP_double m E s t hs ht, show 2 * (b / 2) = b by omega]
        exact hab
      · exact Or.inr hb
    · omega

/-- The doubled walks of the expansion are walks of the padded expansion. -/
private theorem reach_of_expand (hs : s < m) (ht : t < m) {y : ℕ}
    (h : Relation.ReflTransGen (fun a b => (a, b) ∈ expand m E s t) 0 y) :
    Relation.ReflTransGen (fun a b => (a, b) ∈ expandP m E s t) 0 (2 * y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ((mem_expandP_double m E s t hs ht).2 hbc)

/-- The padded expansion reaches its last node exactly when the expansion does. -/
theorem expandP_reaches_iff (hs : s < m) (ht : t < m) :
    Reaches (expandSizeP m) (expandP m E s t) ↔ Reaches (expandSize m) (expand m E s t) := by
  unfold Reaches
  rw [show expandSizeP m - 1 = 2 * (m * m + 1) by unfold expandSizeP; omega,
    show expandSize m - 1 = m * m + 1 by unfold expandSize; omega]
  constructor
  · intro h
    rcases reach_double m E s t hs ht h with ⟨y, hy, h⟩ | h
    · rwa [show m * m + 1 = y by omega]
    · omega
  · exact reach_of_expand m E s t hs ht

/-- The padded expansion reaches its last node exactly when `t` is reachable from `s`. -/
theorem expandP_reaches (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
    Reaches (expandSizeP m) (expandP m E s t) ↔
      Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t := by
  rw [expandP_reaches_iff m E s t hs ht]
  exact expand_reaches m E s t hs ht hE

/-- **Plain reachability, padded.** For a digraph on `m` nodes, the three lock words of the
table of its padded expansion reach a stuck state exactly when `t` is reachable from `s`. -/
theorem stuck_iff_pathP (hs : s < m) (ht : t < m) (hE : ∀ e ∈ E, e.1 < m ∧ e.2 < m) :
    system.closure (Stuck system Final)
        (root (realize (table (expandSizeP m) (expandP m E s t)))) ↔
      Relation.ReflTransGen (fun u v => (u, v) ∈ E) s t := by
  rw [stuck_iff_reaches (expandSizeP m) (expandP m E s t) (by unfold expandSizeP; omega)
    (expandP_sorted m E s t)]
  exact expandP_reaches m E s t hs ht hE

/-! ## The pairs by arithmetic -/

/-- `range a` of blocks `range b` is `range (a * b)` read in two digits. -/
private theorem flatMap_range {α : Type} (a b : ℕ) (g : ℕ → ℕ → α) :
    ((List.range a).flatMap fun i => (List.range b).map (g i)) =
      (List.range (a * b)).map fun j => g (j / b) (j % b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
      List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    obtain ⟨d, r⟩ := layer_div_mod b (l := a) hj
    simp only [Function.comp, d, r]

/-- The first block. -/
private theorem padPair_first {v : ℕ} (hv : v < m) :
    padPair m E s t v = padLink m E s t 0 (1 + v) := by
  rw [padLink_eq m E s t (link_first m E s t v)]
  simp only [padPair, if_pos hv]
  split_ifs <;> rw [Prod.mk.injEq] <;> omega

/-- The block between layers. -/
private theorem padPair_mid {j : ℕ} (hj : j < (m - 1) * (m * m)) :
    padPair m E s t (m + j) = padLink m E s t (1 + j / (m * m) * m + j / m % m)
      (1 + (j / (m * m) + 1) * m + j % m) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hl : j / (m * m) < m - 1 := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hm hm)).2 hj
  rw [padLink_eq m E s t (link_mid m E s t hl (Nat.mod_lt _ hm) (Nat.mod_lt _ hm))]
  simp only [padPair, if_neg (show ¬m + j < m by omega),
    if_pos (show m + j < m + (m - 1) * (m * m) by omega), Nat.add_sub_cancel_left]
  split_ifs <;> rw [Prod.mk.injEq] <;> omega

/-- The last block. -/
private theorem padPair_last (u : ℕ) :
    padPair m E s t (m + (m - 1) * (m * m) + u) =
      padLink m E s t (1 + (m - 1) * m + u) (m * m + 1) := by
  rw [padLink_eq m E s t (link_last m E s t u)]
  simp only [padPair, if_neg (show ¬m + (m - 1) * (m * m) + u < m by omega),
    if_neg (show ¬m + (m - 1) * (m * m) + u < m + (m - 1) * (m * m) by omega),
    show m + (m - 1) * (m * m) + u - m - (m - 1) * (m * m) = u by omega]
  split_ifs <;> rw [Prod.mk.injEq] <;> omega

/-- **The pairs by arithmetic.** The padded expansion lists `padPair m E s t k` for `k` below
`padLength m`. -/
theorem expandP_eq_map : expandP m E s t = (List.range (padLength m)).map (padPair m E s t) := by
  unfold expandP padLength
  simp only [flatMap_range, Nat.mod_mul_right_div_self, Nat.mod_mul_left_mod]
  rw [List.range_add, List.range_add, List.map_append, List.map_append, List.map_map,
    List.map_map]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · exact List.map_congr_left fun v hv => (padPair_first m E s t (List.mem_range.1 hv)).symm
  · exact List.map_congr_left fun j hj => (padPair_mid m E s t (List.mem_range.1 hj)).symm
  · exact List.map_congr_left fun u _ => (padPair_last m E s t u).symm

/-- The length of the padded expansion depends on `m` only. -/
theorem expandP_length : (expandP m E s t).length = padLength m := by
  rw [expandP_eq_map, List.length_map, List.length_range]

/-- The `k`-th pair of the padded expansion. -/
theorem expandP_getElem (k : ℕ) (hk : k < (expandP m E s t).length) :
    (expandP m E s t)[k] = padPair m E s t k := by
  simp only [expandP_eq_map, List.getElem_map, List.getElem_range]

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expandP_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expandP_sorted

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expandP_reaches_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expandP_reaches_iff

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expandP_reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expandP_reaches

/-- info: 'Minerva.Process.Deadlock.EntrySelection.stuck_iff_pathP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.stuck_iff_pathP

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expandP_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expandP_eq_map

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expandP_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expandP_length

/-- info: 'Minerva.Process.Deadlock.EntrySelection.expandP_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.expandP_getElem
