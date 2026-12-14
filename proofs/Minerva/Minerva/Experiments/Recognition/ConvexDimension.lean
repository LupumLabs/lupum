import Minerva.Order.PosetRecognitionMembership

/-!
# Convex dimension is hard to query: the block lower bound in three oracle models

The question. For each fixed `k`, whether an antimatroid given by a one-bit enabling oracle has
convex dimension at most `k` is decided with polynomially many queries, by enumeration with a
size cutoff, but the exponent grows with `k` (register Q499). Can it be made independent
of `k`? This module proves that it cannot, in the three oracle models of the poset recognition
family. On `r` blocks of lengths `t i` and one further letter, every algorithm that decides
convex dimension at most `2 r` asks at least `∏ i, (t i - 2)` queries. The bound holds whether
the algorithm reads the gate, is promised a least gate, or reads membership. For `r` blocks of
length `m` that is `(m - 2) ^ r` queries on `r m + 1` letters, and `2 ^ r` on `4 r + 1` letters.

What it does not say. The bound is proved for even thresholds `k = 2 r` only, not for odd `k`.
It is proved on the block alphabet of `1 + ∑ i, t i` letters only, so it is not a Lean statement
of `Ω(n ^ ⌈k / 2⌉)` at every `k` and every number `n` of letters. It bounds deterministic
algorithms, `Query` decision trees, on one fixed reference input, and says nothing about
randomized or average cost.

What the module owns:

* convex dimension: `prefixUnion w j` is the union of the first `j i` letters of each word
  `w i`. `Realizes F w` says the members of `F` are exactly these unions. `ConvexDimLe G k`
  says some `k` basic words realize the reachable family of `G`: distinct letters, exactly the
  live letters. This is the definition prompt. Words with distinct letters
  suffice, since each extends to a basic word (`convexDimLe_iff_exists_realizes`);
* the antichain bound: `IsPath F x P` says `P` is a member of `F` that holds `x` and has no
  smaller member holding `x`. More than `k` pairwise incomparable paths leave no realizer of
  `k` words (`not_realizes_of_antichain`, `not_convexDimLe_of_antichain`). This is the easy
  direction only; neither Dilworth's theorem nor Edelman and Saks is used;
* the adversary count, for any oracle model: suppose each query separates a reference oracle
  from at most one alternative, and an algorithm returns against each alternative a value other
  than against the reference. Then it asks at least as many queries against the reference as
  there are alternatives (`cost_ge_of_separated`). It packages `Query.asked_congr` and
  `card_le_length_of_hit`;
* the three models, over the `Query` algorithms of `PosetRecognitionQueries`: `DecidesCdim k`
  answers against the gate oracle of every monotone gate, `DecidesCdimLeast k` against that of
  every least gate (`decidesCdimLeast_of_decidesCdim`), and `DecidesCdimMem k` against the
  membership oracle of every monotone gate;
* the reference on `Letter t`, the positions of the blocks and the letter `y`: in
  `blockGate t` a block letter needs every earlier or every later letter of its block, and `y`
  needs a complete block. Its family is `reachable_blockGate_iff`. Its realizer takes each
  block forward or backward, then `y` (`refWord`, `realizes_refWord`, `convexDimLe_blockGate`).
  It is a least gate (`isLeastGate_blockGate`);
* the alternatives: for an interior tuple `a`, `altGate t a` also enables `y` at `Sa t a`, the
  block letters other than those of `a`. Its family adds the one set `Qa t a`
  (`reachable_altGate_iff`, `not_reachable_blockGate_Qa`), and it is a least gate
  (`isLeastGate_altGate`). The prefix and the suffix of each block through `a i`, with
  `Qa t a`, are `2 r + 1` incomparable paths (`not_convexDimLe_altGate`);
* the differences: the gate oracles differ exactly about `y` at the sets whose block letters are
  those of `Sa t a` (`oracle_altGate_ne_iff`). Among the queries about a letter at a set without
  it, that is the one query about `y` at `Sa t a` (`oracle_altGate_ne_iff_of_not_mem`). The
  membership oracles differ exactly at `Qa t a` (`memOracle_altGate_ne_iff`);
* the bounds: there are `∏ i, (t i - 2)` interior tuples (`card_interior`) on `∑ i, t i + 1`
  letters (`card_letter`). Hence `prod_le_cost_of_decidesCdim`,
  `prod_le_cost_of_decidesCdimLeast` and `prod_le_cost_of_decidesCdimMem`. For blocks of one
  length `m` the bound is `(m - 2) ^ r` (`pow_le_cost_of_decidesCdim` and its least and
  membership forms) on `r m + 1` letters (`card_letter_const`). At `m = 4` it is `2 ^ r`
  (`two_pow_le_cost_of_decidesCdim` and its two companions).

Why the adversary works. The reference and every alternative are least gates, so one family of
inputs serves all three models. An alternative adds the single reachable set `Q_a`. The set
`S_a` is reachable, and a reachable set above `S_a` that holds some `a i` holds a complete
block, where `y` was enabled already. So the gate oracles differ only about `y` at `S_a` and at
`Q_a`, and membership only at `Q_a`. Distinct tuples give distinct sets, so a query separates the
reference from at most one alternative. A deciding algorithm accepts the reference and rejects
every alternative, so it asks at least one query for each interior tuple.

Non-claims. Beyond the three limits above: the staged construction for odd thresholds, exponent
`r + 1` at `k = 2 r + 1`, is not formalized, and neither is padding by dead letters to an
arbitrary number of letters. On the block lists the intake explorer checked, the reference has
convex dimension exactly `2 r` and each alternative exactly `2 r + 1`. That is a finite check,
not a theorem, and it is false for short blocks: one block of one letter has dimension `1`.
The Lean states only at most `2 r` and not at most `2 r`. `IsPath` is the minimal form. That
it agrees with the form with one endpoint in an antimatroid, and that convex dimension is the
width of the path poset, are not stated. When some `t i ≤ 2` there is no interior tuple and
the bound is `0`; no side condition is needed. The cost counts the queries asked against the
reference, repeats included, and computation is free. The hard input does not depend on the
algorithm. A query may name any set, including one that holds the letter. Since the bound is
for all algorithms, it also covers algorithms that ask only at reachable sets; that reading is
not a separate statement. Nothing is stated about upper bounds, certificates, chains, realizers
under a promise, the closure, rank or extreme-point oracles, or Enright's layered graph-search
bound.

Citations. The construction, its realizer, its antichain and the adversary are the even-threshold
argument report, audited in its intake. The definition of convex dimension is the
 prompt's. The definitions here were compared with the intake explorer on its eight block
lists, up to ten letters, and on three more: no blocks, a block of two, and blocks of five and
three. The comparison covered the families, both gate tables on every pair, leastness, the
realizer, the differences, the antichains and the widths. The widths are `2 r` and `2 r + 1`,
computed by Dilworth matching in the explorer; that is a computation, not a Lean statement.
-/

namespace Minerva.Experiments.Recognition.ConvexDimension

open MinervaOrder MinervaOrder.FiberConnectivity MinervaOrder.LocalPersistence
open Minerva.Order.PosetRecognitionQueries Minerva.Order.PosetRecognitionLeast
  Minerva.Order.PosetRecognitionMembership

/-! ## Realizers and convex dimension -/

section Realizers

variable {α : Type*} [DecidableEq α]

/-- The union of the first `j i` letters of each word `w i`. -/
def prefixUnion {κ : Type*} [Fintype κ] (w : κ → List α) (j : κ → ℕ) : Finset α :=
  Finset.univ.biUnion fun i => ((w i).take (j i)).toFinset

/-- **A realizer.** The words `w` realize the family `F` when the members of `F` are exactly
the unions of one prefix of each word. -/
def Realizes {κ : Type*} [Fintype κ] (F : Finset α → Prop) (w : κ → List α) : Prop :=
  ∀ S, F S ↔ ∃ j : κ → ℕ, S = prefixUnion w j

/-- **Convex dimension at most `k`.** Some `k` basic words realize the reachable family of
`G`: each word has distinct letters, its letters are exactly the live letters (those of some
reachable set), and the reachable sets are exactly the unions of one prefix of each word.
Every prefix of such a word is then reachable, so each word is a basic word. -/
def ConvexDimLe (G : MonotoneGate α) (k : ℕ) : Prop :=
  ∃ w : Fin k → List α,
    (∀ i, (w i).Nodup ∧ ∀ x, x ∈ w i ↔ ∃ S, Reachable G.Enabled S ∧ x ∈ S) ∧
      Realizes (Reachable G.Enabled) w

/-- Prefixes of one word grow with their length. -/
private theorem take_toFinset_mono (l : List α) {m n : ℕ} (h : m ≤ n) :
    (l.take m).toFinset ⊆ (l.take n).toFinset := by
  intro z hz
  rw [List.mem_toFinset] at hz ⊢
  have e : l.take m = (l.take n).take m := by rw [List.take_take, min_eq_left h]
  rw [e] at hz
  exact List.mem_of_mem_take hz

/-- One prefix of one word, the other prefixes empty. -/
private theorem prefixUnion_single {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → List α)
    (i : κ) (n : ℕ) :
    prefixUnion w (fun c => if c = i then n else 0) = ((w i).take n).toFinset := by
  ext z
  simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : c = i
    · subst h
      simpa using hc
    · simp [h] at hc
  · intro hz
    exact ⟨i, by simpa using hz⟩

/-- Every prefix of a word of a realizer is a member. -/
private theorem realizes_take {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Finset α → Prop}
    {w : κ → List α} (hw : Realizes F w) (i : κ) (n : ℕ) : F ((w i).take n).toFinset :=
  (hw _).mpr ⟨_, (prefixUnion_single w i n).symm⟩

/-- The local form of a prefix union: each letter lies in a prefix inside the set. -/
private theorem exists_prefixUnion_iff {κ : Type*} [Fintype κ] (w : κ → List α)
    (S : Finset α) :
    (∃ j, S = prefixUnion w j) ↔
      ∀ x ∈ S, ∃ i n, x ∈ ((w i).take n).toFinset ∧ ((w i).take n).toFinset ⊆ S := by
  constructor
  · rintro ⟨j, rfl⟩ x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, j i, hi, fun z hz => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩⟩
  · intro h
    refine ⟨fun i => Nat.findGreatest (fun n => ((w i).take n).toFinset ⊆ S) (w i).length, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨i, n, hxn, hn⟩ := h x hx
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have e : (w i).take (min n (w i).length) = (w i).take n := by
        rw [← List.take_take, List.take_length]
      have hm : min n (w i).length ≤
          Nat.findGreatest (fun n => ((w i).take n).toFinset ⊆ S) (w i).length :=
        Nat.le_findGreatest (min_le_right _ _) (by rwa [e])
      exact take_toFinset_mono (w i) hm (by rwa [e])
    · intro hx
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
      exact Nat.findGreatest_spec (P := fun n => ((w i).take n).toFinset ⊆ S) (Nat.zero_le _)
        (by simp) hi

/-- Reachable sets of a monotone gate are closed under finite unions. -/
private theorem reachable_biUnion {ι : Type*} (G : MonotoneGate α) (s : Finset ι)
    (f : ι → Finset α) (hf : ∀ i ∈ s, Reachable G.Enabled (f i)) :
    Reachable G.Enabled (s.biUnion f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Reachable.empty : Reachable G.Enabled ∅)
  | insert a s _ ih =>
    rw [Finset.biUnion_insert]
    exact reachable_union (monotone_locallyPersistent G) _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A set covered by reachable subsets is reachable. -/
private theorem reachable_of_cover (G : MonotoneGate α) {S : Finset α}
    (h : ∀ x ∈ S, ∃ A ⊆ S, x ∈ A ∧ Reachable G.Enabled A) : Reachable G.Enabled S := by
  classical
  choose! A hAS hxA hA using h
  have e : S = S.biUnion A := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_biUnion.mpr ⟨x, hx, hxA x hx⟩
    · intro hx
      obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
      exact hAS y hy hxy
  rw [e]
  exact reachable_biUnion G S A hA

/-- A word with distinct letters, new after a reachable set `s`, whose every prefix extends
`s` to a reachable set, is legal after `s`. -/
private theorem legalFrom_of_reachable_take (G : MonotoneGate α) :
    ∀ (l : List α) (s : Finset α), l.Nodup → (∀ z ∈ l, z ∉ s) →
      (∀ n, Reachable G.Enabled (s ∪ (l.take n).toFinset)) → LegalFrom G.Enabled s l
  | [], _, _, _, _ => trivial
  | x :: l, s, hnd, hfresh, hreach => by
    have hx : x ∉ s := hfresh x List.mem_cons_self
    have hs : Reachable G.Enabled s := by simpa using hreach 0
    have h1 : Reachable G.Enabled (insert x s) := by
      have e : s ∪ ((x :: l).take 1).toFinset = insert x s := by
        ext z
        simp
      rw [← e]
      exact hreach 1
    obtain ⟨hxl, hl⟩ := List.nodup_cons.mp hnd
    refine (legalFrom_cons s x l).mpr
      ⟨hx, (enabled_iff (monotone_locallyPersistent G) hs hx).mpr h1, ?_⟩
    refine legalFrom_of_reachable_take G l (insert x s) hl ?_ ?_
    · intro z hz hzs
      rcases Finset.mem_insert.mp hzs with rfl | hzs
      · exact hxl hz
      · exact hfresh z (List.mem_cons_of_mem _ hz) hzs
    · intro n
      have e : s ∪ ((x :: l).take (n + 1)).toFinset = insert x s ∪ (l.take n).toFinset := by
        ext z
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
          List.mem_toFinset]
        tauto
      rw [← e]
      exact hreach (n + 1)

/-- After any set `Y`, the letters of a legal word that are not in `Y` stay legal, in order. -/
private theorem legalFrom_filter (G : MonotoneGate α) (Y : Finset α) :
    ∀ (v : List α) (s : Finset α), LegalFrom G.Enabled s v →
      LegalFrom G.Enabled (Y ∪ s) (v.filter fun z => z ∉ Y)
  | [], _, _ => trivial
  | z :: v, s, h => by
    obtain ⟨hzs, hen, hv⟩ := (legalFrom_cons s z v).mp h
    have ih := legalFrom_filter G Y v (insert z s) hv
    by_cases hzY : z ∈ Y
    · rw [List.filter_cons_of_neg (by simpa using hzY)]
      have e : Y ∪ insert z s = Y ∪ s := by
        rw [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left _ hzY)]
      rwa [e] at ih
    · rw [List.filter_cons_of_pos (by simpa using hzY)]
      refine (legalFrom_cons _ _ _).mpr ⟨?_, G.mono _ _ _ Finset.subset_union_right hen, ?_⟩
      · simp [hzY, hzs]
      · rwa [Finset.union_insert] at ih

/-- Every prefix of a legal word is reachable. -/
private theorem reachable_take_of_legal (G : MonotoneGate α) {w : List α}
    (hw : Legal G.Enabled w) (n : ℕ) : Reachable G.Enabled (w.take n).toFinset := by
  have h := (legalFrom_append ∅ (w.take n) (w.drop n)).mp (by rw [List.take_append_drop]; exact hw)
  simpa using reachable_of_legalFrom Reachable.empty h.1

/-- **Basic words are not needed.** Any `k` words with distinct letters that realize the
reachable family give convex dimension at most `k`: each word extends to a basic word without
changing the family. -/
theorem convexDimLe_iff_exists_realizes (G : MonotoneGate α) (k : ℕ) :
    ConvexDimLe G k ↔
      ∃ w : Fin k → List α, (∀ i, (w i).Nodup) ∧ Realizes (Reachable G.Enabled) w := by
  constructor
  · rintro ⟨w, hb, hw⟩
    exact ⟨w, fun i => (hb i).1, hw⟩
  · rintro ⟨w, hnd, hw⟩
    set L := prefixUnion w fun i => (w i).length with hL
    have hLr : Reachable G.Enabled L := (hw L).mpr ⟨_, rfl⟩
    have hsub : ∀ S, Reachable G.Enabled S → S ⊆ L := by
      intro S hS z hz
      obtain ⟨j, rfl⟩ := (hw S).mp hS
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        take_toFinset_mono (w i) (le_refl _) (by
          rw [List.take_length]
          exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hi)))⟩
    obtain ⟨v, hv, hvL⟩ := exists_legal_of_reachable hLr
    let w' : Fin k → List α := fun i => w i ++ v.filter fun z => z ∉ (w i).toFinset
    have hlegal : ∀ i, Legal G.Enabled (w' i) := by
      intro i
      refine (legalFrom_append ∅ (w i) _).mpr ⟨?_, ?_⟩
      · refine legalFrom_of_reachable_take G (w i) ∅ (hnd i) (by simp) fun n => ?_
        simpa using realizes_take hw i n
      · exact legalFrom_filter G (w i).toFinset v ∅ hv
    refine ⟨w', fun i => ⟨(LocalPersistence.legalFrom_nodup ∅ _ (hlegal i)).1,
      fun x => ⟨fun hx => ⟨L, hLr, ?_⟩, ?_⟩⟩, fun S => ⟨?_, ?_⟩⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa using hx⟩
      · rw [← hvL]
        exact List.mem_toFinset.mpr (List.mem_of_mem_filter hx)
    · rintro ⟨S, hS, hxS⟩
      have hxv : x ∈ v := by
        rw [← List.mem_toFinset, hvL]
        exact hsub S hS hxS
      by_cases hxw : x ∈ w i
      · exact List.mem_append_left _ hxw
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hxv, by simpa using hxw⟩)
    · intro hS
      obtain ⟨j, rfl⟩ := (hw _).mp hS
      refine ⟨fun i => min (j i) (w i).length, ?_⟩
      refine Finset.biUnion_congr rfl fun i _ => ?_
      have e : (w' i).take (min (j i) (w i).length) = (w i).take (j i) := by
        rw [List.take_append_of_le_length (min_le_right _ _), ← List.take_take, List.take_length]
      rw [e]
    · rintro ⟨j, rfl⟩
      exact reachable_biUnion G _ _ fun i _ => reachable_take_of_legal G (hlegal i) (j i)

/-- Reindexing the words of a realizer. -/
private theorem realizes_comp_equiv {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {F : Finset α → Prop} {w : κ → List α} (e : κ' ≃ κ) (hw : Realizes F w) :
    Realizes F (w ∘ e) := by
  intro S
  rw [hw S]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j ∘ e, ?_⟩
    ext x
    simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j ∘ e.symm, ?_⟩
    ext x
    simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

/-- **A path** of `F` with endpoint `x`: a member of `F` that contains `x`, inside which no
smaller member of `F` contains `x`. In an antimatroid these are the feasible sets whose only
endpoint is `x`; that equivalence is not used here. -/
def IsPath (F : Finset α → Prop) (x : α) (P : Finset α) : Prop :=
  F P ∧ x ∈ P ∧ ∀ A, F A → A ⊆ P → x ∈ A → A = P

/-- **The antichain bound.** A family with more than `k` pairwise incomparable paths has no
realizer of `k` words: each path is one prefix of one word, and two prefixes of one word are
comparable. -/
theorem not_realizes_of_antichain {F : Finset α → Prop} {ι : Type*} [Fintype ι]
    (P : ι → Finset α) (x : ι → α) (hpath : ∀ c, IsPath F (x c) (P c))
    (hanti : ∀ c d, c ≠ d → ¬P c ⊆ P d) {k : ℕ} (hk : k < Fintype.card ι)
    (w : Fin k → List α) : ¬Realizes F w := by
  intro hw
  have hone : ∀ c, ∃ i n, P c = ((w i).take n).toFinset := by
    intro c
    obtain ⟨hF, hx, hmin⟩ := hpath c
    obtain ⟨j, hj⟩ := (hw _).mp hF
    have hxj : x c ∈ prefixUnion w j := by
      rw [← hj]
      exact hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hxj
    refine ⟨i, j i, (hmin _ (realizes_take hw i (j i)) ?_ hi).symm⟩
    intro z hz
    rw [hj]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩
  choose f n hfn using hone
  obtain ⟨c, d, hcd, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hk)
  rcases le_total (n c) (n d) with h | h
  · refine hanti c d hcd ?_
    rw [hfn c, hfn d, hf]
    exact take_toFinset_mono _ h
  · refine hanti d c hcd.symm ?_
    rw [hfn c, hfn d, hf]
    exact take_toFinset_mono _ h

/-- More than `k` pairwise incomparable paths of the reachable family refute convex dimension
at most `k`. -/
theorem not_convexDimLe_of_antichain {G : MonotoneGate α} {ι : Type*} [Fintype ι]
    (P : ι → Finset α) (x : ι → α) (hpath : ∀ c, IsPath (Reachable G.Enabled) (x c) (P c))
    (hanti : ∀ c d, c ≠ d → ¬P c ⊆ P d) {k : ℕ} (hk : k < Fintype.card ι) :
    ¬ConvexDimLe G k :=
  fun ⟨w, _, hw⟩ => not_realizes_of_antichain P x hpath hanti hk w hw

end Realizers

/-! ## Separated alternatives -/

/-- **Separated alternatives.** Suppose that the algorithm `q` returns against each
alternative oracle `o a` a value other than the one it returns against the reference `o₀`,
and that each query separates the reference from at most one alternative. Then `q` asks at
least as many queries against the reference as there are alternatives. -/
theorem cost_ge_of_separated {α β ι : Type*} [Fintype ι] (q : Query α β)
    (o₀ : α → Finset α → Bool) (o : ι → α → Finset α → Bool)
    (hrun : ∀ a, q.run (o a) ≠ q.run o₀)
    (hsep : ∀ a b x S, o a x S ≠ o₀ x S → o b x S ≠ o₀ x S → a = b) :
    Fintype.card ι ≤ q.cost o₀ := by
  classical
  have h := card_le_length_of_hit (Finset.univ : Finset ι) (q.asked o₀)
    (fun a p => o a p.1 p.2 ≠ o₀ p.1 p.2) ?_ (fun a _ b _ p ha hb => hsep a b p.1 p.2 ha hb)
  · simpa [Query.cost] using h
  · intro a _
    by_contra hno
    refine hrun a (Query.asked_congr q fun p hp => ?_).2
    by_contra hne
    exact hno ⟨p, hp, hne⟩

/-! ## Deciding convex dimension in three oracle models -/

section Decision

variable {α : Type*} [DecidableEq α]

/-- **Deciding from the gate.** Against the gate oracle of every monotone gate, `q` answers
whether the convex dimension is at most `k`. -/
def DecidesCdim (k : ℕ) (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)],
    q.run (oracle G) = true ↔ ConvexDimLe G k

/-- **Deciding on least gates.** Against the gate oracle of every least gate, `q` answers
whether the convex dimension is at most `k`. -/
def DecidesCdimLeast (k : ℕ) (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)], IsLeastGate G →
    (q.run (oracle G) = true ↔ ConvexDimLe G k)

/-- **Deciding from membership.** Against the membership oracle of every monotone gate, `q`
answers whether the convex dimension is at most `k`. -/
def DecidesCdimMem [Fintype α] (k : ℕ) (q : Query α Bool) : Prop :=
  ∀ (G : MonotoneGate α) [∀ x s, Decidable (G.Enabled x s)],
    q.run (memOracle G) = true ↔ ConvexDimLe G k

/-- An algorithm that decides from the gate decides on least gates. -/
theorem decidesCdimLeast_of_decidesCdim {k : ℕ} {q : Query α Bool} (hq : DecidesCdim k q) :
    DecidesCdimLeast k q :=
  fun G _ _ => hq G

end Decision

/-! ## The block construction -/

section Blocks

variable {r : ℕ} (t : Fin r → ℕ)

/-- The letters of the block construction: `some ⟨i, p⟩` is position `p` of block `i`, of
length `t i`, and `none` is the extra letter `y`. -/
abbrev Letter (t : Fin r → ℕ) : Type := Option (Σ i : Fin r, Fin (t i))

/-- **The reference gate.** A letter of a block is enabled once every earlier letter of its
block is present, or every later one; `y` is enabled once some block is complete. -/
def blockGate : MonotoneGate (Letter t) where
  Enabled
    | some ⟨i, p⟩, S => (∀ q : Fin (t i), q < p → some ⟨i, q⟩ ∈ S) ∨
        ∀ q : Fin (t i), p < q → some ⟨i, q⟩ ∈ S
    | none, S => ∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S
  mono
    | some ⟨_, _⟩, _, _, hst, h => h.imp (fun h q hq => hst (h q hq)) fun h q hq => hst (h q hq)
    | none, _, _, hst, ⟨i, h⟩ => ⟨i, fun q => hst (h q)⟩

/-- **An interior tuple:** one letter of each block, neither the first nor the last of its
block. -/
abbrev Interior : Type :=
  {a : (i : Fin r) → Fin (t i) // ∀ i, 0 < (a i : ℕ) ∧ (a i : ℕ) + 1 < t i}

/-- `S_a`: every block letter except the letters of `a`. -/
def Sa (a : Interior t) : Finset (Letter t) :=
  (Finset.univ.filter fun x : Σ i : Fin r, Fin (t i) => x.2 ≠ a.1 x.1).image some

/-- `Q_a`: the set `S_a` with `y`. -/
def Qa (a : Interior t) : Finset (Letter t) :=
  insert none (Sa t a)

/-- **The alternative gate of `a`:** the reference gate, where `y` is also enabled at every set
that holds `S_a`. -/
def altGate (a : Interior t) : MonotoneGate (Letter t) where
  Enabled
    | some ⟨i, p⟩, S => (∀ q : Fin (t i), q < p → some ⟨i, q⟩ ∈ S) ∨
        ∀ q : Fin (t i), p < q → some ⟨i, q⟩ ∈ S
    | none, S => (∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S) ∨ Sa t a ⊆ S
  mono
    | some ⟨_, _⟩, _, _, hst, h => h.imp (fun h q hq => hst (h q hq)) fun h q hq => hst (h q hq)
    | none, _, _, hst, h => h.imp (fun ⟨i, h⟩ => ⟨i, fun q => hst (h q)⟩) fun h => h.trans hst

/-- The reference gate is decidable at every letter and set. -/
instance blockGate_decidable :
    ∀ (x : Letter t) (S : Finset (Letter t)), Decidable ((blockGate t).Enabled x S)
  | some ⟨i, p⟩, S => inferInstanceAs (Decidable ((∀ q : Fin (t i), q < p → some ⟨i, q⟩ ∈ S) ∨
      ∀ q : Fin (t i), p < q → some ⟨i, q⟩ ∈ S))
  | none, S => inferInstanceAs (Decidable (∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S))

/-- Each alternative gate is decidable at every letter and set. -/
instance altGate_decidable (a : Interior t) :
    ∀ (x : Letter t) (S : Finset (Letter t)), Decidable ((altGate t a).Enabled x S)
  | some ⟨i, p⟩, S => inferInstanceAs (Decidable ((∀ q : Fin (t i), q < p → some ⟨i, q⟩ ∈ S) ∨
      ∀ q : Fin (t i), p < q → some ⟨i, q⟩ ∈ S))
  | none, S => inferInstanceAs
      (Decidable ((∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S) ∨ Sa t a ⊆ S))

/-! ### Blocks, prefixes and suffixes -/

/-- Two letters of blocks are equal when their blocks and positions are. -/
private theorem sigma_mk_eq_iff {i j : Fin r} {p : Fin (t i)} {q : Fin (t j)} :
    (⟨i, p⟩ : Σ i : Fin r, Fin (t i)) = ⟨j, q⟩ ↔ i = j ∧ (p : ℕ) = q := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact congrArg _ (Fin.ext h)

/-- The first `m` letters of block `i`. -/
private def pre (i : Fin r) (m : ℕ) : Finset (Letter t) :=
  (Finset.univ.filter fun q : Fin (t i) => (q : ℕ) < m).image fun q => some ⟨i, q⟩

/-- The letters of block `i` from position `m` on. -/
private def suf (i : Fin r) (m : ℕ) : Finset (Letter t) :=
  (Finset.univ.filter fun q : Fin (t i) => m ≤ (q : ℕ)).image fun q => some ⟨i, q⟩

/-- The members of a block prefix. -/
private theorem mem_pre {i : Fin r} {m : ℕ} {x : Letter t} :
    x ∈ pre t i m ↔ ∃ q : Fin (t i), (q : ℕ) < m ∧ x = some ⟨i, q⟩ := by
  simp only [pre, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩⟩

/-- The members of a block suffix. -/
private theorem mem_suf {i : Fin r} {m : ℕ} {x : Letter t} :
    x ∈ suf t i m ↔ ∃ q : Fin (t i), m ≤ (q : ℕ) ∧ x = some ⟨i, q⟩ := by
  simp only [suf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩⟩

/-- A block letter lies in a prefix of its own block, below the cut. -/
private theorem some_mem_pre {i j : Fin r} {m : ℕ} {q : Fin (t j)} :
    some ⟨j, q⟩ ∈ pre t i m ↔ j = i ∧ (q : ℕ) < m := by
  rw [mem_pre]
  constructor
  · rintro ⟨q', hq', h⟩
    obtain ⟨rfl, h⟩ := (sigma_mk_eq_iff t).mp (Option.some_inj.mp h)
    exact ⟨rfl, h ▸ hq'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨q, h, rfl⟩

/-- A block letter lies in a suffix of its own block, from the cut on. -/
private theorem some_mem_suf {i j : Fin r} {m : ℕ} {q : Fin (t j)} :
    some ⟨j, q⟩ ∈ suf t i m ↔ j = i ∧ m ≤ (q : ℕ) := by
  rw [mem_suf]
  constructor
  · rintro ⟨q', hq', h⟩
    obtain ⟨rfl, h⟩ := (sigma_mk_eq_iff t).mp (Option.some_inj.mp h)
    exact ⟨rfl, h ▸ hq'⟩
  · rintro ⟨rfl, h⟩
    exact ⟨q, h, rfl⟩

/-- No prefix of a block holds `y`. -/
private theorem none_notMem_pre (i : Fin r) (m : ℕ) : none ∉ pre t i m := by
  simp [mem_pre]

/-- No suffix of a block holds `y`. -/
private theorem none_notMem_suf (i : Fin r) (m : ℕ) : none ∉ suf t i m := by
  simp [mem_suf]

/-- A prefix grows by its next letter. -/
private theorem insert_pre (i : Fin r) (p : Fin (t i)) :
    insert (some ⟨i, p⟩) (pre t i p) = pre t i (p + 1) := by
  ext x
  rcases x with _ | ⟨j, q⟩
  · simp [none_notMem_pre]
  · rw [Finset.mem_insert, some_mem_pre, some_mem_pre, Option.some_inj, sigma_mk_eq_iff]
    by_cases hj : j = i
    · subst hj
      simp only [true_and]
      omega
    · simp [hj]

/-- A suffix grows by the letter before it. -/
private theorem insert_suf (i : Fin r) (p : Fin (t i)) :
    insert (some ⟨i, p⟩) (suf t i (p + 1)) = suf t i p := by
  ext x
  rcases x with _ | ⟨j, q⟩
  · simp [none_notMem_suf]
  · rw [Finset.mem_insert, some_mem_suf, some_mem_suf, Option.some_inj, sigma_mk_eq_iff]
    by_cases hj : j = i
    · subst hj
      simp only [true_and]
      omega
    · simp [hj]

/-- Every prefix of a block is reachable. -/
private theorem reachable_pre (i : Fin r) : ∀ m, Reachable (blockGate t).Enabled (pre t i m)
  | 0 => by
    have e : pre t i 0 = ∅ := by
      ext x
      simp [mem_pre]
    rw [e]
    exact Reachable.empty
  | m + 1 => by
    by_cases hm : m < t i
    · rw [← insert_pre t i ⟨m, hm⟩]
      refine Reachable.insert (reachable_pre i m) (by simp [some_mem_pre]) ?_
      exact Or.inl fun q hq => (some_mem_pre t).mpr ⟨rfl, Fin.lt_def.mp hq⟩
    · have e : pre t i (m + 1) = pre t i m := by
        ext x
        simp only [mem_pre]
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, by have := q.2; omega, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q, by omega, rfl⟩
      rw [e]
      exact reachable_pre i m

/-- The suffixes of a block, by the number `d` of their letters, are reachable. -/
private theorem reachable_suf_sub (i : Fin r) :
    ∀ d, Reachable (blockGate t).Enabled (suf t i (t i - d))
  | 0 => by
    have e : suf t i (t i - 0) = ∅ := by
      ext x
      simp only [mem_suf, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro q hq
      have := q.2
      omega
    rw [e]
    exact Reachable.empty
  | d + 1 => by
    by_cases hd : d < t i
    · have hm : t i - (d + 1) < t i := by omega
      have e : t i - d = (⟨t i - (d + 1), hm⟩ : Fin (t i)) + 1 := by
        show t i - d = t i - (d + 1) + 1
        omega
      rw [show t i - (d + 1) = ((⟨t i - (d + 1), hm⟩ : Fin (t i)) : ℕ) from rfl,
        ← insert_suf t i ⟨t i - (d + 1), hm⟩]
      refine Reachable.insert (e ▸ reachable_suf_sub i d) (by simp [some_mem_suf]) ?_
      exact Or.inr fun q hq => (some_mem_suf t).mpr ⟨rfl, by
        have := Fin.lt_def.mp hq
        simp only at this
        omega⟩
    · have e : t i - (d + 1) = t i - d := by omega
      rw [e]
      exact reachable_suf_sub i d

/-- Every suffix of a block is reachable. -/
private theorem reachable_suf (i : Fin r) (m : ℕ) :
    Reachable (blockGate t).Enabled (suf t i m) := by
  have e : suf t i m = suf t i (t i - (t i - m)) := by
    ext x
    simp only [mem_suf]
    constructor <;> rintro ⟨q, hq, rfl⟩ <;> exact ⟨q, by have := q.2; omega, rfl⟩
  rw [e]
  exact reachable_suf_sub t i _

/-- A complete block with `y` is reachable. -/
private theorem reachable_block_y (i : Fin r) :
    Reachable (blockGate t).Enabled (insert none (pre t i (t i))) :=
  Reachable.insert (reachable_pre t i _) (none_notMem_pre t i _)
    ⟨i, fun q => (some_mem_pre t).mpr ⟨rfl, q.2⟩⟩

/-- The reference family in its local form: every letter of the set is enabled at it. -/
private theorem reachable_blockGate_iff_enabled (S : Finset (Letter t)) :
    Reachable (blockGate t).Enabled S ↔ ∀ x ∈ S, (blockGate t).Enabled x S := by
  constructor
  · intro h
    induction h with
    | empty => exact fun x hx => absurd hx (Finset.notMem_empty x)
    | @insert s x _ _ hen ih =>
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (blockGate t).mono _ _ _ (Finset.subset_insert _ _) hen
      · exact (blockGate t).mono _ _ _ (Finset.subset_insert _ _) (ih z hz)
  · intro h
    refine reachable_of_cover (blockGate t) fun x hx => ?_
    have hen := h x hx
    rcases x with _ | ⟨i, p⟩
    · obtain ⟨i, hi⟩ := hen
      refine ⟨insert none (pre t i (t i)), ?_, Finset.mem_insert_self _ _, reachable_block_y t i⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hx
      · obtain ⟨q, -, rfl⟩ := (mem_pre t).mp hz
        exact hi q
    · rcases hen with hb | ha
      · refine ⟨pre t i (p + 1), ?_, (some_mem_pre t).mpr ⟨rfl, Nat.lt_succ_self _⟩,
          reachable_pre t i _⟩
        intro z hz
        obtain ⟨q, hq, rfl⟩ := (mem_pre t).mp hz
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
        · exact hb q (Fin.lt_def.mpr hq)
        · rw [Fin.ext hq]
          exact hx
      · refine ⟨suf t i p, ?_, (some_mem_suf t).mpr ⟨rfl, le_rfl⟩, reachable_suf t i _⟩
        intro z hz
        obtain ⟨q, hq, rfl⟩ := (mem_suf t).mp hz
        rcases Nat.lt_or_eq_of_le hq with hq | hq
        · exact ha q (Fin.lt_def.mpr hq)
        · rw [← Fin.ext hq]
          exact hx

/-- **The reference family.** A set is reachable exactly when every present letter of a block
has all earlier or all later letters of its block present (the missing letters of each block
form an interval), and `y` is present only with a complete block. -/
theorem reachable_blockGate_iff (S : Finset (Letter t)) :
    Reachable (blockGate t).Enabled S ↔
      (∀ (i : Fin r) (p : Fin (t i)), some ⟨i, p⟩ ∈ S →
        (∀ q : Fin (t i), q < p → some ⟨i, q⟩ ∈ S) ∨
          ∀ q : Fin (t i), p < q → some ⟨i, q⟩ ∈ S) ∧
      (none ∈ S → ∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S) := by
  rw [reachable_blockGate_iff_enabled]
  constructor
  · intro h
    exact ⟨fun i p hp => h _ hp, fun hy => h _ hy⟩
  · rintro ⟨hb, hy⟩ x hx
    rcases x with _ | ⟨i, p⟩
    · exact hy hx
    · exact hb i p hx

/-! ### The alternatives -/

/-- The block letters of `S_a` are those other than the letters of `a`. -/
private theorem some_mem_Sa (a : Interior t) {i : Fin r} {p : Fin (t i)} :
    some ⟨i, p⟩ ∈ Sa t a ↔ p ≠ a.1 i := by
  simp [Sa]

/-- `S_a` does not hold `y`. -/
private theorem none_notMem_Sa (a : Interior t) : none ∉ Sa t a := by
  simp [Sa]

/-- A letter other than `c j` of a block whose other letters are all present is enabled. -/
private theorem enabled_of_ne (c : (i : Fin r) → Fin (t i)) {S : Finset (Letter t)} {j : Fin r}
    (hS : ∀ p : Fin (t j), p ≠ c j → some ⟨j, p⟩ ∈ S) {q : Fin (t j)} (hq : q ≠ c j) :
    (blockGate t).Enabled (some ⟨j, q⟩) S := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact Or.inl fun p hp => hS p (ne_of_lt (hp.trans h))
  · exact Or.inr fun p hp => hS p (ne_of_gt (h.trans hp))

/-- `S_a` is reachable for the reference: each block misses one interior letter. -/
private theorem reachable_Sa (a : Interior t) : Reachable (blockGate t).Enabled (Sa t a) := by
  rw [reachable_blockGate_iff_enabled]
  intro x hx
  rcases x with _ | ⟨j, q⟩
  · exact absurd hx (none_notMem_Sa t a)
  · exact enabled_of_ne t a.1 (fun p hp => (some_mem_Sa t a).mpr hp) ((some_mem_Sa t a).mp hx)

/-- The block letters of a set are those of `S_a` exactly when it holds `S_a` and completes
no block. -/
private theorem erase_eq_Sa_iff (a : Interior t) (S : Finset (Letter t)) :
    S.erase none = Sa t a ↔ Sa t a ⊆ S ∧ ¬∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S := by
  constructor
  · intro h
    refine ⟨by rw [← h]; exact Finset.erase_subset _ _, ?_⟩
    rintro ⟨i, hi⟩
    have hm : some ⟨i, a.1 i⟩ ∈ S.erase none := Finset.mem_erase.mpr ⟨by simp, hi _⟩
    rw [h] at hm
    exact (some_mem_Sa t a).mp hm rfl
  · rintro ⟨hsub, hno⟩
    ext x
    rcases x with _ | ⟨j, q⟩
    · simp [none_notMem_Sa]
    · rw [Finset.mem_erase, some_mem_Sa]
      constructor
      · rintro ⟨-, hx⟩ rfl
        refine hno ⟨j, fun p => ?_⟩
        by_cases hp : p = a.1 j
        · rw [hp]
          exact hx
        · exact hsub ((some_mem_Sa t a).mpr hp)
      · intro hq
        exact ⟨by simp, hsub ((some_mem_Sa t a).mpr hq)⟩

/-- The alternative enables wherever the reference does. -/
private theorem altGate_of_blockGate (a : Interior t) :
    ∀ x S, (blockGate t).Enabled x S → (altGate t a).Enabled x S
  | some ⟨_, _⟩, _, h => h
  | none, _, h => Or.inl h

/-- So every reachable set of the reference is reachable for each alternative. -/
private theorem reachable_alt_of_block (a : Interior t) {S : Finset (Letter t)}
    (h : Reachable (blockGate t).Enabled S) : Reachable (altGate t a).Enabled S :=
  reachable_of_imp (altGate_of_blockGate t a) h

/-- `Q_a` is reachable for the alternative of `a`: `y` after `S_a`. -/
private theorem reachable_Qa_alt (a : Interior t) : Reachable (altGate t a).Enabled (Qa t a) :=
  Reachable.insert (reachable_alt_of_block t a (reachable_Sa t a)) (none_notMem_Sa t a)
    (Or.inr (Finset.Subset.refl _))

/-- `Q_a` is not reachable for the reference gate. -/
theorem not_reachable_blockGate_Qa (a : Interior t) :
    ¬Reachable (blockGate t).Enabled (Qa t a) := by
  intro h
  obtain ⟨i, hi⟩ := ((reachable_blockGate_iff t _).mp h).2 (Finset.mem_insert_self _ _)
  rcases Finset.mem_insert.mp (hi (a.1 i)) with h | h
  · exact Option.some_ne_none _ h
  · exact (some_mem_Sa t a).mp h rfl

/-- **The alternative family** is the reference family with the one set `Q_a` added. -/
theorem reachable_altGate_iff (a : Interior t) (S : Finset (Letter t)) :
    Reachable (altGate t a).Enabled S ↔ Reachable (blockGate t).Enabled S ∨ S = Qa t a := by
  constructor
  · intro h
    induction h with
    | empty => exact Or.inl Reachable.empty
    | @insert s x _ hx hen ih =>
      rcases ih with ih | rfl
      · rcases x with _ | ⟨i, p⟩
        · rcases hen with hblock | hsub
          · exact Or.inl (Reachable.insert ih hx hblock)
          · by_cases hblock : ∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ s
            · exact Or.inl (Reachable.insert ih hx hblock)
            · right
              have e := (erase_eq_Sa_iff t a s).mpr ⟨hsub, hblock⟩
              rw [Finset.erase_eq_of_notMem hx] at e
              rw [e]
              rfl
        · exact Or.inl (Reachable.insert ih hx hen)
      · left
        rcases x with _ | ⟨i, p⟩
        · exact absurd (Finset.mem_insert_self _ _) hx
        · have hp : p = a.1 i := by
            by_contra hp
            exact hx (Finset.mem_insert_of_mem ((some_mem_Sa t a).mpr hp))
          subst hp
          have hS : ∀ (j : Fin r) (p : Fin (t j)), p ≠ a.1 j →
              some ⟨j, p⟩ ∈ insert (some ⟨i, a.1 i⟩) (Qa t a) := fun j p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((some_mem_Sa t a).mpr hp))
          have hfull : ∀ q : Fin (t i), some ⟨i, q⟩ ∈ insert (some ⟨i, a.1 i⟩) (Qa t a) := by
            intro q
            by_cases hq : q = a.1 i
            · rw [hq]
              exact Finset.mem_insert_self _ _
            · exact hS i q hq
          rw [reachable_blockGate_iff_enabled]
          intro z hz
          rcases z with _ | ⟨j, q⟩
          · exact ⟨i, hfull⟩
          · by_cases hji : j = i
            · subst hji
              exact Or.inl fun q' _ => hfull q'
            · refine enabled_of_ne t a.1 (hS j) ?_
              rintro rfl
              rcases Finset.mem_insert.mp hz with h | h
              · exact hji ((sigma_mk_eq_iff t).mp (Option.some_inj.mp h)).1
              · rcases Finset.mem_insert.mp h with h | h
                · exact Option.some_ne_none _ h
                · exact (some_mem_Sa t a).mp h rfl
  · rintro (h | rfl)
    · exact reachable_alt_of_block t a h
    · exact reachable_Qa_alt t a

/-- The reference gate is a least gate. -/
theorem isLeastGate_blockGate : IsLeastGate (blockGate t) := by
  intro x S hen
  rcases x with _ | ⟨i, p⟩
  · obtain ⟨i, hi⟩ := hen
    refine ⟨pre t i (t i), ?_, none_notMem_pre t i _, reachable_pre t i _, reachable_block_y t i⟩
    intro z hz
    obtain ⟨q, -, rfl⟩ := (mem_pre t).mp hz
    exact hi q
  · rcases hen with hb | ha
    · refine ⟨pre t i p, ?_, by simp [some_mem_pre], reachable_pre t i _, ?_⟩
      · intro z hz
        obtain ⟨q, hq, rfl⟩ := (mem_pre t).mp hz
        exact hb q (Fin.lt_def.mpr hq)
      · rw [insert_pre]
        exact reachable_pre t i _
    · refine ⟨suf t i (p + 1), ?_, by simp [some_mem_suf], reachable_suf t i _, ?_⟩
      · intro z hz
        obtain ⟨q, hq, rfl⟩ := (mem_suf t).mp hz
        exact ha q (Fin.lt_def.mpr hq)
      · rw [insert_suf]
        exact reachable_suf t i _

/-- Each alternative gate is a least gate. -/
theorem isLeastGate_altGate (a : Interior t) : IsLeastGate (altGate t a) := by
  intro x S hen
  rcases x with _ | ⟨i, p⟩
  · rcases hen with hblock | hsub
    · obtain ⟨R, hRS, hxR, hR, hxR'⟩ := isLeastGate_blockGate t none S hblock
      exact ⟨R, hRS, hxR, reachable_alt_of_block t a hR, reachable_alt_of_block t a hxR'⟩
    · exact ⟨Sa t a, hsub, none_notMem_Sa t a, reachable_alt_of_block t a (reachable_Sa t a),
        reachable_Qa_alt t a⟩
  · obtain ⟨R, hRS, hxR, hR, hxR'⟩ := isLeastGate_blockGate t (some ⟨i, p⟩) S hen
    exact ⟨R, hRS, hxR, reachable_alt_of_block t a hR, reachable_alt_of_block t a hxR'⟩

/-! ### The realizer of the reference -/

/-- Block `i` forward, as a word. -/
def fwdWord (i : Fin r) : List (Letter t) :=
  List.ofFn fun p : Fin (t i) => some ⟨i, p⟩

/-- Block `i` backward, as a word. -/
def bwdWord (i : Fin r) : List (Letter t) :=
  List.ofFn fun p : Fin (t i) => some ⟨i, p.rev⟩

/-- The `2 r` words of the reference: each block forward or backward, then `y`. -/
def refWord : Fin r × Bool → List (Letter t)
  | (i, true) => fwdWord t i ++ [none]
  | (i, false) => bwdWord t i ++ [none]

/-- The members of a prefix of a word given by positions. -/
private theorem mem_take_ofFn {β : Type*} {n m : ℕ} {f : Fin n → β} {x : β} :
    x ∈ (List.ofFn f).take m ↔ ∃ q : Fin n, (q : ℕ) < m ∧ f q = x := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.length_ofFn, lt_min_iff] at hj
    exact ⟨⟨j, hj.2⟩, hj.1, by simp⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, by simp [q.2, hq], by simp⟩

/-- A prefix of a forward word, up to its block, is a block prefix. -/
private theorem take_fwd {i : Fin r} {m : ℕ} (hm : m ≤ t i) :
    ((refWord t (i, true)).take m).toFinset = pre t i m := by
  ext x
  simp only [refWord]
  rw [List.take_append_of_le_length (by simpa [fwdWord] using hm), List.mem_toFinset, fwdWord,
    mem_take_ofFn, mem_pre]
  exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩, fun ⟨q, hq, h⟩ => ⟨q, hq, h.symm⟩⟩

/-- A prefix of a backward word, up to its block, is a block suffix. -/
private theorem take_bwd {i : Fin r} {m : ℕ} (hm : m ≤ t i) :
    ((refWord t (i, false)).take m).toFinset = suf t i (t i - m) := by
  ext x
  simp only [refWord]
  rw [List.take_append_of_le_length (by simpa [bwdWord] using hm), List.mem_toFinset, bwdWord,
    mem_take_ofFn, mem_suf]
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.rev, ?_, rfl⟩
    rw [Fin.val_rev]
    omega
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.rev, ?_, by simp⟩
    rw [Fin.val_rev]
    have := p.2
    omega

/-- A prefix of a reference word past its block is the complete block with `y`. -/
private theorem take_long {c : Fin r × Bool} {m : ℕ} (hm : t c.1 < m) :
    ((refWord t c).take m).toFinset = insert none (pre t c.1 (t c.1)) := by
  obtain ⟨i, d⟩ := c
  have hlen : (refWord t (i, d)).length ≤ m := by
    cases d <;> simpa [refWord, fwdWord, bwdWord] using hm
  rw [List.take_of_length_le hlen]
  ext x
  rcases x with _ | ⟨j, q⟩
  · cases d <;> simp [refWord]
  · rw [Finset.mem_insert, some_mem_pre, List.mem_toFinset]
    simp only [reduceCtorEq, false_or]
    constructor
    · intro hx
      cases d
      · simp only [refWord, bwdWord, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, or_false] at hx
        obtain ⟨p, hp⟩ := hx
        obtain ⟨rfl, -⟩ := (sigma_mk_eq_iff t).mp (Option.some_inj.mp hp)
        exact ⟨rfl, q.2⟩
      · simp only [refWord, fwdWord, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, or_false] at hx
        obtain ⟨p, hp⟩ := hx
        obtain ⟨rfl, -⟩ := (sigma_mk_eq_iff t).mp (Option.some_inj.mp hp)
        exact ⟨rfl, q.2⟩
    · rintro ⟨rfl, -⟩
      cases d
      · simp only [refWord, bwdWord, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, or_false]
        exact ⟨q.rev, by simp⟩
      · simp only [refWord, fwdWord, List.mem_append, List.mem_ofFn, List.mem_singleton,
          reduceCtorEq, or_false]
        exact ⟨q, rfl⟩

/-- The reference words have distinct letters. -/
private theorem nodup_refWord (c : Fin r × Bool) : (refWord t c).Nodup := by
  obtain ⟨i, d⟩ := c
  cases d
  · refine List.Nodup.append (List.nodup_ofFn.mpr fun p q h => ?_) (List.nodup_singleton _) ?_
    · simpa using h
    · intro x hx hy
      rw [List.mem_singleton] at hy
      subst hy
      simp [bwdWord, List.mem_ofFn] at hx
  · refine List.Nodup.append (List.nodup_ofFn.mpr fun p q h => ?_) (List.nodup_singleton _) ?_
    · simpa using h
    · intro x hx hy
      rw [List.mem_singleton] at hy
      subst hy
      simp [fwdWord, List.mem_ofFn] at hx

/-- **The realizer of the reference.** The reachable sets of the reference gate are exactly
the unions of one prefix of each word `refWord t (i, d)`. -/
theorem realizes_refWord : Realizes (Reachable (blockGate t).Enabled) (refWord t) := by
  have hpiece : ∀ c n, Reachable (blockGate t).Enabled ((refWord t c).take n).toFinset := by
    rintro ⟨i, d⟩ n
    by_cases hn : n ≤ t i
    · cases d
      · rw [take_bwd t hn]
        exact reachable_suf t i _
      · rw [take_fwd t hn]
        exact reachable_pre t i _
    · rw [take_long t (c := (i, d)) (by simp only; omega)]
      exact reachable_block_y t i
  intro S
  constructor
  · intro hS
    rw [exists_prefixUnion_iff]
    intro x hx
    have hen := (reachable_blockGate_iff_enabled t S).mp hS x hx
    rcases x with _ | ⟨i, p⟩
    · obtain ⟨i, hi⟩ := hen
      refine ⟨(i, true), t i + 1, ?_, ?_⟩
      · rw [take_long t (c := (i, true)) (by simp only; omega)]
        exact Finset.mem_insert_self _ _
      · rw [take_long t (c := (i, true)) (by simp only; omega)]
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · obtain ⟨q, -, rfl⟩ := (mem_pre t).mp hz
          exact hi q
    · rcases hen with hb | ha
      · refine ⟨(i, true), p + 1, ?_, ?_⟩
        · rw [take_fwd t (Nat.succ_le_of_lt p.2)]
          exact (some_mem_pre t).mpr ⟨rfl, Nat.lt_succ_self _⟩
        · rw [take_fwd t (Nat.succ_le_of_lt p.2)]
          intro z hz
          obtain ⟨q, hq, rfl⟩ := (mem_pre t).mp hz
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
          · exact hb q (Fin.lt_def.mpr hq)
          · rw [Fin.ext hq]
            exact hx
      · have e : t i - (t i - p) = p := Nat.sub_sub_self (le_of_lt p.2)
        refine ⟨(i, false), t i - p, ?_, ?_⟩
        · rw [take_bwd t (Nat.sub_le _ _), e]
          exact (some_mem_suf t).mpr ⟨rfl, le_rfl⟩
        · rw [take_bwd t (Nat.sub_le _ _), e]
          intro z hz
          obtain ⟨q, hq, rfl⟩ := (mem_suf t).mp hz
          rcases Nat.lt_or_eq_of_le hq with hq | hq
          · exact ha q (Fin.lt_def.mpr hq)
          · rw [← Fin.ext hq]
            exact hx
  · rintro ⟨j, rfl⟩
    exact reachable_biUnion _ _ _ fun c _ => hpiece c (j c)

/-- **The reference has convex dimension at most `2 r`:** each block forward and backward. -/
theorem convexDimLe_blockGate : ConvexDimLe (blockGate t) (2 * r) := by
  rw [convexDimLe_iff_exists_realizes]
  have hcard : Fintype.card (Fin r × Bool) = 2 * r := by
    simp [Fintype.card_prod, mul_comm]
  let e : Fin (2 * r) ≃ Fin r × Bool := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨refWord t ∘ e, fun n => nodup_refWord t (e n), realizes_comp_equiv e (realizes_refWord t)⟩

/-! ### The antichain of an alternative -/

/-- The `2 r + 1` paths of the alternative of `a`: `Q_a`, and for each block the prefix through
`a i` and the suffix from `a i`. -/
private def chainSet (a : Interior t) : Option (Fin r × Bool) → Finset (Letter t)
  | none => Qa t a
  | some (i, true) => pre t i (a.1 i + 1)
  | some (i, false) => suf t i (a.1 i)

/-- Their endpoints: `y`, and the letter `a i`. -/
private def chainEnd (a : Interior t) : Option (Fin r × Bool) → Letter t
  | none => none
  | some (i, _) => some ⟨i, a.1 i⟩

/-- `Q_a` is a path with endpoint `y`: inside it no reference set holds `y`. -/
private theorem isPath_Qa (a : Interior t) :
    IsPath (Reachable (altGate t a).Enabled) none (Qa t a) := by
  refine ⟨reachable_Qa_alt t a, Finset.mem_insert_self _ _, fun A hA hAQ hyA => ?_⟩
  rcases (reachable_altGate_iff t a A).mp hA with hA | hA
  · exfalso
    obtain ⟨i, hi⟩ := ((reachable_blockGate_iff t A).mp hA).2 hyA
    rcases Finset.mem_insert.mp (hAQ (hi (a.1 i))) with h | h
    · exact Option.some_ne_none _ h
    · exact (some_mem_Sa t a).mp h rfl
  · exact hA

/-- The block prefix through `a i` is a path with endpoint `a i`. -/
private theorem isPath_pre (a : Interior t) (i : Fin r) :
    IsPath (Reachable (altGate t a).Enabled) (some ⟨i, a.1 i⟩) (pre t i (a.1 i + 1)) := by
  refine ⟨reachable_alt_of_block t a (reachable_pre t i _),
    (some_mem_pre t).mpr ⟨rfl, Nat.lt_succ_self _⟩, fun A hA hAP hxA => ?_⟩
  rcases (reachable_altGate_iff t a A).mp hA with hA | rfl
  · refine Finset.Subset.antisymm hAP fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := (mem_pre t).mp hz
    rcases (reachable_blockGate_iff_enabled t A).mp hA _ hxA with hb | ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
      · exact hb q (Fin.lt_def.mpr hq)
      · rw [Fin.ext hq]
        exact hxA
    · exfalso
      have hlast : (a.1 i : ℕ) + 1 < t i := (a.2 i).2
      have hm := hAP (ha ⟨a.1 i + 1, hlast⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)))
      exact lt_irrefl _ ((some_mem_pre t).mp hm).2
  · exact absurd (hAP (Finset.mem_insert_self none _)) (none_notMem_pre t i _)

/-- The block suffix from `a i` is a path with endpoint `a i`. -/
private theorem isPath_suf (a : Interior t) (i : Fin r) :
    IsPath (Reachable (altGate t a).Enabled) (some ⟨i, a.1 i⟩) (suf t i (a.1 i)) := by
  refine ⟨reachable_alt_of_block t a (reachable_suf t i _),
    (some_mem_suf t).mpr ⟨rfl, le_rfl⟩, fun A hA hAP hxA => ?_⟩
  rcases (reachable_altGate_iff t a A).mp hA with hA | rfl
  · refine Finset.Subset.antisymm hAP fun z hz => ?_
    obtain ⟨q, hq, rfl⟩ := (mem_suf t).mp hz
    rcases (reachable_blockGate_iff_enabled t A).mp hA _ hxA with hb | ha
    · exfalso
      have hfirst : 0 < (a.1 i : ℕ) := (a.2 i).1
      have hm := hAP (hb ⟨0, by omega⟩ (Fin.lt_def.mpr hfirst))
      have := ((some_mem_suf t).mp hm).2
      simp only at this
      omega
    · rcases Nat.lt_or_eq_of_le hq with hq | hq
      · exact ha q (Fin.lt_def.mpr hq)
      · rw [← Fin.ext hq]
        exact hxA
  · exact absurd (hAP (Finset.mem_insert_self none _)) (none_notMem_suf t i _)

/-- The `2 r + 1` paths are pairwise incomparable. -/
private theorem chainSet_incomparable (a : Interior t) :
    ∀ c d, c ≠ d → ¬chainSet t a c ⊆ chainSet t a d := by
  have hx : ∀ i, some ⟨i, a.1 i⟩ ∉ Qa t a := by
    intro i h
    rcases Finset.mem_insert.mp h with h | h
    · exact Option.some_ne_none _ h
    · exact (some_mem_Sa t a).mp h rfl
  have hfirst : ∀ i, 0 < (a.1 i : ℕ) := fun i => (a.2 i).1
  have hlast : ∀ i, (a.1 i : ℕ) + 1 < t i := fun i => (a.2 i).2
  rintro (_ | ⟨i, _ | _⟩) (_ | ⟨j, _ | _⟩) hcd hsub <;>
    simp only [chainSet] at hsub
  · exact hcd rfl
  · exact none_notMem_suf t j _ (hsub (Finset.mem_insert_self _ _))
  · exact none_notMem_pre t j _ (hsub (Finset.mem_insert_self _ _))
  · exact hx i (hsub ((some_mem_suf t).mpr ⟨rfl, le_rfl⟩))
  · by_cases hij : i = j
    · subst hij
      exact hcd rfl
    · exact hij ((some_mem_suf t).mp (hsub ((some_mem_suf t).mpr ⟨rfl, le_rfl⟩))).1
  · by_cases hij : i = j
    · subst hij
      have hlt : t i - 1 < t i := by have := hlast i; omega
      have hm := hsub ((some_mem_suf t).mpr ⟨rfl, by
        show (a.1 i : ℕ) ≤ t i - 1
        have := hlast i; omega⟩ : some ⟨i, ⟨t i - 1, hlt⟩⟩ ∈ suf t i (a.1 i))
      have h2 : t i - 1 < (a.1 i : ℕ) + 1 := ((some_mem_pre t).mp hm).2
      have := hlast i
      omega
    · exact hij ((some_mem_pre t).mp (hsub ((some_mem_suf t).mpr ⟨rfl, le_rfl⟩))).1
  · exact hx i (hsub ((some_mem_pre t).mpr ⟨rfl, Nat.lt_succ_self _⟩))
  · by_cases hij : i = j
    · subst hij
      have h0 : 0 < t i := by have := hlast i; omega
      have hm := hsub ((some_mem_pre t).mpr ⟨rfl, Nat.succ_pos _⟩ :
        some ⟨i, ⟨0, h0⟩⟩ ∈ pre t i (a.1 i + 1))
      have h2 : (a.1 i : ℕ) ≤ 0 := ((some_mem_suf t).mp hm).2
      have := hfirst i
      omega
    · exact hij ((some_mem_suf t).mp (hsub ((some_mem_pre t).mpr ⟨rfl, Nat.lt_succ_self _⟩))).1
  · by_cases hij : i = j
    · subst hij
      exact hcd rfl
    · exact hij ((some_mem_pre t).mp (hsub ((some_mem_pre t).mpr ⟨rfl, Nat.lt_succ_self _⟩))).1

/-- **No alternative has convex dimension at most `2 r`:** the prefix and the suffix of each
block through `a i`, and `Q_a`, are `2 r + 1` pairwise incomparable paths. -/
theorem not_convexDimLe_altGate (a : Interior t) : ¬ConvexDimLe (altGate t a) (2 * r) := by
  refine not_convexDimLe_of_antichain (chainSet t a) (chainEnd t a) ?_
    (chainSet_incomparable t a) ?_
  · rintro (_ | ⟨i, _ | _⟩)
    · exact isPath_Qa t a
    · exact isPath_suf t a i
    · exact isPath_pre t a i
  · simp [Fintype.card_option, Fintype.card_prod]
    omega

/-! ### The differences -/

/-- **One gate entry.** The gate oracles of the alternative and of the reference differ exactly
at the queries about `y` at a set whose block letters are those of `S_a`. -/
theorem oracle_altGate_ne_iff (a : Interior t) (x : Letter t) (S : Finset (Letter t)) :
    oracle (altGate t a) x S ≠ oracle (blockGate t) x S ↔ x = none ∧ S.erase none = Sa t a := by
  rcases x with _ | ⟨i, p⟩
  · unfold oracle
    rw [ne_eq, decide_eq_decide, erase_eq_Sa_iff]
    change ¬(((∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S) ∨ Sa t a ⊆ S) ↔
      ∃ i, ∀ q : Fin (t i), some ⟨i, q⟩ ∈ S) ↔ _
    simp only [true_and]
    tauto
  · have e : oracle (altGate t a) (some ⟨i, p⟩) S = oracle (blockGate t) (some ⟨i, p⟩) S :=
      decide_eq_decide.mpr Iff.rfl
    simp [e]

/-- Among the queries about a letter at a set without it, the gate oracles differ exactly at
`y` and `S_a`. -/
theorem oracle_altGate_ne_iff_of_not_mem (a : Interior t) {x : Letter t} {S : Finset (Letter t)}
    (hx : x ∉ S) :
    oracle (altGate t a) x S ≠ oracle (blockGate t) x S ↔ x = none ∧ S = Sa t a := by
  rw [oracle_altGate_ne_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by rwa [Finset.erase_eq_of_notMem hx] at h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, by rwa [Finset.erase_eq_of_notMem hx]⟩

/-- **One membership set.** The membership oracles of the alternative and of the reference
differ exactly at the set `Q_a`. -/
theorem memOracle_altGate_ne_iff (a : Interior t) (x : Letter t) (S : Finset (Letter t)) :
    memOracle (altGate t a) x S ≠ memOracle (blockGate t) x S ↔ S = Qa t a := by
  unfold memOracle
  rw [ne_eq, decide_eq_decide, reachable_altGate_iff]
  constructor
  · intro h
    by_contra hS
    exact h (or_iff_left hS)
  · rintro rfl h
    exact not_reachable_blockGate_Qa t a (h.mp (Or.inr rfl))

/-- Distinct interior tuples give distinct sets `S_a`. -/
private theorem Sa_injective : Function.Injective (Sa t) := by
  intro a b h
  apply Subtype.ext
  funext i
  by_contra hne
  have hm : some ⟨i, a.1 i⟩ ∈ Sa t b := (some_mem_Sa t b).mpr hne
  rw [← h] at hm
  exact (some_mem_Sa t a).mp hm rfl

/-- Distinct interior tuples give distinct sets `Q_a`. -/
private theorem Qa_injective : Function.Injective (Qa t) := by
  intro a b h
  apply Sa_injective t
  have := congrArg (fun s => s.erase none) h
  simpa [Qa, Finset.erase_insert (none_notMem_Sa t _)] using this

/-! ### Counting -/

/-- There are `∏ i, (t i - 2)` interior tuples. -/
theorem card_interior : Fintype.card (Interior t) = ∏ i, (t i - 2) := by
  have e1 : Interior t ≃ ((i : Fin r) → {b : Fin (t i) // 0 < (b : ℕ) ∧ (b : ℕ) + 1 < t i}) :=
    Equiv.subtypePiEquivPi (p := fun i (b : Fin (t i)) => 0 < (b : ℕ) ∧ (b : ℕ) + 1 < t i)
  rw [Fintype.card_congr e1, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : {p : Fin (t i) // 0 < (p : ℕ) ∧ (p : ℕ) + 1 < t i} ≃ Fin (t i - 2) :=
    { toFun := fun p => ⟨(p.1 : ℕ) - 1, by have := p.2; omega⟩
      invFun := fun m => ⟨⟨(m : ℕ) + 1, by have := m.2; omega⟩, by
        constructor
        · simp
        · have := m.2
          simp only
          omega⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Fin.ext
        have := p.2
        simp only
        omega
      right_inv := fun m => by
        apply Fin.ext
        simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- The alphabet has `∑ i, t i + 1` letters. -/
theorem card_letter : Fintype.card (Letter t) = ∑ i, t i + 1 := by
  simp [Fintype.card_option, Fintype.card_sigma]

/-! ### The lower bounds -/

/-- **The lower bound on least gates.** An algorithm that decides convex dimension at most
`2 r` against every least gate asks at least `∏ i, (t i - 2)` queries against the reference
gate. -/
theorem prod_le_cost_of_decidesCdimLeast {q : Query (Letter t) Bool}
    (hq : DecidesCdimLeast (2 * r) q) : ∏ i, (t i - 2) ≤ q.cost (oracle (blockGate t)) := by
  rw [← card_interior]
  refine cost_ge_of_separated q (oracle (blockGate t)) (fun a => oracle (altGate t a))
    (fun a => ?_) (fun a b x S ha hb => ?_)
  · rw [(hq (blockGate t) (isLeastGate_blockGate t)).mpr (convexDimLe_blockGate t)]
    intro h
    exact not_convexDimLe_altGate t a ((hq (altGate t a) (isLeastGate_altGate t a)).mp h)
  · exact Sa_injective t (((oracle_altGate_ne_iff t a x S).mp ha).2.symm.trans
      ((oracle_altGate_ne_iff t b x S).mp hb).2)

/-- **The lower bound from the gate.** An algorithm that decides convex dimension at most
`2 r` against every monotone gate asks at least `∏ i, (t i - 2)` queries against the
reference gate. -/
theorem prod_le_cost_of_decidesCdim {q : Query (Letter t) Bool} (hq : DecidesCdim (2 * r) q) :
    ∏ i, (t i - 2) ≤ q.cost (oracle (blockGate t)) :=
  prod_le_cost_of_decidesCdimLeast t (decidesCdimLeast_of_decidesCdim hq)

/-- **The lower bound from membership.** An algorithm that decides convex dimension at most
`2 r` from the membership oracle of every monotone gate asks at least `∏ i, (t i - 2)`
membership queries against the reference family. -/
theorem prod_le_cost_of_decidesCdimMem {q : Query (Letter t) Bool}
    (hq : DecidesCdimMem (2 * r) q) : ∏ i, (t i - 2) ≤ q.cost (memOracle (blockGate t)) := by
  rw [← card_interior]
  refine cost_ge_of_separated q (memOracle (blockGate t)) (fun a => memOracle (altGate t a))
    (fun a => ?_) (fun a b x S ha hb => ?_)
  · rw [(hq (blockGate t)).mpr (convexDimLe_blockGate t)]
    intro h
    exact not_convexDimLe_altGate t a ((hq (altGate t a)).mp h)
  · exact Qa_injective t (((memOracle_altGate_ne_iff t a x S).mp ha).symm.trans
      ((memOracle_altGate_ne_iff t b x S).mp hb))

end Blocks

/-! ## Blocks of one length -/

section Equal

variable (r m : ℕ)

/-- `r` blocks of length `m` have `r m + 1` letters. -/
theorem card_letter_const : Fintype.card (Letter fun _ : Fin r => m) = r * m + 1 := by
  rw [card_letter]
  simp

/-- `r` blocks of length `m`, from the gate: at least `(m - 2) ^ r` queries. -/
theorem pow_le_cost_of_decidesCdim {q : Query (Letter fun _ : Fin r => m) Bool}
    (hq : DecidesCdim (2 * r) q) :
    (m - 2) ^ r ≤ q.cost (oracle (blockGate fun _ : Fin r => m)) := by
  simpa using prod_le_cost_of_decidesCdim (fun _ : Fin r => m) hq

/-- `r` blocks of length `m`, on least gates: at least `(m - 2) ^ r` queries. -/
theorem pow_le_cost_of_decidesCdimLeast {q : Query (Letter fun _ : Fin r => m) Bool}
    (hq : DecidesCdimLeast (2 * r) q) :
    (m - 2) ^ r ≤ q.cost (oracle (blockGate fun _ : Fin r => m)) := by
  simpa using prod_le_cost_of_decidesCdimLeast (fun _ : Fin r => m) hq

/-- `r` blocks of length `m`, from membership: at least `(m - 2) ^ r` queries. -/
theorem pow_le_cost_of_decidesCdimMem {q : Query (Letter fun _ : Fin r => m) Bool}
    (hq : DecidesCdimMem (2 * r) q) :
    (m - 2) ^ r ≤ q.cost (memOracle (blockGate fun _ : Fin r => m)) := by
  simpa using prod_le_cost_of_decidesCdimMem (fun _ : Fin r => m) hq

/-- **Exponential in the threshold, from the gate.** On `4 r + 1` letters (`card_letter_const`),
deciding convex dimension at most `2 r` takes at least `2 ^ r` queries. -/
theorem two_pow_le_cost_of_decidesCdim {q : Query (Letter fun _ : Fin r => 4) Bool}
    (hq : DecidesCdim (2 * r) q) :
    2 ^ r ≤ q.cost (oracle (blockGate fun _ : Fin r => 4)) :=
  pow_le_cost_of_decidesCdim r 4 hq

/-- Exponential in the threshold, on least gates. -/
theorem two_pow_le_cost_of_decidesCdimLeast {q : Query (Letter fun _ : Fin r => 4) Bool}
    (hq : DecidesCdimLeast (2 * r) q) :
    2 ^ r ≤ q.cost (oracle (blockGate fun _ : Fin r => 4)) :=
  pow_le_cost_of_decidesCdimLeast r 4 hq

/-- Exponential in the threshold, from membership. -/
theorem two_pow_le_cost_of_decidesCdimMem {q : Query (Letter fun _ : Fin r => 4) Bool}
    (hq : DecidesCdimMem (2 * r) q) :
    2 ^ r ≤ q.cost (memOracle (blockGate fun _ : Fin r => 4)) :=
  pow_le_cost_of_decidesCdimMem r 4 hq

end Equal

end Minerva.Experiments.Recognition.ConvexDimension

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.convexDimLe_iff_exists_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.convexDimLe_iff_exists_realizes

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.not_realizes_of_antichain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.not_realizes_of_antichain

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.not_convexDimLe_of_antichain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.not_convexDimLe_of_antichain

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.cost_ge_of_separated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.cost_ge_of_separated

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.decidesCdimLeast_of_decidesCdim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.decidesCdimLeast_of_decidesCdim

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.reachable_blockGate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.reachable_blockGate_iff

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.not_reachable_blockGate_Qa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.not_reachable_blockGate_Qa

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.reachable_altGate_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.reachable_altGate_iff

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.isLeastGate_blockGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.isLeastGate_blockGate

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.isLeastGate_altGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.isLeastGate_altGate

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.realizes_refWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.realizes_refWord

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.convexDimLe_blockGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.convexDimLe_blockGate

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.not_convexDimLe_altGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.not_convexDimLe_altGate

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.oracle_altGate_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.oracle_altGate_ne_iff

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.oracle_altGate_ne_iff_of_not_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.oracle_altGate_ne_iff_of_not_mem

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.memOracle_altGate_ne_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.memOracle_altGate_ne_iff

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.card_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.card_interior

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.card_letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.card_letter

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.prod_le_cost_of_decidesCdimLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.prod_le_cost_of_decidesCdimLeast

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.prod_le_cost_of_decidesCdim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.prod_le_cost_of_decidesCdim

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.prod_le_cost_of_decidesCdimMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.prod_le_cost_of_decidesCdimMem

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.card_letter_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.card_letter_const

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.pow_le_cost_of_decidesCdim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.pow_le_cost_of_decidesCdim

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.pow_le_cost_of_decidesCdimLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.pow_le_cost_of_decidesCdimLeast

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.pow_le_cost_of_decidesCdimMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.pow_le_cost_of_decidesCdimMem

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.two_pow_le_cost_of_decidesCdim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.two_pow_le_cost_of_decidesCdim

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.two_pow_le_cost_of_decidesCdimLeast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.two_pow_le_cost_of_decidesCdimLeast

/-- info: 'Minerva.Experiments.Recognition.ConvexDimension.two_pow_le_cost_of_decidesCdimMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.Recognition.ConvexDimension.two_pow_le_cost_of_decidesCdimMem
