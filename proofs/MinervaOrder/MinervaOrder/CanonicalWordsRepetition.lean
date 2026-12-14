/-
Canonical words for languages with repetition.

The question. The kernel of `CanonicalWords` reads duplicate-free
words. Chip-firing and abelian-network languages repeat letters. Do
lexicographic leastness, the swap metric, and square-hexagon coherence
survive, and what is the cell set?

The answer. They survive for a rooted language that is hereditary,
locally free, and permutable, the axioms of Björner, Lovász, and Shor
(Chip-firing games on graphs, European J. Combin. 12 (1991), 283-291;
journal section not opened). The ordinal-tag lift is not in that
paper. A bounded family form of it, without the word correspondence,
is Kempner and Levit, Poly-dimension of antimatroids, in Zhang (ed.),
New Frontiers in Graph Theory, InTech 2012, Proposition 3.5, p. 95.
The route is an exact ordinal lift to the kernel: the `k`-th copy of a
letter `a` becomes the tag `(a, k)` in `α ×ₗ ℕ`. The kernel does not
change.

What the module owns:

* the language package: scores, the three axioms, attainable scores
  (`MultiLanguage`, `score_eq_iff_perm`);
* ordinal tags and the occurrence support of a score (`ordinalTag`,
  `occSupport`, `toFinset_ordinalTag`);
* the tag gate is locally persistent (`tagGate_lp`), so its reachable
  family, the lift, is an antimatroid (`lift_isAntimatroid`); its legal
  words are exactly the tags of the legal words (`legal_tagGate_iff`,
  `basic_ordinalTag_iff`, `untag_basic`); the feasible sets are the
  occurrence supports of the attainable scores (`lift_feasible_iff`);
  max closure (`attainable_max`) and saturation
  (`legal_iff_prefix_attainable`) follow with no strong exchange;
* the exact correspondence: the legal words of a score are the basic
  words of its occurrence support (`wordEquiv`); edges are swaps of
  distinct adjacent letters (`adj_iff`); squares and hexagons
  correspond in both directions (`cell_pull`, `cell_push`); a hexagon
  has three distinct letters (`LangWord.Cell.hexagon_distinct`);
  zigzags and homotopies transport along a reflection
  (`Reflection.pull`, `Reflection.htpy_pull`, `push`, `htpy_push`);
* the transported theorems: coherence (`multi_word_coherent`,
  `htpy_iff_push`), the tagged pair metric
  (`multi_dist_eq_tagged_inversions`), classes are scores
  (`multi_connected_iff_score`), and letter-first leastness
  (`multi_canon_lex`);
* the score-level prefix laws: for attainable scores
  `p` and `q`, some legal word of score `q` has a prefix of score `p`
  exactly when `p ≤ q` (`exists_prefix_iff_le`); for `p ≤ q`, the
  canonical word of `p` is a prefix of the canonical word of `q`
  exactly when the first letters of the second, as many as the total
  of `p`, have score `p` (`multiCanon_prefix_iff`);
* the area formula: between two words of one score, the
  tagged inversion count is a sum over letter pairs of the absolute
  differences of two copy counts (`copiesBefore`,
  `taggedInversions_eq_sum_abs`);
* the commuting labelled diamond on the reachable states of a
  deterministic machine implies the axioms
  (`axioms_of_commutingDiamond`), so coherence follows
  (`diamond_word_coherent`); chip firing has the diamond
  (`chip_commutingDiamond`);
* the exhibits, decided: without local freedom or without
  permutability, one score class is not connected (`dropLF_row`,
  `dropPM_row`); without permutability, max closure fails
  (`maxFail_row`); the reset machine has the axioms and no diamond
  (`resetMachine_axioms_not_diamond`, H2-N); the H2-S1 language is
  confluent with unit counts, is not locally free, and has a loop that
  no cell fills (`s1_confluent`, `s1_row`).

Placement. This module is a leaf of the schedule-language family above
`CanonicalWords` and `LocalPersistence`. It adds no new family to the
flat `MinervaOrder` tree. As in the other modules of the family, the
namespace follows the module name.

Statement discipline. Scores have finite support. The lift has no
global bound and no top set. The feasibility predicate of the lift is
classical, so `canon` takes its decidability as an instance argument.
Tags order letter first, then copy, by the lexicographic order of
`α ×ₗ ℕ`. Edges never swap two copies of one letter. The area formula
uses a linear order on letters only to read each letter pair once.

Non-claims. The diamond is sufficient and not necessary (H2-N). No
equivalence with confluence is stated: H2-S1 is confluent and not
coherent. `projectionStable_iff_ideals` is not transported, because it
needs a feasible top set and the unbounded lift has none. No bounded
lift, no erased leastness under a letter order other than letter first,
no abelian-network instance, no complexity statement. No encoded word
(run-length or straight-line program) and no checker for one is
stated. The fence bridge
does not change; its copy indices are already ordinal tags.
-/
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Order
import MinervaOrder.CanonicalWords
import MinervaOrder.LocalPersistence

namespace MinervaOrder

namespace CanonicalWordsRepetition

open FiberConnectivity LocalPersistence CanonicalWords

variable {α : Type*} [DecidableEq α]

/-! ## Languages with repetition -/

/-- The score of a word: the number of copies of each letter. -/
noncomputable def score (w : List α) : α →₀ ℕ :=
  Finsupp.onFinset w.toFinset (fun a => w.count a) fun _ h =>
    List.mem_toFinset.mpr (List.count_pos_iff.mp (Nat.pos_of_ne_zero h))

theorem score_apply (w : List α) (a : α) : score w a = w.count a := rfl

/-- Two words have one score exactly when they are permutations. -/
theorem score_eq_iff_perm {u v : List α} : score u = score v ↔ u.Perm v := by
  rw [List.perm_iff_count]
  constructor
  · intro h a
    have := DFunLike.congr_fun h a
    rwa [score_apply, score_apply] at this
  · intro h
    ext a
    rw [score_apply, score_apply, h]

/-- Hereditary: a prefix of a legal word is legal. -/
def Hereditary (legal : List α → Prop) : Prop := ∀ u v, legal (u ++ v) → legal u

/-- Locally free: two distinct letters that extend a legal word extend
it together. -/
def LocallyFree (legal : List α → Prop) : Prop :=
  ∀ u a b, a ≠ b → legal (u ++ [a]) → legal (u ++ [b]) → legal (u ++ [a, b])

/-- Permutable: two legal words of one score have the same legal
one-letter extensions. -/
def Permutable (legal : List α → Prop) : Prop :=
  ∀ u v a, legal u → legal v → score u = score v → legal (u ++ [a]) → legal (v ++ [a])

/-- A rooted language with repetition: the empty word is legal, and the
language is hereditary, locally free, and permutable. -/
structure MultiLanguage (α : Type*) [DecidableEq α] where
  /-- The legal words. -/
  legal : List α → Prop
  /-- The empty word is legal. -/
  root : legal []
  /-- Prefixes of legal words are legal. -/
  hered : Hereditary legal
  /-- Distinct enabled letters stay enabled together. -/
  locFree : LocallyFree legal
  /-- One-letter extensions depend on the score only. -/
  perm : Permutable legal

/-- A score is attainable when some legal word has it. -/
def Attainable (L : MultiLanguage α) (σ : α →₀ ℕ) : Prop := ∃ w, L.legal w ∧ score w = σ

/-! ## Ordinal tags

The `k`-th copy of a letter `a` in a word is tagged `(a, k)`, counted
from zero. The tag counts earlier copies of the same letter only, not
the position. The ambient type is the lexicographic product
`α ×ₗ ℕ`: letter first, then copy. -/

/-- The ordinal tags of a word after the prefix `pre`. -/
def ordinalTagFrom (pre : List α) : List α → List (α ×ₗ ℕ)
  | [] => []
  | a :: w => toLex (a, pre.count a) :: ordinalTagFrom (pre ++ [a]) w

/-- The ordinal tags of a word. -/
def ordinalTag (w : List α) : List (α ×ₗ ℕ) := ordinalTagFrom [] w

/-- Erase the copy indices. -/
def untag (t : List (α ×ₗ ℕ)) : List α := t.map fun x => (ofLex x).1

omit [DecidableEq α] in
theorem untag_append (s t : List (α ×ₗ ℕ)) : untag (s ++ t) = untag s ++ untag t :=
  List.map_append

theorem untag_ordinalTagFrom : ∀ (pre w : List α), untag (ordinalTagFrom pre w) = w
  | _, [] => rfl
  | pre, a :: w => by
    rw [ordinalTagFrom, untag, List.map_cons, ← untag, untag_ordinalTagFrom (pre ++ [a]) w]
    rfl

theorem untag_ordinalTag (w : List α) : untag (ordinalTag w) = w := untag_ordinalTagFrom [] w

theorem ordinalTag_injective {u v : List α} (h : ordinalTag u = ordinalTag v) : u = v := by
  rw [← untag_ordinalTag u, h, untag_ordinalTag]

theorem length_ordinalTagFrom : ∀ (pre w : List α), (ordinalTagFrom pre w).length = w.length
  | _, [] => rfl
  | pre, _ :: w => by rw [ordinalTagFrom, List.length_cons, List.length_cons,
      length_ordinalTagFrom (pre ++ _) w]

theorem ordinalTagFrom_append :
    ∀ (pre u v : List α),
      ordinalTagFrom pre (u ++ v) = ordinalTagFrom pre u ++ ordinalTagFrom (pre ++ u) v
  | _, [], _ => by simp [ordinalTagFrom]
  | pre, a :: u, v => by
    rw [List.cons_append, ordinalTagFrom, ordinalTagFrom, ordinalTagFrom_append (pre ++ [a]) u v,
      List.cons_append, List.append_assoc, List.singleton_append]

/-- The tags after a prefix depend on its score only. -/
theorem ordinalTagFrom_perm : ∀ {pre pre' : List α} (w : List α), pre.Perm pre' →
    ordinalTagFrom pre w = ordinalTagFrom pre' w
  | _, _, [], _ => rfl
  | pre, pre', a :: w, h => by
    rw [ordinalTagFrom, ordinalTagFrom, h.count_eq,
      ordinalTagFrom_perm w (h.append_right [a])]

theorem ordinalTag_append (u v : List α) :
    ordinalTag (u ++ v) = ordinalTag u ++ ordinalTagFrom u v := by
  rw [ordinalTag, ordinalTagFrom_append, List.nil_append]
  rfl

theorem ordinalTag_concat (u : List α) (a : α) :
    ordinalTag (u ++ [a]) = ordinalTag u ++ [toLex (a, u.count a)] := by
  rw [ordinalTag_append]
  rfl

/-- **The copies of a letter are an initial segment.** The tag `(b, k)`
occurs after `pre` exactly when `k` counts at least the copies of `b`
in `pre` and fewer than in `pre ++ w`. -/
theorem mem_ordinalTagFrom : ∀ (pre w : List α) (b : α) (k : ℕ),
    toLex (b, k) ∈ ordinalTagFrom pre w ↔ pre.count b ≤ k ∧ k < (pre ++ w).count b
  | pre, [], b, k => by simp [ordinalTagFrom]
  | pre, a :: w, b, k => by
    rw [ordinalTagFrom, List.mem_cons, mem_ordinalTagFrom (pre ++ [a]) w b k,
      List.append_assoc, List.singleton_append]
    by_cases hab : b = a
    · subst hab
      simp only [toLex_inj, Prod.mk.injEq, true_and, List.count_append, List.count_cons_self,
        List.count_nil]
      omega
    · have hne : toLex (b, k) ≠ toLex (a, pre.count a) := by
        rw [Ne, toLex_inj, Prod.mk.injEq]
        exact fun h => hab h.1
      have hba : (a == b) = false := beq_false_of_ne (Ne.symm hab)
      simp only [hne, false_or, List.count_append, List.count_cons, List.count_nil, hba,
        if_false, Nat.add_zero, Bool.false_eq_true]

theorem mem_ordinalTag (w : List α) (b : α) (k : ℕ) :
    toLex (b, k) ∈ ordinalTag w ↔ k < w.count b := by
  rw [ordinalTag, mem_ordinalTagFrom, List.nil_append]
  simp

theorem nodup_ordinalTagFrom : ∀ (pre w : List α), (ordinalTagFrom pre w).Nodup
  | _, [] => List.nodup_nil
  | pre, a :: w => by
    rw [ordinalTagFrom, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_ordinalTagFrom (pre ++ [a]) w⟩
    rw [mem_ordinalTagFrom] at h
    simp at h

theorem nodup_ordinalTag (w : List α) : (ordinalTag w).Nodup := nodup_ordinalTagFrom [] w

/-- A word and its tags have one length. -/
theorem length_ordinalTag (w : List α) : (ordinalTag w).length = w.length :=
  length_ordinalTagFrom [] w

/-- The tags of a prefix are the prefix of the tags. -/
theorem ordinalTag_take (w : List α) (n : ℕ) :
    (ordinalTag w).take n = ordinalTag (w.take n) := by
  conv_lhs => rw [← List.take_append_drop n w]
  rw [ordinalTag_append, List.take_append,
    List.take_of_length_le (by rw [length_ordinalTag]; exact List.length_take_le n w)]
  rcases le_total n w.length with h | h
  · rw [length_ordinalTag, List.length_take, min_eq_left h, Nat.sub_self, List.take_zero,
      List.append_nil]
  · rw [List.drop_of_length_le h]
    simp [ordinalTagFrom]

/-- The occurrence support of a score: the first `σ a` copies of each
letter `a`. -/
def occSupport (σ : α →₀ ℕ) : Finset (α ×ₗ ℕ) :=
  σ.support.biUnion fun a => (Finset.range (σ a)).image fun k => toLex (a, k)

theorem mem_occSupport (σ : α →₀ ℕ) (b : α) (k : ℕ) : toLex (b, k) ∈ occSupport σ ↔ k < σ b := by
  simp only [occSupport, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, toLex_inj,
    Prod.mk.injEq, Finsupp.mem_support_iff]
  constructor
  · rintro ⟨a, -, j, hj, rfl, rfl⟩
    exact hj
  · intro h
    exact ⟨b, by omega, k, h, rfl, rfl⟩

theorem toFinset_ordinalTag (w : List α) : (ordinalTag w).toFinset = occSupport (score w) := by
  ext x
  rw [← toLex_ofLex x]
  obtain ⟨b, k⟩ := ofLex x
  rw [List.mem_toFinset, mem_ordinalTag, mem_occSupport, score_apply]

theorem occSupport_injective {σ τ : α →₀ ℕ} (h : occSupport σ = occSupport τ) : σ = τ := by
  ext a
  have hk : ∀ k, k < σ a ↔ k < τ a := fun k => by
    rw [← mem_occSupport, ← mem_occSupport, h]
  have h₁ := hk (σ a)
  have h₂ := hk (τ a)
  omega

/-- Two words have one tag support exactly when they are
permutations. -/
theorem toFinset_ordinalTag_eq_iff {u v : List α} :
    (ordinalTag u).toFinset = (ordinalTag v).toFinset ↔ u.Perm v := by
  rw [toFinset_ordinalTag, toFinset_ordinalTag, ← score_eq_iff_perm]
  exact ⟨occSupport_injective, fun h => by rw [h]⟩

/-- Occurrence supports are monotone in the score. -/
theorem occSupport_mono {σ τ : α →₀ ℕ} (h : σ ≤ τ) : occSupport σ ⊆ occSupport τ := by
  intro x hx
  rw [← toLex_ofLex x] at hx ⊢
  rw [mem_occSupport] at hx ⊢
  exact lt_of_lt_of_le hx (Finsupp.le_def.mp h _)

/-- A sum over an occurrence support is a sum over letters and copies. -/
theorem sum_occSupport {M : Type*} [AddCommMonoid M] (σ : α →₀ ℕ) (g : α ×ₗ ℕ → M) :
    ∑ x ∈ occSupport σ, g x = ∑ a ∈ σ.support, ∑ k ∈ Finset.range (σ a), g (toLex (a, k)) := by
  rw [occSupport, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_image]
    intro i _ j _ h
    simpa using h
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, h⟩ := hx'
    exact hab (congrArg Prod.fst (toLex_inj.mp h)).symm

/-- The size of an occurrence support is the total of the score. -/
theorem card_occSupport (σ : α →₀ ℕ) : (occSupport σ).card = σ.sum fun _ n => n := by
  rw [Finset.card_eq_sum_ones, sum_occSupport, Finsupp.sum]
  simp

/-- The letters of positive score are the letters of the word. -/
theorem support_score (w : List α) : (score w).support = w.toFinset := by
  ext a
  simp [Finsupp.mem_support_iff, score_apply, List.count_eq_zero]

/-! ## The tag gate and the ordinal lift

The tag `(a, k)` is enabled at a set `S` when some word with tag
support `S` has `k` copies of `a` and stays legal after one more `a`.
The gate is locally persistent, so its reachable family is an
antimatroid (`LocalPersistence`), and its legal words are exactly the
ordinal tags of the legal words. No strong exchange is used. -/

/-- The tag gate of a language. -/
def tagGate (L : MultiLanguage α) (x : α ×ₗ ℕ) (S : Finset (α ×ₗ ℕ)) : Prop :=
  ∃ u, L.legal (u ++ [(ofLex x).1]) ∧ (ordinalTag u).toFinset = S ∧
    u.count (ofLex x).1 = (ofLex x).2

/-- **The tag gate is locally persistent**, at every set. Two enabled
distinct tags have distinct letters, since the next copy of a letter is
unique; permutability moves both permissions to one witness, and local
freedom appends both letters. -/
theorem tagGate_lp (L : MultiLanguage α) : LocallyPersistent (tagGate L) := by
  intro S _ x y hxy _ _ ⟨u, hu, hS, hc⟩ ⟨v, hv, hS', hc'⟩
  have huv : u.Perm v := toFinset_ordinalTag_eq_iff.mp (hS.trans hS'.symm)
  have hab : (ofLex x).1 ≠ (ofLex y).1 := by
    intro h
    apply hxy
    rw [← toLex_ofLex x, ← toLex_ofLex y]
    congr 1
    refine Prod.ext h ?_
    rw [← hc, ← hc', h, huv.count_eq]
  have hlu : L.legal u := L.hered _ _ hu
  have hlv : L.legal v := L.hered _ _ hv
  have hub : L.legal (u ++ [(ofLex y).1]) :=
    L.perm v u _ hlv hlu (score_eq_iff_perm.mpr huv.symm) hv
  have hab' := L.locFree u _ _ hab hu hub
  refine ⟨u ++ [(ofLex x).1], by simpa using hab', ?_, ?_⟩
  · rw [ordinalTag_concat, List.toFinset_append, ← hS, hc, toLex_ofLex]
    ext z
    simp
  · have hb : ((ofLex x).1 == (ofLex y).1) = false := beq_false_of_ne hab
    simp only [List.count_append, List.count_singleton, hb, Bool.false_eq_true, if_false,
      Nat.add_zero]
    rw [huv.count_eq, hc']

/-- **The legal words of the tag gate**, from the tag support of a legal
word, are the tags of the legal continuations. -/
theorem legalFrom_tagGate (L : MultiLanguage α) :
    ∀ (t : List (α ×ₗ ℕ)) (u : List α), L.legal u →
      (LegalFrom (tagGate L) (ordinalTag u).toFinset t ↔
        ∃ v, L.legal (u ++ v) ∧ ordinalTagFrom u v = t)
  | [], u, hu => ⟨fun _ => ⟨[], by simpa using hu, rfl⟩, fun _ => trivial⟩
  | x :: t, u, hu => by
    rw [legalFrom_cons]
    constructor
    · rintro ⟨-, ⟨u', hu', hS, hc⟩, hrest⟩
      have hperm : u'.Perm u := toFinset_ordinalTag_eq_iff.mp hS
      have hua : L.legal (u ++ [(ofLex x).1]) :=
        L.perm u' u _ (L.hered _ _ hu') hu (score_eq_iff_perm.mpr hperm) hu'
      have hx : x = toLex ((ofLex x).1, u.count (ofLex x).1) := by
        rw [← hperm.count_eq, hc]
        rfl
      have hins :
          insert x (ordinalTag u).toFinset = (ordinalTag (u ++ [(ofLex x).1])).toFinset := by
        rw [ordinalTag_concat, List.toFinset_append, ← hx]
        ext z
        simp
      rw [hins] at hrest
      obtain ⟨v, hv, hvt⟩ := (legalFrom_tagGate L t _ hua).mp hrest
      refine ⟨(ofLex x).1 :: v, by simpa using hv, ?_⟩
      rw [ordinalTagFrom, ← hx, hvt]
    · rintro ⟨_ | ⟨a, v⟩, hv, hvt⟩
      · exact absurd hvt (List.cons_ne_nil x t).symm
      · rw [ordinalTagFrom, List.cons.injEq] at hvt
        obtain ⟨rfl, rfl⟩ := hvt
        have hua : L.legal (u ++ [a]) := L.hered _ v (by simpa using hv)
        refine ⟨?_, ⟨u, hua, rfl, rfl⟩, ?_⟩
        · rw [List.mem_toFinset, mem_ordinalTag]
          exact lt_irrefl _
        · have hins : insert (toLex (a, u.count a)) (ordinalTag u).toFinset =
              (ordinalTag (u ++ [a])).toFinset := by
            rw [ordinalTag_concat, List.toFinset_append]
            ext z
            simp
          rw [hins]
          exact (legalFrom_tagGate L _ _ hua).mpr ⟨v, by simpa using hv, rfl⟩

/-- **The ordinal lift is exact.** The legal words of the tag gate are
exactly the ordinal tags of the legal words. -/
theorem legal_tagGate_iff (L : MultiLanguage α) (t : List (α ×ₗ ℕ)) :
    Legal (tagGate L) t ↔ ∃ w, L.legal w ∧ ordinalTag w = t := by
  have := legalFrom_tagGate L t [] L.root
  rwa [show (ordinalTag ([] : List α)).toFinset = ∅ from rfl] at this

/-- The ordinal lift: the reachable family of the tag gate. -/
def lift (L : MultiLanguage α) : UnionClosed (α ×ₗ ℕ) := family (tagGate_lp L)

/-- The lift is an antimatroid. -/
theorem lift_isAntimatroid (L : MultiLanguage α) : IsAntimatroid (lift L) :=
  family_isAntimatroid (tagGate_lp L)

/-- **Tags of legal words are the basic words of the lift.** -/
theorem basic_ordinalTag_iff (L : MultiLanguage α) (w : List α) :
    Basic (lift L) (ordinalTag w) ↔ L.legal w := by
  rw [lift, ← legal_iff, legal_tagGate_iff]
  exact ⟨fun ⟨v, hv, h⟩ => ordinalTag_injective h ▸ hv, fun h => ⟨w, h, rfl⟩⟩

/-- **A basic word of the lift is the tag of a legal word**, its
erasure. -/
theorem untag_basic (L : MultiLanguage α) {t : List (α ×ₗ ℕ)} (h : Basic (lift L) t) :
    L.legal (untag t) ∧ ordinalTag (untag t) = t := by
  rw [lift, ← legal_iff, legal_tagGate_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [untag_ordinalTag]
  exact ⟨hw, rfl⟩

/-- The feasible sets of the lift are the occurrence supports of the
attainable scores. -/
theorem lift_feasible_iff (L : MultiLanguage α) (S : Finset (α ×ₗ ℕ)) :
    (lift L).Feasible S ↔ ∃ σ, Attainable L σ ∧ occSupport σ = S := by
  rw [lift, family_feasible]
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := exists_legal_of_reachable h
    obtain ⟨w, hw, rfl⟩ := (legal_tagGate_iff L t).mp ht
    exact ⟨score w, ⟨w, hw, rfl⟩, (toFinset_ordinalTag w).symm⟩
  · rintro ⟨σ, ⟨w, hw, rfl⟩, rfl⟩
    have := reachable_of_legalFrom (E := tagGate L) Reachable.empty
      ((legal_tagGate_iff L _).mpr ⟨w, hw, rfl⟩)
    rwa [Finset.union_empty, toFinset_ordinalTag] at this

/-- A score is attainable exactly when its occurrence support is
feasible in the lift. -/
theorem attainable_iff_feasible (L : MultiLanguage α) (σ : α →₀ ℕ) :
    Attainable L σ ↔ (lift L).Feasible (occSupport σ) := by
  rw [lift_feasible_iff]
  exact ⟨fun h => ⟨σ, h, rfl⟩, fun ⟨τ, hτ, h⟩ => occSupport_injective h ▸ hτ⟩

/-- **Max closure.** The coordinatewise maximum of two attainable scores
is attainable. -/
theorem attainable_max (L : MultiLanguage α) {σ τ : α →₀ ℕ} (hσ : Attainable L σ)
    (hτ : Attainable L τ) : ∃ ρ, Attainable L ρ ∧ ∀ a, ρ a = max (σ a) (τ a) := by
  rw [attainable_iff_feasible] at hσ hτ
  obtain ⟨ρ, hρ, he⟩ := (lift_feasible_iff L _).mp ((lift L).union _ _ hσ hτ)
  refine ⟨ρ, hρ, fun a => ?_⟩
  have hk : ∀ k, k < ρ a ↔ k < σ a ∨ k < τ a := fun k => by
    rw [← mem_occSupport, he, Finset.mem_union, mem_occSupport, mem_occSupport]
  have h₁ := hk (ρ a)
  have h₂ := hk (max (σ a) (τ a))
  omega

/-- **Saturation.** A word is legal exactly when the score of each of
its prefixes is attainable. -/
theorem legal_iff_prefix_attainable (L : MultiLanguage α) (w : List α) :
    L.legal w ↔ ∀ i, Attainable L (score (w.take i)) := by
  constructor
  · intro hw i
    exact ⟨w.take i, L.hered _ (w.drop i) (by rwa [List.take_append_drop]), rfl⟩
  · intro h
    rw [← basic_ordinalTag_iff]
    suffices key : ∀ (v u : List α), u ++ v = w →
        BasicFrom (lift L) (ordinalTag u).toFinset (ordinalTagFrom u v) by
      have := key w [] rfl
      rwa [show (ordinalTag ([] : List α)).toFinset = ∅ from rfl] at this
    intro v
    induction v with
    | nil => intro _ _; trivial
    | cons a v ih =>
      intro u huv
      refine ⟨?_, ?_, ?_⟩
      · rw [List.mem_toFinset, mem_ordinalTag]
        exact lt_irrefl _
      · have hins : insert (toLex (a, u.count a)) (ordinalTag u).toFinset =
            occSupport (score (u ++ [a])) := by
          rw [← toFinset_ordinalTag, ordinalTag_concat, List.toFinset_append]
          ext z
          simp
        rw [hins, ← attainable_iff_feasible]
        have := h (u.length + 1)
        rwa [← huv, show u ++ a :: v = (u ++ [a]) ++ v by simp,
          List.take_left' (by simp)] at this
      · have hins : insert (toLex (a, u.count a)) (ordinalTag u).toFinset =
            (ordinalTag (u ++ [a])).toFinset := by
          rw [ordinalTag_concat, List.toFinset_append]
          ext z
          simp
        rw [hins]
        exact ih (u ++ [a]) (by simpa using huv)

/-- **Existential prefix (W-d).** For attainable scores `p` and `q`,
some legal word of score `q` has a prefix of score `p` exactly when
`p ≤ q`. -/
theorem exists_prefix_iff_le (L : MultiLanguage α) (p q : α →₀ ℕ) (hp : Attainable L p)
    (hq : Attainable L q) :
    (∃ u v, L.legal (u ++ v) ∧ score u = p ∧ score (u ++ v) = q) ↔ p ≤ q := by
  constructor
  · rintro ⟨u, v, -, rfl, rfl⟩
    refine Finsupp.le_def.mpr fun a => ?_
    rw [score_apply, score_apply, List.count_append]
    exact Nat.le_add_right _ _
  · intro hpq
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨w, hw, rfl⟩ := hq
    have hlu : Legal (tagGate L) (ordinalTag u) := (legal_tagGate_iff L _).mpr ⟨u, hu, rfl⟩
    have hlw : Legal (tagGate L) (ordinalTag w) := (legal_tagGate_iff L _).mpr ⟨w, hw, rfl⟩
    obtain ⟨g, hg, hset⟩ := merge (tagGate_lp L) _ _ Reachable.empty hlu hlw
    obtain ⟨w', hw', he⟩ := (legal_tagGate_iff L _).mp hg
    have hsub : (ordinalTag u).toFinset ⊆ (ordinalTag w).toFinset := by
      rw [toFinset_ordinalTag, toFinset_ordinalTag]
      exact occSupport_mono hpq
    have hsplit : w' = u ++ untag g := by
      rw [← untag_ordinalTag w', he, untag_append, untag_ordinalTag]
    refine ⟨u, untag g, hsplit ▸ hw', rfl, ?_⟩
    rw [← hsplit]
    apply occSupport_injective
    rw [← toFinset_ordinalTag, ← toFinset_ordinalTag, he, hset, Finset.union_eq_right.mpr hsub]

/-! ## Swaps and tags

A swap of two distinct adjacent letters is a swap of their two tags,
and the tags around the pair do not change. A swap of two tags of one
letter would reverse their copy order, so a swap of tags is a swap of
distinct letters. -/

theorem ordinalTagFrom_swap {pre p : List α} {x y : α} (q : List α) (hxy : x ≠ y) :
    ordinalTagFrom pre (p ++ x :: y :: q) =
      ordinalTagFrom pre p ++ toLex (x, (pre ++ p).count x) :: toLex (y, (pre ++ p).count y) ::
        ordinalTagFrom (pre ++ p ++ [x, y]) q := by
  rw [ordinalTagFrom_append, ordinalTagFrom, ordinalTagFrom]
  have hy : (pre ++ p ++ [x]).count y = (pre ++ p).count y := by
    have hb : (x == y) = false := beq_false_of_ne hxy
    simp only [List.count_append, List.count_singleton, hb, Bool.false_eq_true, if_false,
      Nat.add_zero]
  rw [hy, List.append_assoc (pre ++ p) [x] [y]]
  rfl

theorem ordinalTag_swap {p : List α} {x y : α} (q : List α) (hxy : x ≠ y) :
    ordinalTag (p ++ x :: y :: q) =
      ordinalTag p ++ toLex (x, p.count x) :: toLex (y, p.count y) ::
        ordinalTagFrom (p ++ [x, y]) q := by
  rw [ordinalTag, ordinalTagFrom_swap q hxy, List.nil_append]
  rfl

/-- **A swap of distinct letters is a swap of tags.** -/
theorem adjSwap_ordinalTag {w w' : List α} (h : AdjSwap w w') (hne : w ≠ w') :
    AdjSwap (ordinalTag w) (ordinalTag w') := by
  obtain ⟨p, x, y, q, rfl, rfl⟩ := h
  have hxy : x ≠ y := by
    rintro rfl
    exact hne rfl
  refine ⟨ordinalTag p, toLex (x, p.count x), toLex (y, p.count y),
    ordinalTagFrom (p ++ [x, y]) q, ordinalTag_swap q hxy, ?_⟩
  rw [ordinalTag_swap q (Ne.symm hxy)]
  congr 3
  exact ordinalTagFrom_perm q (List.Perm.append_left p (List.Perm.swap x y []))

omit [DecidableEq α] in
theorem adjSwap_untag {t t' : List (α ×ₗ ℕ)} (h : AdjSwap t t') : AdjSwap (untag t) (untag t') := by
  obtain ⟨p, x, y, q, rfl, rfl⟩ := h
  exact ⟨untag p, (ofLex x).1, (ofLex y).1, untag q, by simp [untag], by simp [untag]⟩

/-- **A swap of tags of two words is a swap of distinct letters.** -/
theorem adjSwap_of_ordinalTag {w w' : List α} (h : AdjSwap (ordinalTag w) (ordinalTag w')) :
    AdjSwap w w' ∧ w ≠ w' := by
  refine ⟨by simpa [untag_ordinalTag] using adjSwap_untag h, ?_⟩
  rintro rfl
  obtain ⟨p, x, y, q, h₁, h₂⟩ := h
  have hnd := nodup_ordinalTag w
  rw [h₁] at hnd
  have hxy : x ≠ y := fun hxy => by
    subst hxy
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 List.mem_cons_self
  rw [h₁] at h₂
  simp only [List.append_cancel_left_eq, List.cons.injEq] at h₂
  exact hxy h₂.1

/-! ## The swap graph of a language

For a predicate on words and a score, the vertices are the admitted
words of that score, the edges swap two distinct adjacent letters, and
the declared two-cells are the commuting squares and the braid
hexagons, as for basic words. No edge swaps two copies of one letter. -/

/-- The words of one score that a predicate admits. -/
def LangWord (legal : List α → Prop) (σ : α →₀ ℕ) : Type _ :=
  {w : List α // legal w ∧ score w = σ}

namespace LangWord

variable {legal : List α → Prop} {σ : α →₀ ℕ}

/-- Adjacency: one swap of two distinct adjacent letters. -/
def Adj (u v : LangWord legal σ) : Prop := AdjSwap u.1 v.1 ∧ u.1 ≠ v.1

theorem Adj.symm {u v : LangWord legal σ} (h : Adj u v) : Adj v u := by
  obtain ⟨⟨p, x, y, q, h₁, h₂⟩, hne⟩ := h
  exact ⟨⟨p, y, x, q, h₂, h₁⟩, Ne.symm hne⟩

/-- The declared two-cells: commuting squares of swaps at positions
apart, and braid hexagons of swaps at overlapping positions. -/
inductive Cell : ∀ {u v : LangWord legal σ}, Zig Adj u v → Zig Adj u v → Prop
  | square {u u₁ u₂ d : LangWord legal σ} (p : List α) (x y : α) (m : List α) (z w : α)
      (q : List α)
      (hu : u.1 = p ++ x :: y :: (m ++ z :: w :: q))
      (hu₁ : u₁.1 = p ++ y :: x :: (m ++ z :: w :: q))
      (hu₂ : u₂.1 = p ++ x :: y :: (m ++ w :: z :: q))
      (hd : d.1 = p ++ y :: x :: (m ++ w :: z :: q))
      (h₁ : Adj u u₁) (h₂ : Adj u₁ d) (h₃ : Adj u u₂) (h₄ : Adj u₂ d) :
      Cell (Zig.cons h₁ (Zig.cons h₂ (Zig.nil d))) (Zig.cons h₃ (Zig.cons h₄ (Zig.nil d)))
  | hexagon {u a₁ a₂ b₁ b₂ d : LangWord legal σ} (p : List α) (x y z : α) (q : List α)
      (hu : u.1 = p ++ x :: y :: z :: q) (ha₁ : a₁.1 = p ++ y :: x :: z :: q)
      (ha₂ : a₂.1 = p ++ y :: z :: x :: q) (hb₁ : b₁.1 = p ++ x :: z :: y :: q)
      (hb₂ : b₂.1 = p ++ z :: x :: y :: q) (hd : d.1 = p ++ z :: y :: x :: q)
      (h₁ : Adj u a₁) (h₂ : Adj a₁ a₂) (h₃ : Adj a₂ d) (h₄ : Adj u b₁) (h₅ : Adj b₁ b₂)
      (h₆ : Adj b₂ d) :
      Cell (Zig.cons h₁ (Zig.cons h₂ (Zig.cons h₃ (Zig.nil d))))
        (Zig.cons h₄ (Zig.cons h₅ (Zig.cons h₆ (Zig.nil d))))

/-- **A hexagon has three distinct letters.** -/
theorem Cell.hexagon_distinct {u a₁ a₂ d : LangWord legal σ} {p q : List α} {x y z : α}
    (ha₁ : a₁.1 = p ++ y :: x :: z :: q) (ha₂ : a₂.1 = p ++ y :: z :: x :: q)
    (hd : d.1 = p ++ z :: y :: x :: q) (hu : u.1 = p ++ x :: y :: z :: q)
    (h₁ : Adj u a₁) (h₂ : Adj a₁ a₂) (h₃ : Adj a₂ d) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨fun h => h₁.2 ?_, fun h => h₂.2 ?_, fun h => h₃.2 ?_⟩
  · rw [hu, ha₁, h]
  · rw [ha₁, ha₂, h]
  · rw [ha₂, hd, h]

end LangWord

/-- The legal words of one score of a language with repetition. -/
abbrev MultiWord (L : MultiLanguage α) (σ : α →₀ ℕ) : Type _ := LangWord L.legal σ

/-! ## Transport of zigzags along a reflection

A map of vertices with a section, injective, that reflects steps pulls
zigzags back. The pull fixes both endpoints and chooses the section at
every inner vertex. Homotopy pulls back when cells do; lowering
zigzags pull back to lowering zigzags. -/

section Transport

variable {V W : Type*}

/-- A bijection of vertices whose inverse direction carries steps. -/
structure Reflection (E : V → V → Prop) (E' : W → W → Prop) where
  /-- The vertex map. -/
  f : V → W
  /-- Its section. -/
  g : W → V
  /-- The section is a right inverse. -/
  fg : ∀ x, f (g x) = x
  /-- The vertex map is injective. -/
  inj : Function.Injective f
  /-- Steps between images come from steps. -/
  adj : ∀ a b, E' (f a) (f b) → E a b

namespace Reflection

variable {E : V → V → Prop} {E' : W → W → Prop} (R : Reflection E E')

/-- The pullback of a zigzag, between given preimages of its ends. -/
def pull : ∀ {x y : W}, Zig E' x y → ∀ a b : V, R.f a = x → R.f b = y → Zig E a b
  | _, _, Zig.nil _, a, _, ha, hb => (R.inj (ha.trans hb.symm)) ▸ Zig.nil a
  | _, _, @Zig.cons _ _ _ x' _ h z, a, b, ha, hb =>
      Zig.cons (R.adj a (R.g x') (by rw [ha, R.fg]; exact h)) (pull z (R.g x') b (R.fg x') hb)

theorem pull_append : ∀ {x y z : W} (p : Zig E' x y) (r : Zig E' y z) (a c : V)
    (ha : R.f a = x) (hc : R.f c = z),
    R.pull (p.append r) a c ha hc =
      (R.pull p a (R.g y) ha (R.fg y)).append (R.pull r (R.g y) c (R.fg y) hc)
  | _, _, _, Zig.nil _, _, a, _, ha, _ => by
    obtain rfl : a = R.g _ := R.inj (ha.trans (R.fg _).symm)
    rfl
  | _, _, _, Zig.cons _ p, r, _, c, _, hc => by
    rw [Zig.cons_append, pull, pull, pull_append p r _ c _ hc, Zig.cons_append]

/-- **Homotopy pulls back** when each declared cell does. -/
theorem htpy_pull {Cell : ∀ {a b : V}, Zig E a b → Zig E a b → Prop}
    {Cell' : ∀ {x y : W}, Zig E' x y → Zig E' x y → Prop}
    (hC : ∀ {x y : W} {z₁ z₂ : Zig E' x y}, Cell' z₁ z₂ → ∀ a b ha hb,
      Htpy E Cell (R.pull z₁ a b ha hb) (R.pull z₂ a b ha hb))
    {x y : W} {z₁ z₂ : Zig E' x y} (h : Htpy E' Cell' z₁ z₂) :
    ∀ a b ha hb, Htpy E Cell (R.pull z₁ a b ha hb) (R.pull z₂ a b ha hb) := by
  induction h with
  | cell h => exact hC h
  | cancel _ _ _ =>
    intro a b ha hb
    obtain rfl : a = R.g _ := R.inj (ha.trans (R.fg _).symm)
    exact Htpy.cancel _ _ _
  | refl _ => exact fun _ _ _ _ => Htpy.refl _
  | symm _ ih => exact fun a b ha hb => (ih a b ha hb).symm
  | trans _ _ ih₁ ih₂ => exact fun a b ha hb => (ih₁ a b ha hb).trans (ih₂ a b ha hb)
  | cons _ _ ih => exact fun _ b _ hb => Htpy.cons _ (ih _ b _ hb)
  | app r _ ih =>
    intro a b ha hb
    rw [R.pull_append, R.pull_append]
    exact Htpy.app _ (ih _ _ ha _)

/-- **Lowering zigzags pull back** to lowering zigzags of the pulled
height. -/
theorem isDec_pull {μ : W → ℕ} :
    ∀ {x y : W} (z : Zig E' x y), IsDec μ z → ∀ a b ha hb, IsDec (μ ∘ R.f) (R.pull z a b ha hb)
  | _, _, Zig.nil _, _, a, b, ha, hb => by
    obtain rfl : b = a := R.inj (hb.trans ha.symm)
    trivial
  | _, _, Zig.cons _ z, hz, _, b, ha, hb => by
    refine ⟨?_, isDec_pull z hz.2 _ b _ hb⟩
    show μ (R.f (R.g _)) + 1 = μ (R.f _)
    rw [R.fg, ha]
    exact hz.1

/-- The first inner vertex of a pulled zigzag may be any preimage. -/
theorem cons_pull_congr {x' y : W} (z : Zig E' x' y) {a c c' : V} (e : E a c) (e' : E a c')
    (hc : R.f c = x') (hc' : R.f c' = x') (b : V) (hb : R.f b = y) :
    Zig.cons e (R.pull z c b hc hb) = Zig.cons e' (R.pull z c' b hc' hb) := by
  obtain rfl : c = c' := R.inj (hc.trans hc'.symm)
  rfl

end Reflection

/-- The image of a zigzag under a vertex map that carries steps. -/
def push {E : V → V → Prop} {E' : W → W → Prop} (f : V → W) (hf : ∀ a b, E a b → E' (f a) (f b)) :
    ∀ {a b : V}, Zig E a b → Zig E' (f a) (f b)
  | _, _, Zig.nil a => Zig.nil (f a)
  | _, _, Zig.cons h p => Zig.cons (hf _ _ h) (push f hf p)

theorem push_append {E : V → V → Prop} {E' : W → W → Prop} (f : V → W)
    (hf : ∀ a b, E a b → E' (f a) (f b)) :
    ∀ {a b c : V} (p : Zig E a b) (r : Zig E b c),
      push f hf (p.append r) = (push f hf p).append (push f hf r)
  | _, _, _, Zig.nil _, _ => rfl
  | _, _, _, Zig.cons _ p, r => by
    rw [Zig.cons_append, push, push, push_append f hf p r, Zig.cons_append]

/-- **Homotopy pushes forward** when each declared cell does. -/
theorem htpy_push {E : V → V → Prop} {E' : W → W → Prop} (f : V → W)
    (hf : ∀ a b, E a b → E' (f a) (f b)) {Cell : ∀ {a b : V}, Zig E a b → Zig E a b → Prop}
    {Cell' : ∀ {x y : W}, Zig E' x y → Zig E' x y → Prop}
    (hC : ∀ {a b : V} {p q : Zig E a b}, Cell p q → Cell' (push f hf p) (push f hf q))
    {a b : V} {p q : Zig E a b} (h : Htpy E Cell p q) :
    Htpy E' Cell' (push f hf p) (push f hf q) := by
  induction h with
  | cell h => exact Htpy.cell (hC h)
  | cancel _ _ _ => exact Htpy.cancel _ _ _
  | refl _ => exact Htpy.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ _ ih => exact Htpy.cons _ ih
  | app r _ ih =>
    rw [push_append, push_append]
    exact Htpy.app _ ih

end Transport

/-! ## The word, edge, and cell correspondence -/

section Correspondence

variable {L : MultiLanguage α} {σ : α →₀ ℕ}

/-- The tags of a legal word, as a basic word of the lift. -/
def toBasic (u : MultiWord L σ) : BasicWord (lift L) (occSupport σ) :=
  ⟨ordinalTag u.1, (basic_ordinalTag_iff L _).mpr u.2.1, by rw [toFinset_ordinalTag, u.2.2]⟩

/-- The erasure of a basic word of the lift, as a legal word. -/
def ofBasic (t : BasicWord (lift L) (occSupport σ)) : MultiWord L σ :=
  ⟨untag t.1, (untag_basic L t.2.1).1, occSupport_injective (by
    rw [← toFinset_ordinalTag, (untag_basic L t.2.1).2, t.2.2])⟩

theorem toBasic_ofBasic (t : BasicWord (lift L) (occSupport σ)) : toBasic (ofBasic t) = t :=
  Subtype.ext (untag_basic L t.2.1).2

theorem ofBasic_toBasic (u : MultiWord L σ) : ofBasic (toBasic u) = u :=
  Subtype.ext (untag_ordinalTag u.1)

theorem toBasic_injective : Function.Injective (toBasic (L := L) (σ := σ)) := fun u v h => by
  rw [← ofBasic_toBasic u, h, ofBasic_toBasic]

/-- **Words correspond.** The legal words of a score are the basic words
of its occurrence support in the lift. -/
def wordEquiv (L : MultiLanguage α) (σ : α →₀ ℕ) :
    MultiWord L σ ≃ BasicWord (lift L) (occSupport σ) where
  toFun := toBasic
  invFun := ofBasic
  left_inv := ofBasic_toBasic
  right_inv := toBasic_ofBasic

/-- **Edges correspond.** -/
theorem adj_iff {u v : MultiWord L σ} : LangWord.Adj u v ↔ BasicWord.Adj (toBasic u) (toBasic v) :=
  ⟨fun h => adjSwap_ordinalTag h.1 h.2, adjSwap_of_ordinalTag⟩

/-- The reflection of the swap graph of a language into the swap graph
of its lift. -/
def reflection (L : MultiLanguage α) (σ : α →₀ ℕ) :
    Reflection (LangWord.Adj (legal := L.legal) (σ := σ))
      (BasicWord.Adj (F := lift L) (X := occSupport σ)) where
  f := toBasic
  g := ofBasic
  fg := toBasic_ofBasic
  inj := toBasic_injective
  adj _ _ h := adj_iff.mpr h

theorem ofBasic_val (t : BasicWord (lift L) (occSupport σ)) : (ofBasic t).1 = untag t.1 := rfl

/-- **Cells pull back to cells.** A square or hexagon of tags erases to
a square or hexagon of letters. -/
theorem cell_pull {x y : BasicWord (lift L) (occSupport σ)} {z₁ z₂ : Zig BasicWord.Adj x y}
    (h : BasicWord.Cell z₁ z₂) (a b : MultiWord L σ) (ha : toBasic a = x) (hb : toBasic b = y) :
    Htpy LangWord.Adj LangWord.Cell ((reflection L σ).pull z₁ a b ha hb)
      ((reflection L σ).pull z₂ a b ha hb) := by
  cases h with
  | square p x y m z w q hu hu₁ hu₂ hd =>
    obtain rfl : a = ofBasic _ := toBasic_injective (ha.trans (toBasic_ofBasic _).symm)
    obtain rfl : b = ofBasic _ := toBasic_injective (hb.trans (toBasic_ofBasic _).symm)
    refine Htpy.cell (LangWord.Cell.square (untag p) (ofLex x).1 (ofLex y).1 (untag m)
      (ofLex z).1 (ofLex w).1 (untag q) ?_ ?_ ?_ ?_ _ _ _ _) <;>
    simp [reflection, ofBasic_val, hu, hu₁, hu₂, hd, untag]
  | hexagon p x y z q hu ha₁ ha₂ hb₁ hb₂ hd =>
    obtain rfl : a = ofBasic _ := toBasic_injective (ha.trans (toBasic_ofBasic _).symm)
    obtain rfl : b = ofBasic _ := toBasic_injective (hb.trans (toBasic_ofBasic _).symm)
    refine Htpy.cell (LangWord.Cell.hexagon (untag p) (ofLex x).1 (ofLex y).1 (ofLex z).1
      (untag q) ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _) <;>
    simp [reflection, ofBasic_val, hu, ha₁, ha₂, hb₁, hb₂, hd, untag]

/-- **Square-hexagon coherence with repetition.** For a rooted,
hereditary, locally free, permutable language and every score, any two
zigzags of swaps of distinct adjacent letters between the same legal
words are homotopic under commuting squares, braid hexagons on three
distinct letters, and backtracking. The proof pulls the universal pivot
of the lift back to the language. -/
theorem multi_word_coherent {u v : MultiWord L σ} (p q : Zig LangWord.Adj u v) :
    Htpy LangWord.Adj LangWord.Cell p q := by
  let R := reflection L σ
  refine coherent_pivot (μ := fun w => BasicWord.height (toBasic u) (toBasic w)) (t := u)
    (fun h => h.symm) ?_ ?_ p q
  · intro a b h
    have h' := adj_iff.mp h
    exact inversions_adjSwap h' (toBasic a).2.1.nodup fun x hx => BasicWord.mem_of_mem hx
  · intro a ha
    have hne : toBasic a ≠ toBasic u := fun h => ha (toBasic_injective h)
    obtain ⟨b', hab', -, hb', link⟩ := word_pivot (toBasic u) (toBasic a) hne
    have hab : LangWord.Adj a (ofBasic b') := adj_iff.mpr (by rwa [toBasic_ofBasic])
    refine ⟨ofBasic b', hab, by simpa [toBasic_ofBasic] using hb', ?_⟩
    intro c hac hc hbc
    have hbc' : b' ≠ toBasic c := fun h => hbc (by rw [h, ofBasic_toBasic])
    obtain ⟨d', p', q', hp', hq', H⟩ := link (toBasic c) (adj_iff.mp hac) hc hbc'
    refine ⟨ofBasic d', R.pull p' (ofBasic b') (ofBasic d') (toBasic_ofBasic b')
      (toBasic_ofBasic d'), R.pull q' c (ofBasic d') rfl (toBasic_ofBasic d'),
      R.isDec_pull p' hp' _ _ _ _, R.isDec_pull q' hq' _ _ _ _, ?_⟩
    have H' := R.htpy_pull (fun h => cell_pull h) H a (ofBasic d') rfl (toBasic_ofBasic d')
    exact (R.cons_pull_congr q' _ hac _ rfl _ _) ▸ H'


theorem ordinalTag_square {p m : List α} {x y z w : α} (q : List α) (hxy : x ≠ y) (hzw : z ≠ w) :
    ordinalTag (p ++ x :: y :: (m ++ z :: w :: q)) =
      ordinalTag p ++ toLex (x, p.count x) :: toLex (y, p.count y) ::
        (ordinalTagFrom (p ++ [x, y]) m ++ toLex (z, (p ++ [x, y] ++ m).count z) ::
          toLex (w, (p ++ [x, y] ++ m).count w) ::
            ordinalTagFrom (p ++ [x, y] ++ m ++ [z, w]) q) := by
  rw [ordinalTag_swap _ hxy, ordinalTagFrom_swap q hzw]

theorem ordinalTag_triple {p : List α} {x y z : α} (q : List α) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    ordinalTag (p ++ x :: y :: z :: q) =
      ordinalTag p ++ toLex (x, p.count x) :: toLex (y, p.count y) :: toLex (z, p.count z) ::
        ordinalTagFrom (p ++ [x, y, z]) q := by
  rw [ordinalTag_swap _ hxy, ordinalTagFrom]
  have hz : (p ++ [x, y]).count z = p.count z := by
    have h₁ : (x == z) = false := beq_false_of_ne hxz
    have h₂ : (y == z) = false := beq_false_of_ne hyz
    simp [List.count_append, List.count_cons, h₁, h₂]
  rw [hz]
  simp

/-- **Cells push forward to cells.** A square or hexagon of letters is a
square or hexagon of tags. -/
theorem cell_push {a b : MultiWord L σ} {z₁ z₂ : Zig LangWord.Adj a b} (h : LangWord.Cell z₁ z₂) :
    BasicWord.Cell (push toBasic (fun _ _ h => adj_iff.mp h) z₁)
      (push toBasic (fun _ _ h => adj_iff.mp h) z₂) := by
  cases h with
  | square p x y m z w q hu hu₁ hu₂ hd h₁ h₂ h₃ h₄ =>
    have hxy : x ≠ y := fun e => h₁.2 (by rw [hu, hu₁, e])
    have hzw : z ≠ w := fun e => h₃.2 (by rw [hu, hu₂, e])
    have pyx : (p ++ [y, x]).Perm (p ++ [x, y]) := List.Perm.append_left p (List.Perm.swap x y [])
    have pwz : (p ++ [x, y] ++ m ++ [w, z]).Perm (p ++ [x, y] ++ m ++ [z, w]) :=
      List.Perm.append_left _ (List.Perm.swap z w [])
    refine BasicWord.Cell.square (ordinalTag p) (toLex (x, p.count x)) (toLex (y, p.count y))
      (ordinalTagFrom (p ++ [x, y]) m) (toLex (z, (p ++ [x, y] ++ m).count z))
      (toLex (w, (p ++ [x, y] ++ m).count w)) (ordinalTagFrom (p ++ [x, y] ++ m ++ [z, w]) q)
      ?_ ?_ ?_ ?_ _ _ _ _
    · show ordinalTag a.1 = _
      rw [hu, ordinalTag_square q hxy hzw]
    · show ordinalTag _ = _
      rw [hu₁, ordinalTag_square q (Ne.symm hxy) hzw, ordinalTagFrom_perm m pyx,
        (pyx.append_right m).count_eq, (pyx.append_right m).count_eq,
        ordinalTagFrom_perm q ((pyx.append_right m).append_right [z, w])]
    · show ordinalTag _ = _
      rw [hu₂, ordinalTag_square q hxy (Ne.symm hzw), ordinalTagFrom_perm q pwz]
    · show ordinalTag _ = _
      rw [hd, ordinalTag_square q (Ne.symm hxy) (Ne.symm hzw), ordinalTagFrom_perm m pyx,
        (pyx.append_right m).count_eq, (pyx.append_right m).count_eq,
        ordinalTagFrom_perm q (((pyx.append_right m).append_right [w, z]).trans pwz)]
  | hexagon p x y z q hu ha₁ ha₂ hb₁ hb₂ hd h₁ h₂ h₃ h₄ h₅ h₆ =>
    obtain ⟨hxy, hxz, hyz⟩ := LangWord.Cell.hexagon_distinct ha₁ ha₂ hd hu h₁ h₂ h₃
    have hp : ∀ {l : List α}, l.Perm [x, y, z] →
        ordinalTagFrom (p ++ l) q = ordinalTagFrom (p ++ [x, y, z]) q :=
      fun h => ordinalTagFrom_perm q (List.Perm.append_left p h)
    have pyzx : [y, z, x].Perm [x, y, z] :=
      ((List.Perm.swap x z []).cons y).trans (List.Perm.swap x y [z])
    refine BasicWord.Cell.hexagon (ordinalTag p) (toLex (x, p.count x)) (toLex (y, p.count y))
      (toLex (z, p.count z)) (ordinalTagFrom (p ++ [x, y, z]) q) ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ _
    · show ordinalTag _ = _
      rw [hu, ordinalTag_triple q hxy hxz hyz]
    · show ordinalTag _ = _
      rw [ha₁, ordinalTag_triple q (Ne.symm hxy) hyz hxz, hp (List.Perm.swap x y [z])]
    · show ordinalTag _ = _
      rw [ha₂, ordinalTag_triple q hyz (Ne.symm hxy) (Ne.symm hxz), hp pyzx]
    · show ordinalTag _ = _
      rw [hb₁, ordinalTag_triple q hxz hxy (Ne.symm hyz), hp ((List.Perm.swap y z []).cons x)]
    · show ordinalTag _ = _
      rw [hb₂, ordinalTag_triple q (Ne.symm hxz) (Ne.symm hyz) hxy,
        hp ((List.Perm.swap x z [y]).trans ((List.Perm.swap y z []).cons x))]
    · show ordinalTag _ = _
      rw [hd, ordinalTag_triple q (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy),
        hp ((List.Perm.swap y z [x]).trans pyzx)]

/-- **Homotopy is the same on both sides.** Two zigzags of legal words
are homotopic exactly when their tag images are homotopic in the
lift. -/
theorem htpy_iff_push {u v : MultiWord L σ} (p q : Zig LangWord.Adj u v) :
    Htpy LangWord.Adj LangWord.Cell p q ↔
      Htpy BasicWord.Adj BasicWord.Cell (push toBasic (fun _ _ h => adj_iff.mp h) p)
        (push toBasic (fun _ _ h => adj_iff.mp h) q) :=
  ⟨htpy_push _ _ cell_push, fun _ => multi_word_coherent p q⟩

end Correspondence

/-! ## The tagged pair metric and the score quotient -/

/-- One step: a swap of two distinct adjacent letters into an admitted
word. -/
def MStep (legal : List α → Prop) (w w' : List α) : Prop := AdjSwap w w' ∧ w ≠ w' ∧ legal w'

/-- A counted path of steps. -/
inductive MPath (legal : List α → Prop) : ℕ → List α → List α → Prop
  | refl (w : List α) : MPath legal 0 w w
  | tail {n : ℕ} {w w' w'' : List α} : MPath legal n w w' → MStep legal w' w'' →
      MPath legal (n + 1) w w''

omit [DecidableEq α] in
theorem MPath.perm {legal : List α → Prop} {n : ℕ} {u v : List α} (p : MPath legal n u v) :
    u.Perm v := by
  induction p with
  | refl _ => exact List.Perm.refl _
  | tail _ s ih => exact ih.trans s.1.perm

/-- The tagged inversion count: pairs of matched copies that two words
order oppositely, the `j`-th copy of a letter matched to the `j`-th. -/
def taggedInversions (u t : List α) : ℕ := inversions (ordinalTag u) (ordinalTag t)

section Metric

variable (L : MultiLanguage α)

theorem mpath_of_path : ∀ {n : ℕ} {s t : List (α ×ₗ ℕ)},
    Basic (lift L) s → FiberConnectivity.Path (lift L) n s t →
      MPath L.legal n (untag s) (untag t) := by
  intro n s t hs p
  induction p with
  | refl _ => exact MPath.refl _
  | @tail n w w' w'' p st ih =>
    have hb' : Basic (lift L) w' := p.basic_right hs
    obtain ⟨hl'', ht''⟩ := untag_basic L st.2
    obtain ⟨-, ht'⟩ := untag_basic L hb'
    refine MPath.tail (ih hs) ⟨adjSwap_untag st.1, fun h => ?_, hl''⟩
    have hsw := st.1
    rw [← ht', ← ht'', h] at hsw
    obtain ⟨p, x, y, q, h₁, h₂⟩ := hsw
    rw [h₁] at h₂
    have hnd := nodup_ordinalTag (untag w'')
    rw [h₁] at hnd
    simp only [List.append_cancel_left_eq, List.cons.injEq] at h₂
    rw [h₂.1] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 List.mem_cons_self

theorem path_of_mpath : ∀ {n : ℕ} {u v : List α},
    MPath L.legal n u v → FiberConnectivity.Path (lift L) n (ordinalTag u) (ordinalTag v) := by
  intro n u v p
  induction p with
  | refl _ => exact FiberConnectivity.Path.refl _
  | tail _ s ih =>
    exact FiberConnectivity.Path.tail ih
      ⟨adjSwap_ordinalTag s.1 s.2.1, (basic_ordinalTag_iff L _).mpr s.2.2⟩

/-- **The tagged pair metric.** Between two legal words of one score,
the least number of swaps of distinct adjacent letters through legal
words is the tagged inversion count. -/
theorem multi_dist_eq_tagged_inversions {u t : List α} (hu : L.legal u) (ht : L.legal t)
    (h : u.Perm t) :
    MPath L.legal (taggedInversions u t) u t ∧
      ∀ n, MPath L.legal n u t → taggedInversions u t ≤ n := by
  have hb := (basic_ordinalTag_iff L u).mpr hu
  have hbt := (basic_ordinalTag_iff L t).mpr ht
  obtain ⟨p, hmin⟩ := dist_eq_inversions (lift L) hb hbt (toFinset_ordinalTag_eq_iff.mpr h)
  refine ⟨?_, fun n q => hmin n (path_of_mpath L q)⟩
  have := mpath_of_path L hb p
  rwa [untag_ordinalTag, untag_ordinalTag] at this

/-- **Classes are scores.** Two legal words are joined by swaps of
distinct adjacent letters through legal words exactly when they have
one score. -/
theorem multi_connected_iff_score {u v : List α} (hu : L.legal u) (hv : L.legal v) :
    (∃ n, MPath L.legal n u v) ↔ score u = score v := by
  rw [score_eq_iff_perm]
  exact ⟨fun ⟨_, p⟩ => p.perm, fun h => ⟨_, (multi_dist_eq_tagged_inversions L hu hv h).1⟩⟩

end Metric

/-! ## The area formula

`copiesBefore w a b l` counts the copies of `a` before the `l`-th copy
of `b`, copies counted from zero as in the lift. Two tags of distinct
letters are ordered by this count, and two copies of one letter never
change order. So the tagged inversion count of two words of one score
is a sum of interval sizes over letter pairs. -/

/-- The copies of `a` before the `l`-th copy of `b` in `w`, counted
from zero. The `l`-th copy of `b` sits at the position of the tag
`(b, l)`. -/
def copiesBefore (w : List α) (a b : α) (l : ℕ) : ℕ :=
  (w.take ((ordinalTag w).idxOf (toLex (b, l)))).count a

omit [DecidableEq α] in
/-- A member of a list lies before position `j` exactly when it is in
the first `j` entries. -/
theorem idxOf_lt_iff_mem_take {β : Type*} [BEq β] [LawfulBEq β] {l : List β} {x : β} (hx : x ∈ l)
    (j : ℕ) : l.idxOf x < j ↔ x ∈ l.take j := by
  have hl := List.idxOf_lt_length_iff.mpr hx
  constructor
  · intro h
    have hlt : l.idxOf x < (l.take j).length := by rw [List.length_take]; omega
    have he : (l.take j)[l.idxOf x] = x := by rw [List.getElem_take, List.getElem_idxOf]
    rw [← he]
    exact List.getElem_mem hlt
  · intro h
    have := List.idxOf_lt_length_iff.mpr h
    rw [← List.take_append_drop j l, List.idxOf_append_of_mem h]
    exact lt_of_lt_of_le this (List.length_take_le _ _)

/-- The tag `(a, k)` of a word lies before position `j` exactly when
the first `j` letters hold more than `k` copies of `a`. -/
theorem idxOf_tag_lt_iff (w : List α) {a : α} {k : ℕ} (hk : k < w.count a) (j : ℕ) :
    (ordinalTag w).idxOf (toLex (a, k)) < j ↔ k < (w.take j).count a := by
  rw [idxOf_lt_iff_mem_take ((mem_ordinalTag w a k).mpr hk), ordinalTag_take, mem_ordinalTag]

/-- **Copies are in order.** Before the `l`-th copy of `a` there are
exactly `l` copies of `a`. -/
theorem copiesBefore_self (w : List α) {a : α} {l : ℕ} (hl : l < w.count a) :
    copiesBefore w a a l = l := by
  have h₁ := idxOf_tag_lt_iff w hl ((ordinalTag w).idxOf (toLex (a, l)))
  have h₂ := idxOf_tag_lt_iff w hl ((ordinalTag w).idxOf (toLex (a, l)) + 1)
  simp only [lt_irrefl, false_iff, not_lt, Nat.lt_succ_self, true_iff] at h₁ h₂
  have h₃ : (w.take ((ordinalTag w).idxOf (toLex (a, l)) + 1)).count a ≤
      (w.take ((ordinalTag w).idxOf (toLex (a, l)))).count a + 1 := by
    rw [List.take_add_one, List.count_append]
    cases w[(ordinalTag w).idxOf (toLex (a, l))]? <;> simp [List.count_singleton]; split <;> omega
  unfold copiesBefore
  omega

/-- The copies before a position are at most the copies in the word. -/
theorem copiesBefore_le (w : List α) (a b : α) (l : ℕ) : copiesBefore w a b l ≤ w.count a :=
  (List.take_sublist _ _).count_le a

/-- The index of a tag does not depend on which lawful equality test
reads it. -/
theorem idxOf_tag_decEq (l : List (α ×ₗ ℕ)) (x : α ×ₗ ℕ) :
    @List.idxOf _ instBEqOfDecidableEq x l = l.idxOf x := by
  congr 1
  exact lawful_beq_subsingleton _ _

omit [DecidableEq α] in
/-- **Inversions as a pair count.** For a duplicate-free word, the
inversion count against a target is the number of pairs the word and
the target order oppositely. -/
theorem inversions_eq_sum {β : Type*} [DecidableEq β] :
    ∀ (U T : List β), U.Nodup →
      inversions U T = ∑ x ∈ U.toFinset, ∑ y ∈ U.toFinset,
        if U.idxOf x < U.idxOf y ∧ T.idxOf y < T.idxOf x then 1 else 0
  | [], _, _ => rfl
  | x :: U, T, h => by
    obtain ⟨hx, hU⟩ := List.nodup_cons.mp h
    have hxs : x ∉ U.toFinset := by simpa using hx
    have hne : ∀ p ∈ U.toFinset, (x :: U).idxOf p = U.idxOf p + 1 := fun p hp =>
      List.idxOf_cons_ne U fun h => hx (h ▸ List.mem_toFinset.mp hp)
    have hfirst : inversions (x :: U) T =
        (U.filter fun y => T.idxOf y < T.idxOf x).length + inversions U T := by
      simp only [inversions, rank, List.map_cons, inv_cons, List.filter_map, List.length_map]
      rfl
    rw [hfirst, inversions_eq_sum U T hU, List.toFinset_cons, Finset.sum_insert hxs]
    simp only [Finset.sum_insert hxs, List.idxOf_cons_self, lt_irrefl, false_and, if_false,
      zero_add]
    rw [Finset.sum_add_distrib]
    have e₁ : ∑ y ∈ U.toFinset, (if 0 < (x :: U).idxOf y ∧ T.idxOf y < T.idxOf x then 1 else 0)
        = (U.filter fun y => T.idxOf y < T.idxOf x).length := by
      rw [← List.toFinset_card_of_nodup (hU.filter _), List.toFinset_filter, Finset.card_filter]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [hne y hy]
      simp
    have e₂ : ∑ p ∈ U.toFinset,
        (if (x :: U).idxOf p < 0 ∧ T.idxOf x < T.idxOf p then 1 else 0) = 0 := by
      simp
    have e₃ : ∑ p ∈ U.toFinset, ∑ y ∈ U.toFinset,
        (if (x :: U).idxOf p < (x :: U).idxOf y ∧ T.idxOf y < T.idxOf p then 1 else 0) =
        ∑ p ∈ U.toFinset, ∑ y ∈ U.toFinset,
          (if U.idxOf p < U.idxOf y ∧ T.idxOf y < T.idxOf p then 1 else 0) := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun y hy => ?_
      rw [hne p hp, hne y hy]
      simp
    rw [e₁, e₂, e₃, zero_add]

/-- Counting an interval of copies: the `k < n` with `y ≤ k < x` number
`x - y` when `x ≤ n`. -/
theorem sum_range_ite_lt (n x y : ℕ) (hx : x ≤ n) :
    ∑ k ∈ Finset.range n, (if k < x ∧ ¬k < y then 1 else 0) = x - y := by
  rw [Finset.sum_boole, Nat.cast_id]
  have : (Finset.range n).filter (fun k => k < x ∧ ¬k < y) = Finset.Ico y x := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

omit [DecidableEq α] in
/-- A double sum over a finite set with a zero diagonal is a sum over
the pairs `a < b` of both orders. -/
theorem sum_sum_eq_sum_lt [LinearOrder α] (s : Finset α) (g : α → α → ℕ)
    (hg : ∀ a ∈ s, g a a = 0) :
    ∑ a ∈ s, ∑ b ∈ s, g a b = ∑ a ∈ s, ∑ b ∈ s with a < b, (g a b + g b a) := by
  have hsplit : ∀ a ∈ s, ∀ b ∈ s,
      g a b = (if a < b then g a b else 0) + (if b < a then g a b else 0) := by
    intro a ha b _
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hg a ha]
    · simp [h, not_lt.mpr h.le]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsplit a ha b hb]
  simp only [Finset.sum_add_distrib, Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]


/-- **The area formula (W-c).** Between two words of one score, the
tagged inversion count is the sum, over the letter pairs `a < b` and
the copies `l` of `b`, of the absolute difference of the two counts of
copies of `a` before the `l`-th copy of `b`. -/
theorem taggedInversions_eq_sum_abs [LinearOrder α] {u t : List α} (h : score u = score t) :
    taggedInversions u t = ∑ a ∈ u.toFinset, ∑ b ∈ u.toFinset with a < b,
      ∑ l ∈ Finset.range (u.count b),
        (max (copiesBefore u a b l) (copiesBefore t a b l) -
          min (copiesBefore u a b l) (copiesBefore t a b l)) := by
  have hc : ∀ a, t.count a = u.count a := fun a => (DFunLike.congr_fun h a).symm
  have hmu : ∀ a k, k < u.count a → toLex (a, k) ∈ ordinalTag u := fun a k hk =>
    (mem_ordinalTag u a k).mpr hk
  have hmt : ∀ a k, k < u.count a → toLex (a, k) ∈ ordinalTag t := fun a k hk =>
    (mem_ordinalTag t a k).mpr (by rw [hc]; exact hk)
  have hut : ∀ a k, k < u.count a → k < t.count a := fun a k hk => by rw [hc]; exact hk
  -- the pair term
  let c : α ×ₗ ℕ → α ×ₗ ℕ → ℕ := fun x y =>
    if (ordinalTag u).idxOf x < (ordinalTag u).idxOf y ∧
      (ordinalTag t).idxOf y < (ordinalTag t).idxOf x then 1 else 0
  let G : α → α → ℕ := fun a b =>
    ∑ k ∈ Finset.range (u.count a), ∑ l ∈ Finset.range (u.count b), c (toLex (a, k)) (toLex (b, l))
  have hasymm : ∀ (w : List α) (x y : α ×ₗ ℕ), x ∈ ordinalTag w → y ∈ ordinalTag w → x ≠ y →
      ((ordinalTag w).idxOf y < (ordinalTag w).idxOf x ↔
        ¬(ordinalTag w).idxOf x < (ordinalTag w).idxOf y) := by
    intro w x y hx hy hxy
    have := idxOf_ne_of_ne hx hy hxy
    rw [idxOf_tag_decEq, idxOf_tag_decEq] at this
    omega
  have hne : ∀ (a b : α) (k l : ℕ), a ≠ b → toLex (a, k) ≠ toLex (b, l) := fun a b k l hab h =>
    hab (congrArg Prod.fst (toLex_inj.mp h))
  have step : taggedInversions u t = ∑ a ∈ u.toFinset, ∑ b ∈ u.toFinset, G a b := by
    rw [taggedInversions, inversions_eq_sum _ _ (nodup_ordinalTag u), toFinset_ordinalTag,
      sum_occSupport, support_score]
    simp only [idxOf_tag_decEq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [sum_occSupport, support_score, score_apply]
    exact Finset.sum_comm
  have hdiag : ∀ a ∈ u.toFinset, G a a = 0 := by
    intro a _
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hk hl
    have h₁ := idxOf_tag_lt_iff u hk ((ordinalTag u).idxOf (toLex (a, l)))
    have h₂ := idxOf_tag_lt_iff t (hut a l hl) ((ordinalTag t).idxOf (toLex (a, k)))
    have e₁ := copiesBefore_self u hl
    have e₂ := copiesBefore_self t (hut a k hk)
    unfold copiesBefore at e₁ e₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    simp only [c, h₁, h₂]
    split <;> omega
  -- first form: sum over copies of `a`
  have hF₁ : ∀ a b, a ≠ b → G a b = ∑ l ∈ Finset.range (u.count b),
      (copiesBefore u a b l - copiesBefore t a b l) := by
    intro a b hab
    simp only [G]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [← sum_range_ite_lt (u.count a) _ _ (copiesBefore_le u a b l)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h₁ := idxOf_tag_lt_iff u hk ((ordinalTag u).idxOf (toLex (b, l)))
    have h₂ := idxOf_tag_lt_iff t (hut a k hk) ((ordinalTag t).idxOf (toLex (b, l)))
    have h₃ := hasymm t _ _ (hmt a k hk) (hmt b l hl) (hne a b k l hab)
    simp only [c, h₃, h₁, h₂]
    rfl
  -- second form: sum over copies of `b`
  have hF₂ : ∀ a b, a ≠ b → G a b = ∑ k ∈ Finset.range (u.count a),
      (copiesBefore t b a k - copiesBefore u b a k) := by
    intro a b hab
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hle : copiesBefore t b a k ≤ u.count b := hc b ▸ copiesBefore_le t b a k
    rw [← sum_range_ite_lt (u.count b) _ _ hle]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    have h₁ := idxOf_tag_lt_iff u hl ((ordinalTag u).idxOf (toLex (a, k)))
    have h₂ := idxOf_tag_lt_iff t (hut b l hl) ((ordinalTag t).idxOf (toLex (a, k)))
    have h₃ := hasymm u _ _ (hmu b l hl) (hmu a k hk) (hne b a l k (Ne.symm hab))
    simp only [c, h₃, h₁, h₂]
    unfold copiesBefore
    split_ifs <;> omega
  rw [step, sum_sum_eq_sum_lt _ G hdiag]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
  have hab : a ≠ b := ne_of_lt (Finset.mem_filter.mp hb).2
  rw [hF₁ a b hab, hF₂ b a (Ne.symm hab), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  omega

/-! ## Letter-first leastness

Under a linear order on letters, `α ×ₗ ℕ` orders tags by letter, then
by copy. The erased canonical word of the lift is the lexicographically
least legal word of its score. -/

/-- Lexicographic order on tags of words gives lexicographic order on
the words: at the first difference, the copy counts agree, so the
letters differ. -/
theorem lex_of_lex_ordinalTagFrom [LinearOrder α] :
    ∀ (pre u v : List α), List.Lex (· < ·) (ordinalTagFrom pre u) (ordinalTagFrom pre v) →
      List.Lex (· < ·) u v
  | _, [], [], h => absurd h List.not_lex_nil
  | _, [], _ :: _, _ => List.Lex.nil
  | _, _ :: _, [], h => absurd h List.not_lex_nil
  | pre, a :: u, b :: v, h => by
    rw [ordinalTagFrom, ordinalTagFrom, List.cons_lex_cons_iff] at h
    rcases h with h | ⟨he, h⟩
    · rw [Prod.Lex.toLex_lt_toLex] at h
      rcases h with h | ⟨rfl, h⟩
      · exact List.Lex.rel h
      · exact absurd h (lt_irrefl _)
    · rw [toLex_inj, Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact List.Lex.cons (lex_of_lex_ordinalTagFrom (pre ++ [a]) u v h)

section Canon

variable [LinearOrder α] (L : MultiLanguage α) [DecidablePred (lift L).Feasible]

/-- The canonical word of a score: the erasure of the canonical word of
its occurrence support in the lift. -/
def multiCanon (σ : α →₀ ℕ) : List α := untag (canon (lift L) (occSupport σ))

omit [LinearOrder α] [DecidablePred (lift L).Feasible] in
theorem spanned_occSupport {σ : α →₀ ℕ} (hσ : Attainable L σ) :
    Spanned (lift L) (occSupport σ) := by
  obtain ⟨w, hw, rfl⟩ := hσ
  exact ⟨ordinalTag w, (basic_ordinalTag_iff L w).mpr hw, toFinset_ordinalTag w⟩

/-- The canonical word of an attainable score is legal and has that
score. -/
theorem multiCanon_legal {σ : α →₀ ℕ} (hσ : Attainable L σ) :
    L.legal (multiCanon L σ) ∧ score (multiCanon L σ) = σ := by
  have hX := spanned_occSupport L hσ
  obtain ⟨hl, ht⟩ := untag_basic L (canon_basic (lift L) hX)
  refine ⟨hl, occSupport_injective ?_⟩
  rw [← toFinset_ordinalTag, multiCanon, ht, canon_toFinset (lift L) hX]

/-- **Letter-first leastness.** The canonical word of an attainable
score is the lexicographically least legal word of that score. -/
theorem multi_canon_lex {σ : α →₀ ℕ} (hσ : Attainable L σ) {w : List α} (hw : L.legal w)
    (hws : score w = σ) : w = multiCanon L σ ∨ List.Lex (· < ·) (multiCanon L σ) w := by
  have hX := spanned_occSupport L hσ
  have ht := (untag_basic L (canon_basic (lift L) hX)).2
  rcases canon_lex_least (lift L) hX ((basic_ordinalTag_iff L w).mpr hw)
    (by rw [toFinset_ordinalTag, hws]) with h | h
  · left
    rw [multiCanon, ← h, untag_ordinalTag]
  · right
    rw [← ht] at h
    exact lex_of_lex_ordinalTagFrom [] _ _ h

/-- **Canonical prefix (W-e).** For attainable `p ≤ q`, the canonical
word of `p` is a literal prefix of the canonical word of `q` exactly
when the first `N(p)` letters of the canonical word of `q` have score
`p`, where `N(p)` is the total of `p`. -/
theorem multiCanon_prefix_iff {p q : α →₀ ℕ} (hp : Attainable L p) (hq : Attainable L q)
    (hpq : p ≤ q) :
    multiCanon L p <+: multiCanon L q ↔
      score ((multiCanon L q).take (p.sum fun _ n => n)) = p := by
  have hA := spanned_occSupport L hp
  have hX := spanned_occSupport L hq
  have htA : ordinalTag (multiCanon L p) = canon (lift L) (occSupport p) :=
    (untag_basic L (canon_basic (lift L) hA)).2
  have htX : ordinalTag (multiCanon L q) = canon (lift L) (occSupport q) :=
    (untag_basic L (canon_basic (lift L) hX)).2
  have key : multiCanon L p <+: multiCanon L q ↔
      canon (lift L) (occSupport p) <+: canon (lift L) (occSupport q) := by
    constructor
    · rintro ⟨r, hr⟩
      rw [← htA, ← htX]
      exact ⟨ordinalTagFrom (multiCanon L p) r, by rw [← ordinalTag_append, hr]⟩
    · intro h
      exact h.map _
  rw [key, canon_prefix_iff (lift L) hA (occSupport_mono hpq), ← htX, ordinalTag_take,
    toFinset_ordinalTag, card_occSupport]
  exact ⟨fun h => occSupport_injective h, fun h => by rw [h]⟩

end Canon

/-! ## The commuting labelled diamond

A deterministic machine with partial steps. Its language is the set of
words it can run from its start state. A reachable commuting labelled
diamond implies the three axioms, hence coherence by the lift. The
converse fails (`resetMachine_axioms_not_diamond`), and ordinary
confluence is not sufficient (`s1_row`). -/

section Machine

variable {Q : Type*} (δ : Q → α → Option Q) (q₀ : Q)

/-- The state after a word, when every step is defined. -/
def runFrom : Q → List α → Option Q
  | q, [] => some q
  | q, a :: w => (δ q a).bind fun q' => runFrom q' w

/-- The words a machine can run from its start state. -/
def MachineLegal (w : List α) : Prop := ∃ q, runFrom δ q₀ w = some q

/-- The states that some word reaches. -/
def ReachableState (q : Q) : Prop := ∃ u, runFrom δ q₀ u = some q

/-- **The commuting labelled diamond**, on reachable states: two enabled
distinct letters stay enabled in either order, and the two orders reach
one state. -/
def CommutingDiamond : Prop :=
  ∀ q, ReachableState δ q₀ q → ∀ a b qa qb, a ≠ b → δ q a = some qa → δ q b = some qb →
    ∃ r, δ qa b = some r ∧ δ qb a = some r

variable {δ q₀}

omit [DecidableEq α] in
theorem runFrom_append : ∀ (q : Q) (u v : List α),
    runFrom δ q (u ++ v) = (runFrom δ q u).bind fun q' => runFrom δ q' v
  | _, [], _ => rfl
  | q, a :: u, v => by
    simp only [List.cons_append, runFrom]
    cases δ q a with
    | none => rfl
    | some q' => exact runFrom_append q' u v

omit [DecidableEq α] in
theorem reachableState_step {q q' : Q} {a : α} (hq : ReachableState δ q₀ q)
    (h : δ q a = some q') : ReachableState δ q₀ q' := by
  obtain ⟨u, hu⟩ := hq
  exact ⟨u ++ [a], by rw [runFrom_append, hu]; simp [runFrom, h]⟩

omit [DecidableEq α] in
theorem reachableState_run {q q' : Q} {w : List α} (hq : ReachableState δ q₀ q)
    (h : runFrom δ q w = some q') : ReachableState δ q₀ q' := by
  obtain ⟨u, hu⟩ := hq
  exact ⟨u ++ w, by rw [runFrom_append, hu]; exact h⟩

omit [DecidableEq α] in
theorem runFrom_concat (q : Q) (u : List α) (a : α) :
    runFrom δ q (u ++ [a]) = (runFrom δ q u).bind fun q' => δ q' a := by
  rw [runFrom_append]
  congr 1
  funext q'
  simp only [runFrom]
  cases δ q' a <;> rfl

omit [DecidableEq α] in
/-- **Bubbling.** Under the diamond, a letter enabled at a reachable
state stays enabled along a word free of it, and moving it to the front
reaches the same state. -/
theorem bubble (h : CommutingDiamond δ q₀) {a : α} :
    ∀ {q qa s : Q} (v : List α), ReachableState δ q₀ q → δ q a = some qa → a ∉ v →
      runFrom δ q v = some s → ∃ s', δ s a = some s' ∧ runFrom δ qa v = some s'
  | _, qa, _, [], _, ha, _, hv => by
    simp only [runFrom, Option.some.injEq] at hv
    subst hv
    exact ⟨qa, ha, rfl⟩
  | q, qa, s, b :: v, hq, ha, hav, hv => by
    simp only [runFrom, Option.bind_eq_some_iff] at hv
    obtain ⟨qb, hb, hv⟩ := hv
    have hab : a ≠ b := fun e => hav (e ▸ List.mem_cons_self)
    obtain ⟨r, hr₁, hr₂⟩ := h q hq a b qa qb hab ha hb
    obtain ⟨s', hs', hrun⟩ := bubble h v (reachableState_step hq hb) hr₂
      (fun e => hav (List.mem_cons_of_mem b e)) hv
    exact ⟨s', hs', by simp only [runFrom, hr₁, Option.bind_some]; exact hrun⟩

/-- A member splits a list at its first copy. -/
theorem exists_split_first {a : α} : ∀ {v : List α}, a ∈ v → ∃ v₁ v₂, v = v₁ ++ a :: v₂ ∧ a ∉ v₁
  | b :: v, h => by
    by_cases hab : b = a
    · exact ⟨[], v, by rw [hab]; rfl, List.not_mem_nil⟩
    · obtain ⟨v₁, v₂, rfl, hv₁⟩ :=
        exists_split_first ((List.mem_cons.mp h).resolve_left (Ne.symm hab))
      refine ⟨b :: v₁, v₂, rfl, ?_⟩
      rw [List.mem_cons, not_or]
      exact ⟨Ne.symm hab, hv₁⟩

/-- **Equal scores reach equal states.** Under the diamond, two runnable
words of one score from a reachable state end in the same state. -/
theorem runFrom_eq_of_perm (h : CommutingDiamond δ q₀) :
    ∀ {q s t : Q} (u v : List α), ReachableState δ q₀ q → runFrom δ q u = some s →
      runFrom δ q v = some t → u.Perm v → s = t
  | _, s, t, [], v, _, hu, hv, hp => by
    rw [List.nil_perm.mp hp] at hv
    simp only [runFrom, Option.some.injEq] at hu hv
    rw [← hu, hv]
  | q, s, t, a :: u, v, hq, hu, hv, hp => by
    simp only [runFrom, Option.bind_eq_some_iff] at hu
    obtain ⟨qa, ha, hu⟩ := hu
    obtain ⟨v₁, v₂, rfl, hav₁⟩ := exists_split_first (hp.subset List.mem_cons_self)
    rw [runFrom_append, Option.bind_eq_some_iff] at hv
    obtain ⟨s₁, hs₁, hv⟩ := hv
    simp only [runFrom, Option.bind_eq_some_iff] at hv
    obtain ⟨sa, hsa, hv⟩ := hv
    obtain ⟨s', hs', hrun⟩ := bubble h v₁ hq ha hav₁ hs₁
    rw [hsa, Option.some.injEq] at hs'
    subst hs'
    have hrun' : runFrom δ qa (v₁ ++ v₂) = some t := by
      rw [runFrom_append, hrun, Option.bind_some]
      exact hv
    exact runFrom_eq_of_perm h u (v₁ ++ v₂) (reachableState_step hq ha) hu hrun'
      ((List.perm_cons a).mp (hp.trans List.perm_middle))

/-- **The diamond implies the axioms.** A deterministic machine with a
commuting labelled diamond on its reachable states runs a rooted,
hereditary, locally free, permutable language. -/
theorem axioms_of_commutingDiamond (h : CommutingDiamond δ q₀) :
    MachineLegal δ q₀ [] ∧ Hereditary (MachineLegal δ q₀) ∧ LocallyFree (MachineLegal δ q₀) ∧
      Permutable (MachineLegal δ q₀) := by
  refine ⟨⟨q₀, rfl⟩, ?_, ?_, ?_⟩
  · rintro u v ⟨q, hq⟩
    rw [runFrom_append, Option.bind_eq_some_iff] at hq
    obtain ⟨q', hq', -⟩ := hq
    exact ⟨q', hq'⟩
  · rintro u a b hab ⟨qa', ha⟩ ⟨qb', hb⟩
    rw [runFrom_concat, Option.bind_eq_some_iff] at ha hb
    obtain ⟨q, hq, ha⟩ := ha
    obtain ⟨q', hq', hb⟩ := hb
    rw [hq, Option.some.injEq] at hq'
    subst hq'
    obtain ⟨r, hr, -⟩ := h q ⟨u, hq⟩ a b qa' qb' hab ha hb
    refine ⟨r, ?_⟩
    rw [show u ++ [a, b] = (u ++ [a]) ++ [b] by simp, runFrom_concat, runFrom_concat, hq]
    simp [ha, hr]
  · rintro u v a ⟨s, hs⟩ ⟨t, ht⟩ hsc ⟨r, hr⟩
    have hst := runFrom_eq_of_perm h u v ⟨[], rfl⟩ hs ht (score_eq_iff_perm.mp hsc)
    subst hst
    refine ⟨r, ?_⟩
    rw [runFrom_concat] at hr ⊢
    rwa [ht, ← hs]

/-- The language of a machine with a commuting labelled diamond. -/
def ofMachine (h : CommutingDiamond δ q₀) : MultiLanguage α where
  legal := MachineLegal δ q₀
  root := (axioms_of_commutingDiamond h).1
  hered := (axioms_of_commutingDiamond h).2.1
  locFree := (axioms_of_commutingDiamond h).2.2.1
  perm := (axioms_of_commutingDiamond h).2.2.2

/-- **Coherence under the diamond.** For a machine with a commuting
labelled diamond, any two zigzags of swaps between runnable words of
one score are homotopic. -/
theorem diamond_word_coherent (h : CommutingDiamond δ q₀) {σ : α →₀ ℕ}
    {u v : MultiWord (ofMachine h) σ} (p q : Zig LangWord.Adj u v) :
    Htpy LangWord.Adj LangWord.Cell p q :=
  multi_word_coherent p q

end Machine

/-! ## Exhibits

Finite languages are given by their word lists. Each separator keeps
two axioms and drops the third; the reset machine runs a language with
all three axioms and no diamond; the H2-S1 language is confluent with
unit counts and has a loop that no square, hexagon, or cancellation
fills. -/

section Exhibits

omit [DecidableEq α] in
theorem hereditary_of_mem {S : List (List α)}
    (h : ∀ w ∈ S, ∀ i ∈ List.range (w.length + 1), w.take i ∈ S) : Hereditary (· ∈ S) := by
  intro u v huv
  have := h _ huv u.length (List.mem_range.mpr (by simp))
  simpa using this

omit [DecidableEq α] in
theorem locallyFree_of_mem {S : List (List α)} (hH : Hereditary (· ∈ S))
    (h : ∀ u ∈ S, ∀ a b, a ≠ b → u ++ [a] ∈ S → u ++ [b] ∈ S → u ++ [a, b] ∈ S) :
    LocallyFree (· ∈ S) :=
  fun u a b hab ha hb => h u (hH u [a] ha) a b hab ha hb

theorem permutable_of_mem {S : List (List α)}
    (h : ∀ u ∈ S, ∀ v ∈ S, u.Perm v → ∀ a, u ++ [a] ∈ S → v ++ [a] ∈ S) : Permutable (· ∈ S) :=
  fun u v a hu hv hs ha => h u hu v hv (score_eq_iff_perm.mp hs) a ha

omit [DecidableEq α] in
/-- A word whose admitted swaps of distinct letters all leave the
language is isolated. -/
theorem MPath.eq_of_isolated {legal : List α → Prop} {w : List α}
    (h : ∀ x ∈ adjSwaps w, legal x → x = w) {n : ℕ} {w' : List α} (p : MPath legal n w w') :
    w' = w := by
  induction p with
  | refl _ => rfl
  | tail _ s ih =>
    have e := ih h
    subst e
    exact absurd (h _ (adjSwap_iff_mem.mp s.1) s.2.2).symm s.2.1

/-- Prefixes of `aab` and `baa`, with `a = 0` and `b = 1`. -/
def dropLF : List (List (Fin 2)) := [[], [0], [0, 0], [0, 0, 1], [1], [1, 0], [1, 0, 0]]

/-- **Local freedom is needed.** The prefixes of `aab` and `baa` are
hereditary and permutable, not locally free, and the two words of score
`(2, 1)` are not joined. -/
theorem dropLF_row :
    Hereditary (· ∈ dropLF) ∧ Permutable (· ∈ dropLF) ∧ ¬LocallyFree (· ∈ dropLF) ∧
      ¬∃ n, MPath (· ∈ dropLF) n [0, 0, 1] [1, 0, 0] := by
  refine ⟨hereditary_of_mem (by decide), permutable_of_mem (by decide), fun h => ?_, ?_⟩
  · exact absurd (h [] 0 1 (by decide) (by decide) (by decide)) (by decide)
  · rintro ⟨n, p⟩
    exact absurd (MPath.eq_of_isolated (by decide) p) (by decide)

/-- Prefixes of `abab` and `baba`. -/
def dropPM : List (List (Fin 2)) :=
  [[], [0], [0, 1], [0, 1, 0], [0, 1, 0, 1], [1], [1, 0], [1, 0, 1], [1, 0, 1, 0]]

/-- **Permutability is needed.** The prefixes of `abab` and `baba` are
hereditary and locally free, not permutable, and the two words of score
`(2, 2)` are not joined. -/
theorem dropPM_row :
    Hereditary (· ∈ dropPM) ∧ LocallyFree (· ∈ dropPM) ∧ ¬Permutable (· ∈ dropPM) ∧
      ¬∃ n, MPath (· ∈ dropPM) n [0, 1, 0, 1] [1, 0, 1, 0] := by
  have hH : Hereditary (· ∈ dropPM) := hereditary_of_mem (by decide)
  refine ⟨hH, locallyFree_of_mem hH (by decide), fun h => ?_, ?_⟩
  · exact absurd (h [0, 1] [1, 0] 0 (by decide) (by decide)
      (score_eq_iff_perm.mpr (by decide)) (by decide)) (by decide)
  · rintro ⟨n, p⟩
    exact absurd (MPath.eq_of_isolated (by decide) p) (by decide)

/-- Prefixes of `aba` and `bab`. -/
def maxFail : List (List (Fin 2)) := [[], [0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1]]

/-- **Permutability is needed for max closure.** The prefixes of `aba`
and `bab` are hereditary and locally free and not permutable; the
scores `(2, 1)` and `(1, 2)` are attained, and their maximum `(2, 2)` is
not. -/
theorem maxFail_row :
    Hereditary (· ∈ maxFail) ∧ LocallyFree (· ∈ maxFail) ∧ ¬Permutable (· ∈ maxFail) ∧
      (∃ w ∈ maxFail, score w = score [0, 0, 1]) ∧ (∃ w ∈ maxFail, score w = score [0, 1, 1]) ∧
      ¬∃ w ∈ maxFail, score w = score [0, 0, 1, 1] := by
  have hH : Hereditary (· ∈ maxFail) := hereditary_of_mem (by decide)
  simp only [score_eq_iff_perm]
  refine ⟨hH, locallyFree_of_mem hH (by decide), fun h => ?_, by decide, by decide, by decide⟩
  exact absurd (h [0, 1] [1, 0] 0 (by decide) (by decide)
    (score_eq_iff_perm.mpr (by decide)) (by decide)) (by decide)

/-- The duplicate-free words form a language with repetition. -/
def nodupLanguage (α : Type*) [DecidableEq α] : MultiLanguage α where
  legal w := w.Nodup
  root := List.nodup_nil
  hered _ _ h := (List.nodup_append.mp h).1
  locFree u a b hab ha hb := by
    show (u ++ [a, b]).Nodup
    simp [List.nodup_append] at ha hb ⊢
    tauto
  perm u v a _ _ hs ha := by
    exact ((score_eq_iff_perm.mp hs).append_right [a]).nodup_iff.mp ha

/-- The reset machine (H2-N): a letter runs once; it resets the hidden
state to itself. -/
def resetStep (q : Finset (Fin 2) × Fin 2) (a : Fin 2) : Option (Finset (Fin 2) × Fin 2) :=
  if a ∈ q.1 then none else some (insert a q.1, a)

theorem resetStep_run :
    ∀ (w : List (Fin 2)) (q : Finset (Fin 2) × Fin 2),
      (∃ s, runFrom resetStep q w = some s) ↔ w.Nodup ∧ ∀ x ∈ w, x ∉ q.1
  | [], q => by simp [runFrom]
  | a :: w, q => by
    simp only [runFrom, resetStep]
    by_cases ha : a ∈ q.1
    · simp [ha]
    · simp only [ha, if_false, Option.bind_some, resetStep_run w]
      simp only [Finset.mem_insert, not_or, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hnd, hw⟩
        exact ⟨⟨fun h => (hw a h).1 rfl, hnd⟩, ha, fun x hx => (hw x hx).2⟩
      · rintro ⟨⟨hna, hnd⟩, -, hw⟩
        exact ⟨hnd, fun x hx => ⟨fun e => hna (e ▸ hx), hw x hx⟩⟩

/-- **The diamond is not necessary (H2-N).** The reset machine runs the
duplicate-free words, a language with all three axioms, and the two
orders of its two letters end in different hidden states. Coherence of
the language does not make machine states commute. -/
theorem resetMachine_axioms_not_diamond :
    (∀ w, MachineLegal resetStep (∅, 0) w ↔ (nodupLanguage (Fin 2)).legal w) ∧
      ¬CommutingDiamond resetStep (∅, 0) := by
  refine ⟨fun w => (resetStep_run w (∅, 0)).trans (by simp [nodupLanguage]), fun h => ?_⟩
  obtain ⟨r, h₁, h₂⟩ := h (∅, 0) ⟨[], rfl⟩ 0 1 ({0}, 0) ({1}, 1) (by decide) (by decide)
    (by decide)
  revert r
  decide

/-! ### Confluence is not sufficient (H2-S1)

The parity of the number of traversals of one edge that lies in no
declared cell is invariant under homotopy. -/

/-- The weight of a zigzag: the sum of an edge weight over its steps. -/
def zigWeight {V : Type*} {E : V → V → Prop} (c : V → V → ℕ) : ∀ {a b : V}, Zig E a b → ℕ
  | _, _, Zig.nil _ => 0
  | _, _, @Zig.cons _ _ a b _ _ p => c a b + zigWeight c p

theorem zigWeight_append {V : Type*} {E : V → V → Prop} (c : V → V → ℕ) :
    ∀ {a b d : V} (p : Zig E a b) (r : Zig E b d),
      zigWeight c (p.append r) = zigWeight c p + zigWeight c r
  | _, _, _, Zig.nil _, _ => by simp [zigWeight, Zig.nil_append]
  | _, _, _, Zig.cons _ p, r => by
    rw [Zig.cons_append, zigWeight, zigWeight, zigWeight_append c p r, Nat.add_assoc]

/-- **Parity is a homotopy invariant** when the edge weight is symmetric
and the two boundaries of each declared cell have equal parity. -/
theorem htpy_zigWeight {V : Type*} {E : V → V → Prop}
    {Cell : ∀ {a b : V}, Zig E a b → Zig E a b → Prop} (c : V → V → ℕ)
    (hc : ∀ a b, c a b = c b a)
    (hC : ∀ {a b : V} {p q : Zig E a b}, Cell p q → zigWeight c p % 2 = zigWeight c q % 2)
    {a b : V} {p q : Zig E a b} (h : Htpy E Cell p q) : zigWeight c p % 2 = zigWeight c q % 2 := by
  induction h with
  | cell h => exact hC h
  | @cancel a b _ _ _ p =>
    show (c a b + (c b a + zigWeight c p)) % 2 = zigWeight c p % 2
    rw [hc b a]
    omega
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @cons a b _ _ _ _ _ ih =>
    show (c a b + _) % 2 = (c a b + _) % 2
    omega
  | app r _ ih =>
    rw [zigWeight_append, zigWeight_append]
    omega

/-- The H2-S1 language on four letters: duplicate-free words whose first
two letters are neither `{0, 1}` nor `{2, 3}`. Its executed sets are
every subset except those two. -/
def s1Legal (w : List (Fin 4)) : Prop :=
  w.Nodup ∧ ¬(w.take 2).Perm [0, 1] ∧ ¬(w.take 2).Perm [2, 3]

instance : DecidablePred s1Legal := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The complete words of H2-S1: one copy of each letter. -/
abbrev S1Word : Type := LangWord s1Legal (score ([0, 1, 2, 3] : List (Fin 4)))

/-- A complete word of H2-S1, checked. -/
def s1Word (w : List (Fin 4)) (h : s1Legal w ∧ w.Perm [0, 1, 2, 3] := by decide) : S1Word :=
  ⟨w, h.1, score_eq_iff_perm.mpr h.2⟩

theorem s1Adj {u v : S1Word} (h : v.1 ∈ adjSwaps u.1 ∧ u.1 ≠ v.1 := by decide) :
    LangWord.Adj u v :=
  ⟨adjSwap_iff_mem.mpr h.1, h.2⟩

/-- The connector edge `acdb — adcb` weighs one; every other edge weighs
zero. -/
def s1Conn (l l' : List (Fin 4)) : ℕ :=
  if (l = [0, 2, 3, 1] ∧ l' = [0, 3, 2, 1]) ∨ (l = [0, 3, 2, 1] ∧ l' = [0, 2, 3, 1]) then 1 else 0

theorem s1_square_parity : ∀ x y z t : Fin 4,
    (s1Conn [x, y, z, t] [y, x, z, t] + (s1Conn [y, x, z, t] [y, x, t, z] + 0)) % 2 =
      (s1Conn [x, y, z, t] [x, y, t, z] + (s1Conn [x, y, t, z] [y, x, t, z] + 0)) % 2 := by
  decide

theorem s1_hexagon_parity_left : ∀ x y z e : Fin 4,
    s1Legal [x, y, z, e] → s1Legal [y, x, z, e] → s1Legal [y, z, x, e] →
    s1Legal [x, z, y, e] → s1Legal [z, x, y, e] → s1Legal [z, y, x, e] →
    (s1Conn [x, y, z, e] [y, x, z, e] + (s1Conn [y, x, z, e] [y, z, x, e] +
      (s1Conn [y, z, x, e] [z, y, x, e] + 0))) % 2 =
    (s1Conn [x, y, z, e] [x, z, y, e] + (s1Conn [x, z, y, e] [z, x, y, e] +
      (s1Conn [z, x, y, e] [z, y, x, e] + 0))) % 2 := by
  decide

theorem s1_hexagon_parity_right : ∀ e x y z : Fin 4,
    s1Legal [e, x, y, z] → s1Legal [e, y, x, z] → s1Legal [e, y, z, x] →
    s1Legal [e, x, z, y] → s1Legal [e, z, x, y] → s1Legal [e, z, y, x] →
    (s1Conn [e, x, y, z] [e, y, x, z] + (s1Conn [e, y, x, z] [e, y, z, x] +
      (s1Conn [e, y, z, x] [e, z, y, x] + 0))) % 2 =
    (s1Conn [e, x, y, z] [e, x, z, y] + (s1Conn [e, x, z, y] [e, z, x, y] +
      (s1Conn [e, z, x, y] [e, z, y, x] + 0))) % 2 := by
  decide

theorem s1_length {u : S1Word} {l : List (Fin 4)} (h : u.1 = l) : l.length = 4 :=
  h ▸ (score_eq_iff_perm.mp u.2.2).length_eq

theorem s1_legal {u : S1Word} {l : List (Fin 4)} (h : u.1 = l) : s1Legal l := h ▸ u.2.1

/-- **The connector lies in no cell.** The two boundaries of every
declared cell of H2-S1 have equal connector parity. -/
theorem s1_cell_parity {a b : S1Word} {p q : Zig LangWord.Adj a b} (h : LangWord.Cell p q) :
    zigWeight (fun u v : S1Word => s1Conn u.1 v.1) p % 2 =
      zigWeight (fun u v : S1Word => s1Conn u.1 v.1) q % 2 := by
  cases h with
  | square p x y m z w q hu hu₁ hu₂ hd =>
    have hl := s1_length hu
    simp only [List.length_append, List.length_cons] at hl
    obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : m = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [zigWeight]
    rw [hu, hu₁, hu₂, hd]
    exact s1_square_parity x y z w
  | hexagon p x y z q hu ha₁ ha₂ hb₁ hb₂ hd =>
    have hl := s1_length hu
    have lu := s1_legal hu
    have la₁ := s1_legal ha₁
    have la₂ := s1_legal ha₂
    have lb₁ := s1_legal hb₁
    have lb₂ := s1_legal hb₂
    have ld := s1_legal hd
    simp only [zigWeight]
    rw [hu, ha₁, ha₂, hb₁, hb₂, hd]
    simp only [List.length_append, List.length_cons] at hl
    rcases p with _ | ⟨e, p⟩
    · obtain ⟨e, rfl⟩ : ∃ e, q = [e] := by
        rcases q with _ | ⟨e, _ | ⟨_, _⟩⟩
        · simp at hl
        · exact ⟨e, rfl⟩
        · simp at hl
      exact s1_hexagon_parity_left x y z e lu la₁ la₂ lb₁ lb₂ ld
    · simp only [List.length_cons] at hl
      obtain rfl : p = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
      exact s1_hexagon_parity_right e x y z lu la₁ la₂ lb₁ lb₂ ld

/-- A completion of a legal word of H2-S1: after a single letter `a`,
first the letter `a + 2`, then the missing letters in order. -/
def s1Complete : List (Fin 4) → List (Fin 4)
  | [] => [0, 2, 1, 3]
  | [a] => (a + 2) :: ([0, 1, 2, 3] : List (Fin 4)).filter (· ∉ [a, a + 2])
  | w => ([0, 1, 2, 3] : List (Fin 4)).filter (· ∉ w)

/-- **H2-S1 is confluent with unit counts.** Every legal word completes
to a legal word that fires each letter once. -/
theorem s1_confluent (w : List (Fin 4)) (hw : s1Legal w) :
    s1Legal (w ++ s1Complete w) ∧ (w ++ s1Complete w).Perm [0, 1, 2, 3] := by
  have hlen : w.length ≤ 4 := by
    have := hw.1.length_le_card
    simpa using this
  revert hw
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, w⟩⟩⟩⟩⟩
  · decide
  · revert a; decide
  · revert a b; decide
  · revert a b c; decide
  · revert a b c d; decide
  · simp only [List.length_cons] at hlen
    omega

/-- The twelve-step loop of H2-S1 through the connector `acdb — adcb`,
with `a, b, c, d = 0, 1, 2, 3`. -/
def s1Loop : Zig LangWord.Adj (s1Word [0, 2, 3, 1]) (s1Word [0, 2, 3, 1]) :=
  Zig.cons (b := s1Word [0, 3, 2, 1]) s1Adj <| Zig.cons (b := s1Word [0, 3, 1, 2]) s1Adj <|
  Zig.cons (b := s1Word [3, 0, 1, 2]) s1Adj <| Zig.cons (b := s1Word [3, 1, 0, 2]) s1Adj <|
  Zig.cons (b := s1Word [1, 3, 0, 2]) s1Adj <| Zig.cons (b := s1Word [1, 3, 2, 0]) s1Adj <|
  Zig.cons (b := s1Word [1, 2, 3, 0]) s1Adj <| Zig.cons (b := s1Word [1, 2, 0, 3]) s1Adj <|
  Zig.cons (b := s1Word [2, 1, 0, 3]) s1Adj <| Zig.cons (b := s1Word [2, 0, 1, 3]) s1Adj <|
  Zig.cons (b := s1Word [0, 2, 1, 3]) s1Adj <| Zig.cons (b := s1Word [0, 2, 3, 1]) s1Adj <|
  Zig.nil _

/-- **Confluence is not sufficient (H2-S1).** The language is not locally
free, every legal word completes to the one final state with each
letter fired once (`s1_confluent`), and the loop through the connector
is not homotopic to the constant loop. -/
theorem s1_row :
    ¬LocallyFree s1Legal ∧ ¬Htpy LangWord.Adj LangWord.Cell s1Loop (Zig.nil _) := by
  refine ⟨fun h => absurd (h [] 0 1 (by decide) (by decide) (by decide)) (by decide), fun h => ?_⟩
  have := htpy_zigWeight (fun u v : S1Word => s1Conn u.1 v.1)
    (fun u v => by unfold s1Conn; split_ifs <;> tauto) s1_cell_parity h
  revert this
  decide

/-- A chip-firing rule: firing `v` needs `t v` chips at `v`, removes
them, and adds `out v x` chips at each `x`. -/
def chipStep (t : α → ℕ) (out : α → α → ℕ) (c : α → ℕ) (v : α) : Option (α → ℕ) :=
  if t v ≤ c v then some fun x => c x + out v x - (if x = v then t v else 0) else none

/-- **Chip firing has the commuting diamond**, at every configuration.
So its firing language has the three axioms, and its swap complex is
coherent (`diamond_word_coherent`). -/
theorem chip_commutingDiamond (t : α → ℕ) (out : α → α → ℕ) (c₀ : α → ℕ) :
    CommutingDiamond (chipStep t out) c₀ := by
  intro q _ a b qa qb hab ha hb
  unfold chipStep at ha hb
  split_ifs at ha hb with hta htb
  simp only [Option.some.injEq] at ha hb
  subst ha hb
  have hba : b ≠ a := Ne.symm hab
  refine ⟨fun x => q x + out a x + out b x - (if x = a then t a else 0) -
    (if x = b then t b else 0), ?_, ?_⟩
  · unfold chipStep
    rw [if_pos (by simp only [if_neg hba]; omega)]
    congr 1
    funext x
    dsimp only
    split_ifs <;> subst_vars <;> omega
  · unfold chipStep
    rw [if_pos (by simp only [if_neg hab]; omega)]
    congr 1
    funext x
    dsimp only
    split_ifs <;> subst_vars <;> omega

end Exhibits

end CanonicalWordsRepetition

/-! ## Axiom footprints -/

/-- info: 'MinervaOrder.CanonicalWordsRepetition.score_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.score_apply

/-- info: 'MinervaOrder.CanonicalWordsRepetition.score_eq_iff_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.score_eq_iff_perm

/-- info: 'MinervaOrder.CanonicalWordsRepetition.untag_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.untag_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.untag_ordinalTagFrom' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.untag_ordinalTagFrom

/-- info: 'MinervaOrder.CanonicalWordsRepetition.untag_ordinalTag' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.untag_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_injective' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_injective

/-- info: 'MinervaOrder.CanonicalWordsRepetition.length_ordinalTagFrom' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.length_ordinalTagFrom

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTagFrom_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTagFrom_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTagFrom_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTagFrom_perm

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_concat

/-- info: 'MinervaOrder.CanonicalWordsRepetition.mem_ordinalTagFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.mem_ordinalTagFrom

/-- info: 'MinervaOrder.CanonicalWordsRepetition.mem_ordinalTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.mem_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.nodup_ordinalTagFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.nodup_ordinalTagFrom

/-- info: 'MinervaOrder.CanonicalWordsRepetition.nodup_ordinalTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.nodup_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.length_ordinalTag' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.length_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_take

/-- info: 'MinervaOrder.CanonicalWordsRepetition.mem_occSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.mem_occSupport

/-- info: 'MinervaOrder.CanonicalWordsRepetition.toFinset_ordinalTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.toFinset_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.occSupport_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.occSupport_injective

/-- info: 'MinervaOrder.CanonicalWordsRepetition.toFinset_ordinalTag_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.toFinset_ordinalTag_eq_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.occSupport_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.occSupport_mono

/-- info: 'MinervaOrder.CanonicalWordsRepetition.sum_occSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.sum_occSupport

/-- info: 'MinervaOrder.CanonicalWordsRepetition.card_occSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.card_occSupport

/-- info: 'MinervaOrder.CanonicalWordsRepetition.support_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.support_score

/-- info: 'MinervaOrder.CanonicalWordsRepetition.tagGate_lp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.tagGate_lp

/-- info: 'MinervaOrder.CanonicalWordsRepetition.legalFrom_tagGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.legalFrom_tagGate

/-- info: 'MinervaOrder.CanonicalWordsRepetition.legal_tagGate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.legal_tagGate_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.lift_isAntimatroid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.lift_isAntimatroid

/-- info: 'MinervaOrder.CanonicalWordsRepetition.basic_ordinalTag_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.basic_ordinalTag_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.untag_basic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.untag_basic

/-- info: 'MinervaOrder.CanonicalWordsRepetition.lift_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.lift_feasible_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.attainable_iff_feasible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.attainable_iff_feasible

/-- info: 'MinervaOrder.CanonicalWordsRepetition.attainable_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.attainable_max

/-- info: 'MinervaOrder.CanonicalWordsRepetition.legal_iff_prefix_attainable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.legal_iff_prefix_attainable

/-- info: 'MinervaOrder.CanonicalWordsRepetition.exists_prefix_iff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.exists_prefix_iff_le

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTagFrom_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTagFrom_swap

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_swap

/-- info: 'MinervaOrder.CanonicalWordsRepetition.adjSwap_ordinalTag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.adjSwap_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.adjSwap_untag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.adjSwap_untag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.adjSwap_of_ordinalTag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.adjSwap_of_ordinalTag

/-- info: 'MinervaOrder.CanonicalWordsRepetition.LangWord.Adj.symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.LangWord.Adj.symm

/-- info: 'MinervaOrder.CanonicalWordsRepetition.LangWord.Cell.hexagon_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.LangWord.Cell.hexagon_distinct

/-- info: 'MinervaOrder.CanonicalWordsRepetition.Reflection.pull_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.Reflection.pull_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.Reflection.htpy_pull' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.Reflection.htpy_pull

/-- info: 'MinervaOrder.CanonicalWordsRepetition.Reflection.isDec_pull' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.Reflection.isDec_pull

/-- info: 'MinervaOrder.CanonicalWordsRepetition.Reflection.cons_pull_congr' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.Reflection.cons_pull_congr

/-- info: 'MinervaOrder.CanonicalWordsRepetition.push_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.push_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.htpy_push' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.htpy_push

/-- info: 'MinervaOrder.CanonicalWordsRepetition.toBasic_ofBasic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.toBasic_ofBasic

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ofBasic_toBasic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ofBasic_toBasic

/-- info: 'MinervaOrder.CanonicalWordsRepetition.toBasic_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.toBasic_injective

/-- info: 'MinervaOrder.CanonicalWordsRepetition.adj_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.adj_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ofBasic_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ofBasic_val

/-- info: 'MinervaOrder.CanonicalWordsRepetition.cell_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.cell_pull

/-- info: 'MinervaOrder.CanonicalWordsRepetition.multi_word_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.multi_word_coherent

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_square

/-- info: 'MinervaOrder.CanonicalWordsRepetition.ordinalTag_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.ordinalTag_triple

/-- info: 'MinervaOrder.CanonicalWordsRepetition.cell_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.cell_push

/-- info: 'MinervaOrder.CanonicalWordsRepetition.htpy_iff_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.htpy_iff_push

/-- info: 'MinervaOrder.CanonicalWordsRepetition.MPath.perm' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.MPath.perm

/-- info: 'MinervaOrder.CanonicalWordsRepetition.mpath_of_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.mpath_of_path

/-- info: 'MinervaOrder.CanonicalWordsRepetition.path_of_mpath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.path_of_mpath

/-- info: 'MinervaOrder.CanonicalWordsRepetition.multi_dist_eq_tagged_inversions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.multi_dist_eq_tagged_inversions

/-- info: 'MinervaOrder.CanonicalWordsRepetition.multi_connected_iff_score' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.multi_connected_iff_score

/-- info: 'MinervaOrder.CanonicalWordsRepetition.idxOf_lt_iff_mem_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.idxOf_lt_iff_mem_take

/-- info: 'MinervaOrder.CanonicalWordsRepetition.idxOf_tag_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.idxOf_tag_lt_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.copiesBefore_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.copiesBefore_self

/-- info: 'MinervaOrder.CanonicalWordsRepetition.copiesBefore_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.copiesBefore_le

/-- info: 'MinervaOrder.CanonicalWordsRepetition.idxOf_tag_decEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.idxOf_tag_decEq

/-- info: 'MinervaOrder.CanonicalWordsRepetition.inversions_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.inversions_eq_sum

/-- info: 'MinervaOrder.CanonicalWordsRepetition.sum_range_ite_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.sum_range_ite_lt

/-- info: 'MinervaOrder.CanonicalWordsRepetition.sum_sum_eq_sum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.sum_sum_eq_sum_lt

/-- info: 'MinervaOrder.CanonicalWordsRepetition.taggedInversions_eq_sum_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.taggedInversions_eq_sum_abs

/-- info: 'MinervaOrder.CanonicalWordsRepetition.lex_of_lex_ordinalTagFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.lex_of_lex_ordinalTagFrom

/-- info: 'MinervaOrder.CanonicalWordsRepetition.spanned_occSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.spanned_occSupport

/-- info: 'MinervaOrder.CanonicalWordsRepetition.multiCanon_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.multiCanon_legal

/-- info: 'MinervaOrder.CanonicalWordsRepetition.multi_canon_lex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.multi_canon_lex

/-- info: 'MinervaOrder.CanonicalWordsRepetition.multiCanon_prefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.multiCanon_prefix_iff

/-- info: 'MinervaOrder.CanonicalWordsRepetition.runFrom_append' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.runFrom_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.reachableState_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.reachableState_step

/-- info: 'MinervaOrder.CanonicalWordsRepetition.reachableState_run' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.reachableState_run

/-- info: 'MinervaOrder.CanonicalWordsRepetition.runFrom_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.runFrom_concat

/-- info: 'MinervaOrder.CanonicalWordsRepetition.bubble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.bubble

/-- info: 'MinervaOrder.CanonicalWordsRepetition.exists_split_first' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.exists_split_first

/-- info: 'MinervaOrder.CanonicalWordsRepetition.runFrom_eq_of_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.runFrom_eq_of_perm

/-- info: 'MinervaOrder.CanonicalWordsRepetition.axioms_of_commutingDiamond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.axioms_of_commutingDiamond

/-- info: 'MinervaOrder.CanonicalWordsRepetition.diamond_word_coherent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.diamond_word_coherent

/-- info: 'MinervaOrder.CanonicalWordsRepetition.hereditary_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.hereditary_of_mem

/-- info: 'MinervaOrder.CanonicalWordsRepetition.locallyFree_of_mem' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.locallyFree_of_mem

/-- info: 'MinervaOrder.CanonicalWordsRepetition.permutable_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.permutable_of_mem

/-- info: 'MinervaOrder.CanonicalWordsRepetition.MPath.eq_of_isolated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.MPath.eq_of_isolated

/-- info: 'MinervaOrder.CanonicalWordsRepetition.dropLF_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.dropLF_row

/-- info: 'MinervaOrder.CanonicalWordsRepetition.dropPM_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.dropPM_row

/-- info: 'MinervaOrder.CanonicalWordsRepetition.maxFail_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.maxFail_row

/-- info: 'MinervaOrder.CanonicalWordsRepetition.resetStep_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.resetStep_run

/-- info: 'MinervaOrder.CanonicalWordsRepetition.resetMachine_axioms_not_diamond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.resetMachine_axioms_not_diamond

/-- info: 'MinervaOrder.CanonicalWordsRepetition.zigWeight_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.zigWeight_append

/-- info: 'MinervaOrder.CanonicalWordsRepetition.htpy_zigWeight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.htpy_zigWeight

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1Adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1Adj

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_square_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_square_parity

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_hexagon_parity_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_hexagon_parity_left

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_hexagon_parity_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_hexagon_parity_right

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_length

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_legal

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_cell_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_cell_parity

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_confluent

/-- info: 'MinervaOrder.CanonicalWordsRepetition.s1_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.s1_row

/-- info: 'MinervaOrder.CanonicalWordsRepetition.chip_commutingDiamond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.CanonicalWordsRepetition.chip_commutingDiamond

end MinervaOrder
