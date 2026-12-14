import Minerva.Process.Deadlock.OneWord
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Bool.Count
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Partitioned clique as stuck reachability with a lock count in the parameter

## The question

Is stuck reachability of balanced lock scripts with arbitrary release order
fixed-parameter tractable in the number of locks, or hard for W[1] (register Q366,
the remainder of Q350)? `Supersequence` reduces common supersequences with prescribed
letter counts to scripts whose lock count depends only on the number of strings and the
alphabet size, and `SupersequenceLength` reaches the length-bounded problem, whose
hardness is a published theorem. This module gives a reduction from PARTITIONED CLIQUE
itself, with the number of classes as the parameter, and proves it correct. No
published hardness theorem about supersequences is a premise of the chain; the
hardness of partitioned clique is.

## What the module owns

* `gap y ρ`: the zeros of a binary word after its `ρ`-th one and before the next.
  `gap_append_lt`, `gap_append_add`: gaps of a concatenation. `sum_gap`: the gaps add up
  to the zeros. `gap_le_of_sublist`: a subsequence with as many ones as the word sits
  gap by gap inside it. `count_false_le_sum_gap`: the zeros of a factor lie in the gaps
  that the factor spans.
* `iw bs`: the indicator word, `bs.length + 1` ones with a zero behind the `c + 1`-st
  one exactly when entry `c` is set (`gap_iw`, `iw_sublist`).
* The instance, for `r` classes of `m + 1` vertices and a relation `adj`, with
  n = r (m + 1) (`verts`), R = 2n² + 2n + 1 (`reps`), d = R (m + 1) + m (`slots`),
  Q = R r m (`slack`) and h = n + Q + 1 (`sepLen`). `vword adj u` is the indicator word
  of the vertices `v ≠ u` that share the class of `u` or are not adjacent to it
  (`Zero`). A slot list is written with `h` zeros after each slot (`assemble`). The
  class string of class `i` is `R` repetitions of its `m + 1` vertex words. The
  template is `R` periods of `m` full slots and one pure slot, then `m` full slots
  (`shape`, `template`). `strings adj` lists the `r` class strings and the template;
  `counts r m` prescribes the ones of the template and its zeros plus `Q`.
* `supersequence_of_clique`: a choice of pairwise adjacent vertices, one in each class,
  gives a witness: the template with every pure slot replaced by the indicator word of
  the vertices that are not chosen (`chosen`, `witness`). Class `i` embeds with its
  blocks shifted so that its chosen vertex meets the replaced slots
  (`flatten_replicate_rotate`, `block_sublist`).
* `clique_of_supersequence`: a witness gives such a choice. The template uses every
  one of the witness (`gap_template_le`), so the witness is the template with `Q` more
  zeros (`sum_extra`). A factor that holds a separator reaches a slot boundary, since a
  slot has room for fewer than `h` zeros (`sep_boundary`). By induction along a class
  string, at most `2m` slots lack a vertex word of the class that lies gap by gap
  inside them (`fit_count`). So all but `2 r m` of the `R` pure slots carry a vertex
  word of every class; without a clique each of these needs `r m + 1` zeros beyond the
  template, and together they exceed `Q`.
* `clique_iff_supersequence`: the equivalence.
* `stuck_scripts_iff_clique`, `exists_scripts_clique`: the `r + 3` supersequence scripts
  of the instance, over 2r + 7 locks (`card_lock_clique`), reach a stuck state iff the
  classes have one vertex each, pairwise adjacent. `stuck_oneWord_iff_clique`,
  `exists_one_word_clique`: so do at least `r + 3` copies of one word, over 3r + 10
  locks (`card_oneWord_clique`).
* Sizes: `length_template` gives the exact length of the template, the two counts less
  `Q`, which is at most (2n + 1 + h) d; `length_classString_le` bounds a class string
  by (2n + 1 + h) R (m + 1), and R (m + 1) ≤ d; `counts` is explicit. With
  `follower_length` and `pacer_length` every script has polynomially many operations in
  n + m (for r = 0 the template still has 2 (2m + 1) letters).

## Non-claims

These are model equivalences and size bounds. No complexity class, running time or
hardness statement is formalized. The reading "stuck reachability is W[1]-hard in the
lock count under many-one reductions, already for one literal word" needs the
W[1]-hardness of partitioned clique with equal class sizes in the number of classes,
which is standard and is not formalized here. `adj` is any decidable relation; it need
not be symmetric or irreflexive, and pairs inside one class are ignored. For a relation
that is not symmetric, `Clique` asks for both directions between chosen vertices.
"One vertex each" means that one vertex can be chosen in each class. Classes have
equal size `m + 1`, so no class is empty. With no class or one class the choice always
exists and both sides of every equivalence hold; the content starts at two classes. The scripts re-acquire released locks without
bound and are not nested. No claim is made about a Rust source program.

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The architecture (class strings, a template with pure slots, a shift that selects a
vertex, zeros as the budget) is the binary construction of Pietrzak (JCSS 67(4), 2003)
in the prescribed-count form report, 9 November 2026, Theorem 1. This
module changes it: a vertex word has n + 1 single ones in place of 2n blocks of 7n³
ones, because the exact count of ones already synchronizes the witness with the
template; every string ends with a separator; and the converse is proved by gaps and
one induction along a class string, with no embedding maps. These are deductions over
lists, not quotations.
-/

namespace Minerva.Process.Deadlock.SupersequenceClique

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Supersequence
open scoped List

-- Counts over `Bool` read the same equality test as `Supersequence`.
attribute [local instance 2000] instBEqOfDecidableEq

/-! ## Gaps of a binary word -/

/-- The number of zeros after the `ρ`-th one and before the next one. Gap zero is the
run of zeros before the first one. -/
def gap : List Bool → ℕ → ℕ
  | [], _ => 0
  | false :: y, 0 => gap y 0 + 1
  | false :: y, ρ + 1 => gap y (ρ + 1)
  | true :: _, 0 => 0
  | true :: y, ρ + 1 => gap y ρ

/-- Past the last one there is no gap. -/
theorem gap_of_lt : ∀ {y : List Bool} {ρ : ℕ}, y.count true < ρ → gap y ρ = 0
  | [], _, _ => rfl
  | false :: y, 0, h => absurd h (Nat.not_lt_zero _)
  | false :: y, ρ + 1, h => by
    rw [gap]
    exact gap_of_lt (by simpa using h)
  | true :: y, 0, h => absurd h (Nat.not_lt_zero _)
  | true :: y, ρ + 1, h => by
    rw [gap]
    exact gap_of_lt (by simpa using h)

/-- Before the last one of the left factor, a gap of a concatenation is a gap of the
left factor. -/
theorem gap_append_lt : ∀ {a : List Bool} (b : List Bool) {ρ : ℕ}, ρ < a.count true →
    gap (a ++ b) ρ = gap a ρ
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | false :: a, b, 0, h => by
    rw [List.cons_append, gap, gap, gap_append_lt b (by simpa using h)]
  | false :: a, b, ρ + 1, h => by
    rw [List.cons_append, gap, gap, gap_append_lt b (by simpa using h)]
  | true :: a, b, 0, _ => rfl
  | true :: a, b, ρ + 1, h => by
    rw [List.cons_append, gap, gap, gap_append_lt b (by simpa using h)]

/-- From the last one of the left factor on, a gap of a concatenation is the sum of the
two gaps. The left summand is zero unless `ρ` is zero. -/
theorem gap_append_add : ∀ (a b : List Bool) (ρ : ℕ),
    gap (a ++ b) (a.count true + ρ) = gap a (a.count true + ρ) + gap b ρ
  | [], b, ρ => by simp [gap]
  | false :: a, b, ρ => by
    have ih := gap_append_add a b ρ
    have hc : (false :: a).count true = a.count true := by simp
    rw [hc, List.cons_append]
    generalize a.count true + ρ = k at ih ⊢
    cases k with
    | zero => rw [gap, gap, ih]; omega
    | succ k => rw [gap, gap, ih]
  | true :: a, b, ρ => by
    have ih := gap_append_add a b ρ
    have hc : (true :: a).count true + ρ = (a.count true + ρ) + 1 := by simp; omega
    rw [hc, List.cons_append, gap, gap, ih]

theorem gap_append_pos (a b : List Bool) {ρ : ℕ} (h : 0 < ρ) :
    gap (a ++ b) (a.count true + ρ) = gap b ρ := by
  rw [gap_append_add, gap_of_lt (by omega), Nat.zero_add]

theorem gap_le_append_right (a b : List Bool) (ρ : ℕ) : gap a ρ ≤ gap (a ++ b) ρ := by
  rcases Nat.lt_trichotomy ρ (a.count true) with h | h | h
  · rw [gap_append_lt b h]
  · have := gap_append_add a b 0
    rw [Nat.add_zero] at this
    rw [h, this]
    exact Nat.le_add_right _ _
  · rw [gap_of_lt h]
    exact Nat.zero_le _

theorem gap_le_append_left (a b : List Bool) (ρ : ℕ) :
    gap b ρ ≤ gap (a ++ b) (a.count true + ρ) := by
  rw [gap_append_add]
  exact Nat.le_add_left _ _

/-- The gaps add up to the zeros. -/
theorem sum_gap : ∀ y : List Bool,
    ∑ ρ ∈ Finset.range (y.count true + 1), gap y ρ = y.count false
  | [] => by simp [gap]
  | false :: y => by
    have ih := sum_gap y
    have hc : (false :: y).count true = y.count true := by simp
    rw [Finset.sum_range_succ'] at ih
    rw [hc, Finset.sum_range_succ']
    simp only [gap, List.count_cons_self]
    omega
  | true :: y => by
    have ih := sum_gap y
    have hc : (true :: y).count true = y.count true + 1 := by simp
    rw [hc, Finset.sum_range_succ']
    simp only [gap, ih]
    simp

/-- A subsequence that uses every one sits gap by gap inside the word. -/
theorem gap_le_of_sublist {w y : List Bool} (h : w <+ y) (hc : w.count true = y.count true) :
    ∀ ρ, gap w ρ ≤ gap y ρ := by
  induction h with
  | slnil => exact fun _ => Nat.le_refl _
  | @cons w y a h ih =>
    cases a with
    | true =>
      have := h.count_le true
      rw [List.count_cons_self] at hc
      omega
    | false =>
      have hc' : w.count true = y.count true := by simpa using hc
      intro ρ
      cases ρ with
      | zero => exact (ih hc' 0).trans (Nat.le_succ _)
      | succ ρ => exact ih hc' (ρ + 1)
  | @cons_cons w y a h ih =>
    have hc' : w.count true = y.count true := by
      cases a <;> simpa using hc
    intro ρ
    cases a with
    | true =>
      cases ρ with
      | zero => exact Nat.le_refl _
      | succ ρ => exact ih hc' ρ
    | false =>
      cases ρ with
      | zero => exact Nat.succ_le_succ (ih hc' 0)
      | succ ρ => exact ih hc' (ρ + 1)

/-- The zeros of a factor lie in the gaps that the factor spans. -/
theorem count_false_le_sum_gap (p s t : List Bool) :
    s.count false ≤
      ∑ ρ ∈ Finset.range (s.count true + 1), gap (p ++ (s ++ t)) (p.count true + ρ) := by
  rw [← sum_gap s]
  exact Finset.sum_le_sum fun ρ _ =>
    (gap_le_append_right s t ρ).trans (gap_le_append_left p (s ++ t) ρ)

/-! ## Indicator words -/

/-- The letters behind the first one: for each entry a one, behind a zero when the
entry is set. -/
def tail : List Bool → List Bool
  | [] => []
  | true :: bs => false :: true :: tail bs
  | false :: bs => true :: tail bs

/-- The indicator word of a list of bits: `bs.length + 1` ones, with a zero in the gap
behind the `c + 1`-st one exactly when entry `c` is set. -/
def iw (bs : List Bool) : List Bool :=
  true :: tail bs

theorem count_true_tail : ∀ bs : List Bool, (tail bs).count true = bs.length
  | [] => rfl
  | true :: bs => by simp [tail, count_true_tail bs]
  | false :: bs => by simp [tail, count_true_tail bs]

theorem count_false_tail : ∀ bs : List Bool, (tail bs).count false = bs.count true
  | [] => rfl
  | true :: bs => by simp [tail, count_false_tail bs]
  | false :: bs => by simp [tail, count_false_tail bs]

theorem count_true_iw (bs : List Bool) : (iw bs).count true = bs.length + 1 := by
  simp [iw, count_true_tail]

theorem count_false_iw (bs : List Bool) : (iw bs).count false = bs.count true := by
  simp [iw, count_false_tail]

theorem length_tail : ∀ bs : List Bool, (tail bs).length = bs.length + bs.count true
  | [] => rfl
  | true :: bs => by simp [tail, length_tail bs]; omega
  | false :: bs => by simp [tail, length_tail bs]; omega

theorem length_iw (bs : List Bool) : (iw bs).length = bs.length + bs.count true + 1 := by
  simp [iw, length_tail]

/-- The gap behind the `c + 1`-st one of an indicator word reads entry `c`. -/
theorem gap_iw : ∀ (bs : List Bool) (c : ℕ) (h : c < bs.length),
    gap (iw bs) (c + 1) = if bs[c] then 1 else 0
  | [], c, h => absurd h (Nat.not_lt_zero _)
  | true :: bs, 0, _ => by simp [iw, tail, gap]
  | false :: bs, 0, _ => by simp [iw, tail, gap]
  | true :: bs, c + 1, h => gap_iw bs c (by simpa using h)
  | false :: bs, c + 1, h => gap_iw bs c (by simpa using h)

theorem gap_iw_le_one (bs : List Bool) (c : ℕ) (h : c < bs.length) :
    gap (iw bs) (c + 1) ≤ 1 := by
  rw [gap_iw bs c h]
  split <;> omega

theorem tail_sublist {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = true → q a = true) → tail (l.map p) <+ tail (l.map q)
  | [], _ => List.Sublist.slnil
  | a :: l, h => by
    have ih := tail_sublist p q l fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    rw [List.map_cons, List.map_cons]
    cases hp : p a with
    | true =>
      rw [ha hp]
      exact (ih.cons_cons true).cons_cons false
    | false =>
      cases q a with
      | true => exact (ih.cons_cons true).cons false
      | false => exact ih.cons_cons true

/-- Indicator words are monotone in the bits. -/
theorem iw_sublist {α : Type*} (p q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, p a = true → q a = true) : iw (l.map p) <+ iw (l.map q) :=
  (tail_sublist p q l h).cons_cons true

/-! ## Slots and separators -/

/-- The slots, each followed by a separator of `h` zeros. -/
def assemble (h : ℕ) (ws : List (List Bool)) : List Bool :=
  ws.flatMap fun s => s ++ List.replicate h false

theorem assemble_nil (h : ℕ) : assemble h [] = [] := rfl

theorem assemble_cons (h : ℕ) (s : List Bool) (ws : List (List Bool)) :
    assemble h (s :: ws) = (s ++ List.replicate h false) ++ assemble h ws := rfl

theorem assemble_append (h : ℕ) (ws ws' : List (List Bool)) :
    assemble h (ws ++ ws') = assemble h ws ++ assemble h ws' :=
  List.flatMap_append

theorem assemble_flatten_replicate (h : ℕ) (blk : List (List Bool)) :
    ∀ R : ℕ, assemble h (List.replicate R blk).flatten =
      (List.replicate R (assemble h blk)).flatten
  | 0 => rfl
  | R + 1 => by
    rw [List.replicate_succ, List.flatten_cons, assemble_append,
      assemble_flatten_replicate h blk R, List.replicate_succ, List.flatten_cons]

/-- Slot by slot containment gives containment of the assembled words. -/
theorem assemble_sublist_replicate (h : ℕ) (X : List Bool) :
    ∀ ws : List (List Bool), (∀ s ∈ ws, s <+ X) →
      assemble h ws <+ assemble h (List.replicate ws.length X)
  | [], _ => List.Sublist.slnil
  | s :: ws, hs => by
    rw [List.length_cons, List.replicate_succ, assemble_cons, assemble_cons]
    exact ((hs s List.mem_cons_self).append_right _).append
      (assemble_sublist_replicate h X ws fun t ht => hs t (List.mem_cons_of_mem s ht))

theorem count_true_assemble (h w : ℕ) :
    ∀ ws : List (List Bool), (∀ s ∈ ws, s.count true = w) →
      (assemble h ws).count true = w * ws.length
  | [], _ => rfl
  | s :: ws, hs => by
    rw [assemble_cons, List.count_append, List.count_append,
      count_true_assemble h w ws fun t ht => hs t (List.mem_cons_of_mem s ht),
      hs s List.mem_cons_self, List.length_cons, List.count_replicate]
    simp
    ring

theorem count_false_assemble (h : ℕ) :
    ∀ ws : List (List Bool),
      (assemble h ws).count false = (ws.map (List.count false)).sum + h * ws.length
  | [] => rfl
  | s :: ws => by
    rw [assemble_cons, List.count_append, List.count_append, count_false_assemble h ws,
      List.map_cons, List.sum_cons, List.length_cons, List.count_replicate]
    simp
    ring

theorem length_assemble (h : ℕ) :
    ∀ ws : List (List Bool),
      (assemble h ws).length = (ws.map List.length).sum + h * ws.length
  | [] => rfl
  | s :: ws => by
    rw [assemble_cons, List.length_append, List.length_append, length_assemble h ws,
      List.map_cons, List.sum_cons, List.length_cons, List.length_replicate]
    ring

/-- Inside slot `j`, the gaps of the assembled word are the gaps of that slot. -/
theorem gap_assemble (h w : ℕ) :
    ∀ (ws : List (List Bool)), (∀ s ∈ ws, s.count true = w) →
      ∀ (j : ℕ) (hj : j < ws.length) (ρ : ℕ), 0 < ρ → ρ < w →
        gap (assemble h ws) (j * w + ρ) = gap ws[j] ρ
  | [], _, j, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | s :: ws, hs, 0, _, ρ, _, hρ => by
    have h1 : s.count true = w := hs s List.mem_cons_self
    have h2 : (s ++ List.replicate h false).count true = w := by
      rw [List.count_append, h1, List.count_replicate]
      simp
    rw [assemble_cons, Nat.zero_mul, Nat.zero_add, gap_append_lt _ (by omega),
      gap_append_lt _ (by omega)]
    rfl
  | s :: ws, hs, j + 1, hj, ρ, hpos, hρ => by
    have h1 : s.count true = w := hs s List.mem_cons_self
    have h2 : (s ++ List.replicate h false).count true = w := by
      rw [List.count_append, h1, List.count_replicate]
      simp
    have hidx : (j + 1) * w + ρ = (s ++ List.replicate h false).count true + (j * w + ρ) := by
      rw [h2]
      ring
    rw [assemble_cons, hidx, gap_append_pos _ _ (by omega)]
    exact gap_assemble h w ws (fun t ht => hs t (List.mem_cons_of_mem s ht)) j
      (by simpa using hj) ρ hpos hρ

/-- Rotation of a repeated block. -/
theorem flatten_replicate_rotate {α : Type*} (a b : List α) :
    ∀ R : ℕ, (List.replicate R (a ++ b)).flatten ++ a = a ++ (List.replicate R (b ++ a)).flatten
  | 0 => by simp
  | R + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc,
      flatten_replicate_rotate a b R, List.replicate_succ, List.flatten_cons,
      List.append_assoc]

theorem getElem?_flatten_replicate {α : Type*} (blk : List α) :
    ∀ (R a c : ℕ), a < R → c < blk.length →
      (List.replicate R blk).flatten[a * blk.length + c]? = blk[c]?
  | 0, a, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | R + 1, 0, c, _, hc => by
    rw [List.replicate_succ, List.flatten_cons, Nat.zero_mul, Nat.zero_add,
      List.getElem?_append_left hc]
  | R + 1, a + 1, c, ha, hc => by
    have hidx : (a + 1) * blk.length + c - blk.length = a * blk.length + c := by
      rw [Nat.succ_mul]
      omega
    rw [List.replicate_succ, List.flatten_cons,
      List.getElem?_append_right (by rw [Nat.succ_mul]; omega), hidx]
    exact getElem?_flatten_replicate blk R a c (by omega) hc

/-! ## The instance -/

section Instance

variable (r m : ℕ)

/-- The number of vertices: `r` classes of `m + 1` vertices. -/
def verts : ℕ := r * (m + 1)

/-- The number of repetitions of each class block. -/
def reps : ℕ := 2 * verts r m * verts r m + 2 * verts r m + 1

/-- The number of template slots. -/
def slots : ℕ := reps r m * (m + 1) + m

/-- The zeros that a witness has beyond the template. -/
def slack : ℕ := reps r m * (r * m)

/-- The separator length. -/
def sepLen : ℕ := verts r m + slack r m + 1

/-- Coordinate `c` as a vertex. -/
def vert (c : Fin (verts r m)) : Fin r × Fin (m + 1) :=
  finProdFinEquiv.symm c

variable {r m}

/-- Coordinate `v` carries a zero in the word of `u`: another vertex of the class of
`u`, or a vertex that is not adjacent to `u`. -/
def Zero (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop)
    (u v : Fin r × Fin (m + 1)) : Prop :=
  v ≠ u ∧ (v.1 = u.1 ∨ ¬adj u v)

variable (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj]

instance (u v : Fin r × Fin (m + 1)) : Decidable (Zero adj u v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The vertex word of `u`: one more one than there are vertices, and a zero behind
the one of each coordinate in `Zero adj u`. -/
def vword (u : Fin r × Fin (m + 1)) : List Bool :=
  iw ((List.finRange (verts r m)).map fun c => decide (Zero adj u (vert r m c)))

variable (r m) in
/-- The full slot: a zero at every coordinate. -/
def full : List Bool :=
  iw (List.replicate (verts r m) true)

variable (r m) in
/-- The pure slot: no zero. -/
def pure : List Bool :=
  iw (List.replicate (verts r m) false)

variable (r m) in
/-- The slot list of the template shape, with `X` at every `m + 1`-st slot: `R` periods
of `m` full slots and `X`, then `m` full slots. -/
def shape (X : List Bool) : List (List Bool) :=
  (List.replicate (reps r m) (List.replicate m (full r m) ++ [X])).flatten ++
    List.replicate m (full r m)

/-- The block of class `i`: its vertex words in order. -/
def block (i : Fin r) : List (List Bool) :=
  (List.finRange (m + 1)).map fun j => vword adj (i, j)

/-- The class string of class `i`: `R` repetitions of its block. -/
def classString (i : Fin r) : List Bool :=
  assemble (sepLen r m) (List.replicate (reps r m) (block adj i)).flatten

variable (r m) in
/-- The template string. -/
def template : List Bool :=
  assemble (sepLen r m) (shape r m (pure r m))

/-- The `r + 1` strings: the class strings, then the template. -/
def strings : Fin (r + 1) → List Bool :=
  Fin.lastCases (template r m) (classString adj)

variable (r m) in
/-- The prescribed counts: the ones of the template, and its zeros with the slack. -/
def counts : Bool → ℕ
  | true => (verts r m + 1) * slots r m
  | false => sepLen r m * slots r m + verts r m * (reps r m * m + m) + slack r m

/-! ### Sizes of the slots -/

theorem count_true_vword (u : Fin r × Fin (m + 1)) :
    (vword adj u).count true = verts r m + 1 := by
  simp [vword, count_true_iw]

theorem count_true_full : (full r m).count true = verts r m + 1 := by
  simp [full, count_true_iw]

theorem count_true_pure : (pure r m).count true = verts r m + 1 := by
  simp [pure, count_true_iw]

theorem count_false_full : (full r m).count false = verts r m := by
  simp [full, count_false_iw]

theorem count_false_pure : (pure r m).count false = 0 := by
  simp [pure, count_false_iw, List.count_replicate]

theorem length_shape (X : List Bool) : (shape r m X).length = slots r m := by
  simp [shape, slots]

theorem count_true_shape {X : List Bool} (hX : X.count true = verts r m + 1) :
    ∀ s ∈ shape r m X, s.count true = verts r m + 1 := by
  intro s hs
  simp only [shape, List.mem_append, List.mem_flatten, List.mem_replicate] at hs
  rcases hs with ⟨l, ⟨-, rfl⟩, hs⟩ | ⟨-, rfl⟩
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ⟨-, rfl⟩ | rfl
    · exact count_true_full
    · exact hX
  · exact count_true_full

theorem sum_count_false_shape (X : List Bool) :
    ((shape r m X).map (List.count false)).sum =
      verts r m * (reps r m * m + m) + reps r m * X.count false := by
  simp [shape, count_false_full]
  ring

/-- The template has the prescribed number of ones. -/
theorem count_true_template : (template r m).count true = counts r m true := by
  rw [template, count_true_assemble _ _ _ (count_true_shape count_true_pure), length_shape]
  rfl

/-- The template lacks exactly the slack in zeros. -/
theorem count_false_template :
    (template r m).count false + slack r m = counts r m false := by
  rw [template, count_false_assemble, sum_count_false_shape, length_shape, count_false_pure]
  simp only [counts, Nat.mul_zero, Nat.add_zero]
  omega

end Instance

/-! ## From a clique to a witness -/

section Complete

variable {r m : ℕ}

/-- Counting set bits over the coordinates is counting vertices. -/
theorem count_bits (p : Fin r × Fin (m + 1) → Prop) [DecidablePred p] :
    ((List.finRange (verts r m)).map fun c => decide (p (vert r m c))).count true =
      (Finset.univ.filter p).card := by
  have h1 : ((List.finRange (verts r m)).map fun c => decide (p (vert r m c))).count true =
      ((List.finRange (verts r m)).filter fun c => decide (p (vert r m c))).length := by
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun c _ => ?_
    simp
  have h2 : ((List.finRange (verts r m)).filter fun c => decide (p (vert r m c))).length =
      (Finset.univ.filter fun c => p (vert r m c)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
      List.toFinset_finRange]
    congr 1
    ext c
    simp
  rw [h1, h2]
  exact Finset.card_equiv finProdFinEquiv.symm fun c => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

theorem replicate_eq_map (b : Bool) :
    List.replicate (verts r m) b = (List.finRange (verts r m)).map fun _ => b := by
  rw [List.map_const', List.length_finRange]

/-- One vertex in each class. The vertices that the choice leaves out number `r * m`. -/
theorem card_unchosen (g : Fin r → Fin (m + 1)) :
    (Finset.univ.filter fun v : Fin r × Fin (m + 1) => v.2 ≠ g v.1).card = r * m := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ i : Fin r, (∑ j : Fin (m + 1), if j ≠ g i then 1 else 0) = m := by
    intro i
    rw [← Finset.card_filter, Finset.filter_ne' Finset.univ (g i),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rfl
  exact (Finset.sum_congr rfl fun i _ => h i).trans (by simp)

variable (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj]

/-- One vertex in each class, all chosen vertices pairwise adjacent. -/
def Clique (f : Fin r → Fin (m + 1)) : Prop :=
  ∀ i i', i ≠ i' → adj (i, f i) (i', f i')

/-- The replacement slot of a choice: a zero at every vertex that is not chosen. -/
def chosen (f : Fin r → Fin (m + 1)) : List Bool :=
  iw ((List.finRange (verts r m)).map fun c => decide ((vert r m c).2 ≠ f (vert r m c).1))

/-- The witness of a choice: the template with every pure slot replaced. -/
def witness (f : Fin r → Fin (m + 1)) : List Bool :=
  assemble (sepLen r m) (shape r m (chosen f))

theorem count_true_chosen (f : Fin r → Fin (m + 1)) :
    (chosen f).count true = verts r m + 1 := by
  simp [chosen, count_true_iw]

theorem count_false_chosen (f : Fin r → Fin (m + 1)) : (chosen f).count false = r * m := by
  rw [chosen, count_false_iw, count_bits fun v => v.2 ≠ f v.1, card_unchosen]

theorem count_witness (f : Fin r → Fin (m + 1)) (a : Bool) :
    (witness f).count a = counts r m a := by
  cases a with
  | true =>
    rw [witness, count_true_assemble _ _ _ (count_true_shape (count_true_chosen f)),
      length_shape]
    rfl
  | false =>
    rw [witness, count_false_assemble, sum_count_false_shape, length_shape,
      count_false_chosen]
    simp only [counts, slack]
    omega

theorem vword_sublist_full (u : Fin r × Fin (m + 1)) : vword adj u <+ full r m := by
  rw [full, replicate_eq_map]
  exact iw_sublist _ _ _ fun _ _ _ => rfl

theorem pure_sublist_chosen (f : Fin r → Fin (m + 1)) : pure r m <+ chosen f := by
  rw [pure, replicate_eq_map]
  exact iw_sublist _ _ _ fun _ _ h => by simp at h

variable {adj} in
/-- The word of a chosen vertex of a clique fits the replacement slot. -/
theorem vword_sublist_chosen {f : Fin r → Fin (m + 1)} (hf : Clique adj f) (i : Fin r) :
    vword adj (i, f i) <+ chosen f := by
  refine iw_sublist _ _ _ fun c _ h => ?_
  simp only [decide_eq_true_eq] at h ⊢
  intro hsel
  obtain ⟨hne, hz⟩ := h
  have hv : vert r m c = ((vert r m c).1, f (vert r m c).1) := Prod.ext rfl hsel
  by_cases hi : (vert r m c).1 = i
  · exact hne (by rw [hv, hi])
  · rcases hz with hz | hz
    · exact hi hz
    · exact hz (by rw [hv]; exact hf i _ (Ne.symm hi))

theorem flatten_replicate_sublist {α : Type*} {a b : List α} (h : a <+ b) :
    ∀ R : ℕ, (List.replicate R a).flatten <+ (List.replicate R b).flatten
  | 0 => List.Sublist.slnil
  | R + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    exact h.append (flatten_replicate_sublist h R)

theorem assemble_shape (X : List Bool) :
    assemble (sepLen r m) (shape r m X) =
      (List.replicate (reps r m) (assemble (sepLen r m) (List.replicate m (full r m)) ++
        (X ++ List.replicate (sepLen r m) false))).flatten ++
        assemble (sepLen r m) (List.replicate m (full r m)) := by
  rw [shape, assemble_append, assemble_flatten_replicate, assemble_append]
  simp [assemble]

/-- The template is a subsequence of every witness. -/
theorem template_sublist_witness (f : Fin r → Fin (m + 1)) : template r m <+ witness f := by
  rw [template, witness, assemble_shape, assemble_shape]
  exact (flatten_replicate_sublist
    ((List.Sublist.refl _).append ((pure_sublist_chosen f).append_right _)) _).append_right _

variable {adj} in
/-- The block of a class fits the slots around the replacement slot at the index of its
chosen vertex. -/
theorem block_sublist {f : Fin r → Fin (m + 1)} (hf : Clique adj f) (i : Fin r) :
    assemble (sepLen r m) (block adj i) <+
      assemble (sepLen r m)
        ((List.replicate (f i).val (full r m) ++ [chosen f]) ++
          List.replicate (m - (f i).val) (full r m)) := by
  have hlt : (f i).val < (List.finRange (m + 1)).length := by
    rw [List.length_finRange]
    exact (f i).isLt
  have hsplit : List.finRange (m + 1) =
      (List.finRange (m + 1)).take (f i).val ++
        f i :: (List.finRange (m + 1)).drop ((f i).val + 1) := by
    conv_lhs => rw [← List.take_append_drop (f i).val (List.finRange (m + 1)),
      List.drop_eq_getElem_cons hlt]
    simp
  have h1 := assemble_sublist_replicate (sepLen r m) (full r m)
    (((List.finRange (m + 1)).take (f i).val).map fun j => vword adj (i, j))
    (by
      intro s hs
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
      exact vword_sublist_full adj _)
  have h2 := assemble_sublist_replicate (sepLen r m) (full r m)
    (((List.finRange (m + 1)).drop ((f i).val + 1)).map fun j => vword adj (i, j))
    (by
      intro s hs
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
      exact vword_sublist_full adj _)
  have hl1 : (((List.finRange (m + 1)).take (f i).val).map
      fun j => vword adj (i, j)).length = (f i).val := by
    simp
  have hl2 : (((List.finRange (m + 1)).drop ((f i).val + 1)).map
      fun j => vword adj (i, j)).length = m - (f i).val := by
    simp
  rw [hl1] at h1
  rw [hl2] at h2
  rw [block, hsplit, List.map_append, List.map_cons, assemble_append, assemble_cons,
    assemble_append, assemble_append, assemble_cons, assemble_nil, List.append_nil]
  have key := h1.append
    (((vword_sublist_chosen hf i).append_right (List.replicate (sepLen r m) false)).append h2)
  simpa only [List.append_assoc] using key

variable {adj} in
/-- Every class string of a clique is a subsequence of the witness. -/
theorem classString_sublist_witness {f : Fin r → Fin (m + 1)} (hf : Clique adj f)
    (i : Fin r) : classString adj i <+ witness f := by
  have hm : m - (f i).val + (f i).val = m := by
    have := (f i).isLt
    omega
  have hrep : List.replicate m (full r m) =
      List.replicate (m - (f i).val) (full r m) ++ List.replicate (f i).val (full r m) := by
    rw [← List.replicate_add, hm]
  have hshape : shape r m (chosen f) =
      (List.replicate (m - (f i).val) (full r m) ++
        (List.replicate (reps r m)
          ((List.replicate (f i).val (full r m) ++ [chosen f]) ++
            List.replicate (m - (f i).val) (full r m))).flatten) ++
        List.replicate (f i).val (full r m) := by
    rw [← flatten_replicate_rotate, shape, hrep]
    simp only [List.append_assoc]
  rw [classString, witness, hshape, assemble_append, assemble_append,
    assemble_flatten_replicate, assemble_flatten_replicate]
  exact List.sublist_append_of_sublist_left
    (List.sublist_append_of_sublist_right (flatten_replicate_sublist (block_sublist hf i) _))

variable {adj} in
/-- A clique gives a common supersequence with the prescribed counts. -/
theorem supersequence_of_clique {f : Fin r → Fin (m + 1)} (hf : Clique adj f) :
    ∃ y : List Bool, (∀ a, y.count a = counts r m a) ∧ ∀ i, strings adj i <+ y := by
  refine ⟨witness f, count_witness f, ?_⟩
  rw [Fin.forall_fin_succ']
  refine ⟨fun i => ?_, ?_⟩
  · rw [strings, Fin.lastCases_castSucc]
    exact classString_sublist_witness hf i
  · rw [strings, Fin.lastCases_last]
    exact template_sublist_witness f

end Complete

/-! ## From a witness to a clique -/

section Sound

variable {r m : ℕ}

/-- Slot `a * (m + 1) + m` of the shape is the special slot. -/
theorem shape_getElem? (X : List Bool) {a : ℕ} (ha : a < reps r m) :
    (shape r m X)[a * (m + 1) + m]? = some X := by
  have hb : (List.replicate m (full r m) ++ [X]).length = m + 1 := by simp
  have h := getElem?_flatten_replicate (List.replicate m (full r m) ++ [X]) (reps r m) a m ha
    (by omega)
  rw [hb] at h
  have hlen : a * (m + 1) + m <
      (List.replicate (reps r m) (List.replicate m (full r m) ++ [X])).flatten.length := by
    simp only [List.length_flatten, List.map_replicate, hb, List.sum_replicate_nat]
    have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at this
    omega
  rw [shape, List.getElem?_append_left hlen, h]
  simp

theorem shape_iw (X : List Bool) (hX : ∃ bs : List Bool, bs.length = verts r m ∧ X = iw bs) :
    ∀ s ∈ shape r m X, ∃ bs : List Bool, bs.length = verts r m ∧ s = iw bs := by
  have hfull : ∃ bs : List Bool, bs.length = verts r m ∧ full r m = iw bs :=
    ⟨_, List.length_replicate, rfl⟩
  intro s hs
  simp only [shape, List.mem_append, List.mem_flatten, List.mem_replicate] at hs
  rcases hs with ⟨l, ⟨-, rfl⟩, hs⟩ | ⟨-, rfl⟩
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ⟨-, rfl⟩ | rfl
    · exact hfull
    · exact hX
  · exact hfull

/-- Inside a slot the template has at most one zero in each gap. -/
theorem gap_template_le_one {j c : ℕ} (hj : j < slots r m) (hc : c < verts r m) :
    gap (template r m) (j * (verts r m + 1) + (c + 1)) ≤ 1 := by
  have hj' : j < (shape r m (pure r m)).length := by rwa [length_shape]
  rw [template, gap_assemble _ _ _ (count_true_shape count_true_pure) j hj' (c + 1)
    (Nat.succ_pos c) (by omega)]
  obtain ⟨bs, hbs, hs⟩ := shape_iw (pure r m) ⟨_, List.length_replicate, rfl⟩ _
    (List.getElem_mem hj')
  rw [hs]
  exact gap_iw_le_one bs c (by omega)

/-- Inside a pure slot the template has no zero. -/
theorem gap_template_pure {a c : ℕ} (ha : a < reps r m) (hc : c < verts r m) :
    gap (template r m) ((a * (m + 1) + m) * (verts r m + 1) + (c + 1)) = 0 := by
  have hj : a * (m + 1) + m < slots r m := by
    have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt ha)
    rw [Nat.succ_mul] at this
    rw [slots]
    omega
  have hj' : a * (m + 1) + m < (shape r m (pure r m)).length := by rwa [length_shape]
  rw [template, gap_assemble _ _ _ (count_true_shape count_true_pure) _ hj' (c + 1)
    (Nat.succ_pos c) (by omega)]
  have hget : (shape r m (pure r m))[a * (m + 1) + m] = pure r m := by
    have h := shape_getElem? (pure r m) ha
    rw [List.getElem?_eq_getElem hj'] at h
    exact Option.some.inj h
  rw [hget, pure, gap_iw _ c (by simpa using hc)]
  simp

/-- A slot index and an offset inside the slot determine each other. -/
theorem slot_index_inj {w j j' c c' : ℕ} (hc : c < w) (hc' : c' < w)
    (h : j * w + c = j' * w + c') : j = j' ∧ c = c' := by
  have hw : 0 < w := by omega
  have h1 : (j * w + c) / w = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hc, Nat.add_zero]
  have h2 : (j' * w + c') / w = j' := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hc', Nat.add_zero]
  have hj : j = j' := by rw [← h1, ← h2, h]
  subst hj
  exact ⟨rfl, by omega⟩

variable (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj]

/-- Class `i` has a vertex whose word lies gap by gap inside slot `j` of `y`. -/
def Fits (y : List Bool) (i : Fin r) (j : ℕ) : Prop :=
  ∃ u : Fin r × Fin (m + 1), u.1 = i ∧ ∀ c, c < verts r m →
    gap (vword adj u) (c + 1) ≤ gap y (j * (verts r m + 1) + (c + 1))

section Witness

variable {y : List Bool} (hy1 : y.count true = counts r m true)
  (hy0 : y.count false = counts r m false) (ht : template r m <+ y)

include hy1 ht in
theorem gap_template_le (ρ : ℕ) : gap (template r m) ρ ≤ gap y ρ :=
  gap_le_of_sublist ht (count_true_template.trans hy1.symm) ρ

include hy1 hy0 ht in
/-- The zeros of a witness beyond the template number the slack. -/
theorem sum_extra :
    ∑ ρ ∈ Finset.range (counts r m true + 1), (gap y ρ - gap (template r m) ρ) =
      slack r m := by
  have h1 := sum_gap y
  have h2 := sum_gap (template r m)
  rw [hy1, hy0] at h1
  rw [count_true_template] at h2
  rw [Finset.sum_tsub_distrib _ fun ρ _ => gap_template_le hy1 ht ρ, h1, h2,
    ← count_false_template]
  omega

include hy1 hy0 ht in
/-- A factor of a witness that holds a separator reaches a slot boundary. -/
theorem sep_boundary {p s t : List Bool} (hy : y = p ++ (s ++ t))
    (hs : sepLen r m ≤ s.count false) :
    ∃ k, p.count true ≤ k * (verts r m + 1) ∧
      k * (verts r m + 1) ≤ p.count true + s.count true := by
  by_contra hno
  have hno : ∀ k, p.count true ≤ k * (verts r m + 1) →
      p.count true + s.count true < k * (verts r m + 1) := fun k hk =>
    Nat.lt_of_not_le fun hle => hno ⟨k, hk, hle⟩
  have hpos : 0 < p.count true := by
    by_contra h0
    have := hno 0 (by omega)
    omega
  have htot : p.count true + s.count true ≤ counts r m true := by
    rw [← hy1, hy, List.count_append, List.count_append]
    omega
  have hjl : (p.count true - 1) / (verts r m + 1) * (verts r m + 1) < p.count true := by
    have := Nat.div_mul_le_self (p.count true - 1) (verts r m + 1)
    omega
  have hju : p.count true ≤ ((p.count true - 1) / (verts r m + 1) + 1) * (verts r m + 1) := by
    have := Nat.lt_div_mul_add (a := p.count true - 1) (Nat.add_pos_right (verts r m) Nat.one_pos)
    rw [Nat.succ_mul]
    omega
  generalize (p.count true - 1) / (verts r m + 1) = j at hjl hju
  have hup := hno (j + 1) hju
  rw [Nat.succ_mul] at hup
  have hj : j < slots r m := by
    have h1 : j * (verts r m + 1) < slots r m * (verts r m + 1) := by
      have : counts r m true = slots r m * (verts r m + 1) :=
        Nat.mul_comm (verts r m + 1) (slots r m)
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hbound := count_false_le_sum_gap p s t
  rw [← hy] at hbound
  have hterm : ∀ ρ ∈ Finset.range (s.count true + 1),
      gap y (p.count true + ρ) ≤
        1 + (gap y (p.count true + ρ) - gap (template r m) (p.count true + ρ)) := by
    intro ρ hρ
    have hρ' : ρ ≤ s.count true := Nat.lt_succ_iff.mp (Finset.mem_range.mp hρ)
    have hidx : p.count true + ρ =
        j * (verts r m + 1) + ((p.count true + ρ - j * (verts r m + 1) - 1) + 1) := by omega
    have h1 : gap (template r m) (p.count true + ρ) ≤ 1 := by
      rw [hidx]
      exact gap_template_le_one hj (by omega)
    omega
  have hshift : ∑ ρ ∈ Finset.range (s.count true + 1),
      (gap y (p.count true + ρ) - gap (template r m) (p.count true + ρ)) ≤ slack r m := by
    rw [← sum_extra hy1 hy0 ht]
    have hico := Finset.sum_Ico_eq_sum_range
      (fun x => gap y x - gap (template r m) x) (p.count true)
      (p.count true + (s.count true + 1))
    rw [Nat.add_sub_cancel_left] at hico
    rw [← hico]
    refine Finset.sum_le_sum_of_subset fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have hfinal : s.count false ≤ (s.count true + 1) + slack r m := by
    refine hbound.trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_one]
    omega
  rw [sepLen] at hs
  omega

open Classical in
include hy1 hy0 ht in
/-- The words of one class, in order with their separators, meet slots that fit them
except for the slots that the count leaves over. -/
theorem fit_count (i : Fin r) : ∀ ws : List (List Bool),
    (∀ s ∈ ws, ∃ u : Fin r × Fin (m + 1), u.1 = i ∧ s = vword adj u) →
    ∀ (p q : List Bool) (t : ℕ), y = p ++ q → t * (verts r m + 1) ≤ p.count true →
      assemble (sepLen r m) ws <+ q →
      2 * ws.length + t ≤ slots r m +
        ((Finset.range (slots r m)).filter fun j => t ≤ j ∧ Fits adj y i j).card := by
  have hones : y.count true = slots r m * (verts r m + 1) :=
    hy1.trans (Nat.mul_comm (verts r m + 1) (slots r m))
  intro ws
  induction ws with
  | nil =>
    intro _ p q t hy htp _
    have hp : p.count true ≤ y.count true := by
      rw [hy, List.count_append]
      omega
    have : t ≤ slots r m := Nat.le_of_mul_le_mul_right (by omega) (Nat.add_pos_right (verts r m) Nat.one_pos)
    simp only [List.length_nil]
    omega
  | cons s ws ih =>
    intro hws p q t hy htp hsub
    obtain ⟨u, hu, rfl⟩ := hws _ List.mem_cons_self
    rw [assemble_cons] at hsub
    obtain ⟨q1, q2, rfl, h1, h2⟩ := List.append_sublist_iff.mp hsub
    obtain ⟨a, b, rfl, ha, hb⟩ := List.append_sublist_iff.mp h1
    have hsep : sepLen r m ≤ b.count false := by
      have := hb.count_le false
      rwa [List.count_replicate_self] at this
    have hy' : y = (p ++ a) ++ (b ++ q2) := by
      rw [hy]
      simp only [List.append_assoc]
    obtain ⟨k, hk1, hk2⟩ := sep_boundary hy1 hy0 ht hy' hsep
    have hy'' : y = (p ++ a ++ b) ++ q2 := by
      rw [hy]
      simp only [List.append_assoc]
    have hih := ih (fun s hs => hws s (List.mem_cons_of_mem _ hs)) (p ++ a ++ b) q2 k hy''
      (by rw [List.count_append]; omega) h2
    have ha1 : verts r m + 1 ≤ a.count true := by
      have := ha.count_le true
      rwa [count_true_vword] at this
    rw [List.count_append] at hk1 hk2
    have hkt : t + 1 ≤ k := by
      have h3 : (t + 1) * (verts r m + 1) ≤ k * (verts r m + 1) := by
        rw [Nat.succ_mul]
        omega
      exact Nat.le_of_mul_le_mul_right h3 (Nat.add_pos_right (verts r m) Nat.one_pos)
    have hmono : ∀ k', t ≤ k' →
        ((Finset.range (slots r m)).filter fun j => k' ≤ j ∧ Fits adj y i j) ⊆
          (Finset.range (slots r m)).filter fun j => t ≤ j ∧ Fits adj y i j := by
      intro k' hk' j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hk'.trans hj.2.1, hj.2.2⟩
    simp only [List.length_cons]
    rcases Nat.lt_or_ge (t + 1) k with hlt | hge
    · have := Finset.card_le_card (hmono k (by omega))
      omega
    · have hk : k = t + 1 := by omega
      subst hk
      rw [Nat.succ_mul] at hk1 hk2
      have hpt : p.count true = t * (verts r m + 1) := by omega
      have hat : a.count true = verts r m + 1 := by omega
      have htslots : t < slots r m := by
        have h3 : (t + 1) * (verts r m + 1) ≤ slots r m * (verts r m + 1) := by
          rw [Nat.succ_mul, ← hones, hy', List.count_append, List.count_append,
            List.count_append]
          omega
        exact Nat.lt_of_succ_le (Nat.le_of_mul_le_mul_right h3 (Nat.add_pos_right (verts r m) Nat.one_pos))
      have hfit : Fits adj y i t := by
        refine ⟨u, hu, fun c hc => ?_⟩
        have hgap : gap y (t * (verts r m + 1) + (c + 1)) = gap a (c + 1) := by
          rw [hy, ← hpt, List.append_assoc,
            gap_append_pos _ _ (Nat.succ_pos c), gap_append_lt _ (by omega)]
        rw [hgap]
        exact gap_le_of_sublist ha (by rw [count_true_vword, hat]) (c + 1)
      have hstrict : ((Finset.range (slots r m)).filter fun j => t + 1 ≤ j ∧ Fits adj y i j) ⊂
          (Finset.range (slots r m)).filter fun j => t ≤ j ∧ Fits adj y i j := by
        refine Finset.ssubset_iff_of_subset (hmono (t + 1) (Nat.le_succ t)) |>.mpr
          ⟨t, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨htslots, Nat.le_refl t, hfit⟩
        · rw [Finset.mem_filter]
          rintro ⟨-, h, -⟩
          omega
      have := Finset.card_lt_card hstrict
      omega

end Witness

/-- The gap behind the one of coordinate `c` in a vertex word. -/
theorem gap_vword (u : Fin r × Fin (m + 1)) (c : Fin (verts r m)) :
    gap (vword adj u) (c.val + 1) = if Zero adj u (vert r m c) then 1 else 0 := by
  rw [vword, gap_iw _ c.val (by simp)]
  simp

theorem pure_lt_slots {a : ℕ} (ha : a < reps r m) : a * (m + 1) + m < slots r m := by
  have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at this
  rw [slots]
  omega

open Classical in
/-- A common supersequence with the prescribed counts gives a clique. -/
theorem clique_of_supersequence
    (h : ∃ y : List Bool, (∀ a, y.count a = counts r m a) ∧ ∀ i, strings adj i <+ y) :
    ∃ f, Clique adj f := by
  obtain ⟨y, hcount, hsub⟩ := h
  have hy1 := hcount true
  have hy0 := hcount false
  rw [Fin.forall_fin_succ'] at hsub
  obtain ⟨hcls, ht⟩ := hsub
  simp only [strings, Fin.lastCases_castSucc] at hcls
  rw [strings, Fin.lastCases_last] at ht
  by_contra hno
  have hno : ∀ f, ¬Clique adj f := fun f hf => hno ⟨f, hf⟩
  -- Each class leaves at most `2 * m` slots without a fitting vertex word.
  have hfit : ∀ i : Fin r,
      ((Finset.range (slots r m)).filter fun j => ¬Fits adj y i j).card ≤ 2 * m := by
    intro i
    have h := fit_count adj hy1 hy0 ht i (List.replicate (reps r m) (block adj i)).flatten
      (by
        intro s hs
        simp only [List.mem_flatten, List.mem_replicate] at hs
        obtain ⟨l, ⟨-, rfl⟩, hs⟩ := hs
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
        exact ⟨(i, j), rfl, rfl⟩)
      [] y 0 rfl (by simp) (hcls i)
    have hlen : (List.replicate (reps r m) (block adj i)).flatten.length =
        reps r m * (m + 1) := by
      simp [block]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.range (slots r m)) fun j => Fits adj y i j
    rw [Finset.card_range] at hsplit
    have hsame : ((Finset.range (slots r m)).filter fun j => 0 ≤ j ∧ Fits adj y i j) =
        (Finset.range (slots r m)).filter fun j => Fits adj y i j :=
      Finset.filter_congr fun j _ => by simp
    rw [hlen, hsame] at h
    have hslots : slots r m = reps r m * (m + 1) + m := rfl
    omega
  -- The pure slots that fit a vertex word of every class.
  let pureIdx : Finset ℕ := (Finset.range (reps r m)).image fun a => a * (m + 1) + m
  have hpcard : pureIdx.card = reps r m := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro a b hab
    have hab' : a * (m + 1) = b * (m + 1) := Nat.add_right_cancel hab
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hab'
  let bad : Finset ℕ := Finset.univ.biUnion fun i : Fin r =>
    (Finset.range (slots r m)).filter fun j => ¬Fits adj y i j
  have hbad : bad.card ≤ r * (2 * m) := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 * m) fun i _ => hfit i).trans ?_
    simp
  have hnice : reps r m - r * (2 * m) ≤ (pureIdx \ bad).card := by
    have := Finset.le_card_sdiff bad pureIdx
    omega
  -- Each such slot holds more zeros beyond the template than a clique would need.
  have hslot : ∀ j ∈ pureIdx \ bad, r * m + 1 ≤ ∑ c ∈ Finset.range (verts r m),
      (gap y (j * (verts r m + 1) + (c + 1)) -
        gap (template r m) (j * (verts r m + 1) + (c + 1))) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    obtain ⟨hjp, hjb⟩ := hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hjp
    rw [Finset.mem_range] at ha
    have hfits : ∀ i, Fits adj y i (a * (m + 1) + m) := by
      intro i
      by_contra hni
      exact hjb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pure_lt_slots ha), hni⟩⟩)
    choose u hu1 hu2 using hfits
    have hui : ∀ i, (i, (u i).2) = u i := fun i => Prod.ext (hu1 i).symm rfl
    have hg := hno fun i => (u i).2
    simp only [Clique, not_forall] at hg
    obtain ⟨i, i', hne, hnadj⟩ := hg
    rw [hui, hui] at hnadj
    have hcard : r * m + 1 ≤
        (Finset.univ.filter fun v : Fin r × Fin (m + 1) => ∃ i, Zero adj (u i) v).card := by
      have hsub : insert (u i')
          (Finset.univ.filter fun v : Fin r × Fin (m + 1) => v.2 ≠ (u v.1).2) ⊆
          Finset.univ.filter fun v : Fin r × Fin (m + 1) => ∃ i, Zero adj (u i) v := by
        intro v hv
        rw [Finset.mem_insert] at hv
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hv with rfl | hv
        · exact ⟨i, fun h => hne ((hu1 i).symm.trans
            ((congrArg Prod.fst h.symm).trans (hu1 i'))), Or.inr hnadj⟩
        · rw [Finset.mem_filter] at hv
          exact ⟨v.1, fun h => hv.2 (congrArg Prod.snd h), Or.inl (hu1 v.1).symm⟩
      have hnot : u i' ∉
          Finset.univ.filter fun v : Fin r × Fin (m + 1) => v.2 ≠ (u v.1).2 := by
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        exact h (by rw [hu1 i'])
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hle
      have hc := card_unchosen fun i : Fin r => (u i).2
      omega
    have hcoord : (Finset.univ.filter fun c : Fin (verts r m) =>
          ∃ i, Zero adj (u i) (vert r m c)).card =
        (Finset.univ.filter fun v : Fin r × Fin (m + 1) => ∃ i, Zero adj (u i) v).card :=
      Finset.card_equiv finProdFinEquiv.symm fun c => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
    rw [← Fin.sum_univ_eq_sum_range (fun c => gap y ((a * (m + 1) + m) * (verts r m + 1) +
      (c + 1)) - gap (template r m) ((a * (m + 1) + m) * (verts r m + 1) + (c + 1)))
      (verts r m)]
    calc r * m + 1
        ≤ (Finset.univ.filter fun c : Fin (verts r m) =>
            ∃ i, Zero adj (u i) (vert r m c)).card := by rw [hcoord]; exact hcard
      _ = ∑ _c ∈ Finset.univ.filter fun c : Fin (verts r m) =>
            ∃ i, Zero adj (u i) (vert r m c), 1 := by simp
      _ ≤ ∑ c ∈ Finset.univ.filter fun c : Fin (verts r m) =>
            ∃ i, Zero adj (u i) (vert r m c),
            (gap y ((a * (m + 1) + m) * (verts r m + 1) + (c.val + 1)) -
              gap (template r m) ((a * (m + 1) + m) * (verts r m + 1) + (c.val + 1))) := by
          refine Finset.sum_le_sum fun c hc => ?_
          obtain ⟨i, hz⟩ := (Finset.mem_filter.mp hc).2
          have h1 := hu2 i c.val c.isLt
          rw [gap_vword adj (u i) c, if_pos hz] at h1
          rw [gap_template_pure ha c.isLt]
          exact h1
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  -- The slots are disjoint, so their zeros add up inside the slack.
  have hones : counts r m true = slots r m * (verts r m + 1) :=
    Nat.mul_comm (verts r m + 1) (slots r m)
  have htotal : (pureIdx \ bad).card * (r * m + 1) ≤ slack r m := by
    rw [← sum_extra hy1 hy0 ht]
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * (verts r m + 1) + (x.2 + 1))
        ((pureIdx \ bad) ×ˢ Finset.range (verts r m) : Finset (ℕ × ℕ)) := by
      intro x hx x' hx' hxx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hx'
      obtain ⟨h1, h2⟩ := slot_index_inj (c := x.2 + 1) (c' := x'.2 + 1) (by omega) (by omega)
        hxx
      exact Prod.ext h1 (by omega)
    calc (pureIdx \ bad).card * (r * m + 1)
        = ∑ _j ∈ pureIdx \ bad, (r * m + 1) := by simp
      _ ≤ ∑ j ∈ pureIdx \ bad, ∑ c ∈ Finset.range (verts r m),
            (gap y (j * (verts r m + 1) + (c + 1)) -
              gap (template r m) (j * (verts r m + 1) + (c + 1))) := Finset.sum_le_sum hslot
      _ = ∑ x ∈ (pureIdx \ bad) ×ˢ Finset.range (verts r m),
            (gap y (x.1 * (verts r m + 1) + (x.2 + 1)) -
              gap (template r m) (x.1 * (verts r m + 1) + (x.2 + 1))) :=
          (Finset.sum_product' _ _ _).symm
      _ = ∑ ρ ∈ ((pureIdx \ bad) ×ˢ Finset.range (verts r m)).image
            (fun x : ℕ × ℕ => x.1 * (verts r m + 1) + (x.2 + 1)),
            (gap y ρ - gap (template r m) ρ) :=
          (Finset.sum_image (f := fun ρ => gap y ρ - gap (template r m) ρ) hinj).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset fun ρ hρ => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hρ
          rw [Finset.mem_product, Finset.mem_range] at hx
          obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx.1).1
          have hlt := pure_lt_slots (Finset.mem_range.mp ha)
          rw [hxa] at hlt
          have := Nat.mul_le_mul_right (verts r m + 1) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at this
          rw [Finset.mem_range, hones]
          omega
  -- The repetitions outnumber the exceptions.
  have hn : r * m ≤ verts r m := Nat.mul_le_mul_left r (Nat.le_succ m)
  have hR : 2 * (r * m) * (r * m) + 2 * (r * m) + 1 ≤ reps r m := by
    have h1 : 2 * (r * m) * (r * m) ≤ 2 * verts r m * verts r m :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hn
    rw [reps]
    omega
  have hcomm : r * (2 * m) = 2 * (r * m) := by ring
  rw [hcomm] at hnice
  obtain ⟨x, hx⟩ : ∃ x, reps r m = x + 2 * (r * m) := ⟨reps r m - 2 * (r * m), by omega⟩
  rw [hx] at hnice hR
  have h3 : x * (r * m + 1) ≤ (x + 2 * (r * m)) * (r * m) := by
    refine (Nat.mul_le_mul_right _ (by omega)).trans (htotal.trans ?_)
    rw [slack, hx]
  have h4 : x * (r * m + 1) = x * (r * m) + x := by ring
  have h5 : (x + 2 * (r * m)) * (r * m) = x * (r * m) + 2 * (r * m) * (r * m) := by ring
  omega

/-- Partitioned clique as a common supersequence with prescribed counts: `r` classes of
`m + 1` vertices have one vertex each, pairwise adjacent, iff the `r + 1` binary strings
have a common supersequence with the prescribed number of each bit. -/
theorem clique_iff_supersequence :
    (∃ f, Clique adj f) ↔
      ∃ y : List Bool, (∀ a, y.count a = counts r m a) ∧ ∀ i, strings adj i <+ y :=
  ⟨fun ⟨_, hf⟩ => supersequence_of_clique hf, clique_of_supersequence adj⟩

end Sound

/-! ## Sizes -/

section Size

variable {r m : ℕ} (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj]

/-- The template has as many letters as the counts prescribe, less the slack. -/
theorem length_template :
    (template r m).length + slack r m = counts r m true + counts r m false := by
  rw [← count_true_template, ← count_false_template,
    ← List.count_true_add_count_false (l := template r m)]
  omega

theorem length_vword_le (u : Fin r × Fin (m + 1)) :
    (vword adj u).length ≤ 2 * verts r m + 1 := by
  rw [vword, length_iw]
  have := List.count_le_length (a := true)
    (l := (List.finRange (verts r m)).map fun c => decide (Zero adj u (vert r m c)))
  simp only [List.length_map, List.length_finRange] at this ⊢
  omega

/-- Every class string has at most `2n + 1 + h` letters for each of its `R (m + 1)`
vertex words. -/
theorem length_classString_le (i : Fin r) :
    (classString adj i).length ≤
      (2 * verts r m + 1 + sepLen r m) * (reps r m * (m + 1)) := by
  have hlen : (List.replicate (reps r m) (block adj i)).flatten.length =
      reps r m * (m + 1) := by
    simp [block]
  have hsum : (((List.replicate (reps r m) (block adj i)).flatten).map List.length).sum ≤
      (reps r m * (m + 1)) * (2 * verts r m + 1) := by
    have h := List.sum_le_card_nsmul
      (((List.replicate (reps r m) (block adj i)).flatten).map List.length)
      (2 * verts r m + 1) (by
        intro n hn
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
        simp only [List.mem_flatten, List.mem_replicate] at hs
        obtain ⟨l, ⟨-, rfl⟩, hs⟩ := hs
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hs
        exact length_vword_le adj _)
    rwa [List.length_map, hlen, smul_eq_mul] at h
  rw [classString, length_assemble, hlen]
  have h5 : (2 * verts r m + 1 + sepLen r m) * (reps r m * (m + 1)) =
      (reps r m * (m + 1)) * (2 * verts r m + 1) + sepLen r m * (reps r m * (m + 1)) := by
    ring
  omega

end Size

/-! ## Lock programs -/

section Locks

variable {r m : ℕ} (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj]

/-- The lock count of the clique scripts depends on the number of classes only. -/
theorem card_lock_clique : Fintype.card (Lock (r + 1) Bool) = 2 * r + 7 := by
  rw [Supersequence.card_lock]
  simp
  omega

/-- The lock count of the one word of a clique instance. -/
theorem card_oneWord_clique :
    Fintype.card (Lock (r + 1) Bool ⊕ (Fin (r + 1) ⊕ Bool)) = 3 * r + 10 := by
  rw [OneWord.card_lock]
  simp
  omega

/-- The `r + 3` scripts of a clique instance reach a stuck state iff the classes have
one vertex each, pairwise adjacent. -/
theorem stuck_scripts_iff_clique {succ : Fin (r + 1) ⊕ Bool → Fin (r + 1) ⊕ Bool}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t') :
    system.closure (Stuck system Final)
        (root (scripts succ (strings adj) (counts r m))) ↔ ∃ f, Clique adj f :=
  (stuck_iff_supersequence hfix hcyc _ _).trans (clique_iff_supersequence adj).symm

/-- The reduction from partitioned clique to stuck reachability with `2r + 7` locks: one
ring order serves every graph on `r` classes of `m + 1` vertices. The scripts are `WF`,
`Balanced` and free of re-acquires of a held lock. -/
theorem exists_scripts_clique (r m : ℕ) :
    ∃ succ : Fin (r + 1) ⊕ Bool → Fin (r + 1) ⊕ Bool,
      ∀ (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj],
        WF (scripts succ (strings adj) (counts r m)) ∧
        Balanced (scripts succ (strings adj) (counts r m)) ∧
        Reduction.NoReacquire (scripts succ (strings adj) (counts r m)) ∧
        (system.closure (Stuck system Final)
            (root (scripts succ (strings adj) (counts r m))) ↔ ∃ f, Clique adj f) := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := r + 1) (A := Bool) (by simp)
  exact ⟨succ, fun adj _ => ⟨scripts_wf succ hfix _ _, scripts_balanced succ hfix _ _,
    scripts_noReacquire succ hfix _ _, stuck_scripts_iff_clique adj hfix hcyc⟩⟩

section OneWord

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ]

/-- At least `r + 3` copies of the one word of a clique instance reach a stuck state iff
the classes have one vertex each, pairwise adjacent. -/
theorem stuck_oneWord_iff_clique {succ : Fin (r + 1) ⊕ Bool → Fin (r + 1) ⊕ Bool}
    (hfix : ∀ t, succ t ≠ t) (hcyc : ∀ t t', ∃ n, succ^[n] t = t')
    {order : List (Fin (r + 1) ⊕ Bool)} (hnd : order.Nodup) (hall : ∀ t, t ∈ order)
    (hΘ : r + 3 ≤ Fintype.card Θ) :
    system.closure (Stuck system Final)
        (root fun _ : Θ => OneWord.oneWord succ order (strings adj) (counts r m)) ↔
      ∃ f, Clique adj f :=
  (OneWord.stuck_oneWord_iff hfix hcyc hnd hall (by simp; omega) _ _).trans
    (clique_iff_supersequence adj).symm

/-- The reduction from partitioned clique to copies of one word over `3r + 10` locks:
one ring order and one block order serve every graph on `r` classes of `m + 1`
vertices. -/
theorem exists_one_word_clique (r m : ℕ) :
    ∃ (succ : Fin (r + 1) ⊕ Bool → Fin (r + 1) ⊕ Bool) (order : List (Fin (r + 1) ⊕ Bool)),
      ∀ (adj : Fin r × Fin (m + 1) → Fin r × Fin (m + 1) → Prop) [DecidableRel adj],
        WF (fun _ : Θ => OneWord.oneWord succ order (strings adj) (counts r m)) ∧
        Balanced (fun _ : Θ => OneWord.oneWord succ order (strings adj) (counts r m)) ∧
        Reduction.NoReacquire
          (fun _ : Θ => OneWord.oneWord succ order (strings adj) (counts r m)) ∧
        (r + 3 ≤ Fintype.card Θ →
          (system.closure (Stuck system Final)
              (root fun _ : Θ => OneWord.oneWord succ order (strings adj) (counts r m)) ↔
            ∃ f, Clique adj f)) := by
  obtain ⟨succ, hfix, hcyc⟩ := exists_ring (k := r + 1) (A := Bool) (by simp)
  refine ⟨succ, Finset.univ.toList, fun adj _ => ⟨
    Guarded.wf_copies (scripts_wf succ hfix _ _) (scripts_balanced succ hfix _ _) _,
    Guarded.balanced_copies (scripts_balanced succ hfix _ _) _,
    Guarded.noReacquire_copies (scripts_noReacquire succ hfix _ _)
      (scripts_balanced succ hfix _ _) _,
    fun hΘ => stuck_oneWord_iff_clique adj hfix hcyc (Finset.nodup_toList _)
      (fun t => Finset.mem_toList.mpr (Finset.mem_univ t)) hΘ⟩⟩

end OneWord

end Locks

end Minerva.Process.Deadlock.SupersequenceClique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_of_lt

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_append_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_append_lt

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_append_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_append_add

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_append_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_append_pos

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_le_append_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_le_append_right

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_le_append_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_le_append_left

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.sum_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.sum_gap

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_le_of_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_le_of_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_le_sum_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_le_sum_gap

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_tail

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_tail' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_tail

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_iw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_iw

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_iw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_iw

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_tail

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_iw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_iw

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_iw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_iw

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_iw_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_iw_le_one

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.tail_sublist' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.tail_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.iw_sublist' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.iw_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.assemble_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.assemble_nil

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.assemble_cons' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.assemble_cons

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.assemble_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.assemble_append

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.assemble_flatten_replicate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.assemble_flatten_replicate

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.assemble_sublist_replicate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.assemble_sublist_replicate

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_assemble' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_assemble

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_assemble' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_assemble

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_assemble' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_assemble

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_assemble

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.flatten_replicate_rotate' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.flatten_replicate_rotate

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.getElem?_flatten_replicate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.getElem?_flatten_replicate

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_vword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_vword

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_full' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_full

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_pure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_pure

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_full

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_pure

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_shape

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_shape

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.sum_count_false_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.sum_count_false_shape

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_template' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_template

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_template' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_template

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_bits

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.replicate_eq_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.replicate_eq_map

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.card_unchosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.card_unchosen

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_true_chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_true_chosen

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_false_chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_false_chosen

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.count_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.count_witness

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.vword_sublist_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.vword_sublist_full

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.pure_sublist_chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.pure_sublist_chosen

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.vword_sublist_chosen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.vword_sublist_chosen

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.flatten_replicate_sublist' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.flatten_replicate_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.assemble_shape' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.assemble_shape

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.template_sublist_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.template_sublist_witness

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.block_sublist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.block_sublist

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.classString_sublist_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.classString_sublist_witness

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.supersequence_of_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.supersequence_of_clique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.shape_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.shape_getElem?

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.shape_iw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.shape_iw

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_template_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_template_le_one

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_template_pure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_template_pure

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.slot_index_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.slot_index_inj

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_template_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_template_le

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.sum_extra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.sum_extra

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.sep_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.sep_boundary

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.fit_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.fit_count

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.gap_vword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.gap_vword

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.pure_lt_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.pure_lt_slots

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.clique_of_supersequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.clique_of_supersequence

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.clique_iff_supersequence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.clique_iff_supersequence

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_template' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_template

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_vword_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_vword_le

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.length_classString_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.length_classString_le

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.card_lock_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.card_lock_clique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.card_oneWord_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.card_oneWord_clique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.stuck_scripts_iff_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.stuck_scripts_iff_clique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.exists_scripts_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.exists_scripts_clique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.stuck_oneWord_iff_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.stuck_oneWord_iff_clique

/-- info: 'Minerva.Process.Deadlock.SupersequenceClique.exists_one_word_clique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.SupersequenceClique.exists_one_word_clique
