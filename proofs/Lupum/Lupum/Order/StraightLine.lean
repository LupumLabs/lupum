import Mathlib.Data.Finset.Card

/-!
# Straight-line programs and the factor bound

 slice K3 (report `R:91`, `R:136`). A straight-line program over an alphabet `α` is a list
of rules. A rule is a terminal letter or the concatenation of two earlier rules. The start is
the last rule.

* `expandAt` reads one rule as a word. A concatenation whose indices are not both smaller than
  its own index reads as the empty word, so `expandAt` is total on every rule list. For a
  well-formed program (`StraightLine`, field `acyclic`) the guard always holds
  (`expandAt_concat`), and `expand` is the usual expansion.
* `factors ℓ w` is the finite set of distinct contiguous factors of length `ℓ` of `w`
  (`mem_factors`).
* `cross rules ℓ r` is the set of length-`ℓ` words that cross the boundary of the
  concatenation rule `r` with `s` letters on its left side, `1 ≤ s < ℓ`. It has at most `ℓ - 1`
  elements (`card_cross_le`).
* `factors_subset_crossAll`: for `2 ≤ ℓ`, every length-`ℓ` factor of every rule crosses the
  boundary of some concatenation rule of the list. A terminal has length one and contains no
  such factor; a factor of a concatenation lies in the left part, lies in the right part, or
  crosses the boundary.
* `card_factors_le`: for `2 ≤ ℓ`, the expansion of a program with `g` concatenation rules has
  at most `g * (ℓ - 1)` distinct factors of length `ℓ`. This is the binary-rule form of the
  factor lemma of Charikar et al. (IEEE TIT 51, 2005, Lemma 3, p. 2557) that the report proves
  at `R:136`.

The bound is stated for `expandAt rules i` on every rule list and every index
(`card_factors_le_expandAt`), so it does not use the field `acyclic`. The program form is the
special case at the last index. Without `2 ≤ ℓ` the bound fails: a one-letter program has one
factor of length one and no concatenation rule (`one_letter_factors`).

Non-claims. No grammar size measure other than the number of concatenation rules, no smallest
grammar, no compressor, no checker for a chip-firing word.
-/

namespace Lupum.Order.StraightLine

variable {α : Type*}

/-- A rule of a straight-line program: a terminal letter, or the concatenation of the rules at
two indices. -/
inductive Rule (α : Type*) where
  /-- A terminal letter. -/
  | term (a : α)
  /-- The concatenation of the rules at indices `j` and `k`. -/
  | concat (j k : ℕ)
  deriving DecidableEq

/-- A rule is a concatenation rule. -/
def Rule.isConcat : Rule α → Bool
  | .term _ => false
  | .concat _ _ => true

/-- A well-formed acyclic straight-line program: every concatenation rule refers to two
strictly earlier rules. The start is the last rule. -/
structure Program (α : Type*) where
  /-- The rules, in order. -/
  rules : List (Rule α)
  /-- Concatenations refer only to earlier rules. -/
  acyclic : ∀ i j k, rules[i]? = some (Rule.concat j k) → j < i ∧ k < i

/-- The word of the rule at index `i`. A concatenation that refers to a rule that is not
strictly earlier reads as the empty word; in a `StraightLine` this case does not occur. -/
def expandAt (rules : List (Rule α)) (i : ℕ) : List α :=
  match rules[i]? with
  | some (.term a) => [a]
  | some (.concat j k) =>
      if _ : j < i ∧ k < i then expandAt rules j ++ expandAt rules k else []
  | none => []
termination_by i

/-- The expansion of a program: the word of its last rule. -/
def expand (G : Program α) : List α := expandAt G.rules (G.rules.length - 1)

/-- The number of concatenation rules of a program. -/
def concatCount (G : Program α) : ℕ := G.rules.countP Rule.isConcat

theorem expandAt_term {rules : List (Rule α)} {i : ℕ} {a : α}
    (h : rules[i]? = some (.term a)) : expandAt rules i = [a] := by
  rw [expandAt.eq_def rules i, h]

/-- In a well-formed program a concatenation rule reads as the concatenation of the words of
its two rules. -/
theorem expandAt_concat (G : Program α) {i j k : ℕ}
    (h : G.rules[i]? = some (Rule.concat j k)) :
    expandAt G.rules i = expandAt G.rules j ++ expandAt G.rules k := by
  rw [expandAt.eq_def G.rules i, h]
  simp only
  rw [dif_pos (G.acyclic i j k h)]

section Factors

variable [DecidableEq α]

/-- The distinct contiguous factors of length `ℓ` of a word. -/
def factors (ℓ : ℕ) (w : List α) : Finset (List α) :=
  ((List.range (w.length + 1 - ℓ)).map fun n => (w.drop n).take ℓ).toFinset

theorem mem_factors {ℓ : ℕ} {w u : List α} :
    u ∈ factors ℓ w ↔ ∃ n, n + ℓ ≤ w.length ∧ (w.drop n).take ℓ = u := by
  unfold factors
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    rw [List.mem_range] at hn
    exact ⟨n, by omega, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨n, List.mem_range.mpr (by omega), rfl⟩

theorem length_of_mem_factors {ℓ : ℕ} {w u : List α} (h : u ∈ factors ℓ w) :
    u.length = ℓ := by
  obtain ⟨n, hn, rfl⟩ := mem_factors.mp h
  simp only [List.length_take, List.length_drop]
  omega

/-- The length-`ℓ` words that cross the boundary of a concatenation rule, with `s` letters,
`1 ≤ s < ℓ`, on its left side. A terminal rule has none. -/
def cross (rules : List (Rule α)) (ℓ : ℕ) : Rule α → Finset (List α)
  | .term _ => ∅
  | .concat j k => (Finset.range (ℓ - 1)).image fun d =>
      (expandAt rules j).drop ((expandAt rules j).length - (d + 1)) ++
        (expandAt rules k).take (ℓ - (d + 1))

theorem card_cross_le (rules : List (Rule α)) (ℓ : ℕ) (r : Rule α) :
    (cross rules ℓ r).card ≤ if r.isConcat then ℓ - 1 else 0 := by
  cases r with
  | term a => simp [cross]
  | concat j k =>
      simp only [cross, Rule.isConcat, if_true]
      exact Finset.card_image_le.trans (by simp)

/-- The crossing words of all rules of a list, read against the rule list `rules`. -/
def crossAll (rules : List (Rule α)) (ℓ : ℕ) (l : List (Rule α)) : Finset (List α) :=
  l.foldr (fun r acc => cross rules ℓ r ∪ acc) ∅

theorem mem_crossAll {rules l : List (Rule α)} {ℓ : ℕ} {u : List α} :
    u ∈ crossAll rules ℓ l ↔ ∃ r ∈ l, u ∈ cross rules ℓ r := by
  induction l with
  | nil => simp [crossAll]
  | cons r l ih =>
      simp only [crossAll, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
      rw [ih]
      constructor
      · rintro (h | ⟨r', hr', h⟩)
        · exact ⟨r, Or.inl rfl, h⟩
        · exact ⟨r', Or.inr hr', h⟩
      · rintro ⟨r', rfl | hr', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨r', hr', h⟩

theorem card_crossAll_le (rules l : List (Rule α)) (ℓ : ℕ) :
    (crossAll rules ℓ l).card ≤ l.countP Rule.isConcat * (ℓ - 1) := by
  induction l with
  | nil => simp [crossAll]
  | cons r l ih =>
      simp only [crossAll, List.foldr_cons] at ih ⊢
      refine (Finset.card_union_le _ _).trans ?_
      have hr := card_cross_le rules ℓ r
      rw [List.countP_cons]
      cases hc : r.isConcat <;> simp only [hc, if_true, if_false, Bool.false_eq_true] at hr ⊢ <;>
        rw [Nat.add_mul] <;> omega

/-- **Three places for a factor.** A length-`ℓ` factor of `X ++ Y` is a factor of `X`, a factor
of `Y`, or crosses the boundary with `s` letters on the left, `1 ≤ s < ℓ`. -/
theorem factor_append {ℓ : ℕ} {X Y u : List α} (h : u ∈ factors ℓ (X ++ Y)) :
    u ∈ factors ℓ X ∨ u ∈ factors ℓ Y ∨
      ∃ s, 1 ≤ s ∧ s < ℓ ∧ u = X.drop (X.length - s) ++ Y.take (ℓ - s) := by
  obtain ⟨n, hn, rfl⟩ := mem_factors.mp h
  rw [List.length_append] at hn
  rw [List.drop_append, List.take_append]
  by_cases h1 : n + ℓ ≤ X.length
  · left
    have : ℓ - (X.drop n).length = 0 := by rw [List.length_drop]; omega
    rw [this, List.take_zero, List.append_nil]
    exact mem_factors.mpr ⟨n, h1, rfl⟩
  · by_cases h2 : X.length ≤ n
    · right; left
      rw [List.drop_of_length_le h2, List.take_nil, List.nil_append, List.length_nil,
        Nat.sub_zero]
      exact mem_factors.mpr ⟨n - X.length, by omega, rfl⟩
    · right; right
      refine ⟨X.length - n, by omega, by omega, ?_⟩
      rw [List.take_of_length_le (by rw [List.length_drop]; omega), List.length_drop,
        show n - X.length = 0 by omega, List.drop_zero,
        show X.length - (X.length - n) = n by omega]

/-- **Every factor crosses a boundary.** For `2 ≤ ℓ`, every length-`ℓ` factor of the word of
any rule is a crossing word of some concatenation rule of the list. -/
theorem factors_subset_crossAll {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (rules : List (Rule α)) :
    ∀ i, factors ℓ (expandAt rules i) ⊆ crossAll rules ℓ rules := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u hu
    rw [expandAt] at hu
    split at hu
    · have := length_of_mem_factors hu
      obtain ⟨n, hn, -⟩ := mem_factors.mp hu
      simp at hn
      omega
    · rename_i j k hr
      split at hu
      · rename_i hjk
        rcases factor_append hu with h | h | ⟨s, hs1, hs2, rfl⟩
        · exact ih j hjk.1 h
        · exact ih k hjk.2 h
        · refine mem_crossAll.mpr ⟨.concat j k, List.mem_of_getElem? hr, ?_⟩
          refine Finset.mem_image.mpr ⟨s - 1, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Nat.sub_add_cancel hs1]
      · obtain ⟨n, hn, -⟩ := mem_factors.mp hu
        simp at hn
        omega
    · obtain ⟨n, hn, -⟩ := mem_factors.mp hu
      simp at hn
      omega

/-- **The factor bound on every rule.** For `2 ≤ ℓ`, the word of any rule of a list has at
most `(number of concatenation rules) * (ℓ - 1)` distinct factors of length `ℓ`. -/
theorem card_factors_le_expandAt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (rules : List (Rule α)) (i : ℕ) :
    (factors ℓ (expandAt rules i)).card ≤ rules.countP Rule.isConcat * (ℓ - 1) :=
  (Finset.card_le_card (factors_subset_crossAll hℓ rules i)).trans
    (card_crossAll_le rules rules ℓ)

/-- **The factor lemma (`R:136`).** For `2 ≤ ℓ`, the expansion of a straight-line program has
at most `concatCount G * (ℓ - 1)` distinct factors of length `ℓ`. -/
theorem card_factors_le (G : Program α) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (factors ℓ (expand G)).card ≤ concatCount G * (ℓ - 1) :=
  card_factors_le_expandAt hℓ G.rules _

end Factors

/-! ## Pins -/

/-- The three-rule program `0, 1, 0 · 1` over `Fin 2`. -/
def pinProgram : Program (Fin 2) where
  rules := [.term 0, .term 1, .concat 0 1]
  acyclic := by
    intro i j k h
    match i with
    | 0 | 1 => simp at h
    | 2 => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Rule.concat.injEq] at h; omega
    | _ + 3 => simp at h

/-- The three-rule program expands to `[0, 1]`, has one concatenation rule, and meets the
factor bound at `ℓ = 2` with equality. -/
theorem pinProgram_row :
    expand pinProgram = [0, 1] ∧ concatCount pinProgram = 1 ∧
      (factors 2 (expand pinProgram)).card = 1 ∧
      (factors 2 (expand pinProgram)).card ≤ concatCount pinProgram * (2 - 1) := by
  decide +kernel

/-- The one-letter program. -/
def oneLetter : Program (Fin 2) where
  rules := [.term 0]
  acyclic := by
    intro i j k h
    match i with
    | 0 => simp at h
    | _ + 1 => simp at h

/-- **The side condition `2 ≤ ℓ` is necessary.** At `ℓ = 1` the one-letter program has one
factor and no concatenation rule. -/
theorem one_letter_factors :
    (factors 1 (expand oneLetter)).card = 1 ∧ concatCount oneLetter * (1 - 1) = 0 := by
  decide +kernel

end Lupum.Order.StraightLine

/-! ## Axiom footprints -/

/-- info: 'Lupum.Order.StraightLine.Rule' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.Rule

/-- info: 'Lupum.Order.StraightLine.Rule.isConcat' does not depend on any axioms -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.Rule.isConcat

/-- info: 'Lupum.Order.StraightLine.Program' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.Program

/-- info: 'Lupum.Order.StraightLine.expandAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.expandAt

/-- info: 'Lupum.Order.StraightLine.expand' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.expand

/-- info: 'Lupum.Order.StraightLine.concatCount' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.concatCount

/-- info: 'Lupum.Order.StraightLine.expandAt_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.expandAt_term

/-- info: 'Lupum.Order.StraightLine.expandAt_concat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.expandAt_concat

/-- info: 'Lupum.Order.StraightLine.factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.factors

/-- info: 'Lupum.Order.StraightLine.mem_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.mem_factors

/-- info: 'Lupum.Order.StraightLine.length_of_mem_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.length_of_mem_factors

/-- info: 'Lupum.Order.StraightLine.cross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.cross

/-- info: 'Lupum.Order.StraightLine.card_cross_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.card_cross_le

/-- info: 'Lupum.Order.StraightLine.crossAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.crossAll

/-- info: 'Lupum.Order.StraightLine.mem_crossAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.mem_crossAll

/-- info: 'Lupum.Order.StraightLine.card_crossAll_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.card_crossAll_le

/-- info: 'Lupum.Order.StraightLine.factor_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.factor_append

/-- info: 'Lupum.Order.StraightLine.factors_subset_crossAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.factors_subset_crossAll

/-- info: 'Lupum.Order.StraightLine.card_factors_le_expandAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.card_factors_le_expandAt

/-- info: 'Lupum.Order.StraightLine.card_factors_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.card_factors_le

/-- info: 'Lupum.Order.StraightLine.pinProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.pinProgram

/-- info: 'Lupum.Order.StraightLine.pinProgram_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.pinProgram_row

/-- info: 'Lupum.Order.StraightLine.oneLetter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.oneLetter

/-- info: 'Lupum.Order.StraightLine.one_letter_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lupum.Order.StraightLine.one_letter_factors
