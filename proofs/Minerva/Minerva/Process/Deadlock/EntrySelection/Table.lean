import Minerva.Process.Deadlock.EntrySelection.Slots

/-!
# Entry selection: the table as a maze

## The question

Read as a `Maze (Fin 3)`, do the Boolean cells of `Defs` reach the same dead ends as the counter
machine of `Machine`?

Yes: `bridge`, for the table and the shifted machine. More generally, a maze on the words of the
table whose exclusions are the closed cells of the machine with flag `sh` (`Reads`) reaches the
same vectors (`cReach_iff`) and the same dead ends (`bridge_of`) as that machine; `Unshifted`
uses this with `sh = false`.

## What the module owns

* `excluded`, `word`, `table`: the excluded pairs (the smaller thread first; counters at zero or
  at their last round are free), the three words of partners, and the maze.
* `length_word`, `count_word`: each word has two letters per round, and a thread meets each
  partner once per round.
* `any_slots`, `any_range`, `not_excluded01_of`: Boolean searches over slots and nodes as bounded
  quantifiers, and the free pairs of plane 01 for any Boolean form of its cells.
* `Reads`, `table_reads`: mazes that read as the machine `sh`; the table reads as `sh = true`.
* `cfg`, `cReach_iff`, `bridge_of`, `bridge`: the counters of a position vector; reachable vectors
  and dead ends of a maze that reads as the machine are those of the machine.

## Proof

A position vector `k` reads as the counters `x02 = (k 0 + 1) / 2`, `x01 = k 0 / 2`, and likewise
for threads 1 and 2 (`cfg`). Within the words a thread is enabled iff the machine step that its
parity names is, the Boolean cells being the propositional ones; so runs, final vectors and dead
ends correspond. A vector is the sum of its two counters thread by thread, so `cfg` is injective.
-/

namespace Minerva.Process.Deadlock.EntrySelection

open Exclusion

variable (n : ℕ) (es : List (ℕ × ℕ))

/-- Excluded pairs, the smaller thread first; counters at zero or at the last round are free. -/
def excluded (i j : Fin 3) (p q : ℕ) : Prop :=
  0 < p ∧ p < rounds n es i ∧ 0 < q ∧ q < rounds n es j ∧
    match i, j with
    | 0, 1 => legal01 n es p q = false
    | 1, 2 => legal12 n es p q = false
    | 0, 2 => legal02 n es p q = false
    | _, _ => False

instance (i j : Fin 3) (p q : ℕ) : Decidable (excluded n es i j p q) := by
  unfold excluded
  split <;> infer_instance

/-- The words: thread 0 steps against 2 then 1, thread 1 against 0 then 2, thread 2 against 1
then 0, `rounds` times each. -/
def word (i : Fin 3) : List (Fin 3) :=
  (List.replicate (rounds n es i) (match i with
    | 0 => [2, 1]
    | 1 => [0, 2]
    | 2 => [1, 0])).flatten

/-! ## Words of pairs -/

section Pairs

variable {α : Type*}

/-- Letter `s` of `m` copies of `[a, b]`. -/
private theorem getElem?_pairs (a b : α) (m s : ℕ) :
    ((List.replicate m [a, b]).flatten)[s]? =
      if s < 2 * m then some (if s % 2 = 0 then a else b) else none := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases s with _ | _ | s
    · simp
    · simp
      omega
    · rw [List.cons_append, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_succ, ih]
      rw [show (s + 1 + 1) % 2 = s % 2 by omega]
      exact if_congr (by omega) rfl rfl

/-- `m` copies of `[a, b]` have length `2 m`. -/
private theorem length_pairs (a b : α) (m : ℕ) :
    ((List.replicate m [a, b]).flatten).length = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    simp
    omega

variable [DecidableEq α]

/-- One more letter counts iff it is the letter counted. -/
private theorem count_take_succ (L : List α) (c : α) (s : ℕ) :
    (L.take (s + 1)).count c = (L.take s).count c + if L[s]? = some c then 1 else 0 := by
  rw [List.take_add_one, List.count_append]
  cases L[s]? with
  | none => simp
  | some x => by_cases h : x = c <;> simp [h]

/-- The first letter is counted once per started pair. -/
private theorem count_pairs_fst {a b : α} (hab : a ≠ b) {m s : ℕ} (hs : s ≤ 2 * m) :
    (((List.replicate m [a, b]).flatten).take s).count a = (s + 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [count_take_succ, ih (by omega), getElem?_pairs, if_pos (show s < 2 * m by omega)]
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · simp [h]
      omega
    · simp [h, hab.symm]
      omega

/-- The second letter is counted once per finished pair. -/
private theorem count_pairs_snd {a b : α} (hab : a ≠ b) {m s : ℕ} (hs : s ≤ 2 * m) :
    (((List.replicate m [a, b]).flatten).take s).count b = s / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [count_take_succ, ih (by omega), getElem?_pairs, if_pos (show s < 2 * m by omega)]
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · simp [h, hab]
      omega
    · simp [h]
      omega

/-- A letter is counted once per copy of the pair. -/
private theorem count_rep (c : α) (l : List α) (m : ℕ) :
    ((List.replicate m l).flatten).count c = m * l.count c := by
  rw [List.count_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

end Pairs

/-- The three words, each a run of pairs. -/
private theorem word_zero : word n es 0 = (List.replicate (rounds n es 0) [2, 1]).flatten := rfl
private theorem word_one : word n es 1 = (List.replicate (rounds n es 1) [0, 2]).flatten := rfl
private theorem word_two : word n es 2 = (List.replicate (rounds n es 2) [1, 0]).flatten := rfl

/-- Each word has two letters per round. -/
theorem length_word (i : Fin 3) : (word n es i).length = 2 * rounds n es i := by
  fin_cases i
  · exact length_pairs _ _ _
  · exact length_pairs _ _ _
  · exact length_pairs _ _ _

/-- A thread meets each partner once per round. -/
theorem count_word (i j : Fin 3) :
    (word n es i).count j = if i = j then 0 else rounds n es i := by
  fin_cases i <;> fin_cases j <;> simp [word, count_rep]

/-- Only the pairs `01`, `12`, `02` are excluded. -/
private theorem lt_of_excluded {i j : Fin 3} {p q : ℕ} (h : excluded n es i j p q) : i < j := by
  unfold excluded at h
  fin_cases i <;> fin_cases j <;> simp_all

/-- The entry-selection table. -/
def table : Maze (Fin 3) where
  steps := word n es
  bad i j p q := if i < j then excluded n es i j p q else excluded n es j i q p
  decBad _ _ _ _ := by infer_instance
  irrefl := by
    intro i
    exact List.count_eq_zero.1 (by rw [count_word, if_pos rfl])
  symm := by
    intro i j p q
    show (if i < j then _ else _) ↔ (if j < i then _ else _)
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_pos h, if_neg (not_lt_of_gt h)]
    · rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
      exact iff_of_false (fun h => lt_irrefl _ (lt_of_excluded n es h))
        (fun h => lt_irrefl _ (lt_of_excluded n es h))
    · rw [if_neg (not_lt_of_gt h), if_pos h]
  zero_free := by
    intro i j q h
    change if i < j then excluded n es i j 0 q else excluded n es j i q 0 at h
    split_ifs at h <;> obtain ⟨h1, h2, h3, h4, -⟩ := h <;> omega
  last_free := by
    intro i j q h
    change if i < j then excluded n es i j ((word n es i).count j) q
      else excluded n es j i q ((word n es i).count j) at h
    rw [count_word] at h
    split_ifs at h <;> obtain ⟨h1, h2, h3, h4, -⟩ := h <;> omega

/-! ## Cells -/

/-- Slot `k` serves edge `k` at round `Y n k`. -/
private theorem mem_slots {s : Slot} :
    s ∈ slots n es ↔ ∃ k, k < es.length ∧ s = ⟨U es k, V es k, Y n k⟩ := by
  unfold slots
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨e, k⟩, he, rfl⟩
    obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 he)
    dsimp only at hk he ⊢
    refine ⟨k, hk, ?_⟩
    rw [← he, getElem_eq_UV es hk]
    rfl
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨(U es k, V es k), k⟩, ?_, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk, getElem_eq_UV es hk]

/-- A search over the slots is a search over edge indices. -/
theorem any_slots (f : Slot → Bool) :
    (slots n es).any f = true ↔ ∃ k, k < es.length ∧ f ⟨U es k, V es k, Y n k⟩ = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, hf⟩
    obtain ⟨k, hk, rfl⟩ := (mem_slots n es).1 hs
    exact ⟨k, hk, hf⟩
  · rintro ⟨k, hk, hf⟩
    exact ⟨_, (mem_slots n es).2 ⟨k, hk, rfl⟩, hf⟩

/-- A search over the nodes. -/
theorem any_range (f : ℕ → Bool) :
    (List.range n).any f = true ↔ ∃ w, w < n ∧ f w = true := by
  simp [List.any_eq_true, List.mem_range]

/-- The turn round of slot `k`. -/
private theorem slot_z (k : ℕ) : Slot.z ⟨U es k, V es k, Y n k⟩ = Z n es k := rfl

/-- A propositional `if` as a disjunction, the `else` branch first. -/
private theorem ite_iff_or {C X W : Prop} [Decidable C] :
    (if C then W else X) ↔ (¬C ∧ X) ∨ (C ∧ W) := by
  by_cases h : C <;> simp [h]

/-- A bounded search for a disjunction splits. -/
private theorem exists_lt_and_or {P Q : ℕ → Prop} {m : ℕ} :
    (∃ k, k < m ∧ (P k ∨ Q k)) ↔ (∃ k, k < m ∧ P k) ∨ ∃ k, k < m ∧ Q k := by
  simp only [and_or_left, exists_or]

/-- The Boolean cell of plane 01 is the propositional one of the shifted machine. -/
private theorem legal01_iff (a b : ℤ) : legal01 n es a b = true ↔ Cell01 n es true a b := by
  unfold legal01 Cell01 Band01 Row01 Fun01 Bump01
  simp only [Bool.or_eq_true, any_slots, any_range, decide_eq_true_eq, ite_iff_or, or_assoc,
    Shifted, true_and]

/-- The Boolean cell of plane 12 is the propositional one. -/
private theorem legal12_iff (b c : ℤ) : legal12 n es b c = true ↔ Cell12 n es b c := by
  unfold legal12 Cell12 Band12 Row12 Col12 Fun12 Lag12
  simp only [Bool.or_eq_true, any_slots, decide_eq_true_eq, slot_z, exists_lt_and_or, or_assoc]

/-- The Boolean cell of plane 02 is the propositional one. -/
private theorem legal02_iff (a c : ℤ) : legal02 n es a c = true ↔ Cell02 n es a c := by
  unfold legal02 Cell02 Band02 Blocked02 Row02 Fun02 Detour02 Ladder02
  simp only [Bool.or_eq_true, any_slots, any_range, decide_eq_true_eq, slot_z, or_assoc]

/-! ## Open cells -/

/-- The last value of each counter is its number of rounds. -/
private theorem rounds_zero : (rounds n es 0 : ℤ) = R0 n es := by
  have h1 := horizon_ge n es
  have h2 := span_nonneg n
  show ((horizon n es + span n + 12).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (by omega)

private theorem rounds_one : (rounds n es 1 : ℤ) = R1 n es := by
  have h1 := horizon_ge n es
  show ((horizon n es + 9).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (by omega)

private theorem rounds_two : (rounds n es 2 : ℤ) = R2 n es := by
  have h1 := horizon_ge n es
  show ((horizon n es + 6).toNat : ℤ) = _
  exact Int.toNat_of_nonneg (by omega)

/-- A pair of plane 01 is not excluded iff its cell is open, for any Boolean form `l` of the
cells of the machine `sh`. -/
theorem not_excluded01_of {sh : Bool} {l : ℤ → ℤ → Bool}
    (hl : ∀ a b, l a b = true ↔ Cell01 n es sh a b) (p q : ℕ) :
    ¬(0 < p ∧ p < rounds n es 0 ∧ 0 < q ∧ q < rounds n es 1 ∧ l p q = false) ↔
      Open01 n es sh p q := by
  unfold Open01
  rw [← hl, ← rounds_zero, ← rounds_one]
  cases l p q
  · simp
    omega
  · simp

private theorem not_excluded01 (p q : ℕ) : ¬excluded n es 0 1 p q ↔ Open01 n es true p q :=
  not_excluded01_of n es (legal01_iff n es) p q

private theorem not_excluded12 (p q : ℕ) : ¬excluded n es 1 2 p q ↔ Open12 n es p q := by
  change ¬(0 < p ∧ p < rounds n es 1 ∧ 0 < q ∧ q < rounds n es 2 ∧ legal12 n es p q = false) ↔ _
  unfold Open12
  rw [← legal12_iff, ← rounds_one, ← rounds_two]
  cases legal12 n es p q
  · simp
    omega
  · simp

private theorem not_excluded02 (p q : ℕ) : ¬excluded n es 0 2 p q ↔ Open02 n es p q := by
  change ¬(0 < p ∧ p < rounds n es 0 ∧ 0 < q ∧ q < rounds n es 2 ∧ legal02 n es p q = false) ↔ _
  unfold Open02
  rw [← legal02_iff, ← rounds_zero, ← rounds_two]
  cases legal02 n es p q
  · simp
    omega
  · simp

/-! ## Mazes that read as the machine -/

/-- A maze on the words of the table whose pairs `01`, `12`, `02` are not excluded exactly at
the open cells of the machine `sh`. -/
structure Reads (sh : Bool) (M : Maze (Fin 3)) : Prop where
  steps : M.steps = word n es
  open01 : ∀ p q : ℕ, ¬M.bad 0 1 p q ↔ Open01 n es sh p q
  open12 : ∀ p q : ℕ, ¬M.bad 1 2 p q ↔ Open12 n es p q
  open02 : ∀ p q : ℕ, ¬M.bad 0 2 p q ↔ Open02 n es p q

/-- The exclusion of the table, read from the smaller thread. -/
private theorem table_bad (i j : Fin 3) (p q : ℕ) :
    (table n es).bad i j p q = if i < j then excluded n es i j p q else excluded n es j i q p :=
  rfl

/-- The table reads as the shifted machine. -/
theorem table_reads : Reads n es true (table n es) where
  steps := rfl
  open01 p q := by
    rw [table_bad, if_pos (show ((0 : Fin 3) < 1) by decide)]
    exact not_excluded01 n es p q
  open12 p q := by
    rw [table_bad, if_pos (show ((1 : Fin 3) < 2) by decide)]
    exact not_excluded12 n es p q
  open02 p q := by
    rw [table_bad, if_pos (show ((0 : Fin 3) < 2) by decide)]
    exact not_excluded02 n es p q

variable {n es} {sh : Bool} {M : Maze (Fin 3)}

/-- The three other orientations, by symmetry. -/
private theorem nb10 (hM : Reads n es sh M) (p q : ℕ) : ¬M.bad 1 0 p q ↔ Open01 n es sh q p := by
  rw [M.symm]
  exact hM.open01 q p

private theorem nb21 (hM : Reads n es sh M) (p q : ℕ) : ¬M.bad 2 1 p q ↔ Open12 n es q p := by
  rw [M.symm]
  exact hM.open12 q p

private theorem nb20 (hM : Reads n es sh M) (p q : ℕ) : ¬M.bad 2 0 p q ↔ Open02 n es q p := by
  rw [M.symm]
  exact hM.open02 q p

/-! ## Positions and counters -/

/-- The first partner of a thread is met once per started round. -/
private theorem val_fst (hM : Reads n es sh M) {i a b : Fin 3}
    (hw : word n es i = (List.replicate (rounds n es i) [a, b]).flatten) (hab : a ≠ b) {s : ℕ}
    (hs : s ≤ 2 * rounds n es i) : val M i a s = (s + 1) / 2 := by
  show ((M.steps i).take s).count a = _
  rw [hM.steps, hw]
  exact count_pairs_fst hab hs

/-- The second partner of a thread is met once per finished round. -/
private theorem val_snd (hM : Reads n es sh M) {i a b : Fin 3}
    (hw : word n es i = (List.replicate (rounds n es i) [a, b]).flatten) (hab : a ≠ b) {s : ℕ}
    (hs : s ≤ 2 * rounds n es i) : val M i b s = s / 2 := by
  show ((M.steps i).take s).count b = _
  rw [hM.steps, hw]
  exact count_pairs_snd hab hs

/-- A thread steps against its first partner at even positions, its second at odd ones. -/
private theorem enabled_iff (hM : Reads n es sh M) {k : Fin 3 → ℕ} {i a b : Fin 3}
    (hw : word n es i = (List.replicate (rounds n es i) [a, b]).flatten) (hab : a ≠ b)
    (hk : k i ≤ 2 * rounds n es i) :
    CEnabled M k i ↔
      (k i % 2 = 0 ∧ k i < 2 * rounds n es i ∧
          ¬M.bad i a ((k i + 1) / 2 + 1) (val M a i (k a))) ∨
        (k i % 2 = 1 ∧ ¬M.bad i b (k i / 2 + 1) (val M b i (k b))) := by
  have hst : M.steps i = (List.replicate (rounds n es i) [a, b]).flatten := by
    rw [hM.steps]
    exact hw
  rw [← val_fst hM hw hab hk, ← val_snd hM hw hab hk]
  constructor
  · rintro ⟨j, hj, hb⟩
    rw [hst, getElem?_pairs] at hj
    split_ifs at hj with h1 h2
    · cases hj
      exact Or.inl ⟨h2, h1, hb⟩
    · cases hj
      exact Or.inr ⟨by omega, hb⟩
  · rintro (⟨h1, h2, hb⟩ | ⟨h1, hb⟩)
    · refine ⟨a, ?_, hb⟩
      rw [hst, getElem?_pairs, if_pos h2, if_pos h1]
    · refine ⟨b, ?_, hb⟩
      rw [hst, getElem?_pairs, if_pos (show k i < 2 * rounds n es i by omega),
        if_neg (show ¬k i % 2 = 0 by omega)]

/-- The counters of a position vector: each thread has taken `k i` steps, alternating. -/
def cfg (k : Fin 3 → ℕ) : Cfg :=
  ⟨((k 0 + 1) / 2 : ℕ), (k 0 / 2 : ℕ), ((k 1 + 1) / 2 : ℕ), (k 1 / 2 : ℕ), ((k 2 + 1) / 2 : ℕ),
    (k 2 / 2 : ℕ)⟩

variable (n es) in
/-- Every thread is within its word. -/
private def InRange (k : Fin 3 → ℕ) : Prop := ∀ i, k i ≤ 2 * rounds n es i

/-- Thread 0 can step: against 2 at an even position, against 1 at an odd one. -/
private theorem enabled0 (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k) :
    CEnabled M k 0 ↔
      ((cfg k).x02 = (cfg k).x01 ∧ (cfg k).x01 < R0 n es ∧
          Open02 n es ((cfg k).x02 + 1) (cfg k).x20) ∨
        ((cfg k).x02 = (cfg k).x01 + 1 ∧ Open01 n es sh ((cfg k).x01 + 1) (cfg k).x10) := by
  rw [enabled_iff hM (word_zero n es) (by decide) (hk 0),
    val_snd hM (word_two n es) (by decide) (hk 2),
    val_fst hM (word_one n es) (by decide) (hk 1), hM.open02, hM.open01, ← rounds_zero]
  simp only [cfg]
  push_cast
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, h3⟩

/-- Thread 1 can step: against 0 at an even position, against 2 at an odd one. -/
private theorem enabled1 (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k) :
    CEnabled M k 1 ↔
      ((cfg k).x10 = (cfg k).x12 ∧ (cfg k).x12 < R1 n es ∧
          Open01 n es sh (cfg k).x01 ((cfg k).x10 + 1)) ∨
        ((cfg k).x10 = (cfg k).x12 + 1 ∧ Open12 n es ((cfg k).x12 + 1) (cfg k).x21) := by
  rw [enabled_iff hM (word_one n es) (by decide) (hk 1),
    val_snd hM (word_zero n es) (by decide) (hk 0),
    val_fst hM (word_two n es) (by decide) (hk 2), nb10 hM, hM.open12, ← rounds_one]
  simp only [cfg]
  push_cast
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, h3⟩

/-- Thread 2 can step: against 1 at an even position, against 0 at an odd one. -/
private theorem enabled2 (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k) :
    CEnabled M k 2 ↔
      ((cfg k).x21 = (cfg k).x20 ∧ (cfg k).x20 < R2 n es ∧
          Open12 n es (cfg k).x12 ((cfg k).x21 + 1)) ∨
        ((cfg k).x21 = (cfg k).x20 + 1 ∧ Open02 n es (cfg k).x02 ((cfg k).x20 + 1)) := by
  rw [enabled_iff hM (word_two n es) (by decide) (hk 2),
    val_snd hM (word_one n es) (by decide) (hk 1),
    val_fst hM (word_zero n es) (by decide) (hk 0), nb21 hM, nb20 hM, ← rounds_two]
  simp only [cfg]
  push_cast
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨by omega, by omega, h3⟩
    · exact Or.inr ⟨by omega, h3⟩

/-- One more step of a thread advances the counter that its parity names. -/
private theorem upd02 {k : Fin 3 → ℕ} (h : (cfg k).x02 = (cfg k).x01) :
    cfg (Function.update k 0 (k 0 + 1)) = { cfg k with x02 := (cfg k).x02 + 1 } := by
  simp only [cfg] at h ⊢
  ext <;> simp <;> omega

private theorem upd01 {k : Fin 3 → ℕ} (h : (cfg k).x02 = (cfg k).x01 + 1) :
    cfg (Function.update k 0 (k 0 + 1)) = { cfg k with x01 := (cfg k).x01 + 1 } := by
  simp only [cfg] at h ⊢
  ext <;> simp <;> omega

private theorem upd10 {k : Fin 3 → ℕ} (h : (cfg k).x10 = (cfg k).x12) :
    cfg (Function.update k 1 (k 1 + 1)) = { cfg k with x10 := (cfg k).x10 + 1 } := by
  simp only [cfg] at h ⊢
  ext <;> simp <;> omega

private theorem upd12 {k : Fin 3 → ℕ} (h : (cfg k).x10 = (cfg k).x12 + 1) :
    cfg (Function.update k 1 (k 1 + 1)) = { cfg k with x12 := (cfg k).x12 + 1 } := by
  simp only [cfg] at h ⊢
  ext <;> simp <;> omega

private theorem upd21 {k : Fin 3 → ℕ} (h : (cfg k).x21 = (cfg k).x20) :
    cfg (Function.update k 2 (k 2 + 1)) = { cfg k with x21 := (cfg k).x21 + 1 } := by
  simp only [cfg] at h ⊢
  ext <;> simp <;> omega

private theorem upd20 {k : Fin 3 → ℕ} (h : (cfg k).x21 = (cfg k).x20 + 1) :
    cfg (Function.update k 2 (k 2 + 1)) = { cfg k with x20 := (cfg k).x20 + 1 } := by
  simp only [cfg] at h ⊢
  ext <;> simp <;> omega

/-- An enabled thread 0, 1 or 2 is a machine step. -/
private theorem step0 (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k)
    (h : CEnabled M k 0) : MStep n es sh (cfg k) (cfg (Function.update k 0 (k 0 + 1))) := by
  rcases (enabled0 hM hk).1 h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [upd02 h1]
    exact MStep.t02 _ h1 h2 h3
  · rw [upd01 h1]
    exact MStep.t01 _ h1 h2

private theorem step1 (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k)
    (h : CEnabled M k 1) : MStep n es sh (cfg k) (cfg (Function.update k 1 (k 1 + 1))) := by
  rcases (enabled1 hM hk).1 h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [upd10 h1]
    exact MStep.t10 _ h1 h2 h3
  · rw [upd12 h1]
    exact MStep.t12 _ h1 h2

private theorem step2 (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k)
    (h : CEnabled M k 2) : MStep n es sh (cfg k) (cfg (Function.update k 2 (k 2 + 1))) := by
  rcases (enabled2 hM hk).1 h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · rw [upd21 h1]
    exact MStep.t21 _ h1 h2 h3
  · rw [upd20 h1]
    exact MStep.t20 _ h1 h2

/-- An enabled thread is a machine step. -/
private theorem step_of_enabled (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k)
    {i : Fin 3} (h : CEnabled M k i) :
    MStep n es sh (cfg k) (cfg (Function.update k i (k i + 1))) := by
  fin_cases i
  · exact step0 hM hk h
  · exact step1 hM hk h
  · exact step2 hM hk h

/-- Every machine step is an enabled thread. -/
private theorem enabled_of_step (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k)
    {t : Cfg} (h : MStep n es sh (cfg k) t) :
    ∃ i, CEnabled M k i ∧ t = cfg (Function.update k i (k i + 1)) := by
  cases h with
  | t02 h1 h2 h3 => exact ⟨0, (enabled0 hM hk).2 (Or.inl ⟨h1, h2, h3⟩), (upd02 h1).symm⟩
  | t01 h1 h2 => exact ⟨0, (enabled0 hM hk).2 (Or.inr ⟨h1, h2⟩), (upd01 h1).symm⟩
  | t10 h1 h2 h3 => exact ⟨1, (enabled1 hM hk).2 (Or.inl ⟨h1, h2, h3⟩), (upd10 h1).symm⟩
  | t12 h1 h2 => exact ⟨1, (enabled1 hM hk).2 (Or.inr ⟨h1, h2⟩), (upd12 h1).symm⟩
  | t21 h1 h2 h3 => exact ⟨2, (enabled2 hM hk).2 (Or.inl ⟨h1, h2, h3⟩), (upd21 h1).symm⟩
  | t20 h1 h2 => exact ⟨2, (enabled2 hM hk).2 (Or.inr ⟨h1, h2⟩), (upd20 h1).symm⟩

/-! ## Runs and dead ends -/

/-- The origin of the maze reads as the origin of the machine. -/
private theorem cfg_zero : cfg (fun _ => 0) = origin := rfl

/-- A position vector is the sum of its two counters, thread by thread. -/
private theorem cfg_inj {k k1 : Fin 3 → ℕ} (h : cfg k1 = cfg k) : k1 = k := by
  have h1 := congrArg Cfg.x02 h
  have h2 := congrArg Cfg.x01 h
  have h3 := congrArg Cfg.x10 h
  have h4 := congrArg Cfg.x12 h
  have h5 := congrArg Cfg.x21 h
  have h6 := congrArg Cfg.x20 h
  simp only [cfg] at h1 h2 h3 h4 h5 h6
  have e0 : k1 0 = k 0 := by omega
  have e1 : k1 1 = k 1 := by omega
  have e2 : k1 2 = k 2 := by omega
  funext i
  fin_cases i
  exacts [e0, e1, e2]

/-- An enabled thread is inside its word. -/
private theorem lt_of_enabled (hM : Reads n es sh M) {k : Fin 3 → ℕ} {i : Fin 3}
    (h : CEnabled M k i) : k i < 2 * rounds n es i := by
  obtain ⟨j, hj, -⟩ := h
  have := (List.getElem?_eq_some_iff.1 hj).1
  rwa [hM.steps, length_word] at this

/-- A reachable vector is in range and reads as a reachable configuration. -/
private theorem reach_of_cReach (hM : Reads n es sh M) {k : Fin 3 → ℕ} (h : CReach M k) :
    InRange n es k ∧ MReach n es sh (cfg k) := by
  induction h with
  | refl => exact ⟨fun _ => Nat.zero_le _, by rw [cfg_zero]; exact Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨i, hi, rfl⟩ := hst
    refine ⟨fun m => ?_, ih.2.tail (step_of_enabled hM ih.1 hi)⟩
    rcases eq_or_ne m i with rfl | hm
    · rw [Function.update_self]
      exact lt_of_enabled hM hi
    · rw [Function.update_of_ne hm]
      exact ih.1 m

/-- A reachable configuration is read from a reachable vector. -/
private theorem cReach_of_reach (hM : Reads n es sh M) {s : Cfg} (h : MReach n es sh s) :
    ∃ k, CReach M k ∧ cfg k = s := by
  induction h with
  | refl => exact ⟨fun _ => 0, Relation.ReflTransGen.refl, cfg_zero⟩
  | tail _ hst ih =>
    obtain ⟨k, hk, rfl⟩ := ih
    obtain ⟨i, hi, rfl⟩ := enabled_of_step hM (reach_of_cReach hM hk).1 hst
    exact ⟨_, hk.tail ⟨i, hi, rfl⟩, rfl⟩

/-- The configuration is final iff every thread has finished. -/
private theorem cfg_eq_fin {k : Fin 3 → ℕ} :
    cfg k = fin n es ↔
      k 0 = 2 * rounds n es 0 ∧ k 1 = 2 * rounds n es 1 ∧ k 2 = 2 * rounds n es 2 := by
  have e0 := rounds_zero n es
  have e1 := rounds_one n es
  have e2 := rounds_two n es
  constructor
  · intro h
    have h1 := congrArg Cfg.x02 h
    have h2 := congrArg Cfg.x01 h
    have h3 := congrArg Cfg.x10 h
    have h4 := congrArg Cfg.x12 h
    have h5 := congrArg Cfg.x21 h
    have h6 := congrArg Cfg.x20 h
    simp only [cfg, fin] at h1 h2 h3 h4 h5 h6
    omega
  · rintro ⟨h0, h1, h2⟩
    simp only [cfg, fin, h0, h1, h2]
    ext <;> dsimp only <;> omega

/-- In range, a dead end of the maze is a dead configuration. -/
private theorem deadEnd_iff (hM : Reads n es sh M) {k : Fin 3 → ℕ} (hk : InRange n es k) :
    DeadEnd M k ↔ MDead n es sh (cfg k) := by
  unfold DeadEnd MDead
  refine and_congr ?_ ⟨fun h t hs => ?_, fun h i hi => h _ (step_of_enabled hM hk hi)⟩
  · rw [Ne, cfg_eq_fin, hM.steps]
    simp only [length_word]
    constructor
    · rintro ⟨i, hi⟩ ⟨h0, h1, h2⟩
      have hall : ∀ m, k m = 2 * rounds n es m := by
        intro m
        fin_cases m
        · exact h0
        · exact h1
        · exact h2
      have := hall i
      omega
    · intro h
      refine Classical.byContradiction fun hc => h ?_
      have hle : ∀ i, 2 * rounds n es i ≤ k i := fun i =>
        Nat.not_lt.1 fun hi => hc ⟨i, hi⟩
      exact ⟨le_antisymm (hk 0) (hle 0), le_antisymm (hk 1) (hle 1), le_antisymm (hk 2) (hle 2)⟩
  · obtain ⟨i, hi, -⟩ := enabled_of_step hM hk hs
    exact h i hi

/-- A vector is reachable in the maze iff its counters are reachable in the machine. -/
theorem cReach_iff (hM : Reads n es sh M) (k : Fin 3 → ℕ) :
    CReach M k ↔ MReach n es sh (cfg k) := by
  refine ⟨fun h => (reach_of_cReach hM h).2, fun h => ?_⟩
  obtain ⟨k1, hk1, he⟩ := cReach_of_reach hM h
  rwa [← cfg_inj he]

/-- A maze that reads as the machine has the same reachable dead ends. -/
theorem bridge_of (hM : Reads n es sh M) :
    (∃ k, CReach M k ∧ DeadEnd M k) ↔ ∃ s, MReach n es sh s ∧ MDead n es sh s := by
  constructor
  · rintro ⟨k, hk, hd⟩
    obtain ⟨hr, hm⟩ := reach_of_cReach hM hk
    exact ⟨cfg k, hm, (deadEnd_iff hM hr).1 hd⟩
  · rintro ⟨s, hs, hd⟩
    obtain ⟨k, hk, rfl⟩ := cReach_of_reach hM hs
    exact ⟨k, hk, (deadEnd_iff hM (reach_of_cReach hM hk).1).2 hd⟩

variable (n es) in
/-- The table and the shifted machine have the same reachable dead ends. -/
theorem bridge :
    (∃ k, CReach (table n es) k ∧ DeadEnd (table n es) k) ↔
      ∃ s, MReach n es true s ∧ MDead n es true s :=
  bridge_of (table_reads n es)

end Minerva.Process.Deadlock.EntrySelection

/-- info: 'Minerva.Process.Deadlock.EntrySelection.length_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.length_word

/-- info: 'Minerva.Process.Deadlock.EntrySelection.count_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.count_word

/-- info: 'Minerva.Process.Deadlock.EntrySelection.any_slots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.any_slots

/-- info: 'Minerva.Process.Deadlock.EntrySelection.any_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.any_range

/-- info: 'Minerva.Process.Deadlock.EntrySelection.not_excluded01_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.not_excluded01_of

/-- info: 'Minerva.Process.Deadlock.EntrySelection.table_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.table_reads

/-- info: 'Minerva.Process.Deadlock.EntrySelection.cReach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.cReach_iff

/-- info: 'Minerva.Process.Deadlock.EntrySelection.bridge_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.bridge_of

/-- info: 'Minerva.Process.Deadlock.EntrySelection.bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.EntrySelection.bridge
