import Minerva.Transition.AdapterSample
import Minerva.Transition.AdapterSampleDiameter

set_option autoImplicit false

/-!
# The coding theorem for samples of binary Cayley graphs

## The question

A graph on the words of length `k` whose adjacency depends only on the xor gives a sample: each
vertex is its own code. Which words does the sample separate, and how many memories does a
completing machine need?

## What the module owns

* `cayleySample k S`: the word `u ++ true :: w.reverse` is labelled `true` when `w = u`, `false`
  when `S (xorW u w)`, and is free otherwise; depth `2 k + 1`, leaves only.
* `level k`: the vertex of a word. `SepBound L f w`: separated sets of `f` at depth `L` have at
  most `w` words.
* `sampleSep_level`, `pairwiseSep_le_two`, `sepBound_two`, `run_ne_of_adj`, `pow_le_mul_card`.

## The answer

Separated words have adjacent vertices (`sampleSep_level`), so a triangle-free graph gives
separated sets of at most two words (`pairwiseSep_le_two`, `sepBound_two`). A completing machine
is in different memories after the codes of adjacent vertices (`run_ne_of_adj`): its memory is a
proper colouring, so `2 ^ k ≤ α * card Mem` when independent sets have at most `α` vertices
(`pow_le_mul_card`).

* `sampleSep_level`. Labelled words have length `2 k + 1`, so separated words have the same
  length `d`, and the suffix gives one of them the label 1 and the other 0. For `d ≤ k` the
  suffix is `z ++ true :: w.reverse` with `u z = w` and `S ((v z) xor w)`, and the tail `z`
  cancels in the xor of the two levels. For `d = k + 1 + j` the words are `a b 1 (reverse s)`
  with `|b| = |s| = j`; the positive word has level `a' 0..0`, the negative one `a (b xor s)`,
  and their xor is in `S`. A word with a 0 after its code has no labelled extension.

## Credit

The sample of a graph: the reduction of Chalermsook, Laekhanukit and Nanongkai, arXiv 1408.0828,
section 5.1.1. The coding theorem: the deduction of a literature report (17 November 2026),
restated here for `sampleSep`.

## Not claimed

* The colouring bound need not be the minimum number of memories.

Evidence: MACHINE-CHECKED. Before the proof, `sampleSep_level` was checked on every pair of words
at `k = 2` and `k = 3` for eight graphs (FINITE CHECK, research notes outside the repository).
-/

namespace Minerva.Transition.Adapter.Sample

/-! ## The sample of a binary Cayley graph -/

/-- The reduction sample of the graph on words of length `k` with `u`, `w` adjacent when
`S (xorW u w)`: the word `u ++ true :: w.reverse` is labelled `true` when `w = u`, `false` when
`S (xorW u w)`, and is free otherwise. -/
def cayleySample (k : ℕ) (S : List Bool → Bool) : ProfileSample := fun x =>
  if x.length = 2 * k + 1 ∧ x[k]? = some true then
    if (x.drop (k + 1)).reverse = x.take k then some true
    else if S (xorW (x.take k) (x.drop (k + 1)).reverse) then some false
    else none
  else none

/-- The vertex of a word. Up to length `k`: the word padded with zeros. Length `k + 1 + j`,
read as `a b 1 (reverse s)` with `|b| = |s| = j`: `a (b xor s)`. -/
def level (k : ℕ) (p : List Bool) : List Bool :=
  if p.length ≤ k then p ++ List.replicate (k - p.length) false
  else
    p.take (k - (p.length - (k + 1))) ++
      xorW ((p.take k).drop (k - (p.length - (k + 1)))) (p.drop (k + 1)).reverse

/-- Separated sets of the sample `f` at depth `L` have at most `w` words. -/
def SepBound (L : ℕ) (f : ProfileSample) (w : ℕ) : Prop :=
  ∀ ws : List (List Bool), ws.all (·.length ≤ L) = true → pairwiseSep L f ws = true →
    ws.length ≤ w

/-! ## Letterwise xor -/

theorem length_xorW (u v : List Bool) : (xorW u v).length = min u.length v.length :=
  List.length_zipWith

theorem xorW_comm (u v : List Bool) : xorW u v = xorW v u :=
  List.zipWith_comm_of_comm Bool.xor_comm

/-- Xor of concatenations whose first blocks have equal lengths. -/
theorem xorW_append {u₁ u₂ v₁ v₂ : List Bool} (h : u₁.length = v₁.length) :
    xorW (u₁ ++ u₂) (v₁ ++ v₂) = xorW u₁ v₁ ++ xorW u₂ v₂ :=
  List.zipWith_append h

/-- `xorW u u` is all false. -/
theorem xorW_self : ∀ u : List Bool, xorW u u = List.replicate u.length false
  | [] => rfl
  | a :: u => by
    simp only [xorW, List.zipWith_cons_cons, Bool.xor_self, List.length_cons,
      List.replicate_succ, List.cons.injEq, true_and]
    exact xorW_self u

/-- The all-false word is neutral. -/
theorem replicate_xorW :
    ∀ (u : List Bool) {n : ℕ}, u.length = n → xorW (List.replicate n false) u = u
  | [], _, h => by subst h; rfl
  | a :: u, _, h => by
    subst h
    simp only [xorW, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      Bool.false_xor, List.cons.injEq, true_and]
    exact replicate_xorW u rfl

/-! ## Labelled words -/

/-- The label of a code word `a ++ true :: reverse c`. -/
theorem cayleySample_code (k : ℕ) (S : List Bool → Bool) (a c : List Bool) (ha : a.length = k)
    (hc : c.length = k) :
    cayleySample k S (a ++ true :: c.reverse) =
      if c = a then some true else if S (xorW a c) then some false else none := by
  have h1 : (a ++ true :: c.reverse).length = 2 * k + 1 := by
    simp only [List.length_append, List.length_cons, List.length_reverse, ha, hc]; omega
  have h2 : (a ++ true :: c.reverse)[k]? = some true := by
    rw [List.getElem?_append_right (by omega)]; simp [ha]
  have h3 : (a ++ true :: c.reverse).drop (k + 1) = c.reverse := by
    rw [List.drop_append]; simp [ha]
  have h4 : (a ++ true :: c.reverse).take k = a := List.take_left' ha
  simp only [cayleySample, h1, h2, h3, h4, List.reverse_reverse, and_self, if_true]

/-- A labelled word is a code word. -/
theorem eq_code_of_cayleySample {k : ℕ} {S : List Bool → Bool} {x : List Bool} {b : Bool}
    (h : cayleySample k S x = some b) :
    ∃ a c : List Bool, a.length = k ∧ c.length = k ∧ x = a ++ true :: c.reverse := by
  by_cases h1 : x.length = 2 * k + 1 ∧ x[k]? = some true
  · obtain ⟨hl, hk⟩ := h1
    have hlt : k < x.length := by omega
    have hxk : x[k] = true := by rw [List.getElem?_eq_getElem hlt] at hk; exact Option.some.inj hk
    refine ⟨x.take k, (x.drop (k + 1)).reverse, by simp; omega, by simp; omega, ?_⟩
    rw [List.reverse_reverse, ← hxk, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  · simp [cayleySample, h1] at h

/-- A word labelled 1 is `a ++ true :: reverse a`. -/
theorem cayleySample_eq_true {k : ℕ} {S : List Bool → Bool} {x : List Bool}
    (h : cayleySample k S x = some true) :
    ∃ a : List Bool, a.length = k ∧ x = a ++ true :: a.reverse := by
  obtain ⟨a, c, ha, hc, rfl⟩ := eq_code_of_cayleySample h
  rw [cayleySample_code k S a c ha hc] at h
  by_cases hca : c = a
  · exact ⟨a, ha, by rw [hca]⟩
  · rw [if_neg hca] at h; split_ifs at h; simp at h

/-- A word labelled 0 is `b ++ true :: reverse c` with `S (xorW b c)`. -/
theorem cayleySample_eq_false {k : ℕ} {S : List Bool → Bool} {x : List Bool}
    (h : cayleySample k S x = some false) :
    ∃ b c : List Bool, b.length = k ∧ c.length = k ∧ x = b ++ true :: c.reverse ∧
      S (xorW b c) = true := by
  obtain ⟨a, c, ha, hc, rfl⟩ := eq_code_of_cayleySample h
  rw [cayleySample_code k S a c ha hc] at h
  refine ⟨a, c, ha, hc, rfl, ?_⟩
  split_ifs at h with h1 h2
  · simp at h
  · exact h2

/-! ## Levels of prefixes of code words -/

/-- The level of a short word: zero padding. -/
theorem level_short (k : ℕ) (p : List Bool) (hp : p.length ≤ k) :
    level k p = p ++ List.replicate (k - p.length) false := if_pos hp

/-- The level of a word `a 1 (reverse s)`. -/
theorem level_long (k : ℕ) (a s : List Bool) (ha : a.length = k) (hs : s.length ≤ k) :
    level k (a ++ true :: s.reverse) =
      a.take (k - s.length) ++ xorW (a.drop (k - s.length)) s := by
  have hl : (a ++ true :: s.reverse).length = k + 1 + s.length := by simp [ha]; omega
  have h3 : (a ++ true :: s.reverse).drop (k + 1) = s.reverse := by
    rw [List.drop_append]; simp [ha]
  have hj : k + 1 + s.length - (k + 1) = s.length := by omega
  rw [level, if_neg (by omega), hl, hj, List.take_append_of_le_length (by omega),
    List.take_left' ha, h3, List.reverse_reverse]

/-- The prefix of a code word that ends `j` letters past the marker. -/
theorem take_code (k j : ℕ) (a c : List Bool) (ha : a.length = k) (hc : c.length = k) :
    (a ++ true :: c.reverse).take (k + 1 + j) = a ++ true :: (c.drop (k - j)).reverse := by
  rw [List.take_append, List.take_of_length_le (by omega), ha,
    show k + 1 + j - k = j + 1 by omega, List.take_succ_cons, List.take_reverse, hc]

/-- The suffix of a code word after `k + 1 + j` letters. -/
theorem drop_code (k j : ℕ) (a c : List Bool) (ha : a.length = k) (hc : c.length = k) :
    (a ++ true :: c.reverse).drop (k + 1 + j) = (c.take (k - j)).reverse := by
  rw [List.drop_append, List.drop_of_length_le (by omega), ha,
    show k + 1 + j - k = j + 1 by omega, List.drop_succ_cons, List.drop_reverse, hc,
    List.nil_append]

/-- A suffix labels `u ++ x` true and `v ++ x` false: the levels of `u` and `v` are adjacent. -/
theorem level_of_labels (k : ℕ) (S : List Bool → Bool) (u v x : List Bool)
    (hu : cayleySample k S (u ++ x) = some true) (hv : cayleySample k S (v ++ x) = some false) :
    (level k u).length = k ∧ (level k v).length = k ∧
      S (xorW (level k u) (level k v)) = true := by
  obtain ⟨a, ha, hux⟩ := cayleySample_eq_true hu
  obtain ⟨b, c, hb, hc, hvx, hS⟩ := cayleySample_eq_false hv
  have hlu := congrArg List.length hux
  have hlv := congrArg List.length hvx
  simp only [List.length_append, List.length_cons, List.length_reverse] at hlu hlv
  obtain ⟨d, hdu⟩ : ∃ d, u.length = d := ⟨_, rfl⟩
  have hdv : v.length = d := by omega
  have hu' : u = (a ++ true :: a.reverse).take d := by rw [← hux, ← hdu, List.take_left]
  have hv' : v = (b ++ true :: c.reverse).take d := by rw [← hvx, ← hdv, List.take_left]
  have hx : (a ++ true :: a.reverse).drop d = (b ++ true :: c.reverse).drop d := by
    rw [← hux, ← hvx, List.drop_left' hdu, List.drop_left' hdv]
  have hd2 : d ≤ 2 * k + 1 := by omega
  subst hu' hv'
  clear hux hvx hu hv hdu hdv
  suffices hk : (level k ((a ++ true :: a.reverse).take d)).length = k ∧
      (level k ((b ++ true :: c.reverse).take d)).length = k ∧
      xorW (level k ((a ++ true :: a.reverse).take d))
        (level k ((b ++ true :: c.reverse).take d)) = xorW b c from
    ⟨hk.1, hk.2.1, hk.2.2 ▸ hS⟩
  by_cases hdk : d ≤ k
  · rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
    rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)] at hx
    obtain ⟨hab, hac⟩ := List.append_inj hx (by simp [ha, hb])
    have hca : c = a := by simpa using hac.symm
    subst hca
    have hta : (c.take d).length = d := by simp; omega
    have htb : (b.take d).length = d := by simp; omega
    rw [level_short k _ (by omega), level_short k _ (by omega), hta, htb]
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    conv_rhs => rw [← List.take_append_drop d b, ← List.take_append_drop d c]
    rw [xorW_append (by rw [hta, htb]), xorW_append (by rw [hta, htb]), hab, xorW_self,
      xorW_self, xorW_comm (c.take d)]
    simp; omega
  · obtain ⟨j, rfl⟩ : ∃ j, d = k + 1 + j := ⟨d - (k + 1), by omega⟩
    have hj : j ≤ k := by omega
    rw [take_code k j a a ha ha, take_code k j b c hb hc]
    rw [drop_code k j a a ha ha, drop_code k j b c hb hc, List.reverse_inj] at hx
    have hs : ∀ y : List Bool, y.length = k → (y.drop (k - j)).length = j := by
      intro y hy; simp; omega
    rw [level_long k a _ ha (by rw [hs a ha]; omega),
      level_long k b _ hb (by rw [hs c hc]; omega), hs a ha, hs c hc]
    have htm : ∀ y : List Bool, y.length = k → (y.take (k - j)).length = k - j := by
      intro y hy; simp; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_take, length_xorW, List.length_drop, ha]; omega
    · simp only [List.length_append, List.length_take, length_xorW, List.length_drop, hb, hc]
      omega
    conv_rhs => rw [← List.take_append_drop (k - j) b, ← List.take_append_drop (k - j) c]
    rw [xorW_append (by rw [htm a ha, htm b hb]), xorW_append (by rw [htm b hb, htm c hc]),
      xorW_self, hs a ha, replicate_xorW (xorW (b.drop (k - j)) (c.drop (k - j)))
        (by rw [length_xorW, hs b hb, hs c hc]; omega), hx,
      xorW_comm (c.take (k - j))]

/-! ## The coding theorem and the separated-set bound -/

/-- Separated words have adjacent levels. -/
theorem sampleSep_level (k : ℕ) (S : List Bool → Bool) (u v : List Bool)
    (h : sampleSep (2 * k + 1) (cayleySample k S) u v = true) :
    (level k u).length = k ∧ (level k v).length = k ∧
      S (xorW (level k u) (level k v)) = true := by
  simp only [sampleSep, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, -, -, x, -, hd⟩ := h
  cases hu : cayleySample k S (u ++ x) with
  | none => simp [hu, differ] at hd
  | some p =>
    cases hv : cayleySample k S (v ++ x) with
    | none => simp [hu, hv, differ] at hd
    | some q =>
      rw [hu, hv] at hd
      cases p <;> cases q <;> simp [differ] at hd
      · obtain ⟨h1, h2, h3⟩ := level_of_labels k S v u x hv hu
        exact ⟨h2, h1, xorW_comm (level k u) (level k v) ▸ h3⟩
      · exact level_of_labels k S u v x hu hv

/-- Three pairwise separated words would give a triangle of levels. -/
theorem pairwiseSep_le_two (k : ℕ) (S : List Bool → Bool)
    (tri : ∀ a b c : List Bool, a.length = k → b.length = k → c.length = k →
      S (xorW a b) = true → S (xorW b c) = true → S (xorW a c) = true → False)
    (ws : List (List Bool)) (h : pairwiseSep (2 * k + 1) (cayleySample k S) ws = true) :
    ws.length ≤ 2 := by
  match ws, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp
  | u :: v :: w :: _, h =>
    simp only [pairwiseSep, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨huv, huw, -⟩, ⟨hvw, -⟩, -⟩ := h
    obtain ⟨hu, hv, h1⟩ := sampleSep_level k S u v huv
    obtain ⟨-, hw, h2⟩ := sampleSep_level k S v w hvw
    obtain ⟨-, -, h3⟩ := sampleSep_level k S u w huw
    exact (tri _ _ _ hu hv hw h1 h2 h3).elim

/-- Separated sets have at most two words. -/
theorem sepBound_two (k : ℕ) (S : List Bool → Bool)
    (tri : ∀ a b c : List Bool, a.length = k → b.length = k → c.length = k →
      S (xorW a b) = true → S (xorW b c) = true → S (xorW a c) = true → False) :
    SepBound (2 * k + 1) (cayleySample k S) 2 :=
  fun ws _ h => pairwiseSep_le_two k S tri ws h

/-! ## Completing machines colour the graph -/

section Machine

variable {Mem I : Type} (T : Transducer Mem I Bool Unit Unit Bool Empty) (i : I)

/-- The suffix `true :: reverse u` gives label 1 after `u` and 0 after `v`. -/
theorem run_ne_of_adj (k : ℕ) (S : List Bool → Bool)
    (hT : Completes T i (2 * k + 1) (cayleySample k S)) (u v : List Bool) (hu : u.length = k)
    (hv : v.length = k) (huv : u ≠ v) (h : S (xorW u v) = true) :
    T.run (T.init i) (u.map Sum.inl) ≠ T.run (T.init i) (v.map Sum.inl) := by
  intro he
  have h1 := hT (u ++ true :: u.reverse) (by simp [hu]; omega) true
    (by rw [cayleySample_code k S u u hu hu, if_pos rfl])
  have h2 := hT (v ++ true :: u.reverse) (by simp [hu, hv]; omega) false
    (by rw [cayleySample_code k S v u hv hu, if_neg huv, xorW_comm, if_pos h])
  simp only [Separation.outAt, List.map_append, Transducer.run_append, he] at h1 h2
  rw [h1] at h2
  exact absurd h2 (by decide)

/-- The fibres of the memory after a code are independent sets. -/
theorem pow_le_mul_card [Fintype Mem] (k : ℕ) (S : List Bool → Bool) (α : ℕ)
    (hα : ∀ A : Finset (List Bool), (∀ u ∈ A, u.length = k) →
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → S (xorW u v) = false) → A.card ≤ α)
    (hT : Completes T i (2 * k + 1) (cayleySample k S)) :
    2 ^ k ≤ α * Fintype.card Mem := by
  classical
  let W : Finset (List Bool) := (Finset.univ : Finset (Fin k → Bool)).image List.ofFn
  have hWc : W.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  have hWl : ∀ u ∈ W, u.length = k := by
    intro u hu
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hu
    exact List.length_ofFn
  let g : List Bool → Mem := fun u => T.run (T.init i) (u.map Sum.inl)
  have hle := Finset.card_le_mul_card_image (f := g) W α fun m _ => by
    refine hα _ (fun u hu => hWl u (Finset.mem_filter.mp hu).1) fun u hu v hv huv => ?_
    cases hS : S (xorW u v)
    · rfl
    · exact (run_ne_of_adj T i k S hT u v (hWl u (Finset.mem_filter.mp hu).1)
        (hWl v (Finset.mem_filter.mp hv).1) huv hS
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)).elim
  calc 2 ^ k = W.card := hWc.symm
    _ ≤ α * (W.image g).card := hle
    _ ≤ α * Fintype.card Mem := Nat.mul_le_mul_left α (Finset.card_le_univ _)

end Machine

end Minerva.Transition.Adapter.Sample

/-- info: 'Minerva.Transition.Adapter.Sample.length_xorW' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.length_xorW

/-- info: 'Minerva.Transition.Adapter.Sample.xorW_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.xorW_comm

/-- info: 'Minerva.Transition.Adapter.Sample.xorW_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.xorW_append

/-- info: 'Minerva.Transition.Adapter.Sample.xorW_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.xorW_self

/-- info: 'Minerva.Transition.Adapter.Sample.replicate_xorW' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.replicate_xorW

/-- info: 'Minerva.Transition.Adapter.Sample.cayleySample_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.cayleySample_code

/-- info: 'Minerva.Transition.Adapter.Sample.eq_code_of_cayleySample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.eq_code_of_cayleySample

/-- info: 'Minerva.Transition.Adapter.Sample.cayleySample_eq_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.cayleySample_eq_true

/-- info: 'Minerva.Transition.Adapter.Sample.cayleySample_eq_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.cayleySample_eq_false

/-- info: 'Minerva.Transition.Adapter.Sample.level_short' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.level_short

/-- info: 'Minerva.Transition.Adapter.Sample.level_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.level_long

/-- info: 'Minerva.Transition.Adapter.Sample.take_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.take_code

/-- info: 'Minerva.Transition.Adapter.Sample.drop_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.drop_code

/-- info: 'Minerva.Transition.Adapter.Sample.level_of_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.level_of_labels

/-- info: 'Minerva.Transition.Adapter.Sample.sampleSep_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.sampleSep_level

/-- info: 'Minerva.Transition.Adapter.Sample.pairwiseSep_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.pairwiseSep_le_two

/-- info: 'Minerva.Transition.Adapter.Sample.sepBound_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.sepBound_two

/-- info: 'Minerva.Transition.Adapter.Sample.run_ne_of_adj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.run_ne_of_adj

/-- info: 'Minerva.Transition.Adapter.Sample.pow_le_mul_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.pow_le_mul_card
