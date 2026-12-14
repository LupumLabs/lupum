import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.UpperLower.Basic

set_option autoImplicit false

/-!
# Sets of bounded diameter: Kleitman's theorem, and words as subsets

## The question

The colouring bound of `AdapterSampleGap` needs the largest set of words of length `3 r` at
pairwise Hamming distance at most `2 r`. How many subsets of an `m`-set can have pairwise
symmetric differences of at most `d` elements?

## What the module owns

* `xorW`, `weight`: letterwise xor and the number of ones of a word; `far r d`: more than `2 r`
  ones; `ball m r`: the size of a Hamming ball of radius `r` in `m` coordinates.
* The weak bound: `exists_lowerSet_of_diameter`, `card_sq_le_of_union`, `card_sq_le_of_diameter`,
  `sum_choose_mul_le`, `card_sq_le_of_far`.
* The exact bound: `exists_shifted_of_union`, `card_le_ball_of_union` (Katona 1964, in complement
  form), `card_le_ball_of_diameter` (Kleitman 1966), `ball_sharp`, `ball_mul_le`,
  `card_le_ball_of_far`.
* `far_triangle`: the graph of far words has no triangle.

## The answer

At most a ball. A family of diameter at most `2 r < m` on `m` points has at most
`ball m r = Σ_{i ≤ r} C(m, i)` members (`card_le_ball_of_diameter`), and the sets of at most `r`
elements attain it (`ball_sharp`). Words of length `3 r` at distance at most `2 r` number at
most `ball (3 r) r ≤ (27 / 4) ^ r` (`card_le_ball_of_far`, `ball_mul_le`). With no hypothesis
`2 r < m`, a weaker bound: `a ^ 2 ≤ Σ_{j ≤ d} C(n, j) 3 ^ j` (`card_sq_le_of_diameter`), so
`a ^ 2 * 4 ^ r ≤ 243 ^ r` on the words (`card_sq_le_of_far`).

* Compression to a lower set keeps the size and the diameter (`exists_lowerSet_of_diameter`):
  removing a point from every set whose removal is not already present does not increase the
  diameter, and the sum of the sizes drops. In a lower set `B \ A` is a member and
  `A Δ (B \ A) = A ∪ B`, so every union has at most `d` elements.
* The weak bound: an ordered pair is determined by its union and a map of the union to three
  values (`card_sq_le_of_union`); for `j ≤ 2 r`, `3 ^ j * 4 ^ r ≤ 2 ^ j * 9 ^ r`
  (`sum_choose_mul_le`).
* The exact bound, by one induction on the ground set (`card_le_ball_of_union`): at `2 r = m - 1`
  a set and its complement are not both members; otherwise shift away from a point `x`
  (`exists_shifted_of_union`, by Mathlib's UV-compression), after which two members containing
  `x` have a union of at most `2 r - 1`; split at `x` and apply Pascal's rule.
* `far_triangle`: a coordinate adds 0 or 2 to the three distances of a triple.

## Credit

The diameter theorem: Kleitman 1966; a recent proof, Huang, Klurman and Pohoata 2020, Theorem
1.1. The intersection theorem in its union form: Katona 1964. The induction by shifting and
splitting at a point is the classical shifting argument in outline (Frankl's survey of the
shifting technique; recalled, not opened); the union form and the one-point shift are arranged
here. The weak bound by pair counting is elementary and was not searched in print.

## Not claimed

* The weak bound is not claimed sharp; it is kept because it needs no hypothesis `2 r < m`.

Evidence: MACHINE-CHECKED. Before the proofs, both bounds were checked on every family of at most
four points (FINITE CHECK, research notes outside the repository).
-/

namespace Minerva.Transition.Adapter.Sample

open Finset

/-! ## Words -/

/-- Letterwise xor. -/
def xorW (u v : List Bool) : List Bool := List.zipWith xor u v

/-- The number of ones. -/
def weight (u : List Bool) : ℕ := u.count true

section Diameter

variable {α : Type*} [DecidableEq α]

/-- Down-compression keeps a diameter bound. -/
private lemma compression_diam {𝒜 : Finset (Finset α)} {d : ℕ}
    (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, (symmDiff A B).card ≤ d) (a : α) :
    ∀ X ∈ Down.compression a 𝒜, ∀ Y ∈ Down.compression a 𝒜, (symmDiff X Y).card ≤ d := by
  have key1 : ∀ X Y : Finset α, a ∉ X → symmDiff X Y ⊆ symmDiff (insert a X) (Y.erase a) := by
    intro X Y hX x hx
    simp only [mem_symmDiff, mem_insert, mem_erase] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; tauto
    · tauto
  have key2 : ∀ X Y : Finset α, a ∉ X → a ∉ Y →
      symmDiff X Y ⊆ symmDiff (insert a X) (insert a Y) := by
    intro X Y hX hY x hx
    simp only [mem_symmDiff, mem_insert] at hx ⊢
    by_cases hxa : x = a
    · subst hxa; tauto
    · tauto
  have notin : ∀ X : Finset α, X ∉ 𝒜 → insert a X ∈ 𝒜 → a ∉ X := fun X hX hi ha =>
    hX (by rwa [insert_eq_of_mem ha] at hi)
  intro X hX Y hY
  rw [Down.mem_compression] at hX hY
  rcases hX with ⟨hX1, hX2⟩ | ⟨hX1, hX2⟩ <;> rcases hY with ⟨hY1, hY2⟩ | ⟨hY1, hY2⟩
  · exact h X hX1 Y hY1
  · rw [symmDiff_comm]
    exact (card_le_card (key1 Y X (notin Y hY1 hY2))).trans (h _ hY2 _ hX2)
  · exact (card_le_card (key1 X Y (notin X hX1 hX2))).trans (h _ hX2 _ hY2)
  · exact (card_le_card (key2 X Y (notin X hX1 hX2) (notin Y hY1 hY2))).trans (h _ hX2 _ hY2)

/-- Down-compression at `a` lowers the total size when some member loses `a`. -/
private lemma sum_card_compression_lt (𝒜 : Finset (Finset α)) (a : α) (s : Finset α)
    (hs : s ∈ 𝒜) (hsa : s.erase a ∉ 𝒜) :
    ∑ t ∈ Down.compression a 𝒜, t.card < ∑ t ∈ 𝒜, t.card := by
  have mem : ∀ t ∈ 𝒜.filter (fun t => t.erase a ∉ 𝒜), a ∈ t := by
    intro t ht
    rw [mem_filter] at ht
    by_contra hat
    exact ht.2 (by rw [erase_eq_of_notMem hat]; exact ht.1)
  rw [Down.compression, sum_disjUnion, filter_image,
    sum_image ((erase_injOn' a).mono fun t ht => mem t ht),
    ← sum_filter_add_sum_filter_not 𝒜 (fun t => t.erase a ∈ 𝒜)]
  refine Nat.add_lt_add_left (sum_lt_sum_of_nonempty ?_ fun t ht => card_erase_lt_of_mem (mem t ht)) _
  exact ⟨s, mem_filter.2 ⟨hs, hsa⟩⟩

/-- A family closed under erasing one element is a lower set. -/
private lemma isLowerSet_of_erase {𝒜 : Finset (Finset α)}
    (hc : ∀ s ∈ 𝒜, ∀ a : α, s.erase a ∈ 𝒜) : IsLowerSet (𝒜 : Set (Finset α)) := by
  have sd : ∀ u : Finset α, ∀ s ∈ 𝒜, s \ u ∈ 𝒜 := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | insert x u _ ih =>
      intro s hs
      rw [sdiff_insert]
      exact hc _ (ih s hs) x
  intro s t hts hs
  rw [mem_coe] at hs ⊢
  rw [← Finset.sdiff_sdiff_eq_self hts]
  exact sd _ s hs

theorem exists_lowerSet_of_diameter (𝒜 : Finset (Finset α)) (d : ℕ)
    (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, (symmDiff A B).card ≤ d) :
    ∃ ℬ : Finset (Finset α), ℬ.card = 𝒜.card ∧ IsLowerSet (ℬ : Set (Finset α)) ∧
      ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ d := by
  induction hn : ∑ t ∈ 𝒜, t.card using Nat.strong_induction_on generalizing 𝒜 with
  | _ n ih =>
  by_cases hc : ∃ s ∈ 𝒜, ∃ a : α, s.erase a ∉ 𝒜
  · obtain ⟨s, hs, a, hsa⟩ := hc
    obtain ⟨ℬ, h1, h2, h3⟩ := ih _ (hn ▸ sum_card_compression_lt 𝒜 a s hs hsa)
      (Down.compression a 𝒜) (compression_diam h a) rfl
    exact ⟨ℬ, h1.trans (Down.card_compression a 𝒜), h2, h3⟩
  · simp only [not_exists, not_and, not_not] at hc
    have hlow := isLowerSet_of_erase hc
    refine ⟨𝒜, rfl, hlow, fun A hA B hB => ?_⟩
    have hBA : B \ A ∈ 𝒜 := hlow (sdiff_subset : B \ A ⊆ B) hB
    have := h A hA (B \ A) hBA
    rwa [symmDiff_sdiff_eq_sup] at this

/-- The pairs with union `U`, as `(A, (U \ A) ∪ C)` with `C ⊆ A ⊆ U`. -/
private def unionFiber (U : Finset α) : Finset (Finset α × Finset α) :=
  U.powerset.biUnion fun A => A.powerset.image fun C => (A, (U \ A) ∪ C)

private lemma card_unionFiber_le (U : Finset α) : (unionFiber U).card ≤ 3 ^ U.card := by
  calc (unionFiber U).card
      ≤ ∑ A ∈ U.powerset, (A.powerset.image fun C => (A, (U \ A) ∪ C)).card := card_biUnion_le
    _ ≤ ∑ A ∈ U.powerset, 2 ^ A.card :=
        sum_le_sum fun A _ => card_image_le.trans (card_powerset A).le
    _ = 3 ^ U.card := by simpa using sum_pow_mul_eq_add_pow (2 : ℕ) 1 U

theorem card_sq_le_of_union [Fintype α] (ℬ : Finset (Finset α)) (d : ℕ)
    (h : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ d) :
    ℬ.card ^ 2 ≤ ∑ j ∈ range (d + 1), (Fintype.card α).choose j * 3 ^ j := by
  rw [sq, ← card_product]
  have hsub : ℬ ×ˢ ℬ ⊆ (range (d + 1)).biUnion
      (fun j => (powersetCard j (univ : Finset α)).biUnion unionFiber) := by
    rintro ⟨A, B⟩ hAB
    rw [mem_product] at hAB
    simp only [mem_biUnion, mem_range, mem_powersetCard, subset_univ, true_and]
    refine ⟨(A ∪ B).card, Nat.lt_succ_of_le (h A hAB.1 B hAB.2), A ∪ B, rfl, ?_⟩
    simp only [unionFiber, mem_biUnion, mem_powerset, mem_image]
    refine ⟨A, subset_union_left, A ∩ B, inter_subset_left, ?_⟩
    congr 1
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  calc (ℬ ×ˢ ℬ).card
      ≤ _ := card_le_card hsub
    _ ≤ ∑ j ∈ range (d + 1), ∑ U ∈ powersetCard j (univ : Finset α), (unionFiber U).card :=
        card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le)
    _ ≤ ∑ j ∈ range (d + 1), ∑ _U ∈ powersetCard j (univ : Finset α), 3 ^ j := by
        refine sum_le_sum fun j _ => sum_le_sum fun U hU => ?_
        rw [← (mem_powersetCard.1 hU).2]
        exact card_unionFiber_le U
    _ = _ := by simp [sum_const, card_powersetCard, card_univ]

theorem card_sq_le_of_diameter [Fintype α] (𝒜 : Finset (Finset α)) (d : ℕ)
    (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, (symmDiff A B).card ≤ d) :
    𝒜.card ^ 2 ≤ ∑ j ∈ range (d + 1), (Fintype.card α).choose j * 3 ^ j := by
  obtain ⟨ℬ, hcard, -, hU⟩ := exists_lowerSet_of_diameter 𝒜 d h
  rw [← hcard]
  exact card_sq_le_of_union ℬ d hU

end Diameter

/-! ## The arithmetic -/

/-- For `j ≤ 2 r`: `3 ^ j * 4 ^ r ≤ 2 ^ j * 9 ^ r`. -/
private lemma pow_step (r j : ℕ) (hj : j ≤ 2 * r) : 3 ^ j * 4 ^ r ≤ 2 ^ j * 9 ^ r := by
  have h4 : 4 ^ r = 2 ^ j * 2 ^ (2 * r - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj, pow_mul]; norm_num
  have h9 : 9 ^ r = 3 ^ j * 3 ^ (2 * r - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj, pow_mul]; norm_num
  rw [h4, h9]
  calc 3 ^ j * (2 ^ j * 2 ^ (2 * r - j)) = (3 ^ j * 2 ^ j) * 2 ^ (2 * r - j) := by ring
    _ ≤ (3 ^ j * 2 ^ j) * 3 ^ (2 * r - j) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 2 ^ j * (3 ^ j * 3 ^ (2 * r - j)) := by ring

theorem sum_choose_mul_le (r : ℕ) :
    (∑ j ∈ range (2 * r + 1), (3 * r).choose j * 3 ^ j) * 4 ^ r ≤ 243 ^ r := by
  calc (∑ j ∈ range (2 * r + 1), (3 * r).choose j * 3 ^ j) * 4 ^ r
      = ∑ j ∈ range (2 * r + 1), (3 * r).choose j * (3 ^ j * 4 ^ r) := by
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ range (2 * r + 1), (3 * r).choose j * (2 ^ j * 9 ^ r) :=
        sum_le_sum fun j hj => Nat.mul_le_mul_left _ (pow_step r j (by simp at hj; omega))
    _ ≤ ∑ j ∈ range (3 * r + 1), (3 * r).choose j * (2 ^ j * 9 ^ r) :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
    _ = (∑ j ∈ range (3 * r + 1), 2 ^ j * 1 ^ (3 * r - j) * (3 * r).choose j) * 9 ^ r := by
        rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    _ = 243 ^ r := by
        have hp := add_pow (2 : ℕ) 1 (3 * r)
        simp only [Nat.cast_id] at hp
        rw [← hp, pow_mul, ← mul_pow]; norm_num

/-! ## Words as subsets -/

/-- Letterwise xor reads letterwise. -/
private lemma getD_xorW : ∀ (u v : List Bool), u.length = v.length → ∀ i : ℕ,
    (xorW u v).getD i false = xor (u.getD i false) (v.getD i false)
  | [], [], _, _ => by simp [xorW]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | _ :: _, _ :: _, _, 0 => by simp [xorW]
  | _ :: u, _ :: v, h, i + 1 => by
      simpa [xorW] using getD_xorW u v (by simpa using h) i

private lemma count_true_eq_sum : ∀ w : List Bool,
    w.count true = ∑ i ∈ range w.length, if w.getD i false = true then 1 else 0
  | [] => by simp
  | x :: w => by
      rw [List.count_cons, List.length_cons, sum_range_succ', count_true_eq_sum w]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      cases x <;> simp

/-- The support of a word, as a subset of `Fin n`. -/
private def supp (n : ℕ) (u : List Bool) : Finset (Fin n) :=
  univ.filter fun i => u.getD i false = true

private lemma card_supp (n : ℕ) (w : List Bool) (hw : w.length = n) :
    (supp n w).card = weight w := by
  subst hw
  rw [supp, card_filter, weight, count_true_eq_sum,
    Fin.sum_univ_eq_sum_range (fun i => if w.getD i false = true then 1 else 0)]

private lemma symmDiff_supp (n : ℕ) (u v : List Bool) (h : u.length = v.length) :
    symmDiff (supp n u) (supp n v) = supp n (xorW u v) := by
  ext i
  simp only [supp, mem_symmDiff, mem_filter, mem_univ, true_and, getD_xorW u v h]
  cases u.getD i false <;> cases v.getD i false <;> simp

private lemma supp_injOn (n : ℕ) : Set.InjOn (supp n) {u | u.length = n} := by
  intro u hu v hv huv
  simp only [Set.mem_setOf_eq] at hu hv
  apply List.ext_getElem (hu.trans hv.symm)
  intro i h1 h2
  have hmem : (⟨i, hu ▸ h1⟩ : Fin n) ∈ supp n u ↔ (⟨i, hu ▸ h1⟩ : Fin n) ∈ supp n v := by
    rw [huv]
  simpa [supp, h1, h2] using hmem

theorem card_sq_le_of_far (r : ℕ) (A : Finset (List Bool))
    (hlen : ∀ u ∈ A, u.length = 3 * r)
    (h : ∀ u ∈ A, ∀ v ∈ A, weight (xorW u v) ≤ 2 * r) : A.card ^ 2 * 4 ^ r ≤ 243 ^ r := by
  have hinj : Set.InjOn (supp (3 * r)) A :=
    Set.InjOn.mono (fun u hu => hlen u hu) (supp_injOn (3 * r))
  have hdiam : ∀ X ∈ A.image (supp (3 * r)), ∀ Y ∈ A.image (supp (3 * r)),
      (symmDiff X Y).card ≤ 2 * r := by
    simp only [mem_image]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [symmDiff_supp _ u v ((hlen u hu).trans (hlen v hv).symm),
      card_supp _ _ (by simp [xorW, hlen u hu, hlen v hv])]
    exact h u hu v hv
  have := card_sq_le_of_diameter (A.image (supp (3 * r))) (2 * r) hdiam
  rw [card_image_of_injOn hinj, Fintype.card_fin] at this
  exact (Nat.mul_le_mul_right _ this).trans (sum_choose_mul_le r)

/-! ## The far graph has no triangle -/

/-- Far apart: more than `2 r` ones in the xor. -/
def far (r : ℕ) (d : List Bool) : Bool := decide (2 * r < weight d)


/-- Per coordinate the three xors of a triple have zero or two ones. -/
private lemma weight_xorW_triple : ∀ a b c : List Bool, b.length = a.length →
    c.length = a.length →
    weight (xorW a b) + weight (xorW b c) + weight (xorW a c) ≤ 2 * a.length
  | [], b, c, hb, hc => by
      rw [List.length_nil, List.length_eq_zero_iff] at hb hc
      subst hb hc
      simp [xorW, weight]
  | _ :: _, [], _, hb, _ => by simp at hb
  | _ :: _, _ :: _, [], _, hc => by simp at hc
  | x :: a, y :: b, z :: c, hb, hc => by
      have ih := weight_xorW_triple a b c (by simpa using hb) (by simpa using hc)
      simp only [xorW, weight, List.zipWith_cons_cons, List.count_cons,
        List.length_cons] at ih ⊢
      cases x <;> cases y <;> cases z <;> simp <;> omega

theorem far_triangle (r : ℕ) (a b c : List Bool) (ha : a.length = 3 * r)
    (hb : b.length = 3 * r) (hc : c.length = 3 * r) (hab : far r (xorW a b) = true)
    (hbc : far r (xorW b c) = true) (hac : far r (xorW a c) = true) : False := by
  simp only [far, decide_eq_true_eq] at hab hbc hac
  have := weight_xorW_triple a b c (hb.trans ha.symm) (hc.trans ha.symm)
  rw [ha] at this
  omega
/-! ## Kleitman's diameter theorem -/

/-- The size of a Hamming ball of radius `r` in `m` coordinates. -/
def ball (m r : ℕ) : ℕ := ∑ i ∈ range (r + 1), m.choose i

section Katona

variable {α : Type*} [DecidableEq α]

/-! ## The shift -/

/-- The UV-compression of `x` to `j` on one set. -/
private lemma compress_single {j x : α} (hjx : j ≠ x) (A : Finset α) :
    UV.compress {j} {x} A = if x ∈ A ∧ j ∉ A then insert j (A.erase x) else A := by
  unfold UV.compress
  have hc : (Disjoint ({j} : Finset α) A ∧ ({x} : Finset α) ≤ A) ↔ (x ∈ A ∧ j ∉ A) := by
    rw [disjoint_singleton_left, le_iff_subset, singleton_subset_iff, and_comm]
  by_cases h : x ∈ A ∧ j ∉ A
  · rw [if_pos (hc.2 h), if_pos h]
    ext y
    simp only [sup_eq_union, mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    by_cases hy : y = x
    · subst hy
      simp [hjx.symm]
    · tauto
  · rw [if_neg (mt hc.1 h), if_neg h]

/-- A member of the shifted family stays, or is a moved member. -/
private lemma mem_shift {j x : α} (hjx : j ≠ x) {ℬ : Finset (Finset α)} {X : Finset α}
    (hX : X ∈ UV.compression {j} {x} ℬ) :
    (X ∈ ℬ ∧ UV.compress {j} {x} X ∈ ℬ) ∨
      (X ∉ ℬ ∧ ∃ A ∈ ℬ, x ∈ A ∧ X = insert j (A.erase x)) := by
  rw [UV.mem_compression] at hX
  rcases hX with h | ⟨hXn, A, hA, hAX⟩
  · exact Or.inl h
  · right
    refine ⟨hXn, A, hA, ?_⟩
    rw [compress_single hjx] at hAX
    split_ifs at hAX with hc
    · exact ⟨hc.1, hAX.symm⟩
    · exact absurd (hAX ▸ hA) hXn

/-- Moving `x ∈ Z` to `j` does not grow `Z`. -/
private lemma card_insert_erase_le {j x : α} {Z : Finset α} (hx : x ∈ Z) :
    (insert j (Z.erase x)).card ≤ Z.card := by
  have h1 := card_insert_le j (Z.erase x)
  have h2 := card_erase_of_mem hx
  have h3 := card_pos.2 ⟨x, hx⟩
  omega

/-- A moved member against a staying one. -/
private lemma union_moved_stay {j x : α} (hjx : j ≠ x) {ℬ : Finset (Finset α)} {d : ℕ}
    (h : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ d) {A Y : Finset α} (hA : A ∈ ℬ) (hxA : x ∈ A)
    (hY : Y ∈ ℬ) (hcY : UV.compress {j} {x} Y ∈ ℬ) :
    (insert j (A.erase x) ∪ Y).card ≤ d := by
  rw [compress_single hjx] at hcY
  by_cases hxY : x ∈ Y
  · by_cases hjY : j ∈ Y
    · refine (card_le_card ?_).trans (h A hA Y hY)
      intro y hy
      simp only [mem_union, mem_insert, mem_erase] at hy ⊢
      rcases hy with (rfl | ⟨_, hy⟩) | hy
      · exact Or.inr hjY
      · exact Or.inl hy
      · exact Or.inr hy
    · rw [if_pos ⟨hxY, hjY⟩] at hcY
      have heq : insert j (A.erase x) ∪ Y = A ∪ insert j (Y.erase x) := by
        ext y
        simp only [mem_union, mem_insert, mem_erase]
        by_cases hy : y = x
        · subst hy
          tauto
        · tauto
      rw [heq]
      exact h A hA _ hcY
  · refine (card_le_card ?_).trans
      ((card_insert_erase_le (j := j) (mem_union_left Y hxA)).trans (h A hA Y hY))
    intro y hy
    simp only [mem_union, mem_insert, mem_erase] at hy ⊢
    rcases hy with (hy | ⟨hyx, hy⟩) | hy
    · exact Or.inl hy
    · exact Or.inr ⟨hyx, Or.inl hy⟩
    · exact Or.inr ⟨fun e => hxY (e ▸ hy), Or.inr hy⟩

/-- The shift keeps the union bound. -/
private lemma union_compression {j x : α} (hjx : j ≠ x) {ℬ : Finset (Finset α)} {d : ℕ}
    (h : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ d) :
    ∀ X ∈ UV.compression {j} {x} ℬ, ∀ Y ∈ UV.compression {j} {x} ℬ, (X ∪ Y).card ≤ d := by
  intro X hX Y hY
  rcases mem_shift hjx hX with ⟨hX1, hX2⟩ | ⟨-, A, hA, hxA, rfl⟩ <;>
    rcases mem_shift hjx hY with ⟨hY1, hY2⟩ | ⟨-, B, hB, hxB, rfl⟩
  · exact h X hX1 Y hY1
  · rw [union_comm]
    exact union_moved_stay hjx h hB hxB hX1 hX2
  · exact union_moved_stay hjx h hA hxA hY1 hY2
  · refine (card_le_card ?_).trans
      ((card_insert_erase_le (j := j) (mem_union_left B hxA)).trans (h A hA B hB))
    intro y hy
    simp only [mem_union, mem_insert, mem_erase] at hy ⊢
    tauto

/-- The shift keeps members inside `s` when `j ∈ s`. -/
private lemma subset_compression {j x : α} (hjx : j ≠ x) {s : Finset α} (hj : j ∈ s)
    {ℬ : Finset (Finset α)} (hs : ∀ A ∈ ℬ, A ⊆ s) :
    ∀ X ∈ UV.compression {j} {x} ℬ, X ⊆ s := by
  intro X hX
  rcases mem_shift hjx hX with ⟨hX1, -⟩ | ⟨-, A, hA, -, rfl⟩
  · exact hs X hX1
  · exact insert_subset hj ((erase_subset x A).trans (hs A hA))

/-- A shift that moves a member lowers the number of members containing `x`. -/
private lemma count_compression_lt {j x : α} (hjx : j ≠ x) {ℬ : Finset (Finset α)}
    {A : Finset α} (hA : A ∈ ℬ) (hxA : x ∈ A) (hAj : UV.compress {j} {x} A ∉ ℬ) :
    ((UV.compression {j} {x} ℬ).filter (x ∈ ·)).card < (ℬ.filter (x ∈ ·)).card := by
  have hsub : (UV.compression {j} {x} ℬ).filter (x ∈ ·) ⊆ (ℬ.filter (x ∈ ·)).erase A := by
    intro X hX
    rw [mem_filter] at hX
    rw [mem_erase, mem_filter]
    rcases mem_shift hjx hX.1 with ⟨hX1, hX2⟩ | ⟨-, B, -, -, rfl⟩
    · refine ⟨?_, hX1, hX.2⟩
      rintro rfl
      exact hAj hX2
    · exfalso
      have h2 := hX.2
      rw [mem_insert, mem_erase] at h2
      rcases h2 with e | ⟨e, -⟩
      · exact hjx e.symm
      · exact e rfl
  calc _ ≤ _ := card_le_card hsub
    _ < _ := card_erase_lt_of_mem (mem_filter.2 ⟨hA, hxA⟩)

theorem exists_shifted_of_union (s : Finset α) (ℬ : Finset (Finset α)) (d : ℕ) (x : α)
    (hs : ∀ A ∈ ℬ, A ⊆ s) (h : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ d) :
    ∃ 𝒞 : Finset (Finset α), 𝒞.card = ℬ.card ∧ (∀ A ∈ 𝒞, A ⊆ s) ∧
      (∀ A ∈ 𝒞, ∀ B ∈ 𝒞, (A ∪ B).card ≤ d) ∧
      ∀ A ∈ 𝒞, x ∈ A → ∀ j ∈ s, j ∉ A → insert j (A.erase x) ∈ 𝒞 := by
  induction hn : (ℬ.filter (x ∈ ·)).card using Nat.strong_induction_on generalizing ℬ with
  | _ n ih =>
  by_cases hc : ∃ A ∈ ℬ, x ∈ A ∧ ∃ j ∈ s, j ∉ A ∧ insert j (A.erase x) ∉ ℬ
  · obtain ⟨A, hA, hxA, j, hj, hjA, hAj⟩ := hc
    have hjx : j ≠ x := fun e => hjA (e ▸ hxA)
    have hAj' : UV.compress {j} {x} A ∉ ℬ := by
      rwa [compress_single hjx, if_pos ⟨hxA, hjA⟩]
    obtain ⟨𝒞, h1, h2, h3, h4⟩ := ih _ (hn ▸ count_compression_lt hjx hA hxA hAj')
      (UV.compression {j} {x} ℬ) (subset_compression hjx hj hs) (union_compression hjx h) rfl
    exact ⟨𝒞, h1.trans (UV.card_compression _ _ _), h2, h3, h4⟩
  · simp only [not_exists, not_and, not_not] at hc
    exact ⟨ℬ, rfl, hs, h, fun A hA hxA j hj hjA => hc A hA hxA j hj hjA⟩

/-! ## Katona's theorem -/

/-- Pascal's rule for balls. -/
lemma ball_succ_succ (n k : ℕ) : ball (n + 1) (k + 1) = ball n (k + 1) + ball n k := by
  unfold ball
  rw [sum_range_succ' _ (k + 1), sum_range_succ' (fun i => n.choose i) (k + 1)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right]
  omega

/-- Complement pairing: a family inside `s` with every union smaller than `s` has at most half
the subsets of `s`. -/
private lemma two_mul_card_le_of_union_lt {s : Finset α} {ℬ : Finset (Finset α)}
    (hs : ∀ A ∈ ℬ, A ⊆ s) (h : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card < s.card) :
    2 * ℬ.card ≤ 2 ^ s.card := by
  have hdisj : Disjoint ℬ (ℬ.image (s \ ·)) := by
    rw [disjoint_left]
    intro A hA hA'
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hA'
    have := h B hB (s \ B) hA
    rw [union_sdiff_of_subset (hs B hB)] at this
    exact lt_irrefl _ this
  have hinj : Set.InjOn (s \ ·) (ℬ : Set (Finset α)) := fun A hA B hB hAB => by
    have := congrArg (s \ ·) hAB
    simp only [sdiff_sdiff_eq_self (hs A hA), sdiff_sdiff_eq_self (hs B hB)] at this
    exact this
  have hsub : ℬ ∪ ℬ.image (s \ ·) ⊆ s.powerset := by
    intro A hA
    rw [mem_union, mem_image] at hA
    rw [mem_powerset]
    rcases hA with hA | ⟨B, -, rfl⟩
    · exact hs A hA
    · exact sdiff_subset
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hinj, card_powerset] at this
  omega

/-- After shifting, two members containing `x` have a union below the bound. -/
private lemma card_union_lt_of_shifted {s : Finset α} {𝒞 : Finset (Finset α)} {d : ℕ} {x : α}
    (hd : d < s.card) (hcu : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, (A ∪ B).card ≤ d)
    (hcx : ∀ A ∈ 𝒞, x ∈ A → ∀ j ∈ s, j ∉ A → insert j (A.erase x) ∈ 𝒞)
    {A B : Finset α} (hA : A ∈ 𝒞) (hB : B ∈ 𝒞) (hxA : x ∈ A) (hxB : x ∈ B) :
    (A ∪ B).card < d := by
  rcases (hcu A hA B hB).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨j, hjs, hjAB⟩ : ∃ j ∈ s, j ∉ A ∪ B := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      have := card_le_card (show s ⊆ A ∪ B from hc)
      omega
    rw [mem_union, not_or] at hjAB
    have hmem := hcx A hA hxA j hjs hjAB.1
    have h2 := hcu _ hmem B hB
    have heq' : insert j (A.erase x) ∪ B = insert j (A ∪ B) := by
      ext y
      simp only [mem_union, mem_insert, mem_erase]
      by_cases hy : y = x
      · subst hy
        tauto
      · tauto
    rw [heq', card_insert_of_notMem (by rw [mem_union]; tauto)] at h2
    omega

private lemma card_le_ball_aux (n : ℕ) : ∀ s : Finset α, s.card = n →
    ∀ (ℬ : Finset (Finset α)) (r : ℕ), (∀ A ∈ ℬ, A ⊆ s) → 2 * r < s.card →
      (∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ 2 * r) → ℬ.card ≤ ball s.card r := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hn ℬ r hs hr h
  rcases Nat.lt_or_ge (2 * r + 1) s.card with hlt | hge
  · rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have hsub : ℬ ⊆ {∅} := by
        intro A hA
        have := h A hA A hA
        rw [union_self, Nat.mul_zero, Nat.le_zero, card_eq_zero] at this
        rw [mem_singleton]
        exact this
      calc ℬ.card ≤ 1 := (card_le_card hsub).trans (card_singleton _).le
        _ = ball s.card 0 := by simp [ball]
    · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      obtain ⟨x, hx⟩ : s.Nonempty := card_pos.1 (by omega)
      obtain ⟨𝒞, hc, hcs, hcu, hcx⟩ := exists_shifted_of_union s ℬ (2 * (k + 1)) x hs h
      rw [← hc]
      have hsplit := card_filter_add_card_filter_not (s := 𝒞) (fun A => x ∈ A)
      have hinj : Set.InjOn (fun A : Finset α => A.erase x)
          (((𝒞.filter (x ∈ ·)) : Finset (Finset α)) : Set (Finset α)) := by
        intro A hA B hB hAB
        rw [coe_filter] at hA hB
        have := congrArg (insert x) hAB
        simp only [insert_erase hA.2, insert_erase hB.2] at this
        exact this
      have hcard : (s.erase x).card = s.card - 1 := card_erase_of_mem hx
      have h0 : (𝒞.filter fun A => x ∉ A).card ≤ ball (s.erase x).card (k + 1) := by
        refine ih _ (by omega) (s.erase x) rfl _ (k + 1) ?_ (by omega) ?_
        · intro A hA
          rw [mem_filter] at hA
          intro y hy
          exact mem_erase.2 ⟨fun e => hA.2 (e ▸ hy), hcs A hA.1 hy⟩
        · intro A hA B hB
          exact hcu A (mem_filter.1 hA).1 B (mem_filter.1 hB).1
      have h1 : ((𝒞.filter (x ∈ ·)).image fun A => A.erase x).card ≤ ball (s.erase x).card k := by
        refine ih _ (by omega) (s.erase x) rfl _ k ?_ (by omega) ?_
        · intro A' hA'
          obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
          exact erase_subset_erase x (hcs A (mem_filter.1 hA).1)
        · intro A' hA' B' hB'
          obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
          rw [mem_filter] at hA hB
          have hlt' := card_union_lt_of_shifted hr hcu hcx hA.1 hB.1 hA.2 hB.2
          rw [← erase_union_distrib, card_erase_of_mem (mem_union_left B hA.2)]
          omega
      rw [card_image_of_injOn hinj] at h1
      have hm : s.card = (s.erase x).card + 1 := by omega
      rw [hm, ball_succ_succ]
      omega
  · have he : s.card = 2 * r + 1 := by omega
    have h2 := two_mul_card_le_of_union_lt hs fun A hA B hB => by
      have := h A hA B hB
      omega
    rw [he, ball, Nat.sum_range_choose_halfway]
    rw [he, pow_succ, pow_mul] at h2
    norm_num at h2
    omega

theorem card_le_ball_of_union (s : Finset α) (ℬ : Finset (Finset α)) (r : ℕ)
    (hs : ∀ A ∈ ℬ, A ⊆ s) (hr : 2 * r < s.card)
    (h : ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∪ B).card ≤ 2 * r) : ℬ.card ≤ ball s.card r :=
  card_le_ball_aux s.card s rfl ℬ r hs hr h

theorem card_le_ball_of_diameter [Fintype α] (𝒜 : Finset (Finset α)) (r : ℕ)
    (hr : 2 * r < Fintype.card α)
    (h : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, (symmDiff A B).card ≤ 2 * r) :
    𝒜.card ≤ ball (Fintype.card α) r := by
  obtain ⟨ℬ, hcard, -, hU⟩ := exists_lowerSet_of_diameter 𝒜 (2 * r) h
  rw [← hcard, ← card_univ]
  exact card_le_ball_of_union univ ℬ r (fun A _ => subset_univ A)
    (by rwa [card_univ]) hU

theorem ball_sharp [Fintype α] (r : ℕ) :
    ((univ : Finset (Finset α)).filter fun A => A.card ≤ r).card = ball (Fintype.card α) r ∧
      ∀ A ∈ (univ : Finset (Finset α)).filter (fun A => A.card ≤ r),
        ∀ B ∈ (univ : Finset (Finset α)).filter (fun A => A.card ≤ r),
          (symmDiff A B).card ≤ 2 * r := by
  refine ⟨?_, ?_⟩
  · rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (r + 1))
      (fun A hA => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hA).2))]
    unfold ball
    refine sum_congr rfl fun i hi => ?_
    rw [← card_univ, ← card_powersetCard]
    congr 1
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have := mem_range.1 hi
    constructor
    · rintro ⟨_, h⟩
      exact h
    · rintro rfl
      exact ⟨by omega, rfl⟩
  · intro A hA B hB
    rw [mem_filter] at hA hB
    calc (symmDiff A B).card ≤ (A ∪ B).card := card_le_card (le_iff_subset.1 symmDiff_le_sup)
      _ ≤ A.card + B.card := card_union_le A B
      _ ≤ 2 * r := by omega

end Katona

/-! ## The arithmetic -/

theorem ball_mul_le (r : ℕ) : ball (3 * r) r * 4 ^ r ≤ 27 ^ r := by
  calc ball (3 * r) r * 4 ^ r
      = ∑ i ∈ range (r + 1), (3 * r).choose i * 4 ^ r := by rw [ball, sum_mul]
    _ ≤ ∑ i ∈ range (r + 1), 1 ^ i * 2 ^ (3 * r - i) * (3 * r).choose i := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        rw [one_pow, one_mul, mul_comm]
        refine Nat.mul_le_mul_right _ ?_
        rw [show (4 : ℕ) ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ i ∈ range (3 * r + 1), 1 ^ i * 2 ^ (3 * r - i) * (3 * r).choose i :=
        sum_le_sum_of_subset (range_subset_range.2 (by omega))
    _ = 27 ^ r := by
        have hp := add_pow (1 : ℕ) 2 (3 * r)
        simp only [Nat.cast_id] at hp
        rw [← hp, pow_mul]; norm_num

/-- The exhibit's ball. -/


theorem card_le_ball_of_far (r : ℕ) (hr : 0 < r) (A : Finset (List Bool))
    (hlen : ∀ u ∈ A, u.length = 3 * r) (h : ∀ u ∈ A, ∀ v ∈ A, weight (xorW u v) ≤ 2 * r) :
    A.card ≤ ball (3 * r) r := by
  have hinj : Set.InjOn (supp (3 * r)) A :=
    Set.InjOn.mono (fun u hu => hlen u hu) (supp_injOn (3 * r))
  have hdiam : ∀ X ∈ A.image (supp (3 * r)), ∀ Y ∈ A.image (supp (3 * r)),
      (symmDiff X Y).card ≤ 2 * r := by
    simp only [mem_image]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [symmDiff_supp _ u v ((hlen u hu).trans (hlen v hv).symm),
      card_supp _ _ (by simp [xorW, hlen u hu, hlen v hv])]
    exact h u hu v hv
  have hcard : 2 * r < Fintype.card (Fin (3 * r)) := by
    rw [Fintype.card_fin]; omega
  have := card_le_ball_of_diameter (A.image (supp (3 * r))) r hcard hdiam
  rwa [card_image_of_injOn hinj, Fintype.card_fin] at this


end Minerva.Transition.Adapter.Sample

/-- info: 'Minerva.Transition.Adapter.Sample.exists_lowerSet_of_diameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.exists_lowerSet_of_diameter

/-- info: 'Minerva.Transition.Adapter.Sample.card_sq_le_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.card_sq_le_of_union

/-- info: 'Minerva.Transition.Adapter.Sample.card_sq_le_of_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.card_sq_le_of_diameter

/-- info: 'Minerva.Transition.Adapter.Sample.sum_choose_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.sum_choose_mul_le

/-- info: 'Minerva.Transition.Adapter.Sample.card_sq_le_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.card_sq_le_of_far

/-- info: 'Minerva.Transition.Adapter.Sample.far_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.far_triangle

/-- info: 'Minerva.Transition.Adapter.Sample.exists_shifted_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.exists_shifted_of_union

/-- info: 'Minerva.Transition.Adapter.Sample.ball_succ_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.ball_succ_succ

/-- info: 'Minerva.Transition.Adapter.Sample.card_le_ball_of_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.card_le_ball_of_union

/-- info: 'Minerva.Transition.Adapter.Sample.card_le_ball_of_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.card_le_ball_of_diameter

/-- info: 'Minerva.Transition.Adapter.Sample.ball_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.ball_sharp

/-- info: 'Minerva.Transition.Adapter.Sample.ball_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.ball_mul_le

/-- info: 'Minerva.Transition.Adapter.Sample.card_le_ball_of_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.Adapter.Sample.card_le_ball_of_far
