/-
Unconditional completeness, forced length, and aligned concatenation
for the RFC 9162 history-tree profile (S630, ruling R-183).

Three theorems ride the walk-shape equivalence. `verify_subproof`: the
iterative verifier accepts every generated proof, over every leaf
sequence, every prefix, and every node function, with no hash
assumption. Its engine `runWalk_shape` exposes the rich final loop
state, both accumulators and the exhausted counter, not only Boolean
acceptance. `verify_length` and `verify_wrong_length`: acceptance
forces the exact walk-determined proof length, so every truncated or
padded transcript is refused, for arbitrary digests and arbitrary
claimed heads. `subproof_append_pow2`: generated proofs concatenate
across a power-of-two checkpoint, and their lengths add; this is the
law the history.pin chain prefers (R-169, R-171).

The soundness half of the R-171 charter, collision extraction from an
accepted forged transcript, is a separate later slice. Nothing here
claims it, and nothing here claims any Rust-source correspondence
(rulings R-112 and R-133).
-/
import MinervaOrder.HistoryTreeEquivalence

namespace MinervaOrder.HistoryTree

/-! ## Shielded division arithmetic

`omega` does not reason under divisions by non-literal powers. Every
quotient fact the fold needs is proved here once, over plain
variables, and consumed as an opaque equation. -/

theorem lt_div_succ_mul (a B : ℕ) (hB : 0 < B) : a < (a / B + 1) * B := by
  have hdm := Nat.div_add_mod a B
  have hmod := Nat.mod_lt a hB
  obtain ⟨X, hX⟩ : ∃ x, x = a / B := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ r, r = a % B := ⟨_, rfl⟩
  rw [← hX] at hdm ⊢
  rw [← hR] at hdm hmod
  have hexp : (X + 1) * B = X * B + B := by ring
  have hcomm : B * X = X * B := by ring
  omega

theorem even_div_mul (F e : ℕ) (h : F % 2 = 0) :
    F / 2 * 2 ^ (e + 1) = F * 2 ^ e := by
  obtain ⟨C, hC⟩ : ∃ c, c = F / 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod F 2
  rw [← hC, h] at hdm
  rw [← hC, ← hdm, pow_succ]
  ring

theorem even_div_succ_mul (F e : ℕ) (h : F % 2 = 0) :
    (F / 2 + 1) * 2 ^ (e + 1) = (F + 2) * 2 ^ e := by
  obtain ⟨C, hC⟩ : ∃ c, c = F / 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod F 2
  rw [← hC, h] at hdm
  rw [← hC, ← hdm, pow_succ]
  ring

theorem odd_div_mul (F e : ℕ) (h : F % 2 = 1) :
    F / 2 * 2 ^ (e + 1) = (F - 1) * 2 ^ e := by
  obtain ⟨C, hC⟩ : ∃ c, c = F / 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod F 2
  rw [← hC, h] at hdm
  rw [← hC, ← hdm, Nat.add_sub_cancel, pow_succ]
  ring

theorem odd_div_succ_mul (F e : ℕ) (h : F % 2 = 1) :
    (F / 2 + 1) * 2 ^ (e + 1) = (F + 1) * 2 ^ e := by
  obtain ⟨C, hC⟩ : ∃ c, c = F / 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod F 2
  rw [← hC, h] at hdm
  rw [← hC, ← hdm, pow_succ]
  ring

theorem realign_div_mul (F e : ℕ) (h0 : F ≠ 0) :
    F / 2 ^ (trailingZeros F + 1) * 2 ^ (e + trailingZeros F + 1) =
      (F - 2 ^ trailingZeros F) * 2 ^ e := by
  have hz := trailingZeros_decompose h0
  have hzo := shiftRight_trailingZeros_odd h0
  obtain ⟨z, hzdef⟩ : ∃ z, z = trailingZeros F := ⟨_, rfl⟩
  rw [← hzdef] at hz hzo ⊢
  obtain ⟨C, hC⟩ : ∃ c, c = F / 2 ^ z := ⟨_, rfl⟩
  rw [← hC] at hz hzo
  have hdiv : F / 2 ^ (z + 1) = C / 2 := by
    rw [← div_pow_div_two, ← hC]
  obtain ⟨D, hD⟩ : ∃ d, d = C / 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod C 2
  rw [← hD, hzo] at hdm
  have hsub : 2 ^ z * (2 * D + 1) - 2 ^ z = 2 ^ z * (2 * D) := by
    have hh : 2 ^ z * (2 * D + 1) = 2 ^ z * (2 * D) + 2 ^ z := by ring
    omega
  have hpp : (2 : ℕ) ^ (e + z + 1) = 2 ^ e * 2 ^ z * 2 := by
    rw [pow_add, pow_add, pow_one]
  rw [hdiv, ← hD, hz, ← hdm, hsub, hpp]
  ring

theorem realign_div_succ_mul (F e : ℕ) (h0 : F ≠ 0) :
    (F / 2 ^ (trailingZeros F + 1) + 1) * 2 ^ (e + trailingZeros F + 1) =
      (F + 2 ^ trailingZeros F) * 2 ^ e := by
  have hz := trailingZeros_decompose h0
  have hzo := shiftRight_trailingZeros_odd h0
  obtain ⟨z, hzdef⟩ : ∃ z, z = trailingZeros F := ⟨_, rfl⟩
  rw [← hzdef] at hz hzo ⊢
  obtain ⟨C, hC⟩ : ∃ c, c = F / 2 ^ z := ⟨_, rfl⟩
  rw [← hC] at hz hzo
  have hdiv : F / 2 ^ (z + 1) = C / 2 := by
    rw [← div_pow_div_two, ← hC]
  obtain ⟨D, hD⟩ : ∃ d, d = C / 2 := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod C 2
  rw [← hD, hzo] at hdm
  have hpp : (2 : ℕ) ^ (e + z + 1) = 2 ^ e * 2 ^ z * 2 := by
    rw [pow_add, pow_add, pow_one]
  rw [hdiv, ← hD, hz, ← hdm, hpp]
  ring

variable {α : Type*} (ε : α) (node : α → α → α)

/-! ## Unfolding the loop -/

theorem runWalk_nil (fe fl : α) (f s : ℕ) :
    runWalk node (fe, fl) f s [] = some (fe, fl, f, s) := rfl

theorem runWalk_cons (fe fl : α) (f s : ℕ) (sib : α) (rest : List α) :
    runWalk node (fe, fl) f s (sib :: rest) =
      if s = 0 then none
      else if f % 2 = 1 ∨ f = s then
        if f % 2 = 0 then
          runWalk node (node sib fe, node sib fl) (f / 2 ^ trailingZeros f / 2)
            (s / 2 ^ trailingZeros f / 2) rest
        else runWalk node (node sib fe, node sib fl) (f / 2) (s / 2) rest
      else runWalk node (fe, node fl sib) (f / 2) (s / 2) rest := rfl

/-! ## The generator emits exactly the shape's heads -/

/-- Over any interval of the ambient leaf list, `subproof` emits
exactly the heads of its shape's intervals. -/
theorem subproof_eq_shape_heads (l : List α) (lo hi m : ℕ) (whole : Bool)
    (hlo : lo ≤ m) (hhi : hi ≤ l.length) :
    subproof ε node (segment l lo hi) (m - lo) whole =
      (subproofShape lo hi m whole).map fun p => head ε node (segment l p.1 p.2) := by
  have hlen : (segment l lo hi).length = hi - lo := segment_length hhi
  by_cases hbase : hi ≤ m ∨ hi - lo ≤ 1
  · rw [subproof_base ε node (by omega), subproofShape_base hbase]
    cases whole <;> simp
  · have hk := splitCount_pos (hi - lo)
    have hk2 := splitCount_lt (size := hi - lo) (by omega)
    have htake : (segment l lo hi).take (splitCount (hi - lo)) =
        segment l lo (lo + splitCount (hi - lo)) := by
      unfold segment
      rw [List.take_take]
      congr 1
      omega
    have hdrop : (segment l lo hi).drop (splitCount (hi - lo)) =
        segment l (lo + splitCount (hi - lo)) hi := by
      unfold segment
      rw [List.drop_take, List.drop_drop]
      congr 1
      omega
    by_cases hbranch : m ≤ lo + splitCount (hi - lo)
    · rw [subproof_left ε node (by omega) (by rw [hlen]; omega),
        subproofShape_left (by omega) hbranch, hlen, htake, hdrop,
        subproof_eq_shape_heads l lo (lo + splitCount (hi - lo)) m whole hlo
          (by omega),
        List.map_append]
      simp
    · rw [subproof_right ε node (by omega) (by rw [hlen]; omega),
        subproofShape_right (by omega) hbranch, hlen, htake, hdrop]
      have hm : m - lo - splitCount (hi - lo) = m - (lo + splitCount (hi - lo)) := by
        omega
      rw [hm,
        subproof_eq_shape_heads l (lo + splitCount (hi - lo)) hi m false (by omega)
          hhi,
        List.map_append]
      simp
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- The top-level form: a generated proof is the heads of its shape. -/
theorem subproof_eq_map (l : List α) (m : ℕ) (whole : Bool) :
    subproof ε node l m whole =
      (subproofShape 0 l.length m whole).map
        fun p => head ε node (segment l p.1 p.2) := by
  have h := subproof_eq_shape_heads ε node l 0 l.length m whole (by omega) (by omega)
  rwa [segment_all, Nat.sub_zero] at h

/-! ## The fold invariant

The verifier's loop, run on the walk shape's heads, carries the head
of the old tree's open interval and the head of the new tree's current
node, and lands on both roots with the counter exhausted. This is the
rich loop-state theorem: the final state is exposed, not only the
Boolean verdict. -/

theorem runWalk_shape (l : List α) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ l.length) :
    ∀ ℓ F S, F = (m - 1) / 2 ^ ℓ → S = (l.length - 1) / 2 ^ ℓ →
      runWalk node
        (head ε node (segment l (F * 2 ^ ℓ) m),
          head ε node (segment l (F * 2 ^ ℓ) (min ((F + 1) * 2 ^ ℓ) l.length)))
        F S
        ((walkShape l.length ℓ F S).map fun p => head ε node (segment l p.1 p.2)) =
      some (head ε node (l.take m), head ε node l, 0, 0) := by
  intro ℓ F S hF hS
  have hpos : (0 : ℕ) < 2 ^ ℓ := by positivity
  have hp2 : (2 : ℕ) ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hFlow : F * 2 ^ ℓ ≤ m - 1 := by
    rw [hF]; exact Nat.div_mul_le_self _ _
  have hFhigh : m - 1 < (F + 1) * 2 ^ ℓ := by
    rw [hF]; exact lt_div_succ_mul _ _ hpos
  have hSlow : S * 2 ^ ℓ ≤ l.length - 1 := by
    rw [hS]; exact Nat.div_mul_le_self _ _
  have hShigh : l.length - 1 < (S + 1) * 2 ^ ℓ := by
    rw [hS]; exact lt_div_succ_mul _ _ hpos
  have hFle : F ≤ S := by
    rw [hF, hS]; exact Nat.div_le_div_right (by omega)
  have hFs1 : (F + 1) * 2 ^ ℓ = F * 2 ^ ℓ + 2 ^ ℓ := by ring
  have hSs1 : (S + 1) * 2 ^ ℓ = S * 2 ^ ℓ + 2 ^ ℓ := by ring
  have hFSmul : F * 2 ^ ℓ ≤ S * 2 ^ ℓ := Nat.mul_le_mul_right _ hFle
  by_cases hS0 : S = 0
  · -- exhausted counter: both open intervals are the whole prefixes
    rw [hS0] at hShigh
    rw [zero_add, one_mul] at hShigh
    have hF0 : F = 0 := by
      by_contra hc
      have h1F : (1 : ℕ) ≤ F := Nat.one_le_iff_ne_zero.mpr hc
      have hge : 1 * 2 ^ ℓ ≤ F * 2 ^ ℓ := Nat.mul_le_mul_right _ h1F
      rw [one_mul] at hge
      omega
    rw [hS0, hF0, walkShape_zero, List.map_nil, runWalk_nil]
    have hmin : min ((0 + 1) * 2 ^ ℓ) l.length = l.length := min_eq_right (by
      rw [zero_add, one_mul]
      omega)
    rw [zero_mul, hmin, segment_zero, segment_zero, List.take_length]
  · rcases Nat.mod_two_eq_zero_or_one F with hFe | hFo
    · by_cases hFS : F = S
      · -- the equal-index realignment arm
        rw [← hFS] at hSlow hShigh
        have hFne : F ≠ 0 := by omega
        have hzle : 2 ^ trailingZeros F ≤ F := two_pow_trailingZeros_le hFne
        have hzpos : (0 : ℕ) < 2 ^ trailingZeros F := by positivity
        have hcompound : (0 : ℕ) < 2 ^ (ℓ + trailingZeros F) := by positivity
        have hlepow : (2 : ℕ) ^ ℓ ≤ 2 ^ (ℓ + trailingZeros F) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hdbl : (2 : ℕ) ^ (ℓ + trailingZeros F + 1) =
            2 * 2 ^ (ℓ + trailingZeros F) := by
          rw [pow_succ]; ring
        have hzz : (2 : ℕ) ^ (ℓ + trailingZeros F) =
            2 ^ trailingZeros F * 2 ^ ℓ := by
          rw [pow_add]; ring
        have hFz2 : F - 2 ^ trailingZeros F + 2 ^ trailingZeros F = F := by omega
        have hmid2 : (F - 2 ^ trailingZeros F) * 2 ^ ℓ + 2 ^ (ℓ + trailingZeros F) =
            F * 2 ^ ℓ := by
          calc (F - 2 ^ trailingZeros F) * 2 ^ ℓ + 2 ^ (ℓ + trailingZeros F)
              = (F - 2 ^ trailingZeros F) * 2 ^ ℓ + 2 ^ trailingZeros F * 2 ^ ℓ := by
                rw [hzz]
            _ = (F - 2 ^ trailingZeros F + 2 ^ trailingZeros F) * 2 ^ ℓ := by ring
            _ = F * 2 ^ ℓ := by rw [hFz2]
        have hminL : min ((F + 1) * 2 ^ ℓ) l.length = l.length :=
          min_eq_right (by omega)
        rw [walkShape_even_eq hS0 hFe hFS, List.map_cons, runWalk_cons,
          if_neg hS0, if_pos (Or.inr hFS), if_pos hFe]
        have hsplit_fe := head_segment_split ε node (l := l)
          (a := (F - 2 ^ trailingZeros F) * 2 ^ ℓ) (b := m)
          (ℓ := ℓ + trailingZeros F) (by omega) (by omega) (by omega)
        rw [hmid2] at hsplit_fe
        have hsplit_fl := head_segment_split ε node (l := l)
          (a := (F - 2 ^ trailingZeros F) * 2 ^ ℓ) (b := l.length)
          (ℓ := ℓ + trailingZeros F) (by omega) (by omega) (by omega)
        rw [hmid2] at hsplit_fl
        have harr2 : ∀ x : ℕ, ℓ + (x + 1) = ℓ + x + 1 := fun x => by omega
        have hIH := runWalk_shape l m h1 h2 (ℓ + trailingZeros F + 1)
          (F / 2 ^ (trailingZeros F + 1)) (S / 2 ^ (trailingZeros F + 1))
          (by rw [hF, div_pow_div, harr2]) (by rw [hS, div_pow_div, harr2])
        rw [realign_div_mul F ℓ hFne, realign_div_succ_mul F ℓ hFne] at hIH
        have hminL2 : min ((F + 2 ^ trailingZeros F) * 2 ^ ℓ) l.length = l.length :=
          min_eq_right (by
            have hh : (F + 2 ^ trailingZeros F) * 2 ^ ℓ =
                F * 2 ^ ℓ + 2 ^ trailingZeros F * 2 ^ ℓ := by ring
            omega)
        rw [hminL2, hsplit_fe, hsplit_fl] at hIH
        rw [hminL, div_pow_div_two, div_pow_div_two]
        exact hIH
      · -- an even index strictly inside the level: the right arm
        have hFlt : F < S := by omega
        have houter : ¬(F % 2 = 1 ∨ F = S) := by
          rintro (h | h)
          · rw [hFe] at h
            exact absurd h (by norm_num)
          · exact hFS h
        have hFS1mul : (F + 1) * 2 ^ ℓ ≤ S * 2 ^ ℓ :=
          Nat.mul_le_mul_right _ (by omega)
        have hminF : min ((F + 1) * 2 ^ ℓ) l.length = (F + 1) * 2 ^ ℓ :=
          min_eq_left (by omega)
        have hFs2 : (F + 2) * 2 ^ ℓ = F * 2 ^ ℓ + 2 ^ ℓ + 2 ^ ℓ := by ring
        rw [walkShape_right hS0 hFe hFS, List.map_cons, runWalk_cons,
          if_neg hS0, if_neg houter]
        have hsplit_fl := head_segment_split ε node (l := l)
          (a := F * 2 ^ ℓ) (b := min ((F + 2) * 2 ^ ℓ) l.length)
          (ℓ := ℓ) (by omega) (by omega) (by omega)
        have hmid : F * 2 ^ ℓ + 2 ^ ℓ = (F + 1) * 2 ^ ℓ := by ring
        rw [hmid] at hsplit_fl
        have hIH := runWalk_shape l m h1 h2 (ℓ + 1) (F / 2) (S / 2)
          (by rw [hF, div_pow_div_two]) (by rw [hS, div_pow_div_two])
        rw [even_div_mul F ℓ hFe, even_div_succ_mul F ℓ hFe] at hIH
        rw [hsplit_fl] at hIH
        rw [hminF]
        exact hIH
    · -- an odd index: the left arm, joint in both trees
      have hFge : 1 ≤ F := by omega
      have hFz : F - 1 + 1 = F := by omega
      have hmid : (F - 1) * 2 ^ ℓ + 2 ^ ℓ = F * 2 ^ ℓ := by
        calc (F - 1) * 2 ^ ℓ + 2 ^ ℓ = (F - 1 + 1) * 2 ^ ℓ := by ring
          _ = F * 2 ^ ℓ := by rw [hFz]
      rw [walkShape_odd hS0 hFo, List.map_cons, runWalk_cons,
        if_neg hS0, if_pos (Or.inl hFo), if_neg (by rw [hFo]; norm_num)]
      have hsplit_fe := head_segment_split ε node (l := l)
        (a := (F - 1) * 2 ^ ℓ) (b := m) (ℓ := ℓ) (by omega) (by omega) (by omega)
      rw [hmid] at hsplit_fe
      have hsplit_fl := head_segment_split ε node (l := l)
        (a := (F - 1) * 2 ^ ℓ) (b := min ((F + 1) * 2 ^ ℓ) l.length)
        (ℓ := ℓ) (by omega) (by omega) (by omega)
      rw [hmid] at hsplit_fl
      have hIH := runWalk_shape l m h1 h2 (ℓ + 1) (F / 2) (S / 2)
        (by rw [hF, div_pow_div_two]) (by rw [hS, div_pow_div_two])
      rw [odd_div_mul F ℓ hFo, odd_div_succ_mul F ℓ hFo] at hIH
      rw [hsplit_fe, hsplit_fl] at hIH
      exact hIH
termination_by _ _ S _ _ => S
decreasing_by
  · simpa [hFS] using shiftRight_trailingZeros_succ_lt hS0
  · exact Nat.div_lt_self (by omega) (by omega)
  · exact Nat.div_lt_self (by omega) (by omega)

/-! ## Unconditional completeness -/

/-- The verifier accepts every generated consistency proof: for every
leaf sequence, every prefix `1 ≤ m ≤ n`, and every node function. RFC
9162 specifies both algorithms; this equation is the theorem neither
the RFC nor the recorded search perimeter supplies (R-171). -/
theorem verify_subproof (l : List α) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ l.length) :
    verify node m l.length (head ε node (l.take m)) (head ε node l)
      (subproof ε node l m true) := by
  by_cases heq : m = l.length
  · unfold verify
    rw [if_neg (by omega), if_pos heq, subproof_base ε node (by omega)]
    subst heq
    rw [List.take_length]
    exact ⟨rfl, rfl⟩
  · have hlt : m < l.length := by omega
    have hproof : subproof ε node l m true =
        (verifierShape m l.length true).map
          fun p => head ε node (segment l p.1 p.2) := by
      rw [subproof_eq_map, walkShape_eq_subproofShape l.length m true h1 hlt]
    have hm_eq : ((m - 1) / 2 ^ trailingOnes (m - 1) + 1) *
        2 ^ trailingOnes (m - 1) = m := by
      have hd := trailingOnes_decompose (m - 1)
      have hcomm : ((m - 1) / 2 ^ trailingOnes (m - 1) + 1) *
          2 ^ trailingOnes (m - 1) =
          2 ^ trailingOnes (m - 1) * ((m - 1) / 2 ^ trailingOnes (m - 1) + 1) := by
        ring
      omega
    have hcore := runWalk_shape ε node l m h1 h2 (trailingOnes (m - 1))
      ((m - 1) / 2 ^ trailingOnes (m - 1))
      ((l.length - 1) / 2 ^ trailingOnes (m - 1)) rfl rfl
    rw [hm_eq, min_eq_left (by omega)] at hcore
    unfold verify
    rw [if_neg (by omega), if_neg heq]
    unfold verifierShape at hproof
    by_cases hp : pow2 m
    · rw [if_pos hp]
      have hf0 : (m - 1) / 2 ^ trailingOnes (m - 1) = 0 :=
        (pow2_iff_stripped_eq_zero h1).mp hp
      rw [if_pos ⟨rfl, hp⟩, List.nil_append] at hproof
      rw [hf0, zero_mul, segment_zero] at hcore
      unfold walkAccept
      rw [hproof, hf0]
      exact ⟨_, _, _, hcore, rfl, rfl⟩
    · rw [if_neg hp]
      rw [if_neg (fun hc => hp hc.2), List.singleton_append, List.map_cons] at hproof
      rw [hproof]
      exact ⟨_, _, _, hcore, rfl, rfl⟩

/-! ## The forced proof length -/

theorem runWalk_final_zero_length (path : List α) :
    ∀ (acc : α × α) (f s : ℕ) (fe fl fend : _),
      runWalk node acc f s path = some (fe, fl, fend, 0) →
      path.length = walkLen f s := by
  induction path with
  | nil =>
    intro acc f s fe fl fend h
    obtain ⟨a1, a2⟩ := acc
    rw [runWalk_nil] at h
    have hs : s = 0 := by
      injection h with h1
      injection h1 with _ h2
      injection h2 with _ h3
      injection h3
    rw [hs, walkLen_zero, List.length_nil]
  | cons sib rest ih =>
    intro acc f s fe fl fend h
    obtain ⟨a1, a2⟩ := acc
    rw [runWalk_cons] at h
    by_cases hs : s = 0
    · rw [if_pos hs] at h
      exact absurd h (by simp)
    · rw [if_neg hs] at h
      by_cases houter : f % 2 = 1 ∨ f = s
      · rw [if_pos houter] at h
        by_cases hinner : f % 2 = 0
        · rw [if_pos hinner] at h
          have hfs : f = s := by
            rcases houter with h1 | h1
            · omega
            · exact h1
          rw [walkLen_even_eq hs hinner hfs, List.length_cons]
          have hrec := ih _ _ _ _ _ _ h
          rw [div_pow_div_two, div_pow_div_two] at hrec
          omega
        · rw [if_neg hinner] at h
          have hfo : f % 2 = 1 := by omega
          rw [walkLen_odd hs hfo, List.length_cons]
          have hrec := ih _ _ _ _ _ _ h
          omega
      · rw [if_neg houter] at h
        have hfe : f % 2 = 0 := by omega
        have hfs : f ≠ s := fun hc => houter (Or.inr hc)
        rw [walkLen_right hs hfe hfs, List.length_cons]
        have hrec := ih _ _ _ _ _ _ h
        omega

/-- Acceptance forces the exact proof length: control flow depends
only on the index pair, never on digests. -/
theorem verify_length {m n : ℕ} {e later : α} {proof : List α}
    (h1 : 1 ≤ m) (h2 : m < n) (hv : verify node m n e later proof) :
    proof.length = consistencyLength m n := by
  unfold verify at hv
  rw [if_neg (by omega), if_neg (by omega)] at hv
  unfold consistencyLength
  by_cases hp : pow2 m
  · rw [if_pos hp] at hv
    rw [if_pos hp]
    obtain ⟨fe, fl, fend, hrw, _, _⟩ := hv
    rw [runWalk_final_zero_length node proof _ _ _ _ _ _ hrw]
    omega
  · rw [if_neg hp] at hv
    rw [if_neg hp]
    cases proof with
    | nil => exact hv.elim
    | cons seed path =>
      obtain ⟨fe, fl, fend, hrw, _, _⟩ := hv
      rw [List.length_cons, runWalk_final_zero_length node path _ _ _ _ _ _ hrw]
      omega

/-- The wrong-length refusal theorem: for arbitrary digests and
arbitrary claimed heads, a proof whose length is not the
walk-determined length is rejected. Truncation and padding refusals
are instances, with no hash assumption. -/
theorem verify_wrong_length {m n : ℕ} (e later : α) (proof : List α)
    (h1 : 1 ≤ m) (h2 : m < n) (hlen : proof.length ≠ consistencyLength m n) :
    ¬verify node m n e later proof :=
  fun hv => hlen (verify_length node h1 h2 hv)

/-- The generated proof has exactly the walk-determined length. -/
theorem subproof_length (l : List α) (m : ℕ) (h1 : 1 ≤ m) (h2 : m < l.length) :
    (subproof ε node l m true).length = consistencyLength m l.length :=
  verify_length node h1 h2 (verify_subproof ε node l m h1 (by omega))

/-! ## Concatenation across a power-of-two checkpoint -/

/-- Generated consistency proofs concatenate across a power-of-two
intermediate size: the checkpoint law the history.pin chain prefers.
A power-of-two prefix is a complete aligned subtree, so extending past
it never rebrackets the old frontier. -/
theorem subproof_append_pow2 (l : List α) (m q : ℕ) (h1 : 1 ≤ m) (h2 : m < 2 ^ q)
    (h3 : 2 ^ q < l.length) :
    subproof ε node (l.take (2 ^ q)) m true ++ subproof ε node l (2 ^ q) true =
      subproof ε node l m true := by
  have hqpos : (0 : ℕ) < 2 ^ q := by positivity
  have hfirst : subproof ε node (l.take (2 ^ q)) m true =
      (subproofShape 0 (2 ^ q) m true).map
        fun p => head ε node (segment l p.1 p.2) := by
    have h := subproof_eq_shape_heads ε node l 0 (2 ^ q) m true (by omega) (by omega)
    rwa [segment_zero, Nat.sub_zero] at h
  rw [hfirst, subproof_eq_map ε node l (2 ^ q) true, subproof_eq_map ε node l m true,
    ← List.map_append]
  congr 1
  rw [walkShape_eq_subproofShape (2 ^ q) m true h1 h2,
    walkShape_eq_subproofShape l.length (2 ^ q) true (by omega) h3,
    walkShape_eq_subproofShape l.length m true h1 (by omega)]
  unfold verifierShape
  rw [trailingOnes_pred_pow]
  have hf2 : (2 ^ q - 1) / 2 ^ q = 0 := Nat.div_eq_of_lt (by omega)
  rw [hf2, if_pos (show (true = true ∧ pow2 (2 ^ q)) from ⟨rfl, pow2_two_pow q⟩),
    List.nil_append, List.append_assoc]
  congr 1
  have ht_le : trailingOnes (m - 1) ≤ q := by
    have hle := two_pow_trailingOnes_le (m - 1)
    by_contra hcon
    have hge : (2 : ℕ) ^ q ≤ 2 ^ trailingOnes (m - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact (walkShape_pow2_prefix q l.length m (trailingOnes (m - 1)) h1 (by omega)
    h3 ht_le).symm

/-- Across a power-of-two checkpoint the proof lengths add. -/
theorem consistencyLength_pow2_add (L m q : ℕ) (h1 : 1 ≤ m) (h2 : m < 2 ^ q)
    (h3 : 2 ^ q < L) :
    consistencyLength m L = consistencyLength m (2 ^ q) + consistencyLength (2 ^ q) L := by
  have hqpos : (0 : ℕ) < 2 ^ q := by positivity
  have ht_le : trailingOnes (m - 1) ≤ q := by
    have hle := two_pow_trailingOnes_le (m - 1)
    by_contra hcon
    have hge : (2 : ℕ) ^ q ≤ 2 ^ trailingOnes (m - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hshape := walkShape_pow2_prefix q L m (trailingOnes (m - 1)) h1 (by omega)
    h3 ht_le
  have hlen := congrArg List.length hshape
  rw [List.length_append, walkShape_length, walkShape_length, walkShape_length]
    at hlen
  unfold consistencyLength
  rw [trailingOnes_pred_pow]
  have hf2 : (2 ^ q - 1) / 2 ^ q = 0 := Nat.div_eq_of_lt (by omega)
  rw [hf2, if_pos (pow2_two_pow q)]
  omega

end MinervaOrder.HistoryTree

/-! The completeness layer adds no axioms beyond the Mathlib baseline. -/

/-- info: 'MinervaOrder.HistoryTree.subproof_eq_shape_heads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_eq_shape_heads

/-- info: 'MinervaOrder.HistoryTree.subproof_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_eq_map

/-- info: 'MinervaOrder.HistoryTree.runWalk_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_shape

/-- info: 'MinervaOrder.HistoryTree.verify_subproof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_subproof

/-- info: 'MinervaOrder.HistoryTree.runWalk_final_zero_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_final_zero_length

/-- info: 'MinervaOrder.HistoryTree.verify_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_length

/-- info: 'MinervaOrder.HistoryTree.verify_wrong_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.verify_wrong_length

/-- info: 'MinervaOrder.HistoryTree.subproof_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_length

/-- info: 'MinervaOrder.HistoryTree.subproof_append_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.subproof_append_pow2

/-- info: 'MinervaOrder.HistoryTree.consistencyLength_pow2_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.consistencyLength_pow2_add

/-- info: 'MinervaOrder.HistoryTree.lt_div_succ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.lt_div_succ_mul

/-- info: 'MinervaOrder.HistoryTree.even_div_mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.even_div_mul

/-- info: 'MinervaOrder.HistoryTree.even_div_succ_mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.even_div_succ_mul

/-- info: 'MinervaOrder.HistoryTree.odd_div_mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.odd_div_mul

/-- info: 'MinervaOrder.HistoryTree.odd_div_succ_mul' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.odd_div_succ_mul

/-- info: 'MinervaOrder.HistoryTree.realign_div_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.realign_div_mul

/-- info: 'MinervaOrder.HistoryTree.realign_div_succ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.realign_div_succ_mul

/-- info: 'MinervaOrder.HistoryTree.runWalk_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_nil

/-- info: 'MinervaOrder.HistoryTree.runWalk_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.HistoryTree.runWalk_cons
