import Cubical.FoundationsIndex

/-! # Foundations of the cube kernel: masks, steps below and above

`@[step]` triples for `table.fits`, `has`, `bit`, `span`, `lower`, `raise`, `below_at`,
`below`, `above_at`, `above`, `card`, `odd`, `origin`. Every triple is total on every input
except `below_at_spec` and `above_at_spec`, which assume `Admitted extent marks` (every
caller has passed `admit`). -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

theorem u32_lt (a : U32) : a.val < 2 ^ 32 := by
  have := a.hBounds
  simpa using this

theorem two_pow_mod_u32 {i : ℕ} (hi : i < 32) : 2 ^ i % U32.size = 2 ^ i := by
  rw [U32.size_eq]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hi) (by norm_num))

/-! ## Bits -/

/-- `fits` decides whether a mask names only axes below `K`. -/
@[step]
theorem table.fits_spec (K : Usize) (mask : U32) :
    table.fits K mask ⦃ b => b = decide (mask.val < 2 ^ K.val) ⦄ := by
  unfold table.fits
  step* +splitIte
  · have h0 : (0#u32 : U32).val = 0 := by simp
    rw [decide_eq_decide, UScalar.eq_equiv, i_post1, h0, Nat.shiftRight_eq_div_pow,
      Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
  · have h1 := u32_lt mask
    have h2 : 2 ^ 32 ≤ 2 ^ K.val := Nat.pow_le_pow_right (by norm_num) (by scalar_tac)
    rw [eq_comm, decide_eq_true_iff]
    omega

/-- `has` reads bit `i` of the mask. -/
@[step]
theorem table.has_spec (mask : U32) (i : Usize) :
    table.has mask i ⦃ b => b = mask.val.testBit i.val ⦄ := by
  unfold table.has
  step* +splitIte
  · have h1 : (1#u32 : U32).val = 1 := by simp
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide, UScalar.eq_equiv, i2_post1,
      UScalar.val_and, i1_post1, h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  · rw [testBit_eq_false_of_lt (u32_lt mask) (by scalar_tac)]

/-- `bit` is the mask `2 ^ i` of axis `i`, empty from bit 32 on. -/
@[step]
theorem table.bit_spec (i : Usize) :
    table.bit i ⦃ m => m.val = if i.val < 32 then 2 ^ i.val else 0 ⦄ := by
  unfold table.bit
  step* +splitIte
  have hi : i.val < 32 := by scalar_tac
  rw [if_pos hi, m_post1, Nat.shiftLeft_eq, one_mul, two_pow_mod_u32 hi]

/-- `span` is `2 ^ K`, the number of masks of `K` axes, and 0 above sixteen axes. -/
@[step]
theorem table.span_spec (K : Usize) :
    table.span K ⦃ s => s.val = if K.val ≤ 16 then 2 ^ K.val else 0 ⦄ := by
  unfold table.span
  have hmax := max_axes_val
  step* +splitIte
  have hK : K.val ≤ 16 := by scalar_tac
  rw [if_pos hK, s_post1, Nat.shiftLeft_eq, one_mul, two_pow_mod_u32 (by omega)]

/-! ## `card` and `odd` -/

/-- `card` counts the set bits (`ones`; `card_axes` gives `(axes K a).card` below `2 ^ K`). -/
@[step]
theorem table.card_spec (a : U32) : table.card a ⦃ c => c.val = ones a.val ⦄ := by
  unfold table.card table.card_loop
  apply loop.spec_decr_nat
    (measure := fun (st : U32 × U32) => 32 - st.2.val)
    (inv := fun (st : U32 × U32) => st.2.val + ones st.1.val = ones a.val)
    (post := fun (c : U32) => c.val = ones a.val)
    (body := fun (m1, c1) => table.card_loop.body m1 c1)
    (x := (a, 0#u32))
  · rintro ⟨m, c⟩ hinv
    simp only at hinv
    unfold table.card_loop.body
    step* +splitIte
    · have hm : m.val ≠ 0 := by omega
      have hm1 : m1.val = m.val &&& (m.val - 1) := by rw [m1_post1, UScalar.val_and, i_post1]
      have := ones_and_pred hm
      refine ⟨?_, by scalar_tac⟩
      rw [c1_post, hm1]
      omega
    · have h1 := ones_le (u32_lt a)
      by_cases hm0 : m.val = 0
      · rw [hm0, ones_zero] at hinv
        omega
      · have := ones_pos hm0
        scalar_tac
    · have hm0 : m.val = 0 := by
        rename_i h
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h
        simp [h]
      rw [hm0, ones_zero] at hinv
      omega
  · simp

/-- `odd` decides the parity of the number of set bits. -/
@[step]
theorem table.odd_spec (a : U32) : table.odd a ⦃ b => (b = true ↔ Odd (ones a.val)) ⦄ := by
  unfold table.odd
  step*
  have h1 : (1#u32 : U32).val = 1 := by simp
  rw [decide_eq_true_iff, UScalar.eq_equiv, i1_post1, UScalar.val_and, i_post, h1,
    Nat.and_one_is_mod, Nat.odd_iff]

/-! ## `origin` -/

/-- `origin` decides whether every coordinate is zero. -/
@[step]
theorem table.origin_spec {K : Usize} (t : Array Usize K) :
    table.origin t ⦃ b => (b = true ↔ vert t = fun _ => 0) ⦄ := by
  unfold table.origin table.origin_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∀ j < st.2.val, coord t j = 0))
    (post := fun r => (r = true ↔ vert t = fun _ => 0))
    (body := fun (zero1, i1) => table.origin_loop.body t zero1 i1)
    (x := (true, 0#usize))
  · rintro ⟨zero, i⟩ ⟨hi, hz⟩
    simp only at hi hz
    unfold table.origin_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      have hv : i1.val = coord t i.val := by rw [i1_post, getElem_coord]
      have hprefix := hz.mp ‹zero = true›
      by_cases hne : (i1 != 0#usize) = true
      · simp only [hne, ↓reduceIte]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simp only [Bool.false_eq_true, false_iff, not_forall]
        refine ⟨i.val, by scalar_tac, ?_⟩
        rw [← hv]
        simp only [bne_iff_ne, ne_eq] at hne
        intro h
        exact hne (by rw [UScalar.eq_equiv, h]; rfl)
      · simp only [hne, Bool.false_eq_true, ↓reduceIte]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simp only [true_iff]
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with hj | rfl
        · exact hprefix j hj
        · rw [← hv]
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
          simp [hne]
    · simp only [Bool.false_eq_true, false_iff]
      intro h0
      exact ‹¬zero = true› (hz.mpr fun j hj => by
        have := congrFun h0 ⟨j, by omega⟩
        simpa [vert_apply] using this)
    · have hik : i.val = K.val := by scalar_tac
      rw [hz, hik]
      constructor
      · intro h
        funext i
        exact h i.val i.isLt
      · intro h j hj
        exact congrFun h ⟨j, hj⟩
  · simp

/-! ## `lower` and `raise` -/

theorem forall_axes_iff {K : Usize} (mask : U32) (P : ℕ → Prop) :
    (∀ i ∈ axes K mask, P i.val) ↔ ∀ j < K.val, mask.val.testBit j = true → P j := by
  constructor
  · intro h j hj hb
    exact h ⟨j, hj⟩ (mem_axes.mpr hb)
  · intro h i hi
    exact h i.val i.isLt (mem_axes.mp hi)

/-- The loop of `lower`. -/
@[local step]
theorem table.lower_loop_spec {K : Usize} (t : Array Usize K) (mask : U32) (ok0 : Bool)
    (h0 : ok0 = decide (mask.val < 2 ^ K.val)) :
    table.lower_loop t mask t ok0 0#usize ⦃ r =>
      (r.2 = true → mask.val < 2 ^ K.val ∧
        (∀ j < K.val, mask.val.testBit j = true → 0 < coord t j) ∧
        ∀ j < K.val, coord r.1 j =
          if mask.val.testBit j = true then coord t j - 1 else coord t j) ∧
      (r.2 = false → ¬ (mask.val < 2 ^ K.val ∧
        ∀ j < K.val, mask.val.testBit j = true → 0 < coord t j)) ⦄ := by
  unfold table.lower_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array Usize K × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Array Usize K × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = true → mask.val < 2 ^ K.val ∧
        (∀ j < st.2.2.val, mask.val.testBit j = true → 0 < coord t j) ∧
        ∀ j < K.val, coord st.1 j =
          if j < st.2.2.val ∧ mask.val.testBit j = true then coord t j - 1 else coord t j) ∧
      (st.2.1 = false → ¬ (mask.val < 2 ^ K.val ∧
        ∀ j < K.val, mask.val.testBit j = true → 0 < coord t j)))
    (post := fun (r : Array Usize K × Bool) =>
      (r.2 = true → mask.val < 2 ^ K.val ∧
        (∀ j < K.val, mask.val.testBit j = true → 0 < coord t j) ∧
        ∀ j < K.val, coord r.1 j =
          if mask.val.testBit j = true then coord t j - 1 else coord t j) ∧
      (r.2 = false → ¬ (mask.val < 2 ^ K.val ∧
        ∀ j < K.val, mask.val.testBit j = true → 0 < coord t j)))
    (body := fun (d1, ok2, i1) => table.lower_loop.body t mask d1 ok2 i1)
    (x := (t, ok0, 0#usize))
  · rintro ⟨d, ok1, i⟩ ⟨hi, ht, hf⟩
    simp only at hi ht hf
    unfold table.lower_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      obtain ⟨hmask, hpos, hd⟩ := ht ‹ok1 = true›
      by_cases hb : b = true
      · have hbit : mask.val.testBit i.val = true := b_post ▸ hb
        simp only [hb, ↓reduceIte]
        step as ⟨i1, hi1⟩
        have hv : i1.val = coord t i.val := by rw [hi1, getElem_coord]
        by_cases hz : i1 = 0#usize
        · simp only [hz, ↓reduceIte]
          step as ⟨i3, hi3⟩
          refine ⟨by scalar_tac, by simp, fun _ => ?_, by scalar_tac⟩
          rintro ⟨_, hall⟩
          have := hall i.val hik hbit
          rw [← hv, hz] at this
          simp at this
        · simp only [hz, ↓reduceIte]
          step as ⟨i2, hi2⟩
          step as ⟨a, ha⟩
          step as ⟨i3, hi3⟩
          refine ⟨by scalar_tac, fun _ => ⟨hmask, ?_, ?_⟩, by simp, by scalar_tac⟩
          · intro j hj hbj
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with hj | rfl
            · exact hpos j hj hbj
            · rw [← hv]
              have : i1 ≠ 0#usize := hz
              scalar_tac
          · intro j hj
            rw [ha, coord_set _ _ _ _ hj, hd j hj]
            by_cases hji : i.val = j
            · subst hji
              have hc : i.val < i3.val ∧ mask.val.testBit i.val = true := ⟨by scalar_tac, hbit⟩
              rw [if_pos rfl, if_pos hc, hi2, hv]
            · have hc : (j < i3.val ∧ mask.val.testBit j = true) ↔
                  (j < i.val ∧ mask.val.testBit j = true) :=
                ⟨fun h => ⟨by scalar_tac, h.2⟩, fun h => ⟨by scalar_tac, h.2⟩⟩
              rw [if_neg hji]
              simp only [hc]
      · have hbit : mask.val.testBit i.val = false := by
          rw [← b_post]
          simpa using hb
        have hbf : b = false := by simpa using hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i3, hi3⟩
        refine ⟨by scalar_tac, fun _ => ⟨hmask, ?_, ?_⟩, by simp, by scalar_tac⟩
        · intro j hj hbj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with hj | rfl
          · exact hpos j hj hbj
          · rw [hbit] at hbj
            exact absurd hbj (by simp)
        · intro j hj
          rw [hd j hj]
          have hc : (j < i3.val ∧ mask.val.testBit j = true) ↔
              (j < i.val ∧ mask.val.testBit j = true) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with h | rfl
              · exact h
              · rw [hbit] at h2
                exact absurd h2 (by simp)
            · exact fun h => ⟨by scalar_tac, h.2⟩
          simp only [hc]
    · have hiK : i.val = K.val := by scalar_tac
      refine ⟨fun h => ?_, hf⟩
      obtain ⟨hmask, hpos, hd⟩ := ht h
      refine ⟨hmask, fun j hj => hpos j (by omega), fun j hj => ?_⟩
      rw [hd j hj]
      simp only [show j < i.val from by omega, true_and]
  · refine ⟨by simp, fun h => ⟨by simpa [h0] using h, by simp, fun j _ => by simp⟩, fun h => ?_⟩
    rw [h0] at h
    simp only [decide_eq_false_iff_not] at h
    exact fun ⟨h', _⟩ => h h'

/-- `lower t mask` is `t - 1(mask)` (`down` of `Minerva.Process.Cubes`), or `none` when the
mask has a bit at `K` or above or names an axis where `t` is zero. -/
@[step]
theorem table.lower_spec {K : Usize} (t : Array Usize K) (mask : U32) :
    table.lower t mask ⦃ o => match o with
      | some d => mask.val < 2 ^ K.val ∧ (∀ i ∈ axes K mask, 0 < vert t i) ∧
          vert d = down (vert t) (axes K mask)
      | none => ¬ (mask.val < 2 ^ K.val ∧ ∀ i ∈ axes K mask, 0 < vert t i) ⦄ := by
  unfold table.lower
  step*
  · obtain ⟨hmask, hpos, hd⟩ := d_post1 ‹_›
    refine ⟨hmask, (forall_axes_iff mask (fun j => 0 < coord t j)).mpr hpos, ?_⟩
    funext i
    rw [vert_apply, hd i.val i.isLt]
    simp only [down, mem_axes, vert_apply]
  · rintro ⟨hmask, hall⟩
    exact d_post2 (by simpa using ‹¬ok2 = true›)
      ⟨hmask, (forall_axes_iff mask (fun j => 0 < coord t j)).mp hall⟩

/-- The loop of `raise`. -/
@[local step]
theorem table.raise_loop_spec {K : Usize} (x : Array Usize K) (mask : U32) (ok0 : Bool)
    (h0 : ok0 = decide (mask.val < 2 ^ K.val)) :
    table.raise_loop x mask x ok0 0#usize ⦃ r =>
      (r.2 = true → mask.val < 2 ^ K.val ∧
        (∀ j < K.val, mask.val.testBit j = true → coord x j < Usize.max) ∧
        ∀ j < K.val, coord r.1 j =
          if mask.val.testBit j = true then coord x j + 1 else coord x j) ∧
      (r.2 = false → ¬ (mask.val < 2 ^ K.val ∧
        ∀ j < K.val, mask.val.testBit j = true → coord x j < Usize.max)) ⦄ := by
  unfold table.raise_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array Usize K × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Array Usize K × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = true → mask.val < 2 ^ K.val ∧
        (∀ j < st.2.2.val, mask.val.testBit j = true → coord x j < Usize.max) ∧
        ∀ j < K.val, coord st.1 j =
          if j < st.2.2.val ∧ mask.val.testBit j = true then coord x j + 1 else coord x j) ∧
      (st.2.1 = false → ¬ (mask.val < 2 ^ K.val ∧
        ∀ j < K.val, mask.val.testBit j = true → coord x j < Usize.max)))
    (post := fun (r : Array Usize K × Bool) =>
      (r.2 = true → mask.val < 2 ^ K.val ∧
        (∀ j < K.val, mask.val.testBit j = true → coord x j < Usize.max) ∧
        ∀ j < K.val, coord r.1 j =
          if mask.val.testBit j = true then coord x j + 1 else coord x j) ∧
      (r.2 = false → ¬ (mask.val < 2 ^ K.val ∧
        ∀ j < K.val, mask.val.testBit j = true → coord x j < Usize.max)))
    (body := fun (u1, ok2, i1) => table.raise_loop.body x mask u1 ok2 i1)
    (x := (x, ok0, 0#usize))
  · rintro ⟨u, ok1, i⟩ ⟨hi, ht, hf⟩
    simp only at hi ht hf
    unfold table.raise_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      obtain ⟨hmask, hlow, hu⟩ := ht ‹ok1 = true›
      by_cases hb : b = true
      · have hbit : mask.val.testBit i.val = true := b_post ▸ hb
        simp only [hb, ↓reduceIte]
        step as ⟨i1, hi1⟩
        have hv : i1.val = coord x i.val := by rw [hi1, getElem_coord]
        step as ⟨o, ho⟩
        rcases o with _ | next <;> simp only at ho ⊢
        · step as ⟨i3, hi3⟩
          refine ⟨by scalar_tac, by simp, fun _ => ?_, by scalar_tac⟩
          rintro ⟨_, hall⟩
          have := hall i.val hik hbit
          omega
        · step as ⟨a, ha⟩
          step as ⟨i3, hi3⟩
          refine ⟨by scalar_tac, fun _ => ⟨hmask, ?_, ?_⟩, by simp, by scalar_tac⟩
          · intro j hj hbj
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with hj | rfl
            · exact hlow j hj hbj
            · omega
          · intro j hj
            rw [ha, coord_set _ _ _ _ hj, hu j hj]
            by_cases hji : i.val = j
            · subst hji
              have hc : i.val < i3.val ∧ mask.val.testBit i.val = true := ⟨by scalar_tac, hbit⟩
              rw [if_pos rfl, if_pos hc, ho.2.1, hv]
            · have hc : (j < i3.val ∧ mask.val.testBit j = true) ↔
                  (j < i.val ∧ mask.val.testBit j = true) :=
                ⟨fun h => ⟨by scalar_tac, h.2⟩, fun h => ⟨by scalar_tac, h.2⟩⟩
              rw [if_neg hji]
              simp only [hc]
      · have hbit : mask.val.testBit i.val = false := by
          rw [← b_post]
          simpa using hb
        have hbf : b = false := by simpa using hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        step as ⟨i3, hi3⟩
        refine ⟨by scalar_tac, fun _ => ⟨hmask, ?_, ?_⟩, by simp, by scalar_tac⟩
        · intro j hj hbj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with hj | rfl
          · exact hlow j hj hbj
          · rw [hbit] at hbj
            exact absurd hbj (by simp)
        · intro j hj
          rw [hu j hj]
          have hc : (j < i3.val ∧ mask.val.testBit j = true) ↔
              (j < i.val ∧ mask.val.testBit j = true) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, h2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with h | rfl
              · exact h
              · rw [hbit] at h2
                exact absurd h2 (by simp)
            · exact fun h => ⟨by scalar_tac, h.2⟩
          simp only [hc]
    · have hiK : i.val = K.val := by scalar_tac
      refine ⟨fun h => ?_, hf⟩
      obtain ⟨hmask, hlow, hu⟩ := ht h
      refine ⟨hmask, fun j hj => hlow j (by omega), fun j hj => ?_⟩
      rw [hu j hj]
      simp only [show j < i.val from by omega, true_and]
  · refine ⟨by simp, fun h => ⟨by simpa [h0] using h, by simp, fun j _ => by simp⟩, fun h => ?_⟩
    rw [h0] at h
    simp only [decide_eq_false_iff_not] at h
    exact fun ⟨h', _⟩ => h h'

/-- `raise x mask` is `x + 1(mask)` (`up` of `Minerva.Process.Cubes`), or `none` when the
mask has a bit at `K` or above or a raised coordinate would exceed `usize`. -/
@[step]
theorem table.raise_spec {K : Usize} (x : Array Usize K) (mask : U32) :
    table.raise x mask ⦃ o => match o with
      | some u => mask.val < 2 ^ K.val ∧ (∀ i ∈ axes K mask, vert x i < Usize.max) ∧
          vert u = up (vert x) (axes K mask)
      | none => ¬ (mask.val < 2 ^ K.val ∧ ∀ i ∈ axes K mask, vert x i < Usize.max) ⦄ := by
  unfold table.raise
  step*
  · obtain ⟨hmask, hlow, hu⟩ := u_post1 ‹_›
    refine ⟨hmask, (forall_axes_iff mask (fun j => coord x j < Usize.max)).mpr hlow, ?_⟩
    funext i
    rw [vert_apply, hu i.val i.isLt]
    simp only [up, mem_axes, vert_apply]
  · rintro ⟨hmask, hall⟩
    exact u_post2 (by simpa using ‹¬ok2 = true›)
      ⟨hmask, (forall_axes_iff mask (fun j => coord x j < Usize.max)).mp hall⟩

/-! ## Steps below and above -/

/-- On admitted inputs, `below_at t mask` decides whether `t - 1(mask)` is a legal vertex:
false for a mask with a bit at `K` or above and for a mask naming an axis where `t` is 0.
Precondition: `Admitted`, which every caller has from `admit`. -/
@[step]
theorem table.below_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (mask : U32) (h : Admitted extent marks) :
    table.below_at extent marks t mask ⦃ b => (b = true ↔ mask.val < 2 ^ K.val ∧
      (∀ i ∈ axes K mask, 0 < vert t i) ∧
      (denote extent marks).legal (down (vert t) (axes K mask))) ⦄ := by
  unfold table.below_at
  step as ⟨o, ho⟩
  rcases o with _ | d <;> simp only at ho ⊢
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun ⟨h1, h2, _⟩ => ho ⟨h1, h2⟩
  · obtain ⟨h1, h2, hd⟩ := ho
    apply WP.spec_mono (table.legal_at_spec extent marks d h)
    intro b hb
    rw [hb, hd]
    exact ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩

/-- On admitted inputs, `above_at x mask` decides whether `x + 1(mask)` is a legal vertex:
false for a mask with a bit at `K` or above. Precondition: `Admitted`, which every caller has
from `admit`. -/
@[step]
theorem table.above_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (mask : U32) (h : Admitted extent marks) :
    table.above_at extent marks x mask ⦃ b => (b = true ↔ mask.val < 2 ^ K.val ∧
      (denote extent marks).legal (up (vert x) (axes K mask))) ⦄ := by
  unfold table.above_at
  step as ⟨o, ho⟩
  rcases o with _ | u <;> simp only at ho ⊢
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h1, hl⟩
    apply ho
    refine ⟨h1, fun i hi => ?_⟩
    have hb := hl.1 i
    simp only [up, hi, if_true] at hb
    have := coord_le_max extent i.val
    simp only [vert_apply] at hb ⊢
    omega
  · obtain ⟨h1, h2, hu⟩ := ho
    apply WP.spec_mono (table.legal_at_spec extent marks u h)
    intro b hb
    rw [hb, hu]
    exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩

/-- `below` answers exactly on admitted inputs, and then decides whether `t - 1(mask)` is a
legal vertex (false for a mask with a bit at `K` or above, or naming an axis where `t` is
0). -/
@[step]
theorem table.below_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (mask : U32) :
    table.below extent marks t mask ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ (b = true ↔ mask.val < 2 ^ K.val ∧
          (∀ i ∈ axes K mask, 0 < vert t i) ∧
          (denote extent marks).legal (down (vert t) (axes K mask)))
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.below
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
  · step*

/-- `above` answers exactly on admitted inputs, and then decides whether `x + 1(mask)` is a
legal vertex (false for a mask with a bit at `K` or above). -/
@[step]
theorem table.above_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (mask : U32) :
    table.above extent marks x mask ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ (b = true ↔ mask.val < 2 ^ K.val ∧
          (denote extent marks).legal (up (vert x) (axes K mask)))
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.above
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
  · step*

end cubical

/-- info: 'cubical.u32_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cubical.u32_lt

/-- info: 'cubical.two_pow_mod_u32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.two_pow_mod_u32

/-- info: 'cubical.table.fits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.fits_spec

/-- info: 'cubical.table.has_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.has_spec

/-- info: 'cubical.table.bit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.bit_spec

/-- info: 'cubical.table.span_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.span_spec

/-- info: 'cubical.table.card_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.card_spec

/-- info: 'cubical.table.odd_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.odd_spec

/-- info: 'cubical.table.origin_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.origin_spec

/-- info: 'cubical.forall_axes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forall_axes_iff

/-- info: 'cubical.table.lower_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.lower_loop_spec

/-- info: 'cubical.table.lower_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.lower_spec

/-- info: 'cubical.table.raise_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.raise_loop_spec

/-- info: 'cubical.table.raise_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.raise_spec

/-- info: 'cubical.table.below_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.below_at_spec

/-- info: 'cubical.table.above_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.above_at_spec

/-- info: 'cubical.table.below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.below_spec

/-- info: 'cubical.table.above_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.above_spec
