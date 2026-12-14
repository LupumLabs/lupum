import Cubical.ForwardPure
import Cubical.ReachTable
import Minerva.Process.Cubes.Count

/-! # The forward cube axiom in the extracted kernel

`@[step]` triples for the generated `table.tally.*` (`lone_at`, `lone_third`, `lone_pair`,
`forward_at`, `forward_on`, with their loops; `forward`, `forward_table`), and the
eight statements against the denoted system: `forward_spec`, `forward_err`, `forward_ok`,
`forward_table_sound`, `forward_table_iff`, `forward_table_false`, `forward_total`,
`forward_table_total`.

* `lone_at_spec` (needs `Admitted`, axes below `K`): `r = true ↔ Lone S (vert x) a b c`.
* The three axis loops scan upward and stop at the first hit: `lone_third` over `b` apart
  from `a, c`, `lone_pair` over `c > a`, `forward_at` over `a`; `forward_at_spec`:
  `r = true ↔ ForwardAt S (vert x)`.
* `forward_on_loop_spec` (needs `Admitted`, any `seen`), invariant at cell `c`: `holds = true ↔
  ∀ j < c, seen[j]! = true → ForwardAt S (digitsOf extent j)`.
* `forward_spec` (total): on `Ok b`, the scratch buffer is the reach table (`IsReachTable`),
  so `forall_cell_iff` makes `b` decide `ForwardCube`; on `Err`, the buffer unchanged.
* `forward_table_spec` (total): as `certified_table_spec`, with one check and one more
  refusal (scratch of the wrong length, both buffers unchanged).

Soundness: `I2_of_forward` and `eulerTable_eq_classes` on the table of
`isEulerTable_of_tableBelow`. No input reaches a `fail` branch: counters are incremented below
`K` or `seen.len`, and the masks are `2 ^ i` for `i < K ≤ 16`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## `lone_at` -/

/-- On admitted inputs and axes below `K`, `lone_at x a b c` decides `Lone` at `x`. -/
@[step]
theorem table.tally.lone_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (a b c : Usize) (h : Admitted extent marks) (ha : a.val < K.val)
    (hb : b.val < K.val) (hc : c.val < K.val) :
    table.tally.lone_at extent marks x a b c ⦃ r =>
      (r = true ↔ Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val, hc⟩) ⦄ := by
  have hK : K.val ≤ 16 := h.1
  unfold table.tally.lone_at
  step as ⟨ea, hea⟩
  step as ⟨eb, heb⟩
  step as ⟨ec, hec⟩
  rw [if_pos (by omega)] at hea heb hec
  have pa : ea.val < 2 ^ K.val := hea ▸ Nat.pow_lt_pow_right (by norm_num) ha
  have pb : eb.val < 2 ^ K.val := heb ▸ Nat.pow_lt_pow_right (by norm_num) hb
  have pc : ec.val < 2 ^ K.val := hec ▸ Nat.pow_lt_pow_right (by norm_num) hc
  have pac : (ea ||| ec).val < 2 ^ K.val := by
    rw [UScalar.val_or]; exact Nat.or_lt_two_pow pa pc
  have pab : (ea ||| eb).val < 2 ^ K.val := by
    rw [UScalar.val_or]; exact Nat.or_lt_two_pow pa pb
  have pbc : (eb ||| ec).val < 2 ^ K.val := by
    rw [UScalar.val_or]; exact Nat.or_lt_two_pow pb pc
  have pabc : (ea ||| eb ||| ec).val < 2 ^ K.val := by
    rw [UScalar.val_or]; exact Nat.or_lt_two_pow pab pc
  have xa := axes_single (K := K) (i := ⟨a.val, ha⟩) hea
  have xb := axes_single (K := K) (i := ⟨b.val, hb⟩) heb
  have xc := axes_single (K := K) (i := ⟨c.val, hc⟩) hec
  have xac := axes_pair (K := K) (i := ⟨a.val, ha⟩) (j := ⟨c.val, hc⟩) hea hec
  have xab := axes_pair (K := K) (i := ⟨a.val, ha⟩) (j := ⟨b.val, hb⟩) hea heb
  have xbc := axes_pair (K := K) (i := ⟨b.val, hb⟩) (j := ⟨c.val, hc⟩) heb hec
  have xabc : axes K (ea ||| eb ||| ec) = {⟨a.val, ha⟩, ⟨b.val, hb⟩, ⟨c.val, hc⟩} := by
    rw [axes_or, xab, xc]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  simp only [lift, bind_tc_ok]
  step* +splitIte
  all_goals
    simp only [xa, xb, xc, xac, xab, xbc, xabc, pa, pb, pc, pac, pab, pbc, pabc, axes_zero,
      true_and, Nat.two_pow_pos, Bool.false_eq_true, false_iff] at *
  all_goals simp_all [Lone]

/-! ## `lone_third` -/

/-- The loop of `lone_third` scans the axes `b` upward and stops after the first with `Lone`
at `x` on `a, b, c`. -/
theorem table.tally.lone_third_loop_spec {K : Usize} (extent : Array Usize K)
    (marks : Slice Bool) (x : Array Usize K) (a c : Usize) (h : Admitted extent marks)
    (ha : a.val < K.val) (hc : c.val < K.val) :
    table.tally.lone_third_loop extent marks x a c false 0#usize ⦃ r =>
      (r = true ↔ ∃ j : Fin K.val, j ≠ ⟨a.val, ha⟩ ∧ j ≠ ⟨c.val, hc⟩ ∧
        Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j ⟨c.val, hc⟩) ⦄ := by
  unfold table.tally.lone_third_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∃ j : Fin K.val, j.val < st.2.val ∧ j ≠ ⟨a.val, ha⟩ ∧ j ≠ ⟨c.val, hc⟩ ∧
        Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j ⟨c.val, hc⟩))
    (post := fun r => (r = true ↔ ∃ j : Fin K.val, j ≠ ⟨a.val, ha⟩ ∧ j ≠ ⟨c.val, hc⟩ ∧
        Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j ⟨c.val, hc⟩))
    (body := fun (found1, b1) => table.tally.lone_third_loop.body extent marks x a c found1 b1)
    (x := (false, 0#usize))
  · rintro ⟨found, b⟩ ⟨hb, hw⟩
    simp only at hb hw
    unfold table.tally.lone_third_loop.body
    dsimp only
    by_cases hbK : b < K
    · rw [if_pos hbK]
      have hbK' : b.val < K.val := hbK
      by_cases hf : found = true
      · rw [if_pos hf]
        obtain ⟨j, _, h1, h2, h3⟩ := hw.mp hf
        simp only [WP.spec_ok, true_iff]
        exact ⟨j, h1, h2, h3⟩
      · rw [if_neg hf]
        have hpre := fun h' => hf (hw.mpr h')
        apply WP.spec_bind (Pₘ := fun found1 => (found1 = true ↔ b.val ≠ a.val ∧
          b.val ≠ c.val ∧ Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ ⟨b.val, hbK'⟩
            ⟨c.val, hc⟩))
        · split_ifs with h1 h2
          · have h1' : b.val ≠ a.val := by simp at h1; scalar_tac
            have h2' : b.val ≠ c.val := by simp at h2; scalar_tac
            apply WP.spec_bind (table.tally.lone_at_spec extent marks x a b c h ha hbK' hc)
            intro l hl
            cases l
            · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
              exact fun ⟨_, _, h3⟩ => absurd (hl.mpr h3) (by simp)
            · simp only [↓reduceIte, WP.spec_ok, true_iff]
              exact ⟨h1', h2', hl.mp rfl⟩
          · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            simp at h2
            exact fun ⟨_, h2', _⟩ => h2' (by rw [h2])
          · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            simp at h1
            exact fun ⟨h1', _, _⟩ => h1' (by rw [h1])
        · intro found1 hf1
          step as ⟨b1, hb1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hf1]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨⟨b.val, hbK'⟩, by simp [hb1], fun e => h1 (Fin.mk.inj_iff.mp e),
              fun e => h2 (Fin.mk.inj_iff.mp e), h3⟩
          · rintro ⟨j, hj, h1, h2, h3⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show j.val < b.val + 1 by omega) with hj' | hj'
            · exact absurd ⟨j, hj', h1, h2, h3⟩ hpre
            · obtain rfl : j = ⟨b.val, hbK'⟩ := Fin.ext hj'
              exact ⟨fun e => h1 (Fin.ext e), fun e => h2 (Fin.ext e), h3⟩
    · rw [if_neg hbK]
      have hbK' : b.val = K.val := by
        have : ¬ b.val < K.val := hbK
        omega
      simp only [WP.spec_ok]
      rw [hw]
      constructor
      · rintro ⟨j, _, h⟩
        exact ⟨j, h⟩
      · rintro ⟨j, h⟩
        exact ⟨j, by omega, h⟩
  · refine ⟨by simp, ?_⟩
    simp

/-- On admitted inputs and axes `a, c` below `K`, `lone_third x a c` decides whether some axis
`b` apart from both has `Lone` at `x` on `a, b, c`. -/
@[step]
theorem table.tally.lone_third_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (a c : Usize) (h : Admitted extent marks) (ha : a.val < K.val)
    (hc : c.val < K.val) :
    table.tally.lone_third extent marks x a c ⦃ r =>
      (r = true ↔ ∃ j : Fin K.val, j ≠ ⟨a.val, ha⟩ ∧ j ≠ ⟨c.val, hc⟩ ∧
        Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j ⟨c.val, hc⟩) ⦄ := by
  unfold table.tally.lone_third
  exact table.tally.lone_third_loop_spec extent marks x a c h ha hc

/-! ## `lone_pair` -/

/-- The loop of `lone_pair` scans the axes `c` upward and stops after the first above `a` with
`lone_third`. -/
theorem table.tally.lone_pair_loop_spec {K : Usize} (extent : Array Usize K)
    (marks : Slice Bool) (x : Array Usize K) (a : Usize) (h : Admitted extent marks)
    (ha : a.val < K.val) :
    table.tally.lone_pair_loop extent marks x a false 0#usize ⦃ r =>
      (r = true ↔ ∃ k : Fin K.val, a.val < k.val ∧ ∃ j : Fin K.val, j ≠ ⟨a.val, ha⟩ ∧ j ≠ k ∧
        Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j k) ⦄ := by
  unfold table.tally.lone_pair_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∃ k : Fin K.val, k.val < st.2.val ∧ a.val < k.val ∧ ∃ j : Fin K.val,
        j ≠ ⟨a.val, ha⟩ ∧ j ≠ k ∧ Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j k))
    (post := fun r => (r = true ↔ ∃ k : Fin K.val, a.val < k.val ∧ ∃ j : Fin K.val,
        j ≠ ⟨a.val, ha⟩ ∧ j ≠ k ∧ Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j k))
    (body := fun (found1, c1) => table.tally.lone_pair_loop.body extent marks x a found1 c1)
    (x := (false, 0#usize))
  · rintro ⟨found, c⟩ ⟨hc, hw⟩
    simp only at hc hw
    unfold table.tally.lone_pair_loop.body
    dsimp only
    by_cases hcK : c < K
    · rw [if_pos hcK]
      have hcK' : c.val < K.val := hcK
      by_cases hf : found = true
      · rw [if_pos hf]
        obtain ⟨k, _, h1, h2⟩ := hw.mp hf
        simp only [WP.spec_ok, true_iff]
        exact ⟨k, h1, h2⟩
      · rw [if_neg hf]
        have hpre := fun h' => hf (hw.mpr h')
        apply WP.spec_bind (Pₘ := fun found1 => (found1 = true ↔ a.val < c.val ∧
          ∃ j : Fin K.val, j ≠ ⟨a.val, ha⟩ ∧ j ≠ ⟨c.val, hcK'⟩ ∧
            Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j ⟨c.val, hcK'⟩))
        · split_ifs with h1
          · have h1' : a.val < c.val := h1
            apply WP.spec_bind (table.tally.lone_third_spec extent marks x a c h ha hcK')
            intro l hl
            cases l
            · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
              exact fun ⟨_, h3⟩ => absurd (hl.mpr h3) (by simp)
            · simp only [↓reduceIte, WP.spec_ok, true_iff]
              exact ⟨h1', hl.mp rfl⟩
          · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            exact fun ⟨h1', _⟩ => h1 h1'
        · intro found1 hf1
          step as ⟨c1, hc1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hf1]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨⟨c.val, hcK'⟩, by simp [hc1], h1, h2⟩
          · rintro ⟨k, hk, h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show k.val < c.val + 1 by omega) with hk' | hk'
            · exact absurd ⟨k, hk', h1, h2⟩ hpre
            · obtain rfl : k = ⟨c.val, hcK'⟩ := Fin.ext hk'
              exact ⟨h1, h2⟩
    · rw [if_neg hcK]
      have hcK' : c.val = K.val := by
        have : ¬ c.val < K.val := hcK
        omega
      simp only [WP.spec_ok]
      rw [hw]
      constructor
      · rintro ⟨k, _, h⟩
        exact ⟨k, h⟩
      · rintro ⟨k, h⟩
        exact ⟨k, by omega, h⟩
  · refine ⟨by simp, ?_⟩
    simp

/-- On admitted inputs and `a < K`, `lone_pair x a` decides whether some `c` above `a` and
some `b` apart from both have `Lone` at `x` on `a, b, c`. -/
@[step]
theorem table.tally.lone_pair_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (a : Usize) (h : Admitted extent marks) (ha : a.val < K.val) :
    table.tally.lone_pair extent marks x a ⦃ r =>
      (r = true ↔ ∃ k : Fin K.val, a.val < k.val ∧ ∃ j : Fin K.val, j ≠ ⟨a.val, ha⟩ ∧ j ≠ k ∧
        Lone (denote extent marks) (vert x) ⟨a.val, ha⟩ j k) ⦄ := by
  unfold table.tally.lone_pair
  exact table.tally.lone_pair_loop_spec extent marks x a h ha

/-! ## `forward_at` -/

/-- The loop of `forward_at` scans the axes `a` upward and stops after the first with
`lone_pair`. -/
theorem table.tally.forward_at_loop_spec {K : Usize} (extent : Array Usize K)
    (marks : Slice Bool) (x : Array Usize K) (h : Admitted extent marks) :
    table.tally.forward_at_loop extent marks x true 0#usize ⦃ r =>
      (r = true ↔ ForwardAt (denote extent marks) (vert x)) ⦄ := by
  unfold table.tally.forward_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∀ i : Fin K.val, i.val < st.2.val → ¬ ∃ k : Fin K.val, i.val < k.val ∧
        ∃ j : Fin K.val, j ≠ i ∧ j ≠ k ∧ Lone (denote extent marks) (vert x) i j k))
    (post := fun r => (r = true ↔ ForwardAt (denote extent marks) (vert x)))
    (body := fun (holds1, a1) => table.tally.forward_at_loop.body extent marks x holds1 a1)
    (x := (true, 0#usize))
  · rintro ⟨holds, a⟩ ⟨ha, hw⟩
    simp only at ha hw
    unfold table.tally.forward_at_loop.body
    dsimp only
    by_cases haK : a < K
    · rw [if_pos haK]
      have haK' : a.val < K.val := haK
      by_cases hh : holds = true
      · rw [if_pos hh]
        have hpre := hw.mp hh
        apply WP.spec_bind (table.tally.lone_pair_spec extent marks x a h haK')
        intro l hl
        apply WP.spec_bind (Pₘ := fun holds1 => holds1 = !l)
        · cases l <;> simp
        · intro holds1 hh1
          step as ⟨a1, ha1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hh1]
          constructor
          · intro hnl i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.val < a.val + 1 by omega) with hi' | hi'
            · exact hpre i hi'
            · obtain rfl : i = ⟨a.val, haK'⟩ := Fin.ext hi'
              intro hex
              have := hl.mpr hex
              simp [this] at hnl
          · intro hall
            have := hall ⟨a.val, haK'⟩ (by simp [ha1])
            cases l
            · rfl
            · exact absurd (hl.mp rfl) this
      · rw [if_neg hh]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hfa
        apply hh
        rw [hw]
        rintro i - ⟨k, hik, j, hji, hjk, hl⟩
        exact hfa i k hik j hji hjk hl
    · rw [if_neg haK]
      have haK' : a.val = K.val := by
        have : ¬ a.val < K.val := haK
        omega
      simp only [WP.spec_ok]
      rw [hw]
      constructor
      · intro hall i k hik j hji hjk hl
        exact hall i (by omega) ⟨k, hik, j, hji, hjk, hl⟩
      · rintro hfa i - ⟨k, hik, j, hji, hjk, hl⟩
        exact hfa i k hik j hji hjk hl
  · refine ⟨by simp, ?_⟩
    simp

/-- On admitted inputs, `forward_at x` decides `ForwardAt` at `x`. -/
@[step]
theorem table.tally.forward_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (h : Admitted extent marks) :
    table.tally.forward_at extent marks x ⦃ r =>
      (r = true ↔ ForwardAt (denote extent marks) (vert x)) ⦄ := by
  unfold table.tally.forward_at
  exact table.tally.forward_at_loop_spec extent marks x h

/-! ## `forward_on` -/

/-- The loop of `forward_on` scans the cells of `seen` upward; the flag says whether
`ForwardAt` holds at the vertex of every marked cell in the prefix. -/
theorem table.tally.forward_on_loop_spec {K : Usize} (extent : Array Usize K)
    (marks seen : Slice Bool) (h : Admitted extent marks) :
    table.tally.forward_on_loop extent marks seen true 0#usize ⦃ r =>
      (r = true ↔ ∀ j < seen.val.length, seen.val[j]! = true →
        ForwardAt (denote extent marks) (digitsOf extent j)) ⦄ := by
  unfold table.tally.forward_on_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => seen.val.length - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ seen.val.length ∧
      (st.1 = true ↔ ∀ j < st.2.val, seen.val[j]! = true →
        ForwardAt (denote extent marks) (digitsOf extent j)))
    (post := fun r => (r = true ↔ ∀ j < seen.val.length, seen.val[j]! = true →
        ForwardAt (denote extent marks) (digitsOf extent j)))
    (body := fun (holds1, c1) => table.tally.forward_on_loop.body extent marks seen holds1 c1)
    (x := (true, 0#usize))
  · rintro ⟨holds, c⟩ ⟨hc, hw⟩
    simp only at hc hw
    unfold table.tally.forward_on_loop.body
    dsimp only
    by_cases hcl : c < seen.len
    · rw [if_pos hcl]
      have hcl' : c.val < seen.val.length := (lt_len_iff seen c).mp hcl
      by_cases hh : holds = true
      · rw [if_pos hh]
        have hpre := hw.mp hh
        step as ⟨b, hb⟩
        have hb' : b = seen.val[c.val]! := by rw [hb, getElem!_pos seen.val c.val hcl']
        apply WP.spec_bind (Pₘ := fun holds1 => (holds1 = true ↔ (b = true →
          ForwardAt (denote extent marks) (digitsOf extent c.val))))
        · by_cases hbt : b = true
          · rw [if_pos hbt]
            step as ⟨v, hv1, hv2⟩
            apply WP.spec_bind (table.tally.forward_at_spec extent marks v h)
            intro b1 hb1
            rw [hv1] at hb1
            cases b1
            · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
              exact fun hf => absurd (hb1.mpr (hf hbt)) (by simp)
            · simp only [↓reduceIte, WP.spec_ok, true_iff]
              exact fun _ => hb1.mp rfl
          · rw [if_neg hbt]
            simp only [WP.spec_ok, true_iff]
            exact fun h' => absurd h' hbt
        · intro holds1 hh1
          step as ⟨c1, hc1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hh1, hb']
          constructor
          · intro hnew j hj hsj
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < c.val + 1 by omega) with hj' | rfl
            · exact hpre j hj' hsj
            · exact hnew hsj
          · intro hall
            exact hall c.val (by omega)
      · rw [if_neg hh]
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hall
        exact hh (hw.mpr fun j hj => hall j (by omega))
    · rw [if_neg hcl]
      have hcl' : c.val = seen.val.length := by
        have : ¬ c.val < seen.val.length := fun h' => hcl ((lt_len_iff seen c).mpr h')
        omega
      simp only [WP.spec_ok]
      rw [hw, hcl']
  · refine ⟨by simp, ?_⟩
    simp

/-- On admitted inputs, `forward_on seen` decides whether `ForwardAt` holds at the vertex of
every cell that `seen` marks. For any `seen`. -/
@[step]
theorem table.tally.forward_on_spec {K : Usize} (extent : Array Usize K)
    (marks seen : Slice Bool) (h : Admitted extent marks) :
    table.tally.forward_on extent marks seen ⦃ r =>
      (r = true ↔ ∀ j < seen.val.length, seen.val[j]! = true →
        ForwardAt (denote extent marks) (digitsOf extent j)) ⦄ := by
  unfold table.tally.forward_on
  exact table.tally.forward_on_loop_spec extent marks seen h

/-! ## `forward` -/

/-- `seen` is the reach table of the denoted system: `size` cells, true exactly at the cells
of the reached vectors of the box. -/
def IsReachTable {K : Usize} (extent : Array Usize K) (marks seen : Slice Bool) : Prop :=
  seen.val.length = size extent ∧ ∀ x : Fin K.val → ℕ, InBox extent x →
    (seen.val[pos extent x]! = true ↔ Reached (denote extent marks) x)

/-- `forward` is total. On `Ok b`: admitted inputs, a scratch buffer of `size` cells, the
output buffer is the reach table, and `b` decides the forward cube axiom. On `Err`: the
buffer unchanged, and the inputs are not admitted or the buffer has the wrong length. -/
@[step]
theorem table.tally.forward_spec {K : Usize} (extent : Array Usize K)
    (marks scratch : Slice Bool) :
    table.tally.forward extent marks scratch ⦃ p => match p.1 with
      | .Ok b => Admitted extent marks ∧ scratch.val.length = size extent ∧
          IsReachTable extent marks p.2 ∧ (b = true ↔ ForwardCube (denote extent marks))
      | .Err _ => p.2 = scratch ∧
          (¬ Admitted extent marks ∨ scratch.val.length ≠ size extent) ⦄ := by
  unfold table.tally.forward
  apply WP.spec_bind (table.reach.reach_table_spec extent marks scratch)
  rintro ⟨r, scratch1⟩ hrp
  rcases r with ⟨⟩ | e <;> simp only at hrp
  · obtain ⟨hadm, hl, hl1, hw⟩ := hrp
    step
    simp only [p_post]
    apply WP.spec_bind (table.tally.forward_on_spec extent marks scratch1 hadm)
    intro b hb
    simp only [WP.spec_ok]
    exact ⟨hadm, hl, ⟨hl1, hw⟩, hb.trans (forall_cell_iff extent marks scratch1 hl1 hw)⟩
  · obtain ⟨rfl, hrp⟩ := hrp
    step*

/-! ## `forward_table` -/

open core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible in
/-- `forward_table` is total. On `Ok true`: admitted inputs, an output of `size` cells, the
scratch buffer is the reach table, the forward cube axiom holds, and the output holds the
count recursion at every vector of the box. On `Ok false`: the same inputs, the output
unchanged, and the axiom fails. On `Err`: `admit` refused (both buffers unchanged), or the
output has the wrong length (`Length`, both unchanged), or the scratch buffer has the wrong
length (both unchanged), or the axiom holds and the recursion overflowed `i64` (`Overflow`,
with `Refused`). -/
@[step]
theorem table.tally.forward_table_spec {K : Usize} (extent : Array Usize K)
    (marks scratch : Slice Bool) (out : Slice I64) :
    table.tally.forward_table extent marks scratch out ⦃ p => match p.1 with
      | .Ok true => Admitted extent marks ∧ out.val.length = size extent ∧
          IsReachTable extent marks p.2.1 ∧ ForwardCube (denote extent marks) ∧
          p.2.2.val.length = size extent ∧ TableBelow extent marks p.2.2 (size extent)
      | .Ok false => Admitted extent marks ∧ out.val.length = size extent ∧
          IsReachTable extent marks p.2.1 ∧ p.2.2 = out ∧ ¬ ForwardCube (denote extent marks)
      | .Err e => (¬ Admitted extent marks ∧ p.2.1 = scratch ∧ p.2.2 = out ∧
            ((16 < K.val ∧ e = .Axes) ∨
            (K.val ≤ 16 ∧ Usize.max < size extent ∧ e = .Size) ∨
            (K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ marks.val.length ≠ size extent ∧
              e = .Length))) ∨
          (Admitted extent marks ∧ out.val.length ≠ size extent ∧ e = .Length ∧
            p.2.1 = scratch ∧ p.2.2 = out) ∨
          (Admitted extent marks ∧ out.val.length = size extent ∧
            scratch.val.length ≠ size extent ∧ p.2.1 = scratch ∧ p.2.2 = out) ∨
          (Admitted extent marks ∧ out.val.length = size extent ∧
            IsReachTable extent marks p.2.1 ∧ ForwardCube (denote extent marks) ∧
            e = .Overflow ∧ p.2.2.val.length = size extent ∧
            Refused extent marks out p.2.2) ⦄ := by
  unfold table.tally.forward_table
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step
    simp only [cf_post]
    by_cases hlen : out.val.length = size extent
    · have hb : (out.len != n) = false := by
        rw [bne_eq_false_iff_eq, UScalar.eq_equiv, Slice.len_val]
        exact hlen.trans hn.symm
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      apply WP.spec_bind (table.tally.forward_spec extent marks scratch)
      rintro ⟨r1, scratch1⟩ hr1
      rcases r1 with b1 | e1 <;> simp only at hr1
      · obtain ⟨_, _, hreach, hfwd⟩ := hr1
        step as ⟨cf1, hcf1⟩
        simp only [hcf1]
        cases b1
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨hadm, hlen, hreach, trivial, fun h => Bool.false_ne_true (hfwd.mpr h)⟩
        · simp only [↓reduceIte]
          have hcube := hfwd.mp rfl
          apply WP.spec_bind (table.euler_table_spec extent marks out)
          rintro ⟨r2, out1⟩ r2_post
          rcases r2 with u | e3 <;> simp only at r2_post
          · step as ⟨cf2, hcf2⟩
            simp only [hcf2, WP.spec_ok]
            obtain ⟨_, _, hl1, htab⟩ := r2_post
            exact ⟨hadm, hlen, hreach, hcube, hl1, htab⟩
          · step as ⟨cf2, hcf2⟩
            simp only [hcf2]
            apply WP.spec_bind
              (from_residual_Err.spec
                Bool (core.convert.FromSame KernelError) e3 e3 rfl)
            intro r4 hr4
            simp only [hr4, WP.spec_ok]
            rcases r2_post with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, he, hl1, href⟩
            · exact absurd hadm h
            · exact absurd hlen h
            · exact Or.inr (Or.inr (Or.inr ⟨hadm, hlen, hreach, hcube, he, hl1, href⟩))
      · obtain ⟨rfl, hr1⟩ := hr1
        step as ⟨cf1, hcf1⟩
        simp only [hcf1]
        apply WP.spec_bind
          (from_residual_Err.spec
            Bool (core.convert.FromSame KernelError) e1 e1 rfl)
        intro r4 hr4
        simp only [hr4, WP.spec_ok]
        rcases hr1 with h | h
        · exact absurd hadm h
        · exact Or.inr (Or.inr (Or.inl ⟨hadm, hlen, h, trivial, trivial⟩))
    · have hb : (out.len != n) = true := by
        rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val]
        exact fun h => hlen (h.trans hn)
      simp only [hb, ↓reduceIte, WP.spec_ok]
      exact Or.inr (Or.inl ⟨hadm, hlen, trivial, trivial, trivial⟩)
  · step*

/-! ## The forward certificate against the denoted system -/

/-- `forward` decides the forward cube axiom of the denoted system. -/
theorem forward_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (b : Bool)
    (h : table.tally.forward extent marks scratch =
      ok (core.result.Result.Ok b, scratch')) :
    b = true ↔ ForwardCube (denote extent marks) :=
  (post_of_ok (table.tally.forward_spec extent marks scratch) h).2.2.2

/-- A refusal leaves the scratch buffer as it was. -/
theorem forward_err {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (e : table.KernelError)
    (h : table.tally.forward extent marks scratch =
      ok (core.result.Result.Err e, scratch')) :
    scratch' = scratch :=
  (post_of_ok (table.tally.forward_spec extent marks scratch) h).1

/-- Admitted inputs with a scratch buffer of the right length get a verdict. -/
theorem forward_ok {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch : Slice Bool) (ha : Admitted extent marks)
    (hl : scratch.val.length = size extent) :
    ∃ b scratch', table.tally.forward extent marks scratch =
      ok (core.result.Result.Ok b, scratch') := by
  obtain ⟨⟨r, scratch'⟩, h⟩ := ok_of_spec (table.tally.forward_spec extent marks scratch)
  have hs := post_of_ok (table.tally.forward_spec extent marks scratch) h
  rcases r with b | e
  · exact ⟨b, scratch', h⟩
  · simp only at hs
    rcases hs.2 with h' | h'
    · exact absurd ha h'
    · exact absurd hl h'

/-- The table filled under the forward cube axiom counts the run classes of the denoted
system at every vector of the box (`I2_of_forward`, `eulerTable_eq_classes`). -/
theorem forward_table_sound {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (out out' : Slice I64)
    (h : table.tally.forward_table extent marks scratch out =
      ok (core.result.Result.Ok true, scratch', out')) :
    out'.val.length = size extent ∧ ∀ t : Fin K.val → ℕ, InBox extent t →
      (out'.val[pos extent t]!).val = (classes (denote extent marks) t : ℤ) := by
  classical
  have hs := post_of_ok (table.tally.forward_table_spec extent marks scratch out) h
  simp only at hs
  obtain ⟨_, _, _, hfwd, hlen', htab⟩ := hs
  refine ⟨hlen', fun t ht => ?_⟩
  have hc := eulerTable_eq_classes (denote extent marks)
    (I2_of_forward (denote extent marks) hfwd)
    (isEulerTable_of_tableBelow extent marks out' htab) t
  simpa only [if_pos ht, cellValue] using hc

/-- The verdict of `forward_table` is the forward cube axiom. -/
theorem forward_table_iff {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (out out' : Slice I64) (b : Bool)
    (h : table.tally.forward_table extent marks scratch out =
      ok (core.result.Result.Ok b, scratch', out')) :
    b = true ↔ ForwardCube (denote extent marks) := by
  have hs := post_of_ok (table.tally.forward_table_spec extent marks scratch out) h
  cases b <;> simp only at hs
  · exact ⟨fun h => absurd h (by simp), fun h => absurd h hs.2.2.2.2⟩
  · exact ⟨fun _ => hs.2.2.2.1, fun _ => rfl⟩

/-- A refusal by the axiom leaves the table buffer as it was. -/
theorem forward_table_false {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch scratch' : Slice Bool) (out out' : Slice I64)
    (h : table.tally.forward_table extent marks scratch out =
      ok (core.result.Result.Ok false, scratch', out')) :
    out' = out := by
  have hs := post_of_ok (table.tally.forward_table_spec extent marks scratch out) h
  simp only at hs
  exact hs.2.2.2.1

/-- No panic and no divergence, on any input. -/
theorem forward_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch : Slice Bool) : ∃ r, table.tally.forward extent marks scratch = ok r :=
  ok_of_spec (table.tally.forward_spec extent marks scratch)

/-- No panic and no divergence, on any input. -/
theorem forward_table_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (scratch : Slice Bool) (out : Slice I64) :
    ∃ r, table.tally.forward_table extent marks scratch out = ok r :=
  ok_of_spec (table.tally.forward_table_spec extent marks scratch out)

end cubical

/-- info: 'cubical.table.tally.lone_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.lone_at_spec

/-- info: 'cubical.table.tally.lone_third_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.lone_third_loop_spec

/-- info: 'cubical.table.tally.lone_third_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.lone_third_spec

/-- info: 'cubical.table.tally.lone_pair_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.lone_pair_loop_spec

/-- info: 'cubical.table.tally.lone_pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.lone_pair_spec

/-- info: 'cubical.table.tally.forward_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.forward_at_loop_spec

/-- info: 'cubical.table.tally.forward_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.forward_at_spec

/-- info: 'cubical.table.tally.forward_on_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.forward_on_loop_spec

/-- info: 'cubical.table.tally.forward_on_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.forward_on_spec

/-- info: 'cubical.table.tally.forward_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.forward_spec

/-- info: 'cubical.table.tally.forward_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.tally.forward_table_spec

/-- info: 'cubical.forward_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_spec

/-- info: 'cubical.forward_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_err

/-- info: 'cubical.forward_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_ok

/-- info: 'cubical.forward_table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_table_sound

/-- info: 'cubical.forward_table_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_table_iff

/-- info: 'cubical.forward_table_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_table_false

/-- info: 'cubical.forward_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_total

/-- info: 'cubical.forward_table_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forward_table_total
