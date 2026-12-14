import Cubical.CountCube

/-! # The count recursion at one vector in the extracted kernel

`@[step]` triples for the generated `table.term`, `accumulate`, `narrow`, `euler_sum` (with its
loop), `euler_value` and `euler_at`, against `cellValue extent out x` (the buffer value at the
cell of `x`) and `eulerRec S g t` (the right side of the count recursion at `t` reading the
table `g`; `IsEulerTable S f` is `∀ t, f t = eulerRec S f t`, `isEulerTable_iff`).

* Reindexing (`count.sum_range_axesN`): the masks below `2 ^ n` enumerate the sets of axes once
  each (`count.axesN`, inverse `count.maskOf`). So the loop of `euler_sum` over the masks from
  1 to `2 ^ K - 1` adds up `eulerTerm` over all sets of axes, which is the recursion off the
  origin (`eulerRec_eq_sum`): `eulerTerm` vanishes off the nonempty legal cubes, and the empty
  set is mask 0.
* No overflow in `i128`: after the masks below `a` the accumulator lies within `a * 2 ^ 63`,
  and `a ≤ 2 ^ 16`, so `accumulate` never refuses. `term` never refuses either: the bottom of a
  legal cube is legal, so in the box, and the buffer has `size` cells. Only the narrowing to
  `i64` refuses (`Overflow`), exactly when the recursion does not fit `i64`.
* `eulerRec_congr`: the recursion at `t` reads the table only at legal vectors of smaller cell;
  `table.euler_at_below_spec` restates `euler_at` for a buffer holding `g` below `t`.

No input reaches a `fail` branch: `a + 1` is taken under `a < 2 ^ K`, the read in `term` under
`c < out.len`, and the casts cannot fail. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

namespace count

/-! ## Masks as natural numbers -/

/-- The axes of a natural mask (`axes K a` is `axesN K.val a.val`). -/
def axesN (n c : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => c.testBit i.val

theorem axes_eq_axesN (K : Usize) (a : U32) : axes K a = axesN K.val a.val := rfl

/-- The mask of a set of axes. -/
def maskOf {n : ℕ} (A : Finset (Fin n)) : ℕ := ∑ i ∈ A, 2 ^ i.val

theorem maskOf_eq_map {n : ℕ} (A : Finset (Fin n)) :
    maskOf A = ∑ k ∈ A.map Fin.valEmbedding, 2 ^ k := by
  rw [maskOf, Finset.sum_map]
  rfl

theorem testBit_maskOf {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (maskOf A).testBit j = true ↔ j ∈ A.map Fin.valEmbedding := by
  rw [maskOf_eq_map, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow]

theorem maskOf_lt {n : ℕ} (A : Finset (Fin n)) : maskOf A < 2 ^ n := by
  rw [maskOf_eq_map]
  apply Nat.geomSum_lt (le_refl 2)
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
  exact i.isLt

theorem axesN_maskOf {n : ℕ} (A : Finset (Fin n)) : axesN n (maskOf A) = A := by
  ext i
  simp only [axesN, Finset.mem_filter, Finset.mem_univ, true_and, testBit_maskOf,
    Finset.mem_map, Fin.valEmbedding_apply, Fin.val_inj, exists_eq_right]

theorem maskOf_axesN {n c : ℕ} (hc : c < 2 ^ n) : maskOf (axesN n c) = c := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_maskOf]
  simp only [axesN, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    exact ⟨⟨j, lt_two_pow_iff_testBit.mp hc j hj⟩, hj, rfl⟩

/-- The masks below `2 ^ n` enumerate the sets of axes, once each: a sum over the sets is the
sum over the masks. -/
theorem sum_range_axesN {M : Type*} [AddCommMonoid M] (n : ℕ) (g : Finset (Fin n) → M) :
    ∑ c ∈ Finset.range (2 ^ n), g (axesN n c) = ∑ A : Finset (Fin n), g A := by
  apply Finset.sum_nbij' (axesN n) maskOf
  · intro c _
    exact Finset.mem_univ _
  · intro A _
    exact Finset.mem_range.mpr (maskOf_lt A)
  · intro c hc
    exact maskOf_axesN (Finset.mem_range.mp hc)
  · intro A _
    exact axesN_maskOf A
  · intro c _
    rfl

theorem axesN_zero (n : ℕ) : axesN n 0 = ∅ := by
  ext i
  simp [axesN]

/-- A nonzero mask below `2 ^ K` names some axis. -/
theorem axes_nonempty {K : Usize} {a : U32} (ha : a.val < 2 ^ K.val) (h0 : a.val ≠ 0) :
    (axes K a).Nonempty := by
  rw [← Finset.card_pos, card_axes ha]
  exact ones_pos h0

end count

/-! ## The recursion -/

/-- The value in the buffer cell of `x`. -/
def cellValue {K : Usize} (extent : Array Usize K) (out : Slice I64) (x : Fin K.val → ℕ) :
    ℤ :=
  (out.val[pos extent x]!).val

open Classical in
/-- One term of the count recursion at `t`, reading the table `g`: the signed value at the
bottom of a nonempty legal cube, zero for any other set of axes. -/
noncomputable def eulerTerm {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) (g : (Θ → ℕ) → ℤ)
    (t : Θ → ℕ) (A : Finset Θ) : ℤ :=
  if A.Nonempty ∧ Cube S t A then (-1) ^ (A.card + 1) * g (down t A) else 0

open Classical in
/-- The right side of the count recursion at `t`, reading the table `g`: at the origin one
if it is legal and zero if not, elsewhere the alternating sum over the nonempty legal cubes
below `t`. `IsEulerTable S f` is `∀ t, f t = eulerRec S f t` (`isEulerTable_iff`). -/
noncomputable def eulerRec {Θ : Type*} [DecidableEq Θ] [Fintype Θ] (S : VSys Θ)
    (g : (Θ → ℕ) → ℤ) (t : Θ → ℕ) : ℤ :=
  if t = (fun _ => 0) then (if S.legal (fun _ => 0) then 1 else 0) else
    ∑ A ∈ (Finset.univ : Finset (Finset Θ)).filter fun A => A.Nonempty ∧ Cube S t A,
      (-1) ^ (A.card + 1) * g (down t A)

theorem isEulerTable_iff {Θ : Type*} [DecidableEq Θ] [Fintype Θ] (S : VSys Θ)
    (f : (Θ → ℕ) → ℤ) : IsEulerTable S f ↔ ∀ t, f t = eulerRec S f t := by
  unfold IsEulerTable eulerRec
  constructor
  · rintro ⟨h0, h⟩ t
    by_cases ht : t = fun _ => 0
    · rw [if_pos ht, ht, h0]
    · rw [if_neg ht]
      exact h t ht
  · intro h
    refine ⟨?_, fun t ht => ?_⟩
    · rw [h, if_pos rfl]
    · rw [h, if_neg ht]

/-- Away from the origin the recursion is the sum of its terms over all sets of axes. -/
theorem eulerRec_eq_sum {Θ : Type*} [DecidableEq Θ] [Fintype Θ] (S : VSys Θ)
    (g : (Θ → ℕ) → ℤ) {t : Θ → ℕ} (ht : t ≠ fun _ => 0) :
    eulerRec S g t = ∑ A : Finset Θ, eulerTerm S g t A := by
  classical
  unfold eulerRec eulerTerm
  rw [if_neg ht, Finset.sum_filter]

/-- The recursion at `t` reads the table only at legal vectors of smaller cell below `t`. -/
theorem eulerRec_congr {K : Usize} (extent : Array Usize K) (S : VSys (Fin K.val))
    (hS : ∀ x, S.legal x → InBox extent x) {g h : (Fin K.val → ℕ) → ℤ}
    (t : Fin K.val → ℕ)
    (hgh : ∀ x, InBox extent x → pos extent x < pos extent t → g x = h x) :
    eulerRec S g t = eulerRec S h t := by
  unfold eulerRec
  by_cases ht : t = fun _ => 0
  · simp only [if_pos ht]
  · simp only [if_neg ht]
    apply Finset.sum_congr rfl
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    obtain ⟨hne, hpos, hleg⟩ := hA
    rw [hgh _ (hS _ (hleg A (Finset.Subset.refl A))) (pos_down_lt extent hpos hne)]

/-! ## `term`, `accumulate`, `narrow` -/

/-- `term t a` reads the buffer at `t - 1(a)`: `some` only when `a` names only axes below
`K`, `t` is positive on them, and the cell of `t - 1(a)` lies in the buffer; `none` only if
one of these fails or `t - 1(a)` is not in a box that fits `usize`. -/
@[step]
theorem table.term_spec {K : Usize} (extent : Array Usize K) (out : Slice I64)
    (t : Array Usize K) (a : U32) :
    table.term extent out t a ⦃ o => match o with
      | some v => a.val < 2 ^ K.val ∧ (∀ i ∈ axes K a, 0 < vert t i) ∧
          pos extent (down (vert t) (axes K a)) < out.val.length ∧
          v = out.val[pos extent (down (vert t) (axes K a))]!
      | none => ¬ (a.val < 2 ^ K.val ∧ (∀ i ∈ axes K a, 0 < vert t i) ∧
          InBox extent (down (vert t) (axes K a)) ∧ size extent ≤ Usize.max ∧
          pos extent (down (vert t) (axes K a)) < out.val.length) ⦄ := by
  unfold table.term
  step as ⟨o, ho⟩
  rcases o with _ | d <;> simp only at ho ⊢
  · simp only [WP.spec_ok]
    exact fun ⟨h1, h2, _⟩ => ho ⟨h1, h2⟩
  · obtain ⟨h1, h2, hd⟩ := ho
    step as ⟨o1, ho1⟩
    rw [hd] at ho1
    rcases o1 with _ | c <;> simp only at ho1 ⊢
    · simp only [WP.spec_ok]
      exact fun ⟨_, _, hin, hsz, _⟩ => ho1 ⟨hin, hsz⟩
    · split_ifs with hc
      · have hc' : c.val < out.val.length := by scalar_tac
        step as ⟨v, hv⟩
        refine ⟨h1, h2, ho1 ▸ hc', ?_⟩
        rw [hv, ← ho1, getElem!_pos out.val c.val hc']
      · simp only [WP.spec_ok]
        rintro ⟨_, _, _, _, hlt⟩
        apply hc
        scalar_tac

/-- `accumulate sum value plus` is `sum + value` or `sum - value`, `none` exactly when that
leaves `i128`. -/
@[step]
theorem table.accumulate_spec (sum : I128) (value : I64) (plus : Bool) :
    table.accumulate sum value plus ⦃ o => match o with
      | some s => s.val = sum.val + (if plus then value.val else -value.val)
      | none => ¬ (I128.min ≤ sum.val + (if plus then value.val else -value.val) ∧
          sum.val + (if plus then value.val else -value.val) ≤ I128.max) ⦄ := by
  unfold table.accumulate
  step* +splitIte
  · have hi : i.val = value.val := by rw [i_post]; simp
    have hspec := I128.checked_add_bv_spec sum i
    have e : I128.checked_add sum i = core.num.checked_add_IScalar sum i := rfl
    rw [e]
    rcases hs : core.num.checked_add_IScalar sum i with _ | s <;> rw [hs] at hspec <;>
      simp only [hi] at hspec ⊢
    · exact hspec
    · exact hspec.2.2.1
  · have hi : i.val = value.val := by rw [i_post]; simp
    have hspec := I128.checked_sub_bv_spec sum i
    have e : I128.checked_sub sum i = core.num.checked_sub_IScalar sum i := rfl
    rw [e]
    rcases hs : core.num.checked_sub_IScalar sum i with _ | s <;> rw [hs] at hspec <;>
      simp only [hi, ← sub_eq_add_neg] at hspec ⊢
    · exact hspec
    · exact hspec.2.2.1

/-- `narrow sum` is `sum` as an `i64`, refused as `Overflow` exactly when it does not fit. -/
@[step]
theorem table.narrow_spec (sum : I128) :
    table.narrow sum ⦃ r => match r with
      | .Ok v => v.val = sum.val
      | .Err e => e = .Overflow ∧ ¬ (I64.min ≤ sum.val ∧ sum.val ≤ I64.max) ⦄ := by
  unfold table.narrow
  step* +splitIte
  · have : i.val = I64.min := by rw [i_post]; simp [core.num.I64.MIN, I64.rMin, I64.min_eq]
    scalar_tac
  · have : i1.val = I64.max := by rw [i1_post]; simp [core.num.I64.MAX, I64.rMax, I64.max_eq]
    scalar_tac
  · have h1 : i.val = I64.min := by rw [i_post]; simp [core.num.I64.MIN, I64.rMin, I64.min_eq]
    have h2 : i1.val = I64.max := by rw [i1_post]; simp [core.num.I64.MAX, I64.rMax, I64.max_eq]
    have h3 : I64.min ≤ sum.val := by scalar_tac
    have h4 : sum.val ≤ I64.max := by scalar_tac
    rw [i2_post]
    apply IScalar.val_mod_pow_inBounds <;> scalar_tac

/-! ## `euler_sum` -/

theorem count.eulerTerm_empty {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) (g : (Θ → ℕ) → ℤ)
    (t : Θ → ℕ) : eulerTerm S g t ∅ = 0 := by
  unfold eulerTerm
  rw [if_neg (fun h => Finset.not_nonempty_empty h.1)]

/-- The sign of a cube of `n` axes, as `accumulate` applies it. -/
theorem count.neg_one_pow_succ_mul (n : ℕ) (x : ℤ) :
    (-1) ^ (n + 1) * x = if Odd n then x else -x := by
  by_cases hn : Odd n
  · rw [if_pos hn, (Odd.add_one hn).neg_one_pow, one_mul]
  · rw [if_neg hn, (Nat.not_odd_iff_even.mp hn).add_one.neg_one_pow, neg_one_mul]

/-- The loop of `euler_sum` over the masks `a` from 1 up: the accumulator holds the terms of
the recursion at the masks below `a`, and stays within `a * 2 ^ 63`, so neither `term` nor
`accumulate` refuses. Precondition: `Admitted` and a buffer of `size` cells, which both
callers check. -/
@[local step]
theorem table.euler_sum_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (t : Array Usize K) (top : U32) (h : Admitted extent marks)
    (hlen : out.val.length = size extent) (htop : top.val = 2 ^ K.val) :
    table.euler_sum_loop extent marks out t top 0#i128 .Overflow false 1#u32 ⦃ r =>
      r.2.2 = false ∧ r.1.val = ∑ c ∈ Finset.range (2 ^ K.val),
        eulerTerm (denote extent marks) (cellValue extent out) (vert t)
          (count.axesN K.val c) ⦄ := by
  have hK16 : 2 ^ K.val ≤ 65536 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h.1
    simpa using this
  have htop1 : 1 ≤ top.val := by rw [htop]; exact Nat.one_le_two_pow
  unfold table.euler_sum_loop
  apply loop.spec_decr_nat
    (measure := fun (st : I128 × table.KernelError × Bool × U32) => top.val - st.2.2.2.val)
    (inv := fun (st : I128 × table.KernelError × Bool × U32) =>
      1 ≤ st.2.2.2.val ∧ st.2.2.2.val ≤ top.val ∧ st.2.2.1 = false ∧
      st.1.val = ∑ c ∈ Finset.range st.2.2.2.val,
        eulerTerm (denote extent marks) (cellValue extent out) (vert t) (count.axesN K.val c) ∧
      -((st.2.2.2.val : ℤ) * 9223372036854775808) ≤ st.1.val ∧
      st.1.val ≤ (st.2.2.2.val : ℤ) * 9223372036854775808)
    (post := fun (r : I128 × table.KernelError × Bool) =>
      r.2.2 = false ∧ r.1.val = ∑ c ∈ Finset.range (2 ^ K.val),
        eulerTerm (denote extent marks) (cellValue extent out) (vert t) (count.axesN K.val c))
    (body := fun (sum1, fault1, stop1, a1) =>
      table.euler_sum_loop.body extent marks out t top sum1 fault1 stop1 a1)
    (x := (0#i128, .Overflow, false, 1#u32))
  · rintro ⟨sum, fault, stop, a⟩ ⟨ha1, hat, hstop, hsum, hlo, hhi⟩
    simp only at ha1 hat hstop hsum hlo hhi
    unfold table.euler_sum_loop.body
    step* +splitIte
    have hak : a.val < 2 ^ K.val := by scalar_tac
    have hsucc : ∑ c ∈ Finset.range (a.val + 1), eulerTerm (denote extent marks)
        (cellValue extent out) (vert t) (count.axesN K.val c) =
        sum.val + eulerTerm (denote extent marks) (cellValue extent out) (vert t) (axes K a) := by
      rw [Finset.sum_range_succ, hsum]
      rfl
    by_cases hb : b = true
    · have hcube := (b_post.mp hb).2
      have hne : (axes K a).Nonempty := count.axes_nonempty hak (by omega)
      have hleg : (denote extent marks).legal (down (vert t) (axes K a)) :=
        hcube.2 _ (Finset.Subset.refl _)
      have hin : InBox extent (down (vert t) (axes K a)) := hleg.1
      have hplt : pos extent (down (vert t) (axes K a)) < out.val.length := by
        rw [hlen]
        exact pos_lt_size hin
      simp only [hb, ↓reduceIte]
      step*
      rcases x with _ | v <;> simp only at x_post ⊢
      · exact absurd ⟨hak, hcube.1, hin, h.2.1, hplt⟩ x_post
      · obtain ⟨_, _, _, hv⟩ := x_post
        have hterm : eulerTerm (denote extent marks) (cellValue extent out) (vert t) (axes K a) =
            if Odd (ones a.val) then v.val else -v.val := by
          unfold eulerTerm
          rw [if_pos ⟨hne, hcube⟩, card_axes hak, count.neg_one_pow_succ_mul, cellValue, ← hv]
        have hvb : -(9223372036854775808 : ℤ) ≤ v.val ∧ v.val ≤ 9223372036854775807 := by
          scalar_tac
        have hT : -(9223372036854775808 : ℤ) ≤
            eulerTerm (denote extent marks) (cellValue extent out) (vert t) (axes K a) ∧
            eulerTerm (denote extent marks) (cellValue extent out) (vert t) (axes K a) ≤
              9223372036854775808 := by
          rw [hterm]
          split <;> omega
        step as ⟨b1, hb1⟩
        have hx : (if b1 = true then v.val else -v.val) =
            eulerTerm (denote extent marks) (cellValue extent out) (vert t) (axes K a) := by
          rw [hterm]
          by_cases hb1' : b1 = true
          · rw [if_pos hb1', if_pos (hb1.mp hb1')]
          · rw [if_neg hb1', if_neg (fun h => hb1' (hb1.mpr h))]
        step as ⟨o1, ho1⟩
        have ha16 : a.val < 65536 := by omega
        rcases o1 with _ | next <;> simp only [hx] at ho1 ⊢
        · exfalso
          apply ho1
          rw [I128.min_eq, I128.max_eq]
          constructor <;> omega
        · step*
          refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
          · rw [a1_post, hsucc, ho1]
          · rw [a1_post, ho1]
            push_cast
            omega
          · rw [a1_post, ho1]
            push_cast
            omega
    · have hbf : b = false := by simpa using hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      step*
      have hterm :
          eulerTerm (denote extent marks) (cellValue extent out) (vert t) (axes K a) = 0 := by
        unfold eulerTerm
        rw [if_neg]
        rintro ⟨_, hc⟩
        exact hb (b_post.mpr ⟨hak, hc⟩)
      refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
      · rw [a1_post, hsucc, hterm, add_zero]
      · rw [a1_post]
        push_cast
        omega
      · rw [a1_post]
        push_cast
        omega
  · refine ⟨by simp, by simpa using htop1, rfl, ?_, by simp, by simp⟩
    simp [count.axesN_zero, count.eulerTerm_empty]

/-- `euler_sum t` is the alternating sum over the nonempty legal cubes below `t` of the
buffer values at their bottoms, refused as `Overflow` exactly when it does not fit `i64`.
Precondition: `Admitted` and a buffer of `size` cells, which both callers check. -/
@[step]
theorem table.euler_sum_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (t : Array Usize K) (h : Admitted extent marks)
    (hlen : out.val.length = size extent) :
    table.euler_sum extent marks out t ⦃ r => match r with
      | .Ok v => v.val = ∑ A : Finset (Fin K.val),
          eulerTerm (denote extent marks) (cellValue extent out) (vert t) A
      | .Err e => e = .Overflow ∧ ¬ (I64.min ≤ ∑ A : Finset (Fin K.val),
          eulerTerm (denote extent marks) (cellValue extent out) (vert t) A ∧
          ∑ A : Finset (Fin K.val),
            eulerTerm (denote extent marks) (cellValue extent out) (vert t) A ≤ I64.max) ⦄ := by
  unfold table.euler_sum
  step as ⟨top, htop⟩
  have htop' : top.val = 2 ^ K.val := by rw [htop, if_pos h.1]
  apply WP.spec_bind (table.euler_sum_loop_spec extent marks out t top h hlen htop')
  rintro ⟨sum, fault, stop⟩ ⟨hstop, hsum⟩
  simp only at hstop hsum ⊢
  rw [count.sum_range_axesN] at hsum
  simp only [hstop]
  apply WP.spec_mono (table.narrow_spec sum)
  rintro (v | e) hr <;> simp only at hr ⊢
  · rw [hr, hsum]
  · rw [← hsum]
    exact hr

/-- `euler_value t` is the count recursion at `t` read from the buffer: at the origin one if
it is legal and zero if not, elsewhere the alternating sum, refused as `Overflow` exactly when
it does not fit `i64`. Precondition: `Admitted` and a buffer of `size` cells, which both
callers check. -/
@[step]
theorem table.euler_value_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (t : Array Usize K) (h : Admitted extent marks)
    (hlen : out.val.length = size extent) :
    table.euler_value extent marks out t ⦃ r => match r with
      | .Ok v => v.val = eulerRec (denote extent marks) (cellValue extent out) (vert t)
      | .Err e => e = .Overflow ∧
          ¬ (I64.min ≤ eulerRec (denote extent marks) (cellValue extent out) (vert t) ∧
            eulerRec (denote extent marks) (cellValue extent out) (vert t) ≤ I64.max) ⦄ := by
  unfold table.euler_value
  step as ⟨b, hb⟩
  by_cases hb' : b = true
  · have h0 := hb.mp hb'
    simp only [hb', ↓reduceIte]
    step as ⟨b1, hb1⟩
    rw [h0] at hb1
    unfold eulerRec
    rw [if_pos h0]
    by_cases hl : b1 = true
    · simp only [hl, ↓reduceIte, WP.spec_ok]
      rw [if_pos (hb1.mp hl)]
      simp
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rw [if_neg (fun h => hl (hb1.mpr h))]
      simp
  · have h0 : vert t ≠ fun _ => 0 := fun h => hb' (hb.mpr h)
    have hbf : b = false := by simpa using hb'
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [eulerRec_eq_sum _ _ h0]
    exact table.euler_sum_spec extent marks out t h hlen

/-- `euler_at t` answers on admitted inputs with a buffer of `size` cells, with the count
recursion at `t` read from the buffer, or `Overflow` exactly when that does not fit `i64`;
otherwise the first failed check. -/
@[step]
theorem table.euler_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (t : Array Usize K) :
    table.euler_at extent marks out t ⦃ r => match r with
      | .Ok v => Admitted extent marks ∧ out.val.length = size extent ∧
          v.val = eulerRec (denote extent marks) (cellValue extent out) (vert t)
      | .Err e => ¬ Admitted extent marks ∨
          (Admitted extent marks ∧ out.val.length ≠ size extent ∧ e = .Length) ∨
          (Admitted extent marks ∧ out.val.length = size extent ∧ e = .Overflow ∧
            ¬ (I64.min ≤ eulerRec (denote extent marks) (cellValue extent out) (vert t) ∧
              eulerRec (denote extent marks) (cellValue extent out) (vert t) ≤ I64.max)) ⦄ := by
  unfold table.euler_at
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step* +splitIte
    have hval : val = n := by
      have h1 : cf = core.ops.control_flow.ControlFlow.Continue val := ‹_›
      rw [cf_post] at h1
      simpa using h1.symm
    have hne : ¬(out.len != val) = true := ‹_›
    have hl : out.val.length = size extent := by
      subst hval
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
      rw [← hn, ← hne, Slice.len_val]
    rcases r with v | e <;> simp only at r_post ⊢
    · exact ⟨hadm, hl, r_post⟩
    · exact Or.inr (Or.inr ⟨hadm, hl, r_post⟩)
  · step*

/-- `euler_at t` on a buffer whose cells below that of `t` hold the values `g` (at the vectors
of the box): the count recursion at `t` reading `g`, or `Overflow` exactly when that does not
fit `i64`; otherwise the first failed check. -/
theorem table.euler_at_below_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (t : Array Usize K) (g : (Fin K.val → ℕ) → ℤ)
    (hg : ∀ x, InBox extent x → pos extent x < pos extent (vert t) →
      cellValue extent out x = g x) :
    table.euler_at extent marks out t ⦃ r => match r with
      | .Ok v => Admitted extent marks ∧ out.val.length = size extent ∧
          v.val = eulerRec (denote extent marks) g (vert t)
      | .Err e => ¬ Admitted extent marks ∨
          (Admitted extent marks ∧ out.val.length ≠ size extent ∧ e = .Length) ∨
          (Admitted extent marks ∧ out.val.length = size extent ∧ e = .Overflow ∧
            ¬ (I64.min ≤ eulerRec (denote extent marks) g (vert t) ∧
              eulerRec (denote extent marks) g (vert t) ≤ I64.max)) ⦄ := by
  rw [← eulerRec_congr extent (denote extent marks) (fun _ hx => hx.1) (vert t) hg]
  exact table.euler_at_spec extent marks out t

end cubical

/-- info: 'cubical.count.axes_eq_axesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.axes_eq_axesN

/-- info: 'cubical.count.maskOf_eq_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.maskOf_eq_map

/-- info: 'cubical.count.testBit_maskOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.testBit_maskOf

/-- info: 'cubical.count.maskOf_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.maskOf_lt

/-- info: 'cubical.count.axesN_maskOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.axesN_maskOf

/-- info: 'cubical.count.maskOf_axesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.maskOf_axesN

/-- info: 'cubical.count.sum_range_axesN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.sum_range_axesN

/-- info: 'cubical.count.axesN_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.axesN_zero

/-- info: 'cubical.count.axes_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.axes_nonempty

/-- info: 'cubical.isEulerTable_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.isEulerTable_iff

/-- info: 'cubical.eulerRec_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eulerRec_eq_sum

/-- info: 'cubical.eulerRec_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.eulerRec_congr

/-- info: 'cubical.table.term_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.term_spec

/-- info: 'cubical.table.accumulate_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.accumulate_spec

/-- info: 'cubical.table.narrow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.narrow_spec

/-- info: 'cubical.count.eulerTerm_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.eulerTerm_empty

/-- info: 'cubical.count.neg_one_pow_succ_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.neg_one_pow_succ_mul

/-- info: 'cubical.table.euler_sum_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_sum_loop_spec

/-- info: 'cubical.table.euler_sum_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_sum_spec

/-- info: 'cubical.table.euler_value_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_value_spec

/-- info: 'cubical.table.euler_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_at_spec

/-- info: 'cubical.table.euler_at_below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_at_below_spec
