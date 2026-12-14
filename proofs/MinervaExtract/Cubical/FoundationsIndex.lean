import Cubical.FoundationsPure

/-! # Foundations of the cube kernel: cells, indices, digits, legality

`@[step]` triples for `table.cells`, `admit`, `inside`, `place`, `offset`, `index`,
`digits`, `decode`, `legal_at`, `legal`, and `legal_spec`. Every triple is total on every input except `legal_at_spec`, which assumes
`Admitted extent marks` (every caller has passed `admit`). -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## Arrays as coordinates -/

theorem max_axes_val : table.MAX_AXES.val = 16 := by
  unfold table.MAX_AXES
  rfl

theorem getElem_coord {K : Usize} (v : Array Usize K) (j : ℕ) (hj : j < v.val.length) :
    (v.val[j]'hj).val = coord v j := by
  unfold coord
  rw [getElem!_pos v.val j hj]

theorem coord_le_max {K : Usize} (v : Array Usize K) (j : ℕ) : coord v j ≤ Usize.max := by
  unfold coord
  scalar_tac

theorem coord_set {K : Usize} (v : Array Usize K) (i x : Usize) (j : ℕ) (hj : j < K.val) :
    coord (v.set i x) j = if i.val = j then x.val else coord v j := by
  have hl : j < (v.set i x).val.length := by simp [hj]
  have hl' : j < v.val.length := by simp [hj]
  unfold coord
  rw [getElem!_pos _ j hl, getElem!_pos v.val j hl']
  simp only [Array.set_val_eq, List.getElem_set]
  split_ifs <;> rfl

theorem radixProd_le_size {K : Usize} (extent : Array Usize K) {n : ℕ} (hn : n ≤ K.val) :
    radixProd (coord extent) n ≤ size extent := by
  rw [size_eq_radixProd]
  exact radixProd_mono _ hn

theorem coord_succ_le_size {K : Usize} (extent : Array Usize K) {j : ℕ} (hj : j < K.val) :
    coord extent j + 1 ≤ size extent :=
  (radix_le_radixProd _ j).trans (radixProd_le_size extent hj)

/-! ## `cells` -/

/-- The loop of `cells`: the running product of the radices, or a flag that the full product
exceeds `usize`. -/
@[local step]
theorem table.cells_loop_spec {K : Usize} (extent : Array Usize K) :
    table.cells_loop extent 1#usize true 0#usize ⦃ r =>
      (r.2 = true → r.1.val = size extent) ∧ (r.2 = false → Usize.max < size extent) ⦄ := by
  unfold table.cells_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Usize × Bool × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Usize × Bool × Usize) => st.2.2.val ≤ K.val ∧
      (st.2.1 = true → st.1.val = radixProd (coord extent) st.2.2.val) ∧
      (st.2.1 = false → Usize.max < size extent))
    (post := fun (r : Usize × Bool) =>
      (r.2 = true → r.1.val = size extent) ∧ (r.2 = false → Usize.max < size extent))
    (body := fun (count1, fits1, i1) => table.cells_loop.body extent count1 fits1 i1)
    (x := (1#usize, true, 0#usize))
  · rintro ⟨count, fits, i⟩ ⟨hi, ht, hf⟩
    simp only at hi ht hf
    unfold table.cells_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      have hc : i1.val = coord extent i.val := by rw [i1_post, getElem_coord]
      have hcount := ht ‹fits = true›
      rcases o with _ | radix <;> simp only at o_post ⊢
      · step*
        refine ⟨by scalar_tac, by simp, fun _ => ?_, by scalar_tac⟩
        have := coord_succ_le_size extent hik
        omega
      · step*
        rcases x with _ | next <;> simp only at x_post ⊢
        · step*
          refine ⟨by scalar_tac, by simp, fun _ => ?_, by scalar_tac⟩
          have h1 : count.val * radix.val = radixProd (coord extent) (i.val + 1) := by
            rw [radixProd_succ, ← hcount, o_post.2.1, hc]
          have := radixProd_le_size extent (n := i.val + 1) (by omega)
          omega
        · step*
          refine ⟨by scalar_tac, fun _ => ?_, by simp, by scalar_tac⟩
          rw [i2_post, radixProd_succ, ← hcount, x_post.2.1, o_post.2.1, hc]
    · have hiK : i.val = K.val := by scalar_tac
      exact ⟨fun h => by rw [ht h, hiK, size_eq_radixProd], hf⟩
  · simp

/-- `cells` returns the number of vertices exactly when there are at most sixteen axes and
the number fits `usize`; otherwise `Axes` (more than sixteen axes) or `Size`. -/
@[step]
theorem table.cells_spec {K : Usize} (extent : Array Usize K) :
    table.cells extent ⦃ r => match r with
      | .Ok n => K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ n.val = size extent
      | .Err e => (16 < K.val ∧ e = .Axes) ∨
          (K.val ≤ 16 ∧ Usize.max < size extent ∧ e = .Size) ⦄ := by
  unfold table.cells
  have hmax := max_axes_val
  step* +splitIte

/-! ## `admit` -/

/-- `admit` returns the number of vertices exactly on admitted inputs; otherwise the first
failed check: `Axes`, `Size`, then `Length`. -/
@[step]
theorem table.admit_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    table.admit extent marks ⦃ r => match r with
      | .Ok n => Admitted extent marks ∧ n.val = size extent
      | .Err e => ¬ Admitted extent marks ∧ ((16 < K.val ∧ e = .Axes) ∨
          (K.val ≤ 16 ∧ Usize.max < size extent ∧ e = .Size) ∨
          (K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ marks.val.length ≠ size extent ∧
            e = .Length)) ⦄ := by
  unfold table.admit
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hK, hsz, hn⟩ := r_post
    step* +splitIte
    · rename_i hcf hlen
      obtain rfl : n = val := by
        rw [cf_post] at hcf
        simpa using hcf
      have hl : marks.val.length = n.val := by rw [← hlen]; exact (Slice.len_val marks).symm
      exact ⟨⟨hK, hsz, hl.trans hn⟩, hn⟩
    · rename_i hcf hlen
      obtain rfl : n = val := by
        rw [cf_post] at hcf
        simpa using hcf
      have hl : marks.val.length ≠ size extent := by
        intro h
        apply hlen
        rw [UScalar.eq_equiv, Slice.len_val]
        exact h.trans hn.symm
      refine ⟨fun ⟨_, _, h⟩ => hl h, ?_⟩
      right
      right
      exact ⟨hK, hsz, hl⟩
  · have hna : ¬ Admitted extent marks := by
      rintro ⟨hK, hsz, _⟩
      rcases r_post with ⟨h, _⟩ | ⟨_, h, _⟩ <;> omega
    step*

/-! ## `inside` -/

/-- `inside` decides the box. -/
@[step]
theorem table.inside_spec {K : Usize} (extent v : Array Usize K) :
    table.inside extent v ⦃ b => (b = true ↔ InBox extent (vert v)) ⦄ := by
  unfold table.inside table.inside_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∀ j < st.2.val, coord v j ≤ coord extent j))
    (post := fun r => (r = true ↔ InBox extent (vert v)))
    (body := fun (within1, i1) => table.inside_loop.body extent v within1 i1)
    (x := (true, 0#usize))
  · rintro ⟨within, i⟩ ⟨hi, hw⟩
    simp only at hi hw
    unfold table.inside_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      have hv : i1.val = coord v i.val := by rw [i1_post, getElem_coord]
      have he : i2.val = coord extent i.val := by rw [i2_post, getElem_coord]
      have hprefix := hw.mp ‹within = true›
      by_cases hgt : i1 > i2
      · simp only [hgt, ↓reduceIte]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simp only [Bool.false_eq_true, false_iff, not_forall, not_le]
        exact ⟨i.val, by scalar_tac, by rw [← hv, ← he]; scalar_tac⟩
      · simp only [hgt, ↓reduceIte]
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        simp only [true_iff]
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show j < i.val + 1 by scalar_tac) with hj | rfl
        · exact hprefix j hj
        · rw [← hv, ← he]
          scalar_tac
    · simp only [Bool.false_eq_true, false_iff]
      intro hin
      exact ‹¬within = true› (hw.mpr fun j hj => (inBox_vert_iff extent v).mp hin j (by omega))
    · have hik : i.val = K.val := by scalar_tac
      rw [hw, inBox_vert_iff, hik]
  · simp

/-! ## `place` and `offset` -/

/-- One mixed radix place: `sum + digit * stride` and `stride * (extent + 1)`, or `none` when
one of them (or `extent + 1`) exceeds `usize`. -/
@[step]
theorem table.place_spec (sum stride digit e : Usize) :
    table.place sum stride digit e ⦃ o => match o with
      | some (next, wider) => next.val = sum.val + digit.val * stride.val ∧
          wider.val = stride.val * (e.val + 1)
      | none => Usize.max < sum.val + digit.val * stride.val ∨ Usize.max < e.val + 1 ∨
          Usize.max < stride.val * (e.val + 1) ⦄ := by
  unfold table.place
  step* +splitMatch

/-- The loop of `offset`: the partial sums and strides, or a flag that the vertex is outside
the box or the box does not fit `usize`. -/
@[local step]
theorem table.offset_loop_spec {K : Usize} (extent v : Array Usize K) :
    table.offset_loop extent v 0#usize 1#usize true 0#usize ⦃ r =>
      (r.2 = true → r.1.val = pos extent (vert v)) ∧
      (r.2 = false → ¬ (InBox extent (vert v) ∧ size extent ≤ Usize.max)) ⦄ := by
  unfold table.offset_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Usize × Usize × Bool × Usize) => K.val - st.2.2.2.val)
    (inv := fun (st : Usize × Usize × Bool × Usize) => st.2.2.2.val ≤ K.val ∧
      (st.2.2.1 = true → st.1.val = radixSum (coord extent) (coord v) st.2.2.2.val ∧
        st.2.1.val = radixProd (coord extent) st.2.2.2.val) ∧
      (st.2.2.1 = false → ¬ (InBox extent (vert v) ∧ size extent ≤ Usize.max)))
    (post := fun (r : Usize × Bool) => (r.2 = true → r.1.val = pos extent (vert v)) ∧
      (r.2 = false → ¬ (InBox extent (vert v) ∧ size extent ≤ Usize.max)))
    (body := fun (sum1, stride1, fits1, i1) =>
      table.offset_loop.body extent v sum1 stride1 fits1 i1)
    (x := (0#usize, 1#usize, true, 0#usize))
  · rintro ⟨sum, stride, fits, i⟩ ⟨hi, ht, hf⟩
    simp only at hi ht hf
    unfold table.offset_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      have hv : i1.val = coord v i.val := by rw [i1_post, getElem_coord]
      have he : i2.val = coord extent i.val := by rw [i2_post, getElem_coord]
      obtain ⟨hsum, hstride⟩ := ht ‹fits = true›
      rcases o with _ | ⟨next, wider⟩ <;> simp only at o_post ⊢
      · step*
        refine ⟨by scalar_tac, by simp, fun _ => ?_, by scalar_tac⟩
        rintro ⟨hin, hsz⟩
        have hpre := (inBox_vert_iff extent v).mp hin
        have h1 : sum.val + i1.val * stride.val =
            radixSum (coord extent) (coord v) (i.val + 1) := by
          rw [radixSum_succ, hsum, hv, hstride]
        have h2 : stride.val * (i2.val + 1) = radixProd (coord extent) (i.val + 1) := by
          rw [radixProd_succ, hstride, he]
        have h3 := radixSum_lt (coord extent) (coord v) (i.val + 1) fun j hj => hpre j (by omega)
        have h4 := radixProd_le_size extent (n := i.val + 1) (by omega)
        have h5 := coord_succ_le_size extent hik
        omega
      · step*
        refine ⟨by scalar_tac, fun _ => ⟨?_, ?_⟩, by simp, by scalar_tac⟩
        · rw [i3_post, radixSum_succ, ← hsum, o_post.1, hv, hstride]
        · rw [i3_post, radixProd_succ, ← hstride, o_post.2, he]
    · have hiK : i.val = K.val := by scalar_tac
      refine ⟨fun h => ?_, hf⟩
      rw [(ht h).1, hiK, pos_vert]
  · simp

/-! ## `digits` -/

/-- The loop of `digits`: the remaining quotient and the digits written so far. -/
@[local step]
theorem table.digits_loop_spec {K : Usize} (extent : Array Usize K) (c : Usize) :
    table.digits_loop extent (Array.repeat K 0#usize) c 0#usize ⦃ v =>
      ∀ j < K.val, coord v j = c.val / radixProd (coord extent) j % (coord extent j + 1) ⦄ := by
  unfold table.digits_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array Usize K × Usize × Usize) => K.val - st.2.2.val)
    (inv := fun (st : Array Usize K × Usize × Usize) => st.2.2.val ≤ K.val ∧
      st.2.1.val = c.val / radixProd (coord extent) st.2.2.val ∧
      ∀ j < st.2.2.val, coord st.1 j = c.val / radixProd (coord extent) j % (coord extent j + 1))
    (post := fun (v : Array Usize K) =>
      ∀ j < K.val, coord v j = c.val / radixProd (coord extent) j % (coord extent j + 1))
    (body := fun (v1, rest1, i1) => table.digits_loop.body extent v1 rest1 i1)
    (x := (Array.repeat K 0#usize, c, 0#usize))
  · rintro ⟨v, rest, i⟩ ⟨hi, hrest, hv⟩
    simp only at hi hrest hv
    unfold table.digits_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      have he : i1.val = coord extent i.val := by rw [i1_post, getElem_coord]
      rcases o with _ | radix <;> simp only at o_post ⊢
      · step*
        have hmax := coord_le_max extent i.val
        have hlt : rest.val < coord extent i.val + 1 := by scalar_tac
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [i2_post, radixProd_succ, ← Nat.div_div_eq_div_mul, ← hrest, Nat.div_eq_of_lt hlt]
          simp
        · intro j hj
          rw [x_post, coord_set _ _ _ _ (by scalar_tac)]
          split_ifs with hji
          · subst hji
            rw [← hrest, Nat.mod_eq_of_lt hlt]
          · exact hv j (by scalar_tac)
      · step as ⟨d, hd⟩
        step as ⟨a, ha⟩
        step as ⟨q, hq⟩
        step as ⟨i2, hi2⟩
        have hr : radix.val = coord extent i.val + 1 := by rw [o_post.2.1, he]
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [hq, hi2, radixProd_succ, ← Nat.div_div_eq_div_mul, ← hrest, hr]
        · intro j hj
          rw [ha, coord_set _ _ _ _ (by scalar_tac)]
          split_ifs with hji
          · subst hji
            rw [hd, hrest, hr]
          · exact hv j (by scalar_tac)
  · refine ⟨by simp, by simp, fun j hj => by simp at hj⟩

/-- `offset` computes `pos` whenever it answers, and answers on every vertex of a box that
fits `usize`. -/
@[step]
theorem table.offset_spec {K : Usize} (extent v : Array Usize K) :
    table.offset extent v ⦃ o => match o with
      | some c => c.val = pos extent (vert v)
      | none => ¬ (InBox extent (vert v) ∧ size extent ≤ Usize.max) ⦄ := by
  unfold table.offset
  step* +splitIte

/-! ## `index` -/

/-- `index` returns `pos` exactly on vertices inside a box with at most sixteen axes that
fits `usize`; otherwise `Axes`, `Size` (from `cells`) or `Vertex`. -/
@[step]
theorem table.index_spec {K : Usize} (extent v : Array Usize K) :
    table.index extent v ⦃ r => match r with
      | .Ok c => K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ InBox extent (vert v) ∧
          c.val = pos extent (vert v)
      | .Err e => (16 < K.val ∧ e = .Axes) ∨
          (K.val ≤ 16 ∧ Usize.max < size extent ∧ e = .Size) ∨
          (K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ ¬ InBox extent (vert v) ∧ e = .Vertex) ⦄ := by
  unfold table.index
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hK, hsz, hn⟩ := r_post
    step* +splitIte
  · step*

/-- `digits` computes the digit recursion `digitsOf`; below `size` it inverts `pos`. -/
@[step]
theorem table.digits_spec {K : Usize} (extent : Array Usize K) (c : Usize) :
    table.digits extent c ⦃ v => vert v = digitsOf extent c.val ∧
      (c.val < size extent → InBox extent (vert v) ∧ pos extent (vert v) = c.val) ⦄ := by
  unfold table.digits
  step*
  have hv : vert v = digitsOf extent c.val := funext fun i => by
    rw [vert_apply, v_post i.val i.isLt]
    rfl
  refine ⟨hv, fun h => ?_⟩
  rw [hv]
  exact ⟨digitsOf_inBox extent _, pos_digitsOf_of_lt h⟩

/-- `decode` returns the vertex of cell `c` exactly when the box has at most sixteen axes,
fits `usize`, and `c` is below `size`; otherwise `Axes`, `Size` or `Vertex`. -/
@[step]
theorem table.decode_spec {K : Usize} (extent : Array Usize K) (c : Usize) :
    table.decode extent c ⦃ r => match r with
      | .Ok v => K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ c.val < size extent ∧
          InBox extent (vert v) ∧ pos extent (vert v) = c.val
      | .Err e => (16 < K.val ∧ e = .Axes) ∨
          (K.val ≤ 16 ∧ Usize.max < size extent ∧ e = .Size) ∨
          (K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ size extent ≤ c.val ∧ e = .Vertex) ⦄ := by
  unfold table.decode
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hK, hsz, hn⟩ := r_post
    step* +splitIte
  · step*

/-! ## Legality -/

/-- On admitted inputs, `legal_at` reads the denoted system. Precondition: `Admitted`, which
every caller has from `admit`. -/
@[step]
theorem table.legal_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) (h : Admitted extent marks) :
    table.legal_at extent marks v ⦃ b => (b = true ↔ (denote extent marks).legal (vert v)) ⦄ := by
  obtain ⟨hK, hsz, hlen⟩ := h
  unfold table.legal_at
  step as ⟨b, hb⟩
  by_cases hin : InBox extent (vert v)
  · simp only [hb.mpr hin, ↓reduceIte]
    step as ⟨o, ho⟩
    rcases o with _ | c <;> simp only at ho ⊢
    · exact absurd ⟨hin, hsz⟩ ho
    · have hpos := pos_lt_size hin
      have hlt : c < marks.len := by scalar_tac
      have hlt' : c.val < marks.val.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step as ⟨m, hm⟩
      show m = true ↔ InBox extent (vert v) ∧ marks.val[pos extent (vert v)]! = true
      rw [hm, ← ho, getElem!_pos marks.val c.val hlt']
      exact ⟨fun h => ⟨hin, h⟩, fun h => h.2⟩
  · have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hb.mp rfl) hin
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
    exact fun h => hin h.1

/-- `legal` answers exactly on admitted inputs, and then reads the denoted system. -/
@[step]
theorem table.legal_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) :
    table.legal extent marks v ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧ (b = true ↔ (denote extent marks).legal (vert v))
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.legal
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
  · step*

/-- A triple read at an `ok` result: the postcondition holds of the value. -/
theorem post_of_ok {α : Type} {m : Result α} {P : α → Prop} {x : α} (hs : m ⦃ P ⦄)
    (h : m = ok x) : P x := by
  rw [h, WP.spec_ok] at hs
  exact hs

/-- `legal` reads the denoted system. -/
theorem legal_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (v : Array Usize K) (b : Bool)
    (h : table.legal extent marks v = ok (core.result.Result.Ok b)) :
    Admitted extent marks ∧ (b = true ↔ (denote extent marks).legal (vert v)) :=
  by have := post_of_ok (table.legal_spec extent marks v) h; exact this

end cubical

/-- info: 'cubical.max_axes_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.max_axes_val

/-- info: 'cubical.getElem_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.getElem_coord

/-- info: 'cubical.coord_le_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.coord_le_max

/-- info: 'cubical.coord_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.coord_set

/-- info: 'cubical.radixProd_le_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.radixProd_le_size

/-- info: 'cubical.coord_succ_le_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.coord_succ_le_size

/-- info: 'cubical.table.cells_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cells_loop_spec

/-- info: 'cubical.table.cells_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cells_spec

/-- info: 'cubical.table.admit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.admit_spec

/-- info: 'cubical.table.inside_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.inside_spec

/-- info: 'cubical.table.place_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.place_spec

/-- info: 'cubical.table.offset_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.offset_loop_spec

/-- info: 'cubical.table.digits_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.digits_loop_spec

/-- info: 'cubical.table.offset_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.offset_spec

/-- info: 'cubical.table.index_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.index_spec

/-- info: 'cubical.table.digits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.digits_spec

/-- info: 'cubical.table.decode_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.decode_spec

/-- info: 'cubical.table.legal_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.legal_at_spec

/-- info: 'cubical.table.legal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.legal_spec

/-- info: 'cubical.post_of_ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms cubical.post_of_ok

/-- info: 'cubical.legal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.legal_spec
