import Cubical.Foundations

/-! # The top-filling check of the extracted kernel

Hoare triples for the generated `table.squares_at`, `table.filling_at` and
`table.top_filling`, and `top_filling_spec`.

* `table.squares_at_spec` (needs `Admitted`): `b = true ↔ ∀ i ∈ axes K a, a < 2 ^ K ∧
  legal (up (vert x) ((axes K a).erase i))`; for three axes, the three squares at `x`.
* `table.filling_at_spec` (needs `Admitted`): `b = true ↔ CubeAt (denote extent marks)
  (vert x)`, the axiom at `x` over distinct axes `i, j, k`.
* `table.top_filling_spec`: `Ok b` iff `Admitted`, then `b = true ↔ ∀ y, InBox extent y →
  CubeAt (denote extent marks) y`; `Err` gives `¬ Admitted`.

`squares_at` and `filling_at` assume `Admitted extent marks`, which `top_filling` has from its
own `admit`; it is what `above_at_spec` needs. No input reaches a `fail` branch: the counters
`i < K`, `a < 2 ^ K ≤ 2 ^ 16` and `c < size ≤ usize::MAX` are incremented only below their
bounds, and `bit i` is `2 ^ i` since `i < K ≤ 16`.

The bridge: a mask of three axes is a set `{i, j, k}` (`axes_surj`, `Finset.card_eq_three`),
its masks with one axis cleared are the three pairs (`erase_triple`), so the mask form
`MaskFilling` is `CubeAt` (`maskFilling_iff_cubeAt`). Outside the box no vector above `x` is
legal, so the axiom at every vertex of the box is `CubeAxiom` (`forall_inBox_cubeAt_iff`). -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## The axiom at one vector -/

/-- The top-filling axiom at one vector `x`: three legal squares at `x` close to a cube. -/
def CubeAt {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) (x : Θ → ℕ) : Prop :=
  ∀ i j k : Θ, i ≠ j → j ≠ k → i ≠ k → S.legal (up x {i, j}) → S.legal (up x {i, k}) →
    S.legal (up x {j, k}) → S.legal (up x {i, j, k})

/-- `CubeAxiom` is the axiom at every vector. -/
theorem cubeAxiom_iff_forall_cubeAt {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) :
    CubeAxiom S ↔ ∀ x, CubeAt S x := Iff.rfl

/-- The axiom at `x` over masks of three axes, as `filling_at` checks it. -/
def MaskFilling {K : Usize} (S : VSys (Fin K.val)) (x : Fin K.val → ℕ) : Prop :=
  ∀ a : U32, a.val < 2 ^ K.val → (axes K a).card = 3 →
    (∀ i ∈ axes K a, S.legal (up x ((axes K a).erase i))) → S.legal (up x (axes K a))

/-- The three two-element subsets of a three-element set. -/
theorem erase_triple {α : Type*} [DecidableEq α] {i j k : α} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) :
    ({i, j, k} : Finset α).erase i = {j, k} ∧ ({i, j, k} : Finset α).erase j = {i, k} ∧
      ({i, j, k} : Finset α).erase k = {i, j} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext l <;>
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] <;> grind

/-- With at most 32 axes, the mask form of the axiom at `x` is the axiom at `x`. -/
theorem maskFilling_iff_cubeAt {K : Usize} (hK : K.val ≤ 32) (S : VSys (Fin K.val))
    (x : Fin K.val → ℕ) : MaskFilling S x ↔ CubeAt S x := by
  constructor
  · intro h i j k hij hjk hik h1 h2 h3
    obtain ⟨e1, e2, e3⟩ := erase_triple hij hjk hik
    obtain ⟨a, ha, hax⟩ := axes_surj hK {i, j, k}
    have hcard : (axes K a).card = 3 := by
      rw [hax]
      exact Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩
    have := h a ha hcard (by
      rw [hax]
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · rw [e1]; exact h3
      · rw [e2]; exact h2
      · rw [e3]; exact h1)
    rwa [hax] at this
  · intro h a _ hcard hsq
    obtain ⟨i, j, k, hij, hik, hjk, hax⟩ := Finset.card_eq_three.mp hcard
    obtain ⟨e1, e2, e3⟩ := erase_triple hij hjk hik
    rw [hax] at hsq ⊢
    apply h i j k hij hjk hik
    · have := hsq k (by simp); rwa [e3] at this
    · have := hsq j (by simp); rwa [e2] at this
    · have := hsq i (by simp); rwa [e1] at this

/-- Outside the box nothing above `x` is legal, so the axiom at every vertex of the box is
`CubeAxiom` of the denoted system. -/
theorem forall_inBox_cubeAt_iff {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    (∀ x, InBox extent x → CubeAt (denote extent marks) x) ↔ CubeAxiom (denote extent marks) := by
  constructor
  · intro h x i j k hij hjk hik h1 h2 h3
    exact h x (inBox_of_inBox_up h1.1) i j k hij hjk hik h1 h2 h3
  · intro h x _
    exact h x

/-- The bridge as the Rust checks it: the axiom at every vertex of the box, over masks below
`2 ^ K` with three axes, is `CubeAxiom` of the denoted system. -/
theorem forall_inBox_maskFilling_iff {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (hK : K.val ≤ 32) :
    (∀ x, InBox extent x → MaskFilling (denote extent marks) x) ↔
      CubeAxiom (denote extent marks) := by
  rw [← forall_inBox_cubeAt_iff]
  exact forall_congr' fun x => imp_congr_right fun _ => maskFilling_iff_cubeAt hK _ x

/-! ## Masks -/

/-- Toggling a bit below `n` keeps a number below `2 ^ n`, or above it. -/
theorem xor_two_pow_lt_iff {a i n : ℕ} (hi : i < n) : a ^^^ 2 ^ i < 2 ^ n ↔ a < 2 ^ n := by
  have hp : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hi
  constructor
  · intro h
    have := Nat.xor_lt_two_pow h hp
    rwa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  · intro h
    exact Nat.xor_lt_two_pow h hp

/-- The axes of a mask depend on its value only. -/
theorem axes_congr {K : Usize} {a b : U32} (h : a.val = b.val) : axes K a = axes K b := by
  simp only [axes, h]

/-! ## `squares_at` -/

/-- The loop of `squares_at` scans the axes `i` upward; the flag says whether every axis of
`a` in the prefix has its square legal. -/
theorem table.squares_at_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (a : U32) (h : Admitted extent marks) :
    table.squares_at_loop extent marks x a true 0#usize ⦃ r => (r = true ↔
      ∀ i ∈ axes K a, a.val < 2 ^ K.val ∧
        (denote extent marks).legal (up (vert x) ((axes K a).erase i))) ⦄ := by
  have hK : K.val ≤ 16 := h.1
  unfold table.squares_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => K.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ K.val ∧
      (st.1 = true ↔ ∀ i ∈ axes K a, i.val < st.2.val → a.val < 2 ^ K.val ∧
        (denote extent marks).legal (up (vert x) ((axes K a).erase i))))
    (post := fun r => (r = true ↔ ∀ i ∈ axes K a, a.val < 2 ^ K.val ∧
        (denote extent marks).legal (up (vert x) ((axes K a).erase i))))
    (body := fun (all1, i1) => table.squares_at_loop.body extent marks x a all1 i1)
    (x := (true, 0#usize))
  · rintro ⟨all, i⟩ ⟨hi, hw⟩
    simp only at hi hw
    unfold table.squares_at_loop.body
    step* +splitIte
    · have hik : i.val < K.val := by scalar_tac
      apply WP.spec_bind (Pₘ := fun all1 => (all1 = true ↔
        (a.val.testBit i.val = true → a.val < 2 ^ K.val ∧
          (denote extent marks).legal (up (vert x) ((axes K a).erase ⟨i.val, hik⟩)))))
      · split_ifs with hb
        · have hbit : a.val.testBit i.val = true := b_post ▸ hb
          step as ⟨i1, hi1⟩
          step as ⟨i2, hi2⟩
          step as ⟨b1, hb1⟩
          have hm : i1.val = 2 ^ i.val := by rw [hi1, if_pos (by omega)]
          have hax : axes K i2 = (axes K a).erase ⟨i.val, hik⟩ := by
            rw [axes_congr hi2]
            exact axes_xor_single hm (mem_axes.mpr hbit)
          have hlt : i2.val < 2 ^ K.val ↔ a.val < 2 ^ K.val := by
            rw [hi2, UScalar.val_xor, hm]
            exact xor_two_pow_lt_iff hik
          rw [hax, hlt] at hb1
          split_ifs with hb1'
          · simp only [WP.spec_ok, true_iff]
            exact fun _ => hb1.mp hb1'
          · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
            exact fun h => hb1' (hb1.mpr (h hbit))
        · have hbit : a.val.testBit i.val = false := by rw [← b_post]; simpa using hb
          simp [hbit]
      · intro all1 hall1
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hall1]
        have hprefix := hw.mp ‹all = true›
        constructor
        · intro hnew l hl hlr
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show l.val < i.val + 1 by scalar_tac) with hl' | hl'
          · exact hprefix l hl hl'
          · obtain rfl : l = ⟨i.val, hik⟩ := Fin.ext hl'
            exact hnew (mem_axes.mp hl)
        · intro hall hbit
          exact hall ⟨i.val, hik⟩ (mem_axes.mpr hbit) (by scalar_tac)
    · have hiK : i.val = K.val := by scalar_tac
      rw [hw]
      exact ⟨fun h l hl => h l hl (by have := l.isLt; omega), fun h l hl _ => h l hl⟩
  · simp

/-- On admitted inputs, `squares_at x a` decides whether, for every axis `i` of `a`, the
vertex `x + 1(a without i)` is legal; for `a` of three axes these are the three squares of
the cube at `x`. A mask with a bit at `K` or above and an axis below `K` gives false.
Precondition: `Admitted`, which `top_filling` has from `admit`. -/
@[step]
theorem table.squares_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (a : U32) (h : Admitted extent marks) :
    table.squares_at extent marks x a ⦃ b => (b = true ↔
      ∀ i ∈ axes K a, a.val < 2 ^ K.val ∧
        (denote extent marks).legal (up (vert x) ((axes K a).erase i))) ⦄ := by
  unfold table.squares_at
  exact table.squares_at_loop_spec extent marks x a h

/-! ## `filling_at` -/

/-- The loop of `filling_at` scans the masks `a` below `top = 2 ^ K` upward; the flag says
whether the axiom holds at `x` for every mask of three axes in the prefix. -/
theorem table.filling_at_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (h : Admitted extent marks) (top : U32)
    (htop : top.val = 2 ^ K.val) :
    table.filling_at_loop extent marks x top true 0#u32 ⦃ r =>
      (r = true ↔ MaskFilling (denote extent marks) (vert x)) ⦄ := by
  unfold table.filling_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × U32) => 2 ^ K.val - st.2.val)
    (inv := fun (st : Bool × U32) => st.2.val ≤ 2 ^ K.val ∧
      (st.1 = true ↔ ∀ m : U32, m.val < st.2.val → (axes K m).card = 3 →
        (∀ i ∈ axes K m, (denote extent marks).legal (up (vert x) ((axes K m).erase i))) →
          (denote extent marks).legal (up (vert x) (axes K m))))
    (post := fun r => (r = true ↔ MaskFilling (denote extent marks) (vert x)))
    (body := fun (holds1, a1) => table.filling_at_loop.body extent marks x top holds1 a1)
    (x := (true, 0#u32))
  · rintro ⟨holds, a⟩ ⟨ha, hw⟩
    simp only at ha hw
    unfold table.filling_at_loop.body
    step* +splitIte
    · have hlt : a.val < 2 ^ K.val := by scalar_tac
      have hcard : (axes K a).card = ones a.val := card_axes hlt
      apply WP.spec_bind (Pₘ := fun holds1 => (holds1 = true ↔ ((axes K a).card = 3 →
        (∀ i ∈ axes K a, (denote extent marks).legal (up (vert x) ((axes K a).erase i))) →
          (denote extent marks).legal (up (vert x) (axes K a)))))
      · split_ifs with h3
        · have h3' : (axes K a).card = 3 := by rw [hcard, ← i_post, h3]; rfl
          step as ⟨b, hb⟩
          split_ifs with hb'
          · step as ⟨b1, hb1⟩
            split_ifs with hb1'
            · simp only [WP.spec_ok, true_iff]
              exact fun _ _ => (hb1.mp hb1').2
            · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
              intro hall
              exact hb1' (hb1.mpr ⟨hlt, hall h3' fun l hl => ((hb.mp hb') l hl).2⟩)
          · simp only [WP.spec_ok, true_iff]
            intro _ hsq
            exact absurd (hb.mpr fun l hl => ⟨hlt, hsq l hl⟩) hb'
        · have h3' : (axes K a).card ≠ 3 := by
            rw [hcard, ← i_post]
            intro he
            exact h3 (by rw [UScalar.eq_equiv]; simpa using he)
          simp only [WP.spec_ok, true_iff]
          exact fun he => absurd he h3'
      · intro holds1 hh
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hh]
        have hprefix := hw.mp ‹holds = true›
        constructor
        · intro hnew m hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show m.val < a.val + 1 by scalar_tac) with hm' | hm'
          · exact hprefix m hm'
          · obtain rfl : m = a := by rw [UScalar.eq_equiv]; exact hm'
            exact hnew
        · intro hall
          exact hall a (by scalar_tac)
    · simp only [Bool.false_eq_true, false_iff]
      intro hf
      exact ‹¬holds = true› (hw.mpr fun m hm => hf m (by omega))
    · have haK : a.val = 2 ^ K.val := by scalar_tac
      rw [hw, haK]
      rfl
  · refine ⟨by simp, ?_⟩
    simp

/-- On admitted inputs, `filling_at x` decides the top-filling axiom at `x`: three legal
squares at `x` on distinct axes `i, j, k` close to a legal cube. It scans the masks below
`2 ^ K` with three axes. Precondition: `Admitted`, which `top_filling` has from `admit`. -/
@[step]
theorem table.filling_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (h : Admitted extent marks) :
    table.filling_at extent marks x ⦃ b =>
      (b = true ↔ CubeAt (denote extent marks) (vert x)) ⦄ := by
  unfold table.filling_at
  step as ⟨top, htop⟩
  rw [if_pos h.1] at htop
  apply WP.spec_mono (table.filling_at_loop_spec extent marks x h top htop)
  intro b hb
  rw [hb]
  exact maskFilling_iff_cubeAt (by have := h.1; omega) _ _

/-! ## `top_filling` -/

/-- The loop of `top_filling` scans the cells `c` below `n = size` upward; the flag says
whether the axiom holds at the vertex of every cell in the prefix. -/
theorem table.top_filling_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (h : Admitted extent marks) (n : Usize) (hn : n.val = size extent) :
    table.top_filling_loop extent marks n true 0#usize ⦃ r =>
      (r = true ↔ ∀ y, InBox extent y → CubeAt (denote extent marks) y) ⦄ := by
  unfold table.top_filling_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × Usize) => n.val - st.2.val)
    (inv := fun (st : Bool × Usize) => st.2.val ≤ n.val ∧
      (st.1 = true ↔ ∀ d < st.2.val, CubeAt (denote extent marks) (digitsOf extent d)))
    (post := fun r => (r = true ↔ ∀ y, InBox extent y → CubeAt (denote extent marks) y))
    (body := fun (holds1, c1) => table.top_filling_loop.body extent marks n holds1 c1)
    (x := (true, 0#usize))
  · rintro ⟨holds, c⟩ ⟨hc, hw⟩
    simp only at hc hw
    unfold table.top_filling_loop.body
    step* +splitIte
    · have hcube : b = true ↔ CubeAt (denote extent marks) (digitsOf extent c.val) := by
        rw [b_post, x_post1]
      apply WP.spec_bind (Pₘ := fun holds1 => holds1 = b)
      · cases b <;> simp
      · intro holds1 hh
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hh, hcube]
        have hprefix := hw.mp ‹holds = true›
        constructor
        · intro hnew d hd
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show d < c.val + 1 by scalar_tac) with hd' | rfl
          · exact hprefix d hd'
          · exact hnew
        · intro hall
          exact hall c.val (by scalar_tac)
    · simp only [Bool.false_eq_true, false_iff]
      intro hall
      exact ‹¬holds = true› (hw.mpr fun d _ => hall _ (digitsOf_inBox extent d))
    · have hcn : c.val = n.val := by scalar_tac
      rw [hn] at hcn
      rw [hw, hcn]
      constructor
      · intro hall y hy
        have := hall (pos extent y) (pos_lt_size hy)
        rwa [digitsOf_pos hy] at this
      · intro hall d _
        exact hall _ (digitsOf_inBox extent d)
  · refine ⟨by simp, ?_⟩
    simp

/-- `top_filling` answers exactly on admitted inputs, and then decides the top-filling axiom
at every vertex of the box. -/
@[step]
theorem table.top_filling_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool) :
    table.top_filling extent marks ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧
          (b = true ↔ ∀ y, InBox extent y → CubeAt (denote extent marks) y)
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.top_filling
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
    rename_i hcf
    obtain rfl : val = n := by
      rw [cf_post] at hcf
      simpa using hcf.symm
    apply WP.spec_bind (Pₘ := fun r =>
      (r = true ↔ ∀ y, InBox extent y → CubeAt (denote extent marks) y))
    · exact table.top_filling_loop_spec extent marks hadm val hn
    · intro holds hh
      simp only [WP.spec_ok]
      exact ⟨hadm, hh⟩
  · step*

/-- `top_filling` decides the top-filling axiom. -/
theorem top_filling_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (b : Bool) (h : table.top_filling extent marks = ok (core.result.Result.Ok b)) :
    b = true ↔ CubeAxiom (denote extent marks) := by
  obtain ⟨_, hb⟩ := post_of_ok (table.top_filling_spec extent marks) h
  rw [hb, forall_inBox_cubeAt_iff]

end cubical

/-- info: 'cubical.cubeAxiom_iff_forall_cubeAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.cubeAxiom_iff_forall_cubeAt

/-- info: 'cubical.erase_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.erase_triple

/-- info: 'cubical.maskFilling_iff_cubeAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.maskFilling_iff_cubeAt

/-- info: 'cubical.forall_inBox_cubeAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forall_inBox_cubeAt_iff

/-- info: 'cubical.forall_inBox_maskFilling_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.forall_inBox_maskFilling_iff

/-- info: 'cubical.xor_two_pow_lt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.xor_two_pow_lt_iff

/-- info: 'cubical.axes_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.axes_congr

/-- info: 'cubical.table.squares_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.squares_at_loop_spec

/-- info: 'cubical.table.squares_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.squares_at_spec

/-- info: 'cubical.table.filling_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.filling_at_loop_spec

/-- info: 'cubical.table.filling_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.filling_at_spec

/-- info: 'cubical.table.top_filling_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.top_filling_loop_spec

/-- info: 'cubical.table.top_filling_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.top_filling_spec

/-- info: 'cubical.top_filling_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.top_filling_spec
