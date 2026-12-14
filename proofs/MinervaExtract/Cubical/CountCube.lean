import Cubical.Foundations

/-! # Legal cubes below a vector in the extracted kernel

`@[step]` triples for the generated `table.cube_at` (with its loop) and `table.cube_below`,
and `cube_below_spec`, its statement against the denoted system.

`cube_at t a` scans every mask `b` below `2 ^ K` and checks `below_at t b` at the submasks of
`a`. A submask `b` is a subset of axes (`and_eq_self_iff`), every subset is a mask below `2 ^ K`
(`axes_surj`), and `below_at t b` is `(∀ i ∈ B, 0 < t i) ∧ legal (t - 1(B))`; so the scan
decides `Cube` (`cube_iff_forall_below`). No input reaches a `fail` branch: `b + 1` is taken
under `b < 2 ^ K ≤ 2 ^ 16`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- `Cube S t A` checked one subset at a time: each `B ⊆ A` has `t - 1(B)` defined and legal. -/
theorem cube_iff_forall_below {K : Usize} (S : VSys (Fin K.val)) (t : Fin K.val → ℕ)
    (A : Finset (Fin K.val)) :
    Cube S t A ↔ ∀ B, B ⊆ A → (∀ i ∈ B, 0 < t i) ∧ S.legal (down t B) := by
  constructor
  · rintro ⟨hpos, hleg⟩ B hB
    exact ⟨fun i hi => hpos i (hB hi), hleg B hB⟩
  · intro h
    exact ⟨(h A (Finset.Subset.refl A)).1, fun B hB => (h B hB).2⟩

/-- The loop of `cube_at`: the flag says whether the masks scanned so far that are submasks of
`a` all have a legal vertex `t - 1(b)`. Precondition: `Admitted` (for `below_at`), and the
arguments `cube_at` passes. -/
@[local step]
theorem table.cube_at_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (a top : U32) (full : Bool) (h : Admitted extent marks)
    (htop : top.val = 2 ^ K.val) (hfull : full = decide (a.val < 2 ^ K.val)) :
    table.cube_at_loop extent marks t a top full 0#u32 ⦃ r =>
      (r = true ↔ a.val < 2 ^ K.val ∧ Cube (denote extent marks) (vert t) (axes K a)) ⦄ := by
  have hK : K.val ≤ 32 := by have := h.1; omega
  unfold table.cube_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Bool × U32) => top.val - st.2.val)
    (inv := fun (st : Bool × U32) => st.2.val ≤ top.val ∧
      (st.1 = true ↔ a.val < 2 ^ K.val ∧ ∀ c : U32, c.val < st.2.val →
        axes K c ⊆ axes K a → (∀ i ∈ axes K c, 0 < vert t i) ∧
          (denote extent marks).legal (down (vert t) (axes K c))))
    (post := fun r =>
      (r = true ↔ a.val < 2 ^ K.val ∧ Cube (denote extent marks) (vert t) (axes K a)))
    (body := fun (full1, b1) => table.cube_at_loop.body extent marks t a top full1 b1)
    (x := (full, 0#u32))
  · rintro ⟨full, b⟩ ⟨hb, hw⟩
    simp only at hb hw
    unfold table.cube_at_loop.body
    step* +splitIte
    · -- Still full, and `b` in range: check `b` if it is a submask of `a`.
      have hbK : b.val < 2 ^ K.val := by scalar_tac
      have hsub : i = b ↔ axes K b ⊆ axes K a := by
        have hi : i = b &&& a := by rw [UScalar.eq_equiv]; exact i_post1
        rw [hi]
        exact and_eq_self_iff hbK
      have hprefix := hw.mp ‹full = true›
      apply WP.spec_bind (Pₘ := fun full1 => (full1 = true ↔ (axes K b ⊆ axes K a →
        (∀ i ∈ axes K b, 0 < vert t i) ∧
          (denote extent marks).legal (down (vert t) (axes K b)))))
      · split_ifs with hib
        · step as ⟨b1, hb1⟩
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff]
            intro hP
            exact absurd (hb1.mpr ⟨hbK, hP (hsub.mp hib)⟩) (by simp)
          · have hP := hb1.mp rfl
            simp only [↓reduceIte, WP.spec_ok, true_iff]
            exact fun _ => hP.2
        · simp only [WP.spec_ok, true_iff]
          intro hs
          exact absurd (hsub.mpr hs) hib
      · intro full1 hfull1
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hfull1]
        constructor
        · intro hP
          refine ⟨hprefix.1, fun c hc hcs => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (show c.val < b.val + 1 by scalar_tac) with hc | hc
          · exact hprefix.2 c hc hcs
          · have hcb : c = b := by rw [UScalar.eq_equiv]; exact hc
            subst hcb
            exact hP hcs
        · rintro ⟨_, hall⟩ hs
          exact hall b (by scalar_tac) hs
    · -- The flag fell: no cube.
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨ha, hcube⟩
      exact ‹¬full = true›
        (hw.mpr ⟨ha, fun c _ hcs => (cube_iff_forall_below _ _ _).mp hcube _ hcs⟩)
    · -- Every mask scanned: every subset of axes has been checked.
      have hbt : b.val = 2 ^ K.val := by scalar_tac
      rw [hw, cube_iff_forall_below]
      constructor
      · rintro ⟨ha, hall⟩
        refine ⟨ha, fun B hB => ?_⟩
        obtain ⟨c, hc, rfl⟩ := axes_surj hK B
        exact hall c (by omega) hB
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun c _ hcs => hall _ hcs⟩
  · refine ⟨by simp, ?_⟩
    rw [hfull]
    simp

/-- On admitted inputs, `cube_at t a` decides whether `a` names only axes below `K` and the
cube below `t` in the directions of `a` is legal. Precondition: `Admitted`, which every caller
has from `admit`. -/
@[step]
theorem table.cube_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (a : U32) (h : Admitted extent marks) :
    table.cube_at extent marks t a ⦃ b =>
      (b = true ↔ a.val < 2 ^ K.val ∧ Cube (denote extent marks) (vert t) (axes K a)) ⦄ := by
  unfold table.cube_at
  step as ⟨top, htop⟩
  step as ⟨full, hfull⟩
  exact table.cube_at_loop_spec extent marks t a top full h (by rw [htop, if_pos h.1]) hfull

/-- `cube_below` answers exactly on admitted inputs, and then decides whether `a` names only
axes below `K` and the cube below `t` in the directions of `a` is legal. -/
@[step]
theorem table.cube_below_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (a : U32) :
    table.cube_below extent marks t a ⦃ r => match r with
      | .Ok b => Admitted extent marks ∧
          (b = true ↔ a.val < 2 ^ K.val ∧ Cube (denote extent marks) (vert t) (axes K a))
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.cube_below
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
  · step*

/-- `cube_below` decides the legal cubes below a vector. -/
theorem cube_below_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (t : Array Usize K) (a : U32) (b : Bool) (ha : a.val < 2 ^ K.val)
    (h : table.cube_below extent marks t a = ok (core.result.Result.Ok b)) :
    b = true ↔ Cube (denote extent marks) (vert t) (axes K a) := by
  have hs := post_of_ok (table.cube_below_spec extent marks t a) h
  simp only at hs
  rw [hs.2]
  exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩

end cubical

/-- info: 'cubical.cube_iff_forall_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.cube_iff_forall_below

/-- info: 'cubical.table.cube_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cube_at_loop_spec

/-- info: 'cubical.table.cube_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cube_at_spec

/-- info: 'cubical.table.cube_below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.cube_below_spec

/-- info: 'cubical.cube_below_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.cube_below_spec
