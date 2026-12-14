import Cubical.Foundations
import Cubical.Eliminate

/-! # Pair graphs in the extracted kernel

Total Hoare triples for the generated `table.row_at`, `table.graph_at` and `table.pair_graph`,
against `PairAdj` of the shifted denoted system.

What the Rust computes: entry `(i, j)` of the graph at `x` is true iff `i != j` and
`above_at` holds at `x` for the masks `bit i`, `bit j` and `bit i | bit j`. For axes below
`K ≤ 16` these masks are `2 ^ i`, `2 ^ j`, `2 ^ i + 2 ^ j`, naming `{i}`, `{j}`, `{i, j}`, so the
entry reads the legality of `x + 1_{i}`, `x + 1_{j}`, `x + 1_{i, j}`, which is `PairAdj` of the
system shifted to `x` (`pairAdj_shift_iff`, a pure lemma). No input reaches a `fail` branch:
`row[j] = ..` and `adj[i] = ..` are guarded by the loop conditions, and the counters stay below
`K`. `row_at` and `graph_at` assume `Admitted extent marks` (for `above_at`), and `row_at` also
`i < K`; `graph_at` calls it only for `i < K`, and every caller of `graph_at` has passed
`admit`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

namespace graph

/-- Reading a list after writing one entry. -/
theorem set_get {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (x : α) (hi : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  split
  · subst_vars
    exact List.set_getElem!_eq l j j x ⟨hi, rfl⟩
  · exact List.set_getElem!_ne l i j x (Or.inl (Ne.symm ‹_›))

end graph

/-! ## The pair graph of a shifted system -/

/-- The pair graph of the system seen from `x`: `a ≠ b` and the three vectors `x + 1_{a}`,
`x + 1_{b}`, `x + 1_{a, b}` are legal. -/
theorem pairAdj_shift_iff {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) (x : Θ → ℕ) (a b : Θ) :
    PairAdj (S.shift x) a b ↔
      a ≠ b ∧ S.legal (up x {a}) ∧ S.legal (up x {b}) ∧ S.legal (up x {a, b}) := by
  unfold PairAdj
  by_cases hab : a = b
  · simp [hab]
  · rw [← up_zero_eq_vec (l := [a]) (A := {a}) (by simp) (by simp),
      ← up_zero_eq_vec (l := [b]) (A := {b}) (by simp) (by simp),
      ← up_zero_eq_vec (l := [a, b]) (A := {a, b}) (by simp [hab]) (by simp),
      shift_legal_up, shift_legal_up, shift_legal_up]

/-- The pair graph through masks `2 ^ i`, `2 ^ j` and their union: what `row_at` reads at
entry `(i, j)` through `above_at`. -/
theorem pairAdj_masks_iff {K : Usize} (S : VSys (Fin K.val)) (x : Fin K.val → ℕ)
    (i j : Fin K.val) {mi mj : U32} (hmi : mi.val = 2 ^ i.val) (hmj : mj.val = 2 ^ j.val) :
    (i ≠ j ∧ (mi.val < 2 ^ K.val ∧ S.legal (up x (axes K mi))) ∧
      (mj.val < 2 ^ K.val ∧ S.legal (up x (axes K mj))) ∧
      ((mi ||| mj).val < 2 ^ K.val ∧ S.legal (up x (axes K (mi ||| mj))))) ↔
    PairAdj (S.shift x) i j := by
  have hi : mi.val < 2 ^ K.val := hmi ▸ Nat.pow_lt_pow_right (by norm_num) i.isLt
  have hj : mj.val < 2 ^ K.val := hmj ▸ Nat.pow_lt_pow_right (by norm_num) j.isLt
  have hij : (mi ||| mj).val < 2 ^ K.val := by
    rw [UScalar.val_or]
    exact Nat.or_lt_two_pow hi hj
  rw [pairAdj_shift_iff, axes_single hmi, axes_single hmj, axes_pair hmi hmj]
  simp only [hi, hj, hij, true_and]

/-! ## `row_at` -/

/-- The loop of `row_at` fills row `i` from column 0 upward. -/
theorem table.row_at_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (i : Usize) (hi : i.val < K.val) (h : Admitted extent marks)
    (row : Array Bool K) :
    table.row_at_loop extent marks x i row 0#usize ⦃ r => ∀ k : Fin K.val,
      (r.val[k.val]! = true ↔ PairAdj ((denote extent marks).shift (vert x)) ⟨i.val, hi⟩ k) ⦄ := by
  unfold table.row_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array Bool K × Usize) => K.val - st.2.val)
    (inv := fun (st : Array Bool K × Usize) => st.2.val ≤ K.val ∧ ∀ k : Fin K.val,
      k.val < st.2.val →
        (st.1.val[k.val]! = true ↔ PairAdj ((denote extent marks).shift (vert x)) ⟨i.val, hi⟩ k))
    (post := fun r => ∀ k : Fin K.val,
      (r.val[k.val]! = true ↔ PairAdj ((denote extent marks).shift (vert x)) ⟨i.val, hi⟩ k))
    (body := fun (row1, j1) => table.row_at_loop.body extent marks x i row1 j1)
    (x := (row, 0#usize))
  · rintro ⟨row, j⟩ ⟨hj, hw⟩
    simp only at hj hw
    unfold table.row_at_loop.body
    step* +splitIte
    have hjK : j.val < K.val := by scalar_tac
    apply WP.spec_bind (Pₘ := fun b => (b = true ↔
      PairAdj ((denote extent marks).shift (vert x)) ⟨i.val, hi⟩ ⟨j.val, hjK⟩))
    · split_ifs with hij
      · have hij' : i.val ≠ j.val := by simp at hij; scalar_tac
        have hne : (⟨i.val, hi⟩ : Fin K.val) ≠ ⟨j.val, hjK⟩ := fun e => hij' (Fin.mk.inj_iff.mp e)
        have hK : K.val ≤ 16 := h.1
        step* +splitIte
        · have hmi : i1.val = 2 ^ i.val := by rw [i1_post, if_pos (by omega)]
          have hmj : i2.val = 2 ^ j.val := by rw [i2_post, if_pos (by omega)]
          have h3 : i3 = i1 ||| i2 := by rw [UScalar.eq_equiv]; exact i3_post1
          subst h3
          rw [b_post, ← pairAdj_masks_iff (denote extent marks) (vert x) ⟨i.val, hi⟩ ⟨j.val, hjK⟩
            hmi hmj]
          exact ⟨fun h3 => ⟨hne, b1_post.mp ‹_›, b2_post.mp ‹_›, h3⟩, fun h => h.2.2.2⟩
        · have hmi : i1.val = 2 ^ i.val := by rw [i1_post, if_pos (by omega)]
          have hmj : i2.val = 2 ^ j.val := by rw [i2_post, if_pos (by omega)]
          simp only [Bool.false_eq_true, false_iff]
          rw [← pairAdj_masks_iff (denote extent marks) (vert x) ⟨i.val, hi⟩ ⟨j.val, hjK⟩
            hmi hmj]
          exact fun h => ‹¬b2 = true› (b2_post.mpr h.2.2.1)
        · have hmi : i1.val = 2 ^ i.val := by rw [i1_post, if_pos (by omega)]
          simp only [Bool.false_eq_true, false_iff]
          rw [pairAdj_shift_iff]
          intro hp
          apply ‹¬b1 = true›
          rw [b1_post, axes_single (i := (⟨i.val, hi⟩ : Fin K.val)) hmi]
          exact ⟨hmi ▸ Nat.pow_lt_pow_right (by norm_num) hi, hp.2.1⟩
      · have hij' : i.val = j.val := by simp at hij; scalar_tac
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        exact fun hp => hp.1 (Fin.ext hij')
    · intro b hb
      step*
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      subst r_post
      have hl : j.val < row.val.length := by simp [hjK]
      rw [Array.set_val_eq, graph.set_get _ _ _ _ hl]
      split_ifs with hkj
      · have hk : k = ⟨j.val, hjK⟩ := Fin.ext hkj
        rw [hk]
        exact hb
      · exact hw k (by omega)
  · refine ⟨by simp, fun k hk => absurd hk (by simp)⟩

/-- `row_at x i`, for an axis `i < K` on admitted inputs: entry `k` is `PairAdj` of the system
seen from `x`, between `i` and `k`. Preconditions: `Admitted` (every caller has passed
`admit`) and `i < K` (`graph_at` calls it under its loop guard). -/
@[step]
theorem table.row_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (i : Usize) (hi : i.val < K.val) (h : Admitted extent marks) :
    table.row_at extent marks x i ⦃ r => ∀ k : Fin K.val,
      (r.val[k.val]! = true ↔ PairAdj ((denote extent marks).shift (vert x)) ⟨i.val, hi⟩ k) ⦄ := by
  unfold table.row_at
  exact table.row_at_loop_spec extent marks x i hi h _

/-! ## `graph_at` and `pair_graph` -/

/-- The loop of `graph_at` fills the rows from row 0 upward. -/
theorem table.graph_at_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (h : Admitted extent marks) (adj : Array (Array Bool K) K) :
    table.graph_at_loop extent marks x adj 0#usize ⦃ r => ∀ i j : Fin K.val,
      ((r.val[i.val]!).val[j.val]! = true ↔
        PairAdj ((denote extent marks).shift (vert x)) i j) ⦄ := by
  unfold table.graph_at_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array (Array Bool K) K × Usize) => K.val - st.2.val)
    (inv := fun (st : Array (Array Bool K) K × Usize) => st.2.val ≤ K.val ∧
      ∀ i j : Fin K.val, i.val < st.2.val →
        ((st.1.val[i.val]!).val[j.val]! = true ↔
          PairAdj ((denote extent marks).shift (vert x)) i j))
    (post := fun r => ∀ i j : Fin K.val,
      ((r.val[i.val]!).val[j.val]! = true ↔ PairAdj ((denote extent marks).shift (vert x)) i j))
    (body := fun (adj1, i1) => table.graph_at_loop.body extent marks x adj1 i1)
    (x := (adj, 0#usize))
  · rintro ⟨adj, i⟩ ⟨hi, hw⟩
    simp only at hi hw
    unfold table.graph_at_loop.body
    dsimp only
    split_ifs with hik
    · have hiK : i.val < K.val := by scalar_tac
      step*
      refine ⟨by scalar_tac, fun k l hk => ?_, by scalar_tac⟩
      subst a1_post
      have hl : i.val < adj.val.length := by simp [hiK]
      rw [Array.set_val_eq, graph.set_get _ _ _ _ hl]
      split_ifs with hki
      · have hk : k = ⟨i.val, hiK⟩ := Fin.ext hki
        rw [hk]
        exact a_post l
      · exact hw k l (by omega)
    · have hiK : i.val = K.val := by scalar_tac
      simp only [WP.spec_ok]
      exact fun k l => hw k l (by omega)
  · refine ⟨by simp, fun i j hi => absurd hi (by simp)⟩

/-- `graph_at x` on admitted inputs is the pair graph of the system seen from `x`: entry
`(i, j)` is `PairAdj` between `i` and `j`. Precondition: `Admitted` (every caller has passed
`admit`). -/
@[step]
theorem table.graph_at_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) (h : Admitted extent marks) :
    table.graph_at extent marks x ⦃ r => ∀ i j : Fin K.val,
      ((r.val[i.val]!).val[j.val]! = true ↔
        PairAdj ((denote extent marks).shift (vert x)) i j) ⦄ := by
  unfold table.graph_at
  exact table.graph_at_loop_spec extent marks x h _

/-- `pair_graph x` answers exactly on admitted inputs, and then returns the pair graph of the
system seen from `x`. -/
@[step]
theorem table.pair_graph_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (x : Array Usize K) :
    table.pair_graph extent marks x ⦃ r => match r with
      | .Ok adj => Admitted extent marks ∧ ∀ i j : Fin K.val,
          ((adj.val[i.val]!).val[j.val]! = true ↔
            PairAdj ((denote extent marks).shift (vert x)) i j)
      | .Err _ => ¬ Admitted extent marks ⦄ := by
  unfold table.pair_graph
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step*
  · step*

end cubical

/-- info: 'cubical.graph.set_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.graph.set_get

/-- info: 'cubical.pairAdj_shift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pairAdj_shift_iff

/-- info: 'cubical.pairAdj_masks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.pairAdj_masks_iff

/-- info: 'cubical.table.row_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.row_at_loop_spec

/-- info: 'cubical.table.row_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.row_at_spec

/-- info: 'cubical.table.graph_at_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.graph_at_loop_spec

/-- info: 'cubical.table.graph_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.graph_at_spec

/-- info: 'cubical.table.pair_graph_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.pair_graph_spec
