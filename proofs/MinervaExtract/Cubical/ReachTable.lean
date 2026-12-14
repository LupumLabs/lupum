import Cubical.ReachBack
import Cubical.Certified

/-! # The reach table of the extracted kernel

Hoare triples for the generated `table.reach.reached_at` and `table.reach.reach_table`, and
`reach_table_sound`, `reach_table_ok`, `reach_table_err` and `reach_table_total`, the
statements against the denoted system.

* `reached_iff` (pure): `Reached S v ↔ S.legal v ∧ (v = 0 ∨ ∃ i, 0 < v i ∧ Reached S (down v
  {i}))`, by cutting the last letter of a run.
* `table.reach.reached_at_spec` (needs `Admitted`, `v` in the box, `seen` of `size` cells
  right below the cell of `v`): `r = true ↔ Reached (denote extent marks) (vert v)`.
* `table.reach.reach_table_spec` (total): on `Ok`, admitted inputs, a buffer of `size` cells,
  and the output marks exactly the reached vectors of the box; on `Err`, the buffer unchanged,
  and the inputs are not admitted or the buffer has the wrong length.

The `else ok out` branch of the loop (`c ≥ out.len`) is dead: `c < n = out.len`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-! ## Cutting the last letter of a run -/

/-- A vector is reached iff it is legal and is the origin or one step above a reached
vector. -/
theorem reached_iff {Θ : Type*} [DecidableEq Θ] (S : VSys Θ) (v : Θ → ℕ) :
    Reached S v ↔ S.legal v ∧ (v = 0 ∨ ∃ i, 0 < v i ∧ Reached S (down v {i})) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨isRun_legal hr, ?_⟩
    rcases List.eq_nil_or_concat r with rfl | ⟨L, b, rfl⟩
    · exact Or.inl vec_nil
    · right
      simp only [List.concat_eq_append] at hr ⊢
      refine ⟨b, by simp [vec], L, isRun_of_prefix hr (List.prefix_append _ _), ?_⟩
      funext j
      simp only [down, Finset.mem_singleton, vec, List.count_append]
      split_ifs with hj
      · subst hj
        simp
      · simp [Ne.symm hj]
  · rintro ⟨hl, rfl | ⟨i, hi, r, hr, hrv⟩⟩
    · refine ⟨[], fun u hu => ?_, vec_nil⟩
      simp only [List.inits, List.mem_singleton] at hu
      subst hu
      rwa [vec_nil]
    · have heq : vec (r ++ [i]) = v := by
        funext j
        rw [vec_append, Pi.add_apply, hrv]
        simp only [down, Finset.mem_singleton, vec]
        split_ifs with hj
        · subst hj
          simp only [List.count_singleton_self]
          omega
        · simp [Ne.symm hj]
      exact ⟨r ++ [i], isRun_append_singleton.mpr ⟨hr, by rwa [heq]⟩, heq⟩

/-! ## `reached_at` -/

/-- Raising one cell of a slice of flags. -/
theorem set_get (l : List Bool) (i j : ℕ) (b : Bool) (hi : i < l.length) :
    (l.set i b)[j]! = if j = i then b else l[j]! := by
  split
  · subst_vars
    exact List.set_getElem!_eq l j j b ⟨hi, rfl⟩
  · exact List.set_getElem!_ne l i j b (Or.inl (Ne.symm ‹_›))

/-- On admitted inputs, with `seen` of `size` cells that marks exactly the reached vectors at
every cell below the cell of `v`, `reached_at v` decides whether `v` is reached. -/
@[step]
theorem table.reach.reached_at_spec {K : Usize} (extent : Array Usize K)
    (marks seen : Slice Bool) (v : Array Usize K) (h : Admitted extent marks)
    (hv : InBox extent (vert v)) (hl : seen.val.length = size extent)
    (hs : ∀ j < pos extent (vert v),
      (seen.val[j]! = true ↔ Reached (denote extent marks) (digitsOf extent j))) :
    table.reach.reached_at extent marks seen v ⦃ r =>
      (r = true ↔ Reached (denote extent marks) (vert v)) ⦄ := by
  unfold table.reach.reached_at
  step as ⟨b, hb⟩
  rw [reached_iff]
  split_ifs with hb'
  · have hleg := hb.mp hb'
    step as ⟨b1, hb1⟩
    split_ifs with hb1'
    · simp only [WP.spec_ok, true_iff]
      refine ⟨hleg, Or.inl ?_⟩
      rw [hb1.mp hb1']
      rfl
    · have hne : vert v ≠ 0 := fun h0 => hb1' (hb1.mpr (by rw [h0]; rfl))
      apply WP.spec_bind (table.reach.back_spec extent seen v h.1 h.2.1 hv)
      intro o ho
      simp only [WP.spec_ok, hleg, true_and, hne, false_or]
      have key : ∀ i : Fin K.val, Earlier extent seen (vert v) i ↔
          0 < vert v i ∧ Reached (denote extent marks) (down (vert v) {i}) := by
        intro i
        unfold Earlier
        constructor
        · rintro ⟨hp, hlt, hseen⟩
          have hd := pos_down_lt extent (A := {i}) (by simpa using hp) (by simp)
          have := (hs _ hd).mp hseen
          rw [digitsOf_pos (inBox_down hv _)] at this
          exact ⟨hp, this⟩
        · rintro ⟨hp, hr⟩
          have hd := pos_down_lt extent (A := {i}) (by simpa using hp) (by simp)
          have hpv := pos_lt_size hv
          refine ⟨hp, by omega, (hs _ hd).mpr ?_⟩
          rwa [digitsOf_pos (inBox_down hv _)]
      rcases o with _ | j <;> simp only at ho
      · simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
        exact fun i hp hr => ho i ((key i).mpr ⟨hp, hr⟩)
      · simp only [Option.isSome_some, true_iff]
        obtain ⟨hj, he, _⟩ := ho
        exact ⟨_, (key _).mp he⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
    exact fun hleg => absurd (hb.mpr hleg) hb'

/-! ## `reach_table` -/

/-- The loop of `reach_table` fills the cells in index order; cell `c` reads only cells
below it. -/
theorem table.reach.reach_table_loop_spec {K : Usize} (extent : Array Usize K)
    (marks out : Slice Bool) (n : Usize) (h : Admitted extent marks)
    (hn : n.val = size extent) (hl : out.val.length = n.val) :
    table.reach.reach_table_loop extent marks out n 0#usize ⦃ out' =>
      out'.val.length = size extent ∧ ∀ j < size extent,
        (out'.val[j]! = true ↔ Reached (denote extent marks) (digitsOf extent j)) ⦄ := by
  unfold table.reach.reach_table_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Slice Bool × Usize) => n.val - st.2.val)
    (inv := fun (st : Slice Bool × Usize) => st.2.val ≤ n.val ∧ st.1.val.length = n.val ∧
      ∀ j < st.2.val,
        (st.1.val[j]! = true ↔ Reached (denote extent marks) (digitsOf extent j)))
    (post := fun out' => out'.val.length = size extent ∧ ∀ j < size extent,
        (out'.val[j]! = true ↔ Reached (denote extent marks) (digitsOf extent j)))
    (body := fun (out1, c1) => table.reach.reach_table_loop.body extent marks n out1 c1)
    (x := (out, 0#usize))
  · rintro ⟨out, c⟩ ⟨hc, hl, hw⟩
    simp only at hc hl hw
    unfold table.reach.reach_table_loop.body
    dsimp only
    by_cases hcn : c < n
    · rw [if_pos hcn]
      have hcn' : c.val < n.val := hcn
      step as ⟨v, hv1, hv2⟩
      obtain ⟨hvin, hvpos⟩ := hv2 (by omega)
      apply WP.spec_bind (table.reach.reached_at_spec extent marks out v h hvin (by omega)
        (by rw [hvpos]; exact hw))
      intro r hr
      have hco : c < out.len := (lt_len_iff out c).mpr (by omega)
      simp only [hco, ↓reduceIte]
      step as ⟨out1, hout1⟩
      step as ⟨c1, hc1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hout1, Slice.set_val_eq, List.length_set, hl]
      · intro j hj
        rw [hout1, Slice.set_val_eq, set_get _ _ _ _ (by omega)]
        split_ifs with hjc
        · rw [hjc, hr, ← hv1]
        · exact hw j (by omega)
    · rw [if_neg hcn]
      have hcn' : c.val = n.val := by
        have : ¬ c.val < n.val := hcn
        omega
      simp only [WP.spec_ok]
      refine ⟨by omega, fun j hj => hw j (by omega)⟩
  · exact ⟨by simp, hl, fun j hj => absurd hj (by simp)⟩

/-- `reach_table` is total. On `Ok`: admitted inputs, a buffer of `size` cells, and the
output marks exactly the reached vectors of the box. On `Err`: the buffer unchanged, and the
inputs are not admitted or the buffer has the wrong length. -/
@[step]
theorem table.reach.reach_table_spec {K : Usize} (extent : Array Usize K)
    (marks out : Slice Bool) :
    table.reach.reach_table extent marks out ⦃ p => match p.1 with
      | .Ok _ => Admitted extent marks ∧ out.val.length = size extent ∧
          p.2.val.length = size extent ∧ ∀ x : Fin K.val → ℕ, InBox extent x →
            (p.2.val[pos extent x]! = true ↔ Reached (denote extent marks) x)
      | .Err _ => p.2 = out ∧ (¬ Admitted extent marks ∨ out.val.length ≠ size extent) ⦄ := by
  unfold table.reach.reach_table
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
      apply WP.spec_bind (table.reach.reach_table_loop_spec extent marks out n hadm hn
        (hlen.trans hn.symm))
      rintro out' ⟨hl', hw⟩
      simp only [WP.spec_ok]
      refine ⟨hadm, hlen, hl', fun x hx => ?_⟩
      have := hw _ (pos_lt_size hx)
      rwa [digitsOf_pos hx] at this
    · have hb : (out.len != n) = true := by
        rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val]
        exact fun h => hlen (h.trans hn)
      simp only [hb, ↓reduceIte, WP.spec_ok]
      exact ⟨trivial, Or.inr hlen⟩
  · step*

/-! ## The reach table against the denoted system -/

/-- The table marks exactly the reached vectors. -/
theorem reach_table_sound {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out out' : Slice Bool)
    (h : table.reach.reach_table extent marks out = ok (core.result.Result.Ok (), out')) :
    Admitted extent marks ∧ out.val.length = size extent ∧ out'.val.length = size extent ∧
      ∀ x : Fin K.val → ℕ, InBox extent x →
        (out'.val[pos extent x]! = true ↔ Reached (denote extent marks) x) := by
  have hs := post_of_ok (table.reach.reach_table_spec extent marks out) h
  exact hs

/-- Admitted inputs with a buffer of the right length are answered. -/
theorem reach_table_ok {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice Bool) (ha : Admitted extent marks) (hl : out.val.length = size extent) :
    ∃ out', table.reach.reach_table extent marks out = ok (core.result.Result.Ok (), out') := by
  obtain ⟨⟨r, out'⟩, h⟩ := ok_of_spec (table.reach.reach_table_spec extent marks out)
  have hs := post_of_ok (table.reach.reach_table_spec extent marks out) h
  rcases r with ⟨⟩ | e
  · exact ⟨out', h⟩
  · simp only at hs
    rcases hs.2 with h' | h'
    · exact absurd ha h'
    · exact absurd hl h'

/-- A refusal leaves the buffer as it was. -/
theorem reach_table_err {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out out' : Slice Bool) (e : table.KernelError)
    (h : table.reach.reach_table extent marks out = ok (core.result.Result.Err e, out')) :
    out' = out :=
  (post_of_ok (table.reach.reach_table_spec extent marks out) h).1

/-- No panic and no divergence, on any input. -/
theorem reach_table_total {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice Bool) : ∃ r, table.reach.reach_table extent marks out = ok r :=
  ok_of_spec (table.reach.reach_table_spec extent marks out)

end cubical

/-- info: 'cubical.reached_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reached_iff

/-- info: 'cubical.set_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.set_get

/-- info: 'cubical.table.reach.reached_at_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.reached_at_spec

/-- info: 'cubical.table.reach.reach_table_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.reach_table_loop_spec

/-- info: 'cubical.table.reach.reach_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.reach.reach_table_spec

/-- info: 'cubical.reach_table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reach_table_sound

/-- info: 'cubical.reach_table_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reach_table_ok

/-- info: 'cubical.reach_table_err' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reach_table_err

/-- info: 'cubical.reach_table_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reach_table_total
