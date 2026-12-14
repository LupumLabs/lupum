import Cubical.CountSum

/-! # The table of the count recursion in the extracted kernel

The `@[step]` triple for the generated `table.euler_table` (with its loop), total on every
input, and `euler_table_sound`, its statement against the denoted system.

The loop writes cell `c` with the recursion at the vector of cell `c` (from `digits`), read
from the buffer as it stands. Invariant (`TableBelow`): every vector of the box with a cell
below `c` holds the recursion read from the buffer, and the cells from `c` on are as given.
Writing cell `c` keeps it, since the recursion at a vector reads only cells below its own
(`eulerRec_congr`, `pos_down_lt`): neither the earlier values nor the new one change. After a
refusal (`Overflow`, the only one after validation) the loop stops with `Refused`: the cells
below the refused one hold the recursion and the rest are untouched. At the end the buffer,
extended by zero outside the box, is a table of the recursion (`isEulerTable_of_tableBelow`):
outside the box no cube is legal, since its top `t - 1(∅) = t` is not.

No input reaches a `fail` branch: the write is under `c < out.len`, `c + 1` under `c < n`. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- The buffer holds the count recursion, read from itself, at every vector of the box whose
cell is below `c`. -/
def TableBelow {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (out : Slice I64)
    (c : ℕ) : Prop :=
  ∀ x, InBox extent x → pos extent x < c →
    cellValue extent out x = eulerRec (denote extent marks) (cellValue extent out) x

/-- What `euler_table` leaves after refusing at `x`: the cells below that of `x` hold the
recursion, its value at `x` does not fit `i64`, and the cells from that of `x` on are those of
the input `out`. -/
def Refused {K : Usize} (extent : Array Usize K) (marks : Slice Bool) (out out' : Slice I64) :
    Prop :=
  ∃ x, InBox extent x ∧ TableBelow extent marks out' (pos extent x) ∧
    ¬ (I64.min ≤ eulerRec (denote extent marks) (cellValue extent out') x ∧
      eulerRec (denote extent marks) (cellValue extent out') x ≤ I64.max) ∧
    ∀ j, pos extent x ≤ j → out'.val[j]! = out.val[j]!

namespace count

theorem set_getElem_bang (l : List I64) (c j : ℕ) (v : I64) (hc : c < l.length) :
    (l.set c v)[j]! = if j = c then v else l[j]! := by
  split
  · subst_vars
    exact List.set_getElem!_eq l j j v ⟨hc, rfl⟩
  · exact List.set_getElem!_ne l c j v (Or.inl (Ne.symm ‹_›))

/-- Writing cell `c` changes `cellValue` at the vectors of cell `c` only. -/
theorem cellValue_set {K : Usize} (extent : Array Usize K) (out : Slice I64) (c : Usize)
    (v : I64) (hc : c.val < out.val.length) (x : Fin K.val → ℕ) :
    cellValue extent (out.set c v) x =
      if pos extent x = c.val then v.val else cellValue extent out x := by
  unfold cellValue
  rw [Slice.set_val_eq, set_getElem_bang _ _ _ _ hc]
  split <;> rfl

theorem down_empty {Θ : Type*} [DecidableEq Θ] (t : Θ → ℕ) : down t ∅ = t := by
  funext i
  simp [down]

end count

/-- The loop of `euler_table` over the cells `c` in increasing order: while no value has been
refused, the cells below `c` hold the recursion and the others are as given; after a refusal,
`Refused`. Precondition: `Admitted` and a buffer of `size` cells, which `euler_table` checks. -/
@[local step]
theorem table.euler_table_loop_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (n : Usize) (h : Admitted extent marks) (hn : n.val = size extent)
    (hlen : out.val.length = size extent) :
    table.euler_table_loop extent marks out n .Overflow false 0#usize ⦃ r =>
      r.1.val.length = size extent ∧
      (r.2.2 = false → TableBelow extent marks r.1 (size extent)) ∧
      (r.2.2 = true → r.2.1 = .Overflow ∧ Refused extent marks out r.1) ⦄ := by
  unfold table.euler_table_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Slice I64 × table.KernelError × Bool × Usize) =>
      n.val - st.2.2.2.val)
    (inv := fun (st : Slice I64 × table.KernelError × Bool × Usize) =>
      st.2.2.2.val ≤ n.val ∧ st.1.val.length = size extent ∧
      (st.2.2.1 = false → TableBelow extent marks st.1 st.2.2.2.val ∧
        ∀ j, st.2.2.2.val ≤ j → st.1.val[j]! = out.val[j]!) ∧
      (st.2.2.1 = true → st.2.1 = .Overflow ∧ Refused extent marks out st.1))
    (post := fun (r : Slice I64 × table.KernelError × Bool) =>
      r.1.val.length = size extent ∧
      (r.2.2 = false → TableBelow extent marks r.1 (size extent)) ∧
      (r.2.2 = true → r.2.1 = .Overflow ∧ Refused extent marks out r.1))
    (body := fun (out1, fault1, stop1, c1) =>
      table.euler_table_loop.body extent marks n out1 fault1 stop1 c1)
    (x := (out, .Overflow, false, 0#usize))
  · rintro ⟨buf, fault, stop, c⟩ ⟨hc, hbl, hf, ht⟩
    simp only at hc hbl hf ht
    unfold table.euler_table_loop.body
    step* +splitIte
    have hcs : c.val < size extent := by scalar_tac
    obtain ⟨hin, hpt⟩ := t_post2 hcs
    obtain ⟨htab, hunt⟩ := hf (by simpa using ‹¬stop = true›)
    rcases r with value | e <;> simp only at r_post ⊢
    · have hcl : c < buf.len := by scalar_tac
      have hcl' : c.val < buf.val.length := by scalar_tac
      simp only [hcl, ↓reduceIte]
      step*
      -- The write changes no cell below `c`, so no value of the recursion at cells up to `c`.
      have hcell : ∀ y, pos extent y < c.val →
          cellValue extent x y = cellValue extent buf y := by
        intro y hy
        rw [x_post, count.cellValue_set extent buf c value hcl' y, if_neg (by omega)]
      have hrec : ∀ y, pos extent y ≤ c.val →
          eulerRec (denote extent marks) (cellValue extent x) y =
            eulerRec (denote extent marks) (cellValue extent buf) y :=
        fun y _ => eulerRec_congr extent (denote extent marks) (fun _ hx => hx.1) y
          (fun z _ hz => hcell z (by omega))
      refine ⟨by scalar_tac, by rw [x_post, Slice.set_val_eq, List.length_set, hbl],
        fun _ => ⟨?_, ?_⟩, fun h => absurd h (by simp), by scalar_tac⟩
      · intro y hy hyc
        rw [c1_post] at hyc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hyc with hlt | heq
        · rw [hcell y hlt, htab y hy hlt, hrec y hlt.le]
        · have hyt : y = vert t := pos_injOn hy hin (heq.trans hpt.symm)
          rw [hrec y heq.le, x_post, count.cellValue_set extent buf c value hcl' y, if_pos heq,
            r_post, hyt]
      · intro j hj
        rw [x_post, Slice.set_val_eq, count.set_getElem_bang _ _ _ _ hcl', if_neg (by omega)]
        exact hunt j (by omega)
    · step*
      refine ⟨by scalar_tac, hbl, fun h => absurd h (by simp), fun _ => ⟨r_post.1, vert t, hin,
        by rw [hpt]; exact htab, r_post.2, fun j hj => hunt j (by rw [← hpt]; exact hj)⟩,
        by scalar_tac⟩
  · refine ⟨by simp, hlen,
      fun _ => ⟨fun x _ hx => absurd hx (Nat.not_lt_zero _), fun _ _ => rfl⟩,
      fun h => absurd h (by simp)⟩

/-- `euler_table` on admitted inputs with a buffer of `size` cells fills the buffer with the
count recursion at every vector of the box, or refuses `Overflow` with `Refused` (cells below
the refused one written, the rest untouched); otherwise it refuses the first failed check and
leaves the buffer as it was. Total: no precondition. -/
@[step]
theorem table.euler_table_spec {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) :
    table.euler_table extent marks out ⦃ p => match p.1 with
      | .Ok _ => Admitted extent marks ∧ out.val.length = size extent ∧
          p.2.val.length = size extent ∧ TableBelow extent marks p.2 (size extent)
      | .Err e => (¬ Admitted extent marks ∧ p.2 = out) ∨
          (Admitted extent marks ∧ out.val.length ≠ size extent ∧ e = .Length ∧
            p.2 = out) ∨
          (Admitted extent marks ∧ out.val.length = size extent ∧ e = .Overflow ∧
            p.2.val.length = size extent ∧ Refused extent marks out p.2) ⦄ := by
  unfold table.euler_table
  step
  rcases r with n | e <;> simp only at r_post
  · obtain ⟨hadm, hn⟩ := r_post
    step* +splitIte
  · step*

open Classical in
/-- A buffer holding the recursion at every vector of the box gives a table of the recursion,
extended by zero outside the box: there no cube is legal, since its top `t - 1(∅) = t` is
not. -/
theorem isEulerTable_of_tableBelow {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out : Slice I64) (htab : TableBelow extent marks out (size extent)) :
    IsEulerTable (denote extent marks)
      (fun t => if InBox extent t then cellValue extent out t else 0) := by
  rw [isEulerTable_iff]
  intro t
  have hcongr := eulerRec_congr extent (denote extent marks) (fun _ hx => hx.1) t
    (g := fun t => if InBox extent t then cellValue extent out t else 0)
    (h := cellValue extent out)
    (fun x hx _ => by simp only [if_pos hx])
  rw [hcongr]
  by_cases ht : InBox extent t
  · simp only [if_pos ht]
    exact htab t ht (pos_lt_size ht)
  · simp only [if_neg ht]
    have h0 : t ≠ fun _ => 0 := by
      rintro rfl
      exact ht fun i => Nat.zero_le _
    unfold eulerRec
    rw [if_neg h0]
    symm
    apply Finset.sum_eq_zero
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    have hleg := hA.2.2 ∅ (Finset.empty_subset _)
    rw [count.down_empty] at hleg
    exact absurd hleg.1 ht

/-- The table of the count recursion, with no hypothesis on the system. -/
theorem euler_table_sound {K : Usize} (extent : Array Usize K) (marks : Slice Bool)
    (out out' : Slice I64)
    (h : table.euler_table extent marks out = ok (core.result.Result.Ok (), out')) :
    out'.val.length = size extent ∧ ∃ f : (Fin K.val → ℕ) → ℤ,
      IsEulerTable (denote extent marks) f ∧
        ∀ t : Fin K.val → ℕ, InBox extent t → (out'.val[pos extent t]!).val = f t := by
  classical
  have hs := post_of_ok (table.euler_table_spec extent marks out) h
  simp only at hs
  obtain ⟨_, _, hlen', htab⟩ := hs
  exact ⟨hlen', _, isEulerTable_of_tableBelow extent marks out' htab,
    fun t ht => by simp only [if_pos ht, cellValue]⟩

end cubical

/-- info: 'cubical.count.set_getElem_bang' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.set_getElem_bang

/-- info: 'cubical.count.cellValue_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.cellValue_set

/-- info: 'cubical.count.down_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cubical.count.down_empty

/-- info: 'cubical.table.euler_table_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_table_loop_spec

/-- info: 'cubical.table.euler_table_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.table.euler_table_spec

/-- info: 'cubical.isEulerTable_of_tableBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.isEulerTable_of_tableBelow

/-- info: 'cubical.euler_table_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.euler_table_sound
