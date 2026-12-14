import Issy.Bisimulation.Writer.Funs

/-! The packed evaluator fills one row per formula node. The cell rule may read any
completed row, and the loops preserve the original scratch beyond the filled cells. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP

private def Ready (width : ℕ) (P : ℕ → ℕ → Prop) (scratch : Slice Bool) (i : ℕ) : Prop :=
  ∀ j, j < i → ∀ y, y < width → ∃ b : Bool,
    scratch.val[j * width + y]? = some b ∧ (b = true ↔ P j y)

private structure Filled (width : ℕ) (P : ℕ → ℕ → Prop) (table scratch : Slice Bool)
    (i x : ℕ) : Prop where
  length : scratch.length = table.length
  prior : Ready width P scratch i
  current : ∀ y, y < x → ∃ b : Bool,
    scratch.val[i * width + y]? = some b ∧ (b = true ↔ P i y)
  untouched : ∀ k, i * width + x ≤ k → scratch.val[k]? = table.val[k]?

private theorem before_row {i j width y : ℕ} (hj : j < i) (hy : y < width) :
    j * width + y < i * width := by
  have le := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at le
  exact (Nat.add_lt_add_left hy _).trans_le le

variable {width i x : ℕ} {P : ℕ → ℕ → Prop} {table scratch : Slice Bool}

private theorem Filled.write (h : Filled width P table scratch i x) (k : Std.Usize)
    (pos : k.val = i * width + x) (room : k.val < scratch.length)
    {b : Bool} (value : b = true ↔ P i x) :
    Filled width P table (scratch.set k b) i (x + 1) := by
  refine ⟨by simpa using h.length, ?_, ?_, ?_⟩
  · intro j hj y hy
    have lt := before_row hj hy
    rw [Slice.set_val_eq, List.getElem?_set, if_neg (by omega)]
    exact h.prior j hj y hy
  · intro y hy
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hy) with lt | rfl
    · rw [Slice.set_val_eq, List.getElem?_set, if_neg (by omega)]
      exact h.current y lt
    · exact ⟨b, by rw [← pos]; exact List.getElem?_set_self room, value⟩
  · intro j hj
    rw [Slice.set_val_eq, List.getElem?_set, if_neg (by omega)]
    exact h.untouched j (by omega)

private theorem Filled.next (h : Filled width P table scratch i width) :
    Filled width P table scratch (i + 1) 0 := by
  refine ⟨h.length, ?_, fun _ hy => by omega, ?_⟩
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact h.prior j lt
    · exact h.current
  · simpa only [Nat.succ_mul, Nat.add_zero] using h.untouched

theorem row_base (index worlds : Std.Usize) (n : ℕ) (table : Slice Bool)
    (inside : index.val < n) (positive : 0 < worlds.val)
    (capacity : n * worlds.val ≤ table.length) :
    ∃ base, index * worlds = ok base ∧ base.val = index.val * worlds.val ∧
      base.val + worlds.val ≤ table.length := by
  have room := (Nat.mul_le_mul_right worlds.val (Nat.succ_le_of_lt inside)).trans capacity
  rw [Nat.succ_mul] at room
  have fit : table.length ≤ Usize.max := Slice.length_ineq _
  have lt : index.val * worlds.val < table.length := by omega
  obtain ⟨base, call, eq⟩ := spec_imp_exists
    (Usize.mul_spec (x := index) (y := worlds) (lt.le.trans fit))
  exact ⟨base, call, eq, by rwa [eq]⟩

private theorem bump (x limit : Std.Usize) (lt : x.val < limit.val) :
    ∃ y, x + 1#usize = ok y ∧ y.val = x.val + 1 := by
  have fit : limit.val ≤ Usize.max := by scalar_tac
  obtain ⟨y, call, eq⟩ := spec_imp_exists
    (Usize.add_spec (x := x) (y := 1#usize) (by simpa using Nat.le_trans lt fit))
  exact ⟨y, call, by simpa using eq⟩

open or.query

private theorem fill_row (system : or.frame.Frame) (atoms : Std.Usize) (values : Slice Bool)
    (node : or.formula.Node) (base : Std.Usize)
    (eq : base.val = i * system.worlds.val) (room : base.val + system.worlds.val ≤ table.length)
    (start : Filled system.worlds.val P table scratch i 0)
    (cell : ∀ x : Std.Usize, x.val < system.worlds.val → ∀ s : Slice Bool,
      s.length = table.length → Ready system.worlds.val P s i →
      ∃ b : Bool, evaluate_cell system atoms values node s x = ok b ∧ (b = true ↔ P i x.val)) :
    evaluate_row system atoms values node scratch base
      ⦃ out => Filled system.worlds.val P table out (i + 1) 0 ⦄ := by
  unfold evaluate_row evaluate_row_loop
  apply loop.spec_decr_nat
    (measure := fun st : Slice Bool × Std.Usize => system.worlds.val - st.2.val)
    (inv := fun st => st.2.val ≤ system.worlds.val ∧
      Filled system.worlds.val P table st.1 i st.2.val)
  · rintro ⟨s, x⟩ ⟨bound, inv⟩
    dsimp only at bound inv
    simp only [evaluate_row_loop.body, or.frame.Frame.impl.worlds, bind_tc_ok]
    by_cases lt : x < system.worlds
    · rw [if_pos lt]
      rw [UScalar.lt_equiv] at lt
      obtain ⟨b, read, value⟩ := cell x lt s inv.length inv.prior
      have inside : base.val + x.val < s.length := by
        rw [inv.length]
        exact (Nat.add_lt_add_left lt _).trans_le room
      obtain ⟨k, add, pos⟩ := spec_imp_exists
        (Usize.add_spec (x := base) (y := x) (inside.le.trans (Slice.length_ineq s)))
      rw [← pos] at inside
      obtain ⟨_, write, rfl⟩ := spec_imp_exists (Slice.update_spec s k b inside)
      obtain ⟨y, step, succ⟩ := bump x system.worlds lt
      simp only [read, add, write, step, bind_tc_ok, spec_ok, succ]
      exact ⟨⟨lt, inv.write k (by rw [pos, eq]) inside value⟩, by omega⟩
    · rw [if_neg lt, spec_ok]
      rw [UScalar.lt_equiv] at lt
      rw [show x.val = system.worlds.val by omega] at inv
      exact inv.next
  · exact ⟨by simp, by simpa using start⟩

/-- A rule for a single cell given earlier rows suffices for the whole evaluation.
The returned offset selects the last row. Scratch beyond the table is unchanged. -/
theorem evaluate_nodes_spec (system : or.frame.Frame) (atoms : Std.Usize) (values : Slice Bool)
    (nodes : Slice or.formula.Node) (table : Slice Bool) (P : ℕ → ℕ → Prop)
    (nonempty : 0 < nodes.length) (positive : 0 < system.worlds.val)
    (capacity : nodes.length * system.worlds.val ≤ table.length)
    (cell : ∀ i (hi : i < nodes.length) (x : Std.Usize), x.val < system.worlds.val →
      ∀ scratch : Slice Bool, scratch.length = table.length →
      (∀ j, j < i → ∀ y, y < system.worlds.val → ∃ b : Bool,
        scratch.val[j * system.worlds.val + y]? = some b ∧ (b = true ↔ P j y)) →
      ∃ b : Bool, evaluate_cell system atoms values nodes.val[i] scratch x = ok b ∧
        (b = true ↔ P i x.val)) :
    ∃ (offset : Std.Usize) (out : Slice Bool),
      evaluate_nodes system atoms values nodes table = ok (offset, out) ∧
      offset.val = (nodes.length - 1) * system.worlds.val ∧ out.length = table.length ∧
      (∀ i, i < nodes.length → ∀ x, x < system.worlds.val → ∃ b : Bool,
        out.val[i * system.worlds.val + x]? = some b ∧ (b = true ↔ P i x)) ∧
      (∀ k, nodes.length * system.worlds.val ≤ k → out.val[k]? = table.val[k]?) := by
  have spec : evaluate_nodes_loop system.worlds system.labels system.edges system.relations
      atoms values nodes table system.worlds 0#usize
      ⦃ out => Filled system.worlds.val P table out nodes.length 0 ⦄ := by
    unfold evaluate_nodes_loop
    apply loop.spec_decr_nat
      (measure := fun st : Slice Bool × Std.Usize => nodes.length - st.2.val)
      (inv := fun st => st.2.val ≤ nodes.length ∧
        Filled system.worlds.val P table st.1 st.2.val 0)
    · rintro ⟨s, index⟩ ⟨bound, inv⟩
      dsimp only at bound inv
      dsimp only [evaluate_nodes_loop.body]
      by_cases lt : index < nodes.len
      · rw [if_pos lt]
        rw [UScalar.lt_equiv] at lt
        obtain ⟨next, step, succ⟩ := bump index nodes.len lt
        rw [Slice.len_val] at lt
        obtain ⟨_, read, rfl⟩ := spec_imp_exists (Slice.index_usize_spec nodes index lt)
        obtain ⟨base, mul, eq, room⟩ :=
          row_base index system.worlds nodes.length table lt positive capacity
        obtain ⟨out, run, filled⟩ := spec_imp_exists
          (fill_row system atoms values nodes.val[index.val] base eq room inv (cell index.val lt))
        simp only [read, mul, run, step, bind_tc_ok, spec_ok, succ]
        exact ⟨⟨lt, filled⟩, by omega⟩
      · rw [if_neg lt, spec_ok]
        rw [UScalar.lt_equiv, Slice.len_val] at lt
        rwa [show index.val = nodes.length by omega] at inv
    · exact ⟨by simp, rfl, fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ => rfl⟩
  obtain ⟨out, run, filled⟩ := spec_imp_exists spec
  obtain ⟨last, sub, eq, _⟩ := spec_imp_exists
    (Usize.sub_spec (x := nodes.len) (y := 1#usize) (by simpa using Nat.succ_le_of_lt nonempty))
  have pos : last.val = nodes.length - 1 := by simpa using eq
  obtain ⟨offset, mul, value, _⟩ :=
    row_base last system.worlds nodes.length table (by omega) positive capacity
  refine ⟨offset, out, ?_, by rw [value, pos], filled.length, filled.prior, filled.untouched⟩
  simp only [evaluate_nodes, or.frame.Frame.impl.worlds, run, sub, mul, bind_tc_ok]

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.evaluate_nodes_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.evaluate_nodes_spec

/-- info: 'Issy.Bisimulation.Writer.row_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.row_base
