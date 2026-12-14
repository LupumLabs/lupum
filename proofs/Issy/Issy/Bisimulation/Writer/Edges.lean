import Issy.Bisimulation.Writer.Evaluation

/-! The packed frame charges a modal node for every target in the selected relation. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP

/-- The full scan budget for one label, summed over all source worlds. -/
def edgeCount (r : Native.Rel) : ℕ :=
  ((List.range r.states.val).map (fun i => (targets (Native.row r i)).length)).sum

/-- The evaluator may short-circuit, and the scratch table may change between worlds. -/
theorem visits_le_edgeCount (r : Native.Rel) (table : ℕ → Slice Bool)
    (base : Std.Usize) (wanted : Bool) :
    ((List.range r.states.val).map (fun i =>
      visits (table i) base wanted (targets (Native.row r i)))).sum ≤ edgeCount r :=
  List.sum_le_sum fun _ _ => visits_le _ _ _ _

private def counted (r : Native.Rel) (n : ℕ) : ℕ :=
  ((List.range n).map (fun i => (targets (Native.row r i)).length)).sum

private theorem counted_succ (r : Native.Rel) (n : ℕ) :
    counted r (n + 1) = counted r n + (targets (Native.row r n)).length := by
  simp [counted, List.range_succ]

private theorem counted_le (r : Native.Rel) (n : ℕ) (hn : n ≤ 64) : counted r n ≤ 4096 := by
  calc
    counted r n ≤ ((List.range n).map (fun _ => 64)).sum := by
      apply List.sum_le_sum
      intro i _
      exact (List.length_filter_le _ _).trans (List.length_range.le)
    _ ≤ 4096 := by
      rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      omega

theorem edgeCount_le (r : Native.Rel) (built : Native.Built r) : edgeCount r ≤ 4096 :=
  counted_le r _ built.bounds.2.1

private theorem count_edges_spec (r : Native.Rel) (built : Native.Built r) :
    or.frame.count_edges ⟨r.states, r.rows⟩ ⦃ n => n.val = edgeCount r ⦄ := by
  have width := built.bounds.2.1
  have capacity : 4096 ≤ Usize.max := by scalar_tac
  unfold or.frame.count_edges or.frame.count_edges_loop
  apply loop.spec_decr_nat
    (measure := fun st : Std.Usize × Std.Usize => r.states.val - st.2.val)
    (inv := fun st => st.2.val ≤ r.states.val ∧ st.1.val = counted r st.2.val)
  · rintro ⟨total, world⟩ ⟨bound, inv⟩
    dsimp only at bound inv
    simp only [or.frame.count_edges_loop.body, or.issy.bisimulation.Steps.impl.states, bind_tc_ok]
    by_cases inside : world < r.states
    · have lt := (UScalar.lt_equiv _ _).mp inside
      obtain ⟨_, read, rfl⟩ := FixedBitRows.index_eq_arow r.rows world (lt.trans_le width)
      obtain ⟨c, pop, val⟩ := count_ones_spec (Native.row r world.val)
      have next : total.val + (UScalar.cast .Usize c).val = counted r (world.val + 1) := by
        rw [counted_succ, inv, U32.cast_Usize_val_eq, val]
        rfl
      obtain ⟨sum, add, eq⟩ := spec_imp_exists
        (Usize.add_spec (x := total) (y := UScalar.cast .Usize c) (by
          rw [next]
          exact (counted_le r _ (Nat.le_trans lt width)).trans capacity))
      obtain ⟨succ, step, succEq⟩ := spec_imp_exists
        (Usize.add_spec (x := world) (y := 1#usize) (by simp; omega))
      have pos : succ.val = world.val + 1 := by simpa using succEq
      unfold Native.row at pop
      simp only [if_pos inside, or.issy.bisimulation.Steps.targets, read, bind_tc_ok,
        pop, lift, add, step, spec_ok, pos]
      exact ⟨⟨lt, eq.trans next⟩, by omega⟩
    · rw [if_neg inside, spec_ok]
      rw [UScalar.lt_equiv] at inside
      rw [show world.val = r.states.val by omega] at inv
      exact inv
  · simp [counted]

/-- The packed branch reads the selected Issy table and returns its exact edge count. -/
theorem label_edges_spec {sys : Slice Native.Rel} {worlds : Std.Usize}
    (built : Constructed sys worlds) (edges label : Std.Usize) (hl : label.val < sys.length) :
    ∃ n, or.frame.Frame.label_edges (packed sys worlds edges) label = ok n ∧
      n.val = edgeCount sys.val[label.val] := by
  let steps : Slice or.issy.bisimulation.Steps :=
    ⟨sys.val.map (fun r => ⟨r.states, r.rows⟩), by rw [List.length_map]; exact Slice.length_ineq _⟩
  obtain ⟨rel, read, eq⟩ := spec_imp_exists (Slice.index_usize_spec steps label
    (by simpa [steps, Slice.length] using hl))
  let r := sys.val[label.val]
  have relEq : rel = ⟨r.states, r.rows⟩ := by rw [eq]; simp [steps, r]
  change ∃ n, (do
    let s ← Slice.index_usize steps label
    or.frame.count_edges s) = ok n ∧ n.val = edgeCount r
  rw [read, bind_tc_ok, relEq]
  exact spec_imp_exists (count_edges_spec r (built _ hl).1)

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.visits_le_edgeCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.visits_le_edgeCount

/-- info: 'Issy.Bisimulation.Writer.edgeCount_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.edgeCount_le

/-- info: 'Issy.Bisimulation.Writer.label_edges_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.label_edges_spec
