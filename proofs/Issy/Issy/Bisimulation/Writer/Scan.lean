import Issy.Bisimulation.Writer.Funs

/-! Correctness and termination of the packed frame's set-bit scan. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std Result ControlFlow WP

/-- A set bit below `j` absorbs the borrow, so subtraction leaves bit `j` intact. -/
private theorem sub_one_above {n i j : ℕ} (set : n.testBit i = true) (lt : i < j) :
    (n - 1).testBit j = n.testBit j := by
  cases n with
  | zero => simp at set
  | succ n =>
    have rem : (n + 1) % 2 ^ j ≠ 0 := by
      intro zero
      have bit := Nat.testBit_mod_two_pow (n + 1) j i
      simp [zero, lt, set] at bit
    rw [Nat.succ_sub_one, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.succ_div_of_mod_ne_zero rem]

private theorem sub_one_at {n i : ℕ} (set : n.testBit i = true)
    (low : ∀ k, k < i → n.testBit k = false) : (n - 1).testBit i = false := by
  induction i generalizing n with
  | zero =>
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
      decide_eq_true_eq, decide_eq_false_iff_not] at set ⊢
    omega
  | succ i ih =>
    have even := low 0 (by omega)
    simp only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
      decide_eq_false_iff_not] at even
    rw [Nat.testBit_succ, show (n - 1) / 2 = n / 2 - 1 by omega]
    rw [Nat.testBit_succ] at set
    exact ih set fun k hk => by rw [← Nat.testBit_succ]; exact low _ (by omega)

/-- Number of target tests, including a successful last test. -/
def visits (table : Slice Bool) (base : Std.Usize) (wanted : Bool) : List ℕ → ℕ
  | [] => 0
  | y :: ys => 1 + if table.val[base.val + y]? = some wanted then 0 else visits table base wanted ys

/-- Count nonempty iterations of the extracted loop body. The final zero-mask
check reads no cell and costs no edge visit. -/
inductive Scan (table : Slice Bool) (base : Std.Usize) (wanted : Bool) : Std.U64 → ℕ → Bool → Prop where
  | empty (mask) : mask.val = 0 →
      or.frame.packed_hit_loop.body table base wanted mask = ok (done false) →
      Scan table base wanted mask 0 false
  | hit (mask) : mask.val ≠ 0 →
      or.frame.packed_hit_loop.body table base wanted mask = ok (done true) →
      Scan table base wanted mask 1 true
  | miss (mask) {next n b} : mask.val ≠ 0 →
      or.frame.packed_hit_loop.body table base wanted mask = ok (cont next) →
      Scan table base wanted next n b → Scan table base wanted mask (1 + n) b

theorem Scan.result {table : Slice Bool} {base : Std.Usize} {wanted b : Bool}
    {mask : Std.U64} {n : ℕ} (h : Scan table base wanted mask n b) :
    or.frame.packed_hit mask table base wanted = ok b := by
  unfold or.frame.packed_hit or.frame.packed_hit_loop
  induction h with
  | empty _ _ step | hit _ _ step => rw [loop.eq_1, step]
  | miss _ _ step _ ih => rw [loop.eq_1, step]; exact ih

theorem Scan.unique {table : Slice Bool} {base : Std.Usize} {wanted a b : Bool}
    {mask : Std.U64} {m n : ℕ} (left : Scan table base wanted mask m a)
    (right : Scan table base wanted mask n b) : m = n ∧ a = b := by
  induction left generalizing n b with
  | empty mask zero step => cases right <;> simp_all
  | hit mask nz step => cases right <;> simp_all
  | miss mask nz step _ ih =>
    cases right with
    | empty _ zero _ => contradiction
    | hit _ _ stop => rw [step] at stop; cases stop
    | miss _ _ next tail =>
      rw [step] at next
      cases next
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

/-- Any increasing enumeration of the row describes the same short-circuit scan.
Clearing the lowest bit consumes exactly the head of that enumeration. -/
theorem packed_trace (mask : Std.U64) (table : Slice Bool) (base : Std.Usize)
    (wanted : Bool) (row : List ℕ) (sorted : row.Pairwise (· < ·))
    (bits : ∀ y, y ∈ row ↔ mask.val.testBit y = true)
    (bound : ∀ y, mask.val.testBit y = true → base.val + y < table.length) :
    ∃ b, Scan table base wanted mask (visits table base wanted row) b ∧
      (b = true ↔ ∃ y ∈ row, table.val[base.val + y]? = some wanted) := by
  induction row generalizing mask with
  | nil =>
    have zero : mask.val = 0 := Nat.eq_of_testBit_eq fun y => by
      simpa using bits y
    exact ⟨false, .empty _ zero (by simp [or.frame.packed_hit_loop.body, zero]), by simp⟩
  | cons y ys ih =>
    obtain ⟨after, order⟩ := List.pairwise_cons.mp sorted
    have set := (bits y).mp List.mem_cons_self
    have nz : mask.val ≠ 0 := by intro h; simp [h] at set
    obtain ⟨count, run, _, first, low⟩ := trailing_zeros_spec mask
    have bit := (first nz).2
    have eq : y = count.val := by
      rcases List.mem_cons.mp ((bits count.val).mpr bit) with eq | mem
      · exact eq.symm
      · rw [low y (after _ mem)] at set
        contradiction
    subst y
    have within := bound _ bit
    have fit : table.length ≤ Usize.max := Slice.length_ineq table
    have cast := U32.cast_Usize_val_eq count
    obtain ⟨pos, add, posEq⟩ := spec_imp_exists
      (Usize.add_spec (x := base) (y := UScalar.cast .Usize count) (by omega))
    rw [cast] at posEq
    obtain ⟨value, read, valueEq⟩ := spec_imp_exists
      (Slice.index_usize_spec table pos (by omega))
    have atCount : table.val[base.val + count.val]? = some value := by
      rw [← posEq, valueEq, List.getElem?_eq_getElem]
    have nonempty : (mask != 0#u64) = true := by simp [nz]
    by_cases hit : value = wanted
    · rw [hit] at atCount read
      rw [visits, if_pos atCount, Nat.add_zero]
      refine ⟨true, .hit _ nz ?_, iff_of_true rfl ⟨_, List.mem_cons_self, atCount⟩⟩
      simp only [or.frame.packed_hit_loop.body, if_pos nonempty, run, lift, bind_tc_ok,
        add, read, ↓reduceIte]
    · obtain ⟨less, sub, lessEq, _⟩ := spec_imp_exists
        (U64.sub_spec (x := mask) (y := 1#u64) (by simp; omega))
      have diff : less.val = mask.val - 1 := by simpa using lessEq
      have tailBits (k : ℕ) : k ∈ ys ↔ (mask &&& less).val.testBit k = true := by
        rw [UScalar.val_and, diff, Nat.testBit_and]
        rcases lt_trichotomy k count.val with lt | same | gt
        · simp [low k lt, show k ∉ ys from fun mem => by have := after _ mem; omega]
        · subst k; simp [sub_one_at bit low, show count.val ∉ ys from fun mem => (after _ mem).false]
        · rw [sub_one_above bit gt, Bool.and_self, ← bits]
          simp [gt.ne']
      obtain ⟨b, trace, result⟩ := ih _ order tailBits fun k hk =>
        bound _ ((bits k).mp (List.mem_cons_of_mem _ ((tailBits k).mpr hk)))
      have miss : table.val[base.val + count.val]? ≠ some wanted := by simp [atCount, hit]
      rw [visits, if_neg miss]
      refine ⟨b, .miss _ nz ?_ trace, result.trans ?_⟩
      · simp only [or.frame.packed_hit_loop.body, if_pos nonempty, run, lift, bind_tc_ok,
          add, read, if_neg hit, sub]
      · simp [or_and_right, exists_or, miss]

/-- All set bits fit the word. In increasing order, each costs at most one test. -/
def targets (mask : Std.U64) : List ℕ :=
  (List.range 64).filter mask.val.testBit

theorem visits_le (table : Slice Bool) (base : Std.Usize) (wanted : Bool) (row : List ℕ) :
    visits table base wanted row ≤ row.length := by
  induction row with
  | nil => exact le_rfl
  | cons _ _ ih => rw [visits, List.length_cons]; split <;> omega

theorem mem_targets (mask : Std.U64) (y : ℕ) : y ∈ targets mask ↔ mask.val.testBit y = true := by
  rw [targets, List.mem_filter, List.mem_range]
  refine and_iff_right_of_imp fun set => ?_
  by_contra ge
  have high := Nat.testBit_lt_two_pow (mask.hBounds.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt ge)))
  rw [high] at set
  contradiction

/-- The packed scan finds exactly the requested values at set bit positions. -/
theorem packed_hit_spec (mask : Std.U64) (table : Slice Bool) (base : Std.Usize)
    (wanted : Bool)
    (bound : ∀ y, mask.val.testBit y = true → base.val + y < table.length) :
    ∃ b, or.frame.packed_hit mask table base wanted = ok b ∧
      (b = true ↔ ∃ y, mask.val.testBit y = true ∧ table.val[base.val + y]? = some wanted) := by
  obtain ⟨b, trace, result⟩ := packed_trace mask table base wanted (targets mask)
    (List.pairwise_lt_range.filter _) (mem_targets mask) bound
  exact ⟨b, trace.result, by simpa only [mem_targets] using result⟩

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.Scan.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Scan.result

/-- info: 'Issy.Bisimulation.Writer.packed_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.packed_trace

/-- info: 'Issy.Bisimulation.Writer.visits_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.visits_le

/-- info: 'Issy.Bisimulation.Writer.packed_hit_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.packed_hit_spec

/-- info: 'Issy.Bisimulation.Writer.Scan.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Scan.unique

/-- info: 'Issy.Bisimulation.Writer.mem_targets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.mem_targets
