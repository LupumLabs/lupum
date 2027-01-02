import Anna.Enumeration
import Anna.Limits

/-! A Rust string already fits a slice and is UTF-8. The two const
    scans check for escaping and for repeated field names. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.shape_summary Anna.Spellings
open Anna.Characters (Raw)
open Anna.Limits (Checked)

namespace Anna.KeyChecks

private theorem byte (b : Std.U8) :
    ∃ v, needs_escape b = ok v ∧ (v = false ↔ Raw b) := by
  have num (n : Nat) : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := rfl
  unfold needs_escape
  split
  all_goals try split_ifs
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp [Raw, UScalar.eq_equiv, UScalar.le_equiv, num] at * <;> omega

theorem plain_exact (x : Slice Std.U8) :
    ∃ v, plain x = ok v ∧ (v = true ↔ ∀ b ∈ x.val, Raw b) := by
  let inv := fun i : Std.Usize => i.val ≤ x.val.length ∧ ∀ b ∈ x.val.take i.val, Raw b
  suffices run : plain x ⦃ v => v = true ↔ ∀ b ∈ x.val, Raw b ⦄ from spec_imp_exists run
  unfold plain plain_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => x.val.length - i.val)
  · rintro i ⟨le, seen⟩
    simp only [plain_loop.body]
    by_cases lt : i < x.len
    · have valid : i.val < x.val.length := by simpa using lt
      obtain ⟨b, get, eq⟩ := spec_imp_exists (x.index_usize_spec i valid)
      obtain ⟨v, test, good⟩ := byte b
      simp only [lt, ite_true, get, bind_tc_ok, test]
      cases check : v with
      | true =>
        simp only [ite_true, spec_ok, Bool.false_eq_true, false_iff]
        intro all
        have bad := good.mpr (all b (by rw [eq]; exact List.getElem_mem _))
        exact Bool.false_ne_true (bad.symm.trans check)
      | false =>
        obtain ⟨j, inc, val⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by
            rw [UScalar.max_USize_eq]; exact valid.trans_le x.length_ineq))
        have succ : j.val = i.val + 1 := by simpa using val
        simp only [Bool.false_eq_true, ite_false, inc, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [succ, List.take_succ_eq_append_getElem valid, ← eq]
        intro c mem
        rcases List.mem_append.mp mem with prev | last
        · exact seen c prev
        · obtain rfl := List.mem_singleton.mp last
          exact good.mp check
    · have end_ : x.val.length ≤ i.val := by simpa using lt
      rw [List.take_of_length_le end_] at seen
      simp only [lt, ite_false, spec_ok, true_iff]
      exact seen
  · simp [inv]

/-- info: 'Anna.KeyChecks.plain_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plain_exact

def RustStr (x : Str) := Utf8.Text (raw x) ∧ (raw x).length ≤ Routes.sliceMax.val

theorem check_name (x : Str) (valid : RustStr x) :
    Checked (assert_plain x) (Alternatives.Plain x) (fun _ => True) := by
  obtain ⟨v, run, good⟩ := plain_exact x
  simp only [assert_plain, run, bind_tc_ok, massert]
  split
  · exact .inl ⟨⟨valid.1, good.mp (by assumption), valid.2⟩, (), rfl, trivial⟩
  · rename_i bad
    exact .inr ⟨fun h => bad (good.mpr h.plain), rfl⟩

/-- info: 'Anna.KeyChecks.check_name' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_name

theorem same_exact (x y : Slice Std.U8) :
    ∃ v, same_name x y = ok v ∧ (v = true ↔ x.val = y.val) := by
  simp only [same_name, bne_iff_ne, ne_eq, UScalar.eq_equiv, Slice.len_val, Slice.length]
  by_cases size : x.val.length = y.val.length
  · simp only [size, not_true_eq_false, ite_false]
    let inv := fun i : Std.Usize => i.val ≤ x.val.length ∧ x.val.take i.val = y.val.take i.val
    suffices run : same_name_loop x y 0#usize ⦃ v => v = true ↔ x.val = y.val ⦄ from
      spec_imp_exists run
    unfold same_name_loop
    apply loop.spec_decr_nat (inv := inv) (measure := fun i => x.val.length - i.val)
    · rintro i ⟨le, seen⟩
      simp only [same_name_loop.body]
      by_cases lt : i < x.len
      · have l : i.val < x.val.length := by simpa using lt
        have r : i.val < y.val.length := by omega
        obtain ⟨a, left, av⟩ := spec_imp_exists (x.index_usize_spec i l)
        obtain ⟨b, right, bv⟩ := spec_imp_exists (y.index_usize_spec i r)
        simp only [lt, ite_true, left, right, bind_tc_ok, bne_iff_ne]
        by_cases same : a = b
        · obtain ⟨j, inc, val⟩ := spec_imp_exists
            (UScalar.add_spec (x := i) (y := 1#usize) (by
              rw [UScalar.max_USize_eq]; exact l.trans_le x.length_ineq))
          have succ : j.val = i.val + 1 := by simpa using val
          simp only [same, ne_eq, not_true_eq_false, ite_false, inc, bind_tc_ok, spec_ok]
          exact ⟨⟨by omega, by rw [succ, List.take_succ_eq_append_getElem l,
            List.take_succ_eq_append_getElem r, ← av, ← bv, same, seen]⟩, by omega⟩
        · simp only [same, ne_eq, not_false_eq_true, ite_true, spec_ok, Bool.false_eq_true, false_iff]
          intro h
          exact same (by rw [av, bv]; simp [h])
      · have end_ : x.val.length ≤ i.val := by simpa using lt
        rw [List.take_of_length_le end_, List.take_of_length_le (size ▸ end_)] at seen
        simp only [lt, ite_false, spec_ok, seen]
    · simp [inv]
  · exact ⟨false, by simp [size], by simp [mt (congrArg List.length) size]⟩

/-- info: 'Anna.KeyChecks.same_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_exact

/-- The driver checks each earlier key against each later one. -/
theorem unique {F : Type} (key : F → Str) (fields : List F) :
    fields.Pairwise (fun f g => distinct (key f) (key g) = ok ()) ↔
    (fields.map fun f => raw (key f)).Nodup := by
  have compare (x y : Str) : distinct x y = ok () ↔ raw x ≠ raw y := by
    obtain ⟨v, run, good⟩ := same_exact x y
    simp only [distinct, run, bind_tc_ok, massert, raw]
    split <;> simp_all
  simp only [List.Nodup, List.pairwise_map, compare]

/-- info: 'Anna.KeyChecks.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique

end Anna.KeyChecks
