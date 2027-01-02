import Anna.Flags

/-! Byte classes are predicates on all 256 byte values. An inverted
    range and an empty set both denote the empty class. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.classes

namespace Anna.Classes

def Allows : Class → Std.U8 → Prop
  | .Range lo hi, b => lo.val ≤ b.val ∧ b.val ≤ hi.val
  | .Mask m, b => Flags.Allowed b.val m.val
  | .Set xs, b => b ∈ xs.val
  | .Plain, b => 32 ≤ b.val ∧ b.val ≤ 127 ∧ b.val ≠ 34 ∧ b.val ≠ 92

def Share (a b : Class) : Prop := ∃ byte, Allows a byte ∧ Allows b byte

private theorem member (b : Std.U8) (xs : List Std.U8) :
    List.anyM (core.cmp.PartialEqU8.eq b) xs = ok (decide (b ∈ xs)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.anyM]
    have eq : core.cmp.PartialEqU8.eq b x = ok (decide (b = x)) := rfl
    rw [eq]
    by_cases h : b = x
    · simp only [h, decide_true, bind_tc_ok, List.mem_cons, true_or]
      rfl
    · simp only [h, decide_false, bind_tc_ok, ih, List.mem_cons, false_or]

theorem allows (a : Class) (b : Std.U8) :
    ∃ found, a.allows b = ok found ∧ (found = true ↔ Allows a b) := by
  cases a with
  | Range lo hi =>
    simp only [Class.allows, Allows, UScalar.le_equiv]
    split <;> simp_all
  | Mask m =>
    simp only [Class.allows, lift, bind_tc_ok, Allows]
    refine ⟨_, rfl, ?_⟩
    rw [decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and, Flags.mask_eq]
  | Set xs => exact ⟨_, member _ _, by simp [Allows]⟩
  | Plain =>
    have num (n : Nat) : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := rfl
    simp only [Class.allows, Allows, UScalar.le_equiv]
    split_ifs <;> simp only [bind_tc_ok, ite_true, Bool.false_eq_true, ite_false]
    · split <;> simp_all [UScalar.eq_equiv]
    all_goals simp_all

/-- info: 'Anna.Classes.allows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allows

theorem accepts_any (a : Class) (xs : Slice Std.U8) :
    ∃ found, a.accepts_any xs = ok found ∧ (found = true ↔ Share (.Set xs) a) := by
  let inv := fun i : Std.Usize => i.val ≤ xs.val.length ∧
    ∀ b ∈ xs.val.take i.val, ¬ Allows a b
  suffices result : a.accepts_any xs ⦃ found => found = true ↔ Share (.Set xs) a ⦄
      from spec_imp_exists result
  unfold Class.accepts_any Class.accepts_any_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => xs.val.length - i.val)
  · rintro i ⟨le, seen⟩
    simp only [Class.accepts_any_loop.body]
    by_cases more : i < xs.len
    · have lt : i.val < xs.val.length := by simpa using more
      obtain ⟨b, read, value⟩ := spec_imp_exists (xs.index_usize_spec i lt)
      obtain ⟨found, call, test⟩ := allows a b
      simp only [more, ite_true, read, call, bind_tc_ok]
      cases verdict : found with
      | true =>
        simp only [ite_true, spec_ok, true_iff]
        exact ⟨b, show b ∈ xs.val by rw [value]; exact List.getElem_mem lt, test.mp verdict⟩
      | false =>
        obtain ⟨n, add, size⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have next : n.val = i.val + 1 := by simpa using size
        simp only [Bool.false_eq_true, ite_false, add, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next, List.take_succ_eq_append_getElem lt, ← value]
        intro c mem
        rcases List.mem_append.mp mem with old | last
        · exact seen c old
        · obtain rfl := List.mem_singleton.mp last
          exact fun h => Bool.false_ne_true (verdict.symm.trans (test.mpr h))
    · have ge : xs.val.length ≤ i.val := by simpa using more
      rw [List.take_of_length_le ge] at seen
      simp only [more, ite_false, spec_ok, Bool.false_eq_true, false_iff]
      exact fun ⟨b, mem, valid⟩ => seen b mem valid
  · simp [inv]

/-- info: 'Anna.Classes.accepts_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms accepts_any

end Anna.Classes
