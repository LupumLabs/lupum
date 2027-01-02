import Anna.Plain

/-! A text shape can finish a plain name exactly when its character
    budget reaches the closing quote. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.common Anna.Paths Anna.Pairs Anna.Overlap Anna.Routes Anna.Quoted

namespace Anna.Names

private theorem at_limit {xs : Bytes} {n : Std.Usize} {limit : Nat} (lt : n.val < xs.length)
    (no_quote : quote ∉ xs) (bound : xs.length ≤ sliceMax.val)
    (valid : Plain (xs.take n.val)) (size : chars (xs.take n.val) = limit) :
    ∃ c, Common.named n false = ok c ∧
      Implements (both (Name xs) (StringOf limit)) c := by
  subst limit
  apply cut lt.le bound
  · exact ⟨_, valid.fits le_rfl, List.cons_prefix_cons.mpr ⟨rfl, List.prefix_append _ _⟩⟩
  · intro y z good l r
    by_contra! longer
    have short : quote :: xs.take n.val <+: wrap xs :=
      List.cons_prefix_cons.mpr ⟨rfl, (List.take_prefix _ xs).trans (List.prefix_append _ _)⟩
    have len : (xs.take n.val).length = n.val := by simp [min_eq_left lt.le]
    have pre := (List.prefix_of_prefix_length_le short l (by simp [len]; omega)).trans r
    cases y with
    | nil => cases good
    | cons b ys =>
      obtain ⟨rfl, seen⟩ := List.cons_prefix_cons.mp pre
      have body := valid.exhausted good.2 seen
      subst ys
      have diff := ends no_quote (show quote ∉ xs.take n.val from
        fun mem => no_quote (List.mem_of_mem_take mem)) (by omega)
      have bad := mismatch diff l r
      omega

private theorem continuation (d : Std.U8) :
    (if 128#u8 ≤ d then if d ≤ 191#u8 then ok true else ok false else ok false) =
      ok (!lead d) := by
  simp only [UScalar.le_equiv]
  split_ifs <;> simp [lead] at * <;> omega

theorem name_text (x : Slice Std.U8) (limit : Std.Usize) (valid : Utf8.Text x.val)
    (raw : ∀ b ∈ x.val, Characters.Raw b) (bound : x.val.length ≤ sliceMax.val) :
    ∃ c, Common.name_text x limit = ok c ∧
      Implements (both (Name x.val) (StringOf limit.val)) c := by
  have plain := plain_of_text valid raw
  have no_quote : quote ∉ x.val := fun h => (raw _ h).2.1 rfl
  let inv := fun p : Std.Usize × Std.Usize => p.2.val ≤ x.val.length ∧
    chars (x.val.take p.2.val) + p.1.val = limit.val
  suffices result : Common.name_text x limit
      ⦃ c => Implements (both (Name x.val) (StringOf limit.val)) c ⦄ from spec_imp_exists result
  unfold Common.name_text Common.name_text_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => x.val.length - p.2.val)
  · rintro ⟨left, n⟩ ⟨le, seen⟩
    change n.val ≤ x.val.length at le
    change chars (x.val.take n.val) + left.val = limit.val at seen
    simp only [Common.name_text_loop.body]
    by_cases more : n < x.len
    · have lt : n.val < x.val.length := by simpa using more
      obtain ⟨b, get, val⟩ := spec_imp_exists (x.index_usize_spec n lt)
      obtain ⟨i, inc, next⟩ := spec_imp_exists
        (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
      have step : i.val = n.val + 1 := by simpa using next
      have tally : chars (x.val.take i.val) =
          chars (x.val.take n.val) + (if lead b then 1 else 0) := by
        rw [step, List.take_succ_eq_append_getElem lt, ← val]
        simp [chars, List.countP_cons]
      simp only [more, ite_true, get, bind_tc_ok, continuation]
      by_cases first : lead b
      · simp only [first, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases zero : left = 0#usize
        · obtain ⟨c, call, good⟩ := at_limit (limit := limit.val) lt no_quote bound
            (plain.boundary lt (val ▸ first)) (by simpa [zero] using seen)
          simpa only [zero, ite_true, call, bind_tc_ok, spec_ok] using good
        · have pos : left.val ≠ 0 := by simpa [UScalar.eq_equiv] using zero
          obtain ⟨k, dec, count, _⟩ := spec_imp_exists
            (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
          have smaller : k.val = left.val - 1 := by simpa using count
          simp only [zero, ite_false, dec, inc, bind_tc_ok, spec_ok, inv]
          rw [if_pos first] at tally
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      · simp only [first, Bool.not_false, ite_true, inc, bind_tc_ok, spec_ok, inv]
        rw [if_neg first] at tally
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    · have last : n.val = x.val.length := by
        have ge := mt (UScalar.lt_equiv _ _).mpr more
        simp at ge
        omega
      rw [List.take_of_length_le last.ge] at seen
      obtain ⟨c, call, good⟩ := complete last bound
        (lang := StringOf limit.val) (plain.fits (by omega))
      simpa only [more, ite_false, call, bind_tc_ok, spec_ok] using good
  · simp [inv, chars]

/-- info: 'Anna.Names.name_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms name_text

end Anna.Names
