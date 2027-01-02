import Anna.Names

/-! Lowercase hexadecimal names. A matching prefix always extends
    to the requested width by appending zero digits. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.common Anna.Paths Anna.Pairs Anna.Overlap Anna.Routes Anna.Quoted

namespace Anna.Names

private theorem no_quote {ds : Bytes} (valid : Digits ds) : quote ∉ ds := by
  intro mem
  have bad := valid quote mem
  simp [Escapes.Hex, quote] at bad

private theorem divergent {xs : Bytes} {n : Std.Usize} {digits : Nat}
    (bound : xs.length ≤ sliceMax.val) (le : n.val ≤ min xs.length digits)
    (seen : Digits (xs.take n.val))
    (different : ∀ ds, Digits ds → ds.length = digits →
      (wrap xs)[n.val + 1]? ≠ (wrap ds)[n.val + 1]?) :
    ∃ c, Common.named n false = ok c ∧ Implements (both (Name xs) (Hex digits)) c := by
  apply cut (by omega) bound
  · let suffix := List.replicate (digits - n.val) 48#u8
    let ds := xs.take n.val ++ suffix
    refine ⟨wrap ds, ⟨ds, ?_, ?_, rfl⟩, List.cons_prefix_cons.mpr ⟨rfl,
      (List.prefix_append _ suffix).trans (List.prefix_append _ _)⟩⟩
    · intro d mem
      rcases List.mem_append.mp mem with good | zero
      · exact seen _ good
      · have eq := (List.mem_replicate.mp zero).2
        simp [eq, Escapes.Hex]
    · simp [ds, suffix]
      omega
  · rintro _ z ⟨ds, valid, len, rfl⟩ l r
    exact mismatch (different _ valid len) l r

private theorem digit_test (d : Std.U8) :
    ∃ b, (if 48#u8 ≤ d then
            if d ≤ 57#u8 then ok true
            else if 97#u8 ≤ d then if d ≤ 102#u8 then ok true else ok false
              else ok false
          else if 97#u8 ≤ d then if d ≤ 102#u8 then ok true else ok false
            else ok false) = ok b ∧ (b = true ↔ Escapes.Hex d) := by
  simp only [UScalar.le_equiv]
  split_ifs <;> exact ⟨_, rfl, by simp [Escapes.Hex] at *; omega⟩

theorem name_hex (x : Slice Std.U8) (digits : Std.Usize) (valid : quote ∉ x.val)
    (bound : x.val.length ≤ sliceMax.val) :
    ∃ c, Common.name_hex x digits = ok c ∧
      Implements (both (Name x.val) (Hex digits.val)) c := by
  obtain ⟨last, run, size⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec x.len digits)
  have stop : last.val = min x.val.length digits.val := by simp [size]
  let inv := fun n : Std.Usize => n.val ≤ last.val ∧ Digits (x.val.take n.val)
  simp only [Common.name_hex, run, bind_tc_ok]
  suffices result : Common.name_hex_loop x digits last 0#usize
      ⦃ c => Implements (both (Name x.val) (Hex digits.val)) c ⦄ from spec_imp_exists result
  unfold Common.name_hex_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun n => last.val - n.val)
  · rintro n ⟨le, seen⟩
    simp only [Common.name_hex_loop.body]
    by_cases more : n < last
    · have below := (UScalar.lt_equiv _ _).mp more
      have lt : n.val < x.val.length := by omega
      obtain ⟨d, get, val⟩ := spec_imp_exists (x.index_usize_spec n lt)
      obtain ⟨b, test, good⟩ := digit_test d
      simp only [more, ite_true, get, bind_tc_ok, test]
      by_cases digit : b = true
      · obtain ⟨i, inc, size⟩ := spec_imp_exists
          (UScalar.add_spec (x := n) (y := 1#usize) (by scalar_tac))
        have next : i.val = n.val + 1 := by simpa using size
        simp only [digit, ite_true, inc, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [next, List.take_succ_eq_append_getElem lt, ← val]
        intro k mem
        rcases List.mem_append.mp mem with old | last
        · exact seen _ old
        · obtain rfl := List.mem_singleton.mp last
          exact good.mp digit
      · have bad := mt good.mpr digit
        obtain ⟨c, call, exact⟩ := divergent (digits := digits.val) bound
          (by omega) seen (by
            intro ds ds_ok len
            have idx : n.val < ds.length := by omega
            rw [inner lt, inner idx, ← val]
            intro agree
            exact bad ((Option.some.inj agree).symm ▸ ds_ok _ (List.getElem_mem idx)))
        simpa only [digit, Bool.false_eq_true, ite_false, call, bind_tc_ok, spec_ok] using exact
    · have done := mt (UScalar.lt_equiv _ _).mpr more
      have end_ : n.val = min x.val.length digits.val := by omega
      simp only [more, ite_false, UScalar.eq_equiv, Slice.len_val, Slice.length]
      by_cases eq : x.val.length = digits.val
      · rw [List.take_of_length_le (by omega : x.val.length ≤ n.val)] at seen
        obtain ⟨c, call, good⟩ := complete (n := n) (by omega) bound
          (lang := Hex digits.val) ⟨_, seen, eq, rfl⟩
        simpa only [eq, decide_true, call, bind_tc_ok, spec_ok] using good
      · obtain ⟨c, call, good⟩ := divergent (digits := digits.val) bound
          (by omega) seen (by
            intro ds ds_ok len
            rw [end_, ← len]
            exact ends valid (no_quote ds_ok) (by omega))
        simpa only [eq, decide_false, call, bind_tc_ok, spec_ok] using good
  · simp [inv, Digits]

/-- info: 'Anna.Names.name_hex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms name_hex

end Anna.Names
