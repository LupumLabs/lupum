import Anna.Lengths

/-! Word conventions for bounded fields, with the length repeated
    bitwise complemented exactly when the layout calls for it. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.wire Anna.Words Anna.Intervals

namespace Anna.Encodings

def width : Word → Std.Usize
  | .U8 => 1#usize
  | .Le16 | .Be16 => 2#usize
  | .Le32 | .Be32 => 4#usize
  | .Le64 | .Be64 => 8#usize

def little : Word → Bool
  | .Le16 | .Le32 | .Le64 => true
  | _ => false

def amount (w : Word) (xs : List Std.U8) : Nat := value (digits (little w) xs)

theorem word (w : Word) :
    w.width = ok (width w) ∧ w.little = ok (little w) ∧
      0 < (width w).val ∧ (width w).val ≤ 8 := by
  cases w <;> exact ⟨rfl, rfl, by decide, by decide⟩

/-- info: 'Anna.Encodings.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word

theorem spell (w : Word) (n : Nat) (fits : n < 256 ^ (width w).val) :
    ∃ xs, xs.length = (width w).val ∧ amount w xs = n := by
  obtain ⟨xs, size, val⟩ := encode (width w).val n fits
  cases h : little w
  · exact ⟨xs.reverse, by simpa, by simp [amount, digits, h, val]⟩
  · exact ⟨xs, size, by simp [amount, digits, h, val]⟩

/-- info: 'Anna.Encodings.spell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms spell

def bytes (h : Length) := Lengths.header (width h.word).val h.complemented

theorem header (h : Length) :
    ∃ n, h.width = ok n ∧ n.val = bytes h ∧ 0 < n.val ∧ n.val ≤ 16 := by
  obtain ⟨eq, _, pos, small⟩ := word h.word
  simp only [Length.width, eq, bind_tc_ok, bytes, Lengths.header]
  split
  · obtain ⟨n, run, val⟩ := spec_imp_exists
      (UScalar.mul_spec (x := width h.word) (y := 2#usize) (by scalar_tac))
    simp only [bind_tc_ok]
    refine ⟨n, run, ?_⟩
    simp only [val]
    scalar_tac
  · obtain ⟨n, run, val⟩ := spec_imp_exists
      (UScalar.mul_spec (x := width h.word) (y := 1#usize) (by scalar_tac))
    simp only [bind_tc_ok]
    refine ⟨n, run, ?_⟩
    simp only [val]
    scalar_tac

/-- info: 'Anna.Encodings.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms header

theorem read (h : Length) (input : Slice Std.U8) (size : anna.prefix.Size) :
    h.read input size =
      anna.prefix.length (little h.word) (width h.word) h.complemented input size := by
  obtain ⟨w, l, _⟩ := word h.word
  simp only [Length.read, w, l, bind_tc_ok]

/-- info: 'Anna.Encodings.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read

end Anna.Encodings
