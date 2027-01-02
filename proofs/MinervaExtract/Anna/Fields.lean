import Anna.Flags
import Anna.Search

/-! Word readers satisfy the local path contract on untrimmed input. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.prefix Anna.Paths Anna.Search Anna.Words Anna.Intervals

namespace Anna.Fields

def Fixed (width : Nat) (accept : Language) : Language :=
  fun xs => xs.length = width ∧ accept xs

private def Possible (width : Nat) (accept : Language) (input : Bytes) : Prop :=
  let front := input.take width
  ∃ ys, ys.length = width - front.length ∧ accept (front ++ ys)

private theorem mismatch {width : Nat} {accept : Language} {input : Bytes}
    (no : ¬ Possible width accept input) : Reads (Fixed width accept) input (.Err .Foreign) := by
  constructor
  · rintro ⟨xs, ⟨len, good⟩, ys, rfl⟩
    apply no
    have room : input.length ≤ width := by rw [List.length_append] at len; omega
    simp only [Possible, List.take_of_length_le room]
    exact ⟨ys, by rw [List.length_append] at len; omega, good⟩
  · rintro ⟨xs, ⟨len, good⟩, pre⟩
    have eq : input.take width = xs := by
      rw [← len]; exact (List.prefix_iff_eq_take.mp pre).symm
    exact no ⟨[], by simp [eq, len], by simp [eq, good]⟩

private theorem cut {width : Nat} {accept : Language} {input : Bytes}
    (short : input.length < width) (fits : Possible width accept input) :
    Reads (Fixed width accept) input (.Err .Cut) := by
  simp only [Possible, List.take_of_length_le short.le] at fits
  obtain ⟨ys, len, valid⟩ := fits
  refine ⟨input ++ ys, ⟨?_, valid⟩, ⟨ys, rfl⟩, ?_⟩ <;> rw [List.length_append] <;> omega

theorem flag_read (little : Bool) (width : Std.Usize) (input : Slice Std.U8) (mask : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) :
    ∃ r, flags little width input mask = ok r ∧
      Reads (Fixed width.val (fun xs => Flags.Allowed (value (digits little xs)) mask.val))
        input.val r := by
  obtain ⟨r, run, whole, partialWord, bad⟩ := Flags.flags_exact little width input mask pos small
  refine ⟨r, run, ?_⟩
  cases r with
  | Err e =>
    cases e with
    | Foreign => exact mismatch (bad.mp rfl)
    | Cut => exact cut (partialWord.mp rfl).1 (partialWord.mp rfl).2
  | Ok n =>
    obtain ⟨rfl, le, ys, len, valid⟩ := (whole n).mp rfl
    have size : (input.val.take n.val).length = n.val := by
      rw [List.length_take, min_eq_left le]
    have empty : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [empty, List.append_nil] at valid
    exact ⟨_, ⟨size, valid⟩, List.take_prefix _ _, size⟩

/-- info: 'Anna.Fields.flag_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flag_read

theorem uint_read (little : Bool) (width : Std.Usize) (input : Slice Std.U8) (lo hi : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) (ord : lo.val ≤ hi.val)
    (fits : hi.val < 256 ^ width.val) :
    ∃ r, uint little width input lo hi = ok r ∧
      Reads (Fixed width.val (fun xs => lo.val ≤ value (digits little xs) ∧
        value (digits little xs) ≤ hi.val)) input.val r := by
  obtain ⟨field, run, whole, partialWord, bad⟩ :=
    word_stream little width input lo hi pos small ord fits
  simp only [uint, run, bind_tc_ok]
  cases field with
  | Err e =>
    cases e with
    | Foreign => exact ⟨_, rfl, mismatch (bad.mp rfl)⟩
    | Cut =>
      have short := (partialWord.mp rfl).1
      rw [List.length_take] at short
      exact ⟨_, rfl, cut (by omega) (partialWord.mp rfl).2⟩
  | Ok n =>
    obtain ⟨len, valueEq, between⟩ := (whole n).mp rfl
    rw [valueEq] at between
    exact ⟨_, rfl, _, ⟨len, between⟩, List.take_prefix _ _, len⟩

/-- info: 'Anna.Fields.uint_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uint_read

/-- An opaque field has a spelling of every requested width. This includes
    the locate pass over a literal whose contents are checked later. -/
theorem take_read (width : Std.Usize) (input : Slice Std.U8) :
    ∃ r, anna.prefix.take width input = ok r ∧
      Reads (fun xs => xs.length = width.val) input.val r := by
  by_cases lt : input.len < width
  · have short : input.val.length < width.val := by simpa using lt
    simp only [anna.prefix.take, lt, ite_true]
    let tail := List.replicate (width.val - input.val.length) 0#u8
    have len : (input.val ++ tail).length = width.val := by simp [tail]; omega
    exact ⟨_, rfl, _, len, ⟨tail, rfl⟩, by omega⟩
  · have enough : width.val ≤ input.val.length := by simpa using lt
    simp only [anna.prefix.take, lt, ite_false]
    have len := List.length_take_of_le enough
    exact ⟨_, rfl, _, len, List.take_prefix _ _, len⟩

/-- info: 'Anna.Fields.take_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms take_read

/-- Validate the observed part of one field, leaving following bytes
    untouched. The validator must characterize completions at this width. -/
theorem checked_take (width : Std.Usize) (input : Slice Std.U8) (accept : Language) (yes : Bool)
    (valid : yes = true ↔ ∃ ys, ys.length = width.val - (input.val.take width.val).length ∧
      accept (input.val.take width.val ++ ys)) :
    ∃ r, (if yes then anna.prefix.take width input else ok (.Err .Foreign)) = ok r ∧
      Reads (Fixed width.val accept) input.val r := by
  cases yes with
  | false => exact ⟨_, rfl, mismatch fun h => Bool.false_ne_true (valid.mpr h)⟩
  | true =>
    by_cases lt : input.len < width
    · have short : input.val.length < width.val := by simpa using lt
      exact ⟨_, by simp [anna.prefix.take, lt], cut short (valid.mp rfl)⟩
    · have enough : width.val ≤ input.val.length := by simpa using lt
      have len := List.length_take_of_le enough
      obtain ⟨ys, size, good⟩ := valid.mp rfl
      have empty : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [empty, List.append_nil] at good
      exact ⟨.Ok width, by simp [anna.prefix.take, lt], _, ⟨len, good⟩, List.take_prefix _ _, len⟩

/-- info: 'Anna.Fields.checked_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checked_take

end Anna.Fields
