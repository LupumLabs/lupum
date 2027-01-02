import Anna.Strings
import Anna.Numbers

/-! Compact non-container values and their enclosing continuation. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.json anna.prefix Anna.Paths Anna.Search Anna.Numbers Anna.Strings

namespace Anna.Atoms

private theorem left_unit (k : Language) : Cat End k = k := by
  funext xs
  simp [Cat, End]

private theorem right_unit (g : Language) : Cat g End = g := by
  funext xs
  simp [Cat, End]

private theorem one_cat (p : Std.U8 → Prop) (a k : Language) :
    One p (Cat a k) = Cat (One p a) k := by
  funext xs
  apply propext
  constructor
  · cases xs with
    | nil => intro h; cases h
    | cons b xs =>
      rintro ⟨hb, x, y, rfl, good, rest⟩
      exact ⟨b :: x, y, rfl, ⟨hb, good⟩, rest⟩
  · rintro ⟨(_ | ⟨b, x⟩), y, rfl, h, rest⟩
    · cases h
    exact ⟨h.1, x, y, rfl, h.2, rest⟩

private theorem digits_cat (a k : Language) : Digits (Cat a k) = Cat (Digits a) k := by
  funext xs
  apply propext
  constructor
  · intro d
    induction d with
    | stop h =>
      obtain ⟨x, y, rfl, h, rest⟩ := h
      exact ⟨_, _, rfl, .stop h, rest⟩
    | @more b _ digit _ ih =>
      obtain ⟨x, y, rfl, h, rest⟩ := ih
      exact ⟨b :: x, y, rfl, .more digit h, rest⟩
  · rintro ⟨x, y, rfl, d, rest⟩
    induction d with
    | stop h => exact .stop ⟨_, _, rfl, h, rest⟩
    | more digit _ ih => exact .more digit ih

private theorem either_cat (a b k : Language) :
    (fun xs => Cat a k xs ∨ Cat b k xs) = Cat (fun xs => a xs ∨ b xs) k := by
  funext xs
  apply propext
  constructor
  · rintro (⟨u, v, rfl, h, rest⟩ | ⟨u, v, rfl, h, rest⟩)
    · exact ⟨u, v, rfl, .inl h, rest⟩
    · exact ⟨u, v, rfl, .inr h, rest⟩
  · rintro ⟨u, v, rfl, h | h, rest⟩
    · exact .inl ⟨u, v, rfl, h, rest⟩
    · exact .inr ⟨u, v, rfl, h, rest⟩

private theorem optional_cat (p : Std.U8 → Prop) (a k : Language) :
    Optional p (Cat a k) = Cat (Optional p a) k := by
  unfold Optional
  rw [one_cat, either_cat]

private theorem exponent_cat (a k : Language) :
    Exponent (Cat a k) = Cat (Exponent a) k := by
  unfold Exponent Power SomeDigits
  rw [digits_cat, one_cat, optional_cat, one_cat, either_cat]

private theorem fraction_cat (a k : Language) :
    Fraction (Cat a k) = Cat (Fraction a) k := by
  unfold Fraction SomeDigits
  rw [digits_cat, one_cat, one_cat, either_cat]

private theorem unsigned_cat (a k : Language) :
    Unsigned (Cat a k) = Cat (Unsigned a) k := by
  unfold Unsigned
  rw [digits_cat, one_cat, one_cat, either_cat]

/-- The decimal grammar splits into the complete numeral and the caller's suffix. -/
theorem decimal_cat (k : Language) : Decimal k = Cat (Decimal End) k := by
  conv => lhs; rw [← left_unit k]
  unfold Decimal
  rw [exponent_cat, fraction_cat, unsigned_cat, optional_cat]

/-- info: 'Anna.Atoms.decimal_cat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decimal_cat

/-- A self-delimiting read can be followed by any nonempty continuation,
    such as the colon after a key or the suffix after a string value. -/
theorem continue_read {a k : Language} {xs : Bytes} {r : Read}
    (free : Free a) (read : Reads a xs r) (live : Strict k []) :
    Strict (Cat a k) xs ↔ Continue k xs r := by
  cases r with
  | Ok n =>
    obtain ⟨x, good, ⟨rest, rfl⟩, size⟩ := read
    rw [Continue, ← size, List.drop_left, strict_iff, strict_iff]
    constructor
    · rintro ⟨b, ys, u, v, eq, hu, hv⟩
      rw [List.append_assoc] at eq
      have pre : x ++ (rest ++ b :: ys) <+: u ++ v := by rw [eq]
      obtain ⟨rfl, _⟩ := split_left free good hu pre
      exact ⟨b, ys, (List.append_cancel_left eq).symm ▸ hv⟩
    · rintro ⟨b, ys, g⟩
      exact ⟨b, ys, _, _, List.append_assoc _ _ _, good, g⟩
  | Err e =>
    cases e with
    | Cut =>
      obtain ⟨x, good, pre, lt⟩ := read
      obtain ⟨ys, rest, _⟩ := live
      exact iff_true_intro ⟨x ++ ys, ⟨_, _, rfl, good, rest⟩, pre.trans ⟨ys, rfl⟩,
        by rw [List.length_append]; omega⟩
    | Foreign =>
      refine iff_false_intro ?_
      rintro ⟨_, ⟨x, y, rfl, good, _⟩, pre, _⟩
      rcases comparable pre (show x <+: x ++ y from ⟨y, rfl⟩) with p | p
      · exact read.1 ⟨_, good, p⟩
      · exact read.2 ⟨_, good, p⟩

/-- info: 'Anna.Atoms.continue_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms continue_read

private theorem read_report {a : Language} {xs : Bytes} {r : Read}
    (free : Free a) (nonempty : ¬ a []) (read : Reads a xs r) : Report (Cat a) xs r := by
  refine ⟨?_, fun _ _ => continue_read free read⟩
  rw [right_unit]
  cases r with
  | Ok n =>
    obtain ⟨x, good, pre, size⟩ := read
    have pos : 0 < x.length := List.length_pos_iff.mpr (fun e => nonempty (e ▸ good))
    have := pre.length_le
    rw [List.prefix_iff_eq_take] at pre
    exact ⟨by omega, by omega, by rwa [← size, ← pre]⟩
  | Err e =>
    intro bad
    cases e with
    | Cut =>
      obtain ⟨x, good, p, lt⟩ := read
      exact lt.ne (congrArg List.length (free xs x bad good p))
    | Foreign => exact read.1 ⟨_, bad, by simp⟩

private theorem report_on_head {a g : Language} {b : Std.U8} {xs : Bytes} {r : Read}
    (ae : ¬a []) (ge : ¬g []) (same : ∀ ys, a (b :: ys) ↔ g (b :: ys))
    (rep : Report (Cat g) (b :: xs) r) : Report (Cat a) (b :: xs) r := by
  obtain ⟨result, strict⟩ := rep
  constructor
  · rw [right_unit] at result ⊢
    cases r with
    | Err => exact mt (same xs).mp result
    | Ok n =>
      obtain ⟨pos, le, hx⟩ := result
      refine ⟨pos, le, ?_⟩
      cases h : n.val with
      | zero => omega
      | succ m =>
        rw [h, List.take_succ_cons] at hx
        exact (same _).mpr hx
  · intro k d live
    rw [← strict k d live, strict_iff, strict_iff]
    constructor
    · rintro ⟨h, ys, (_ | ⟨c, zs⟩), rest, eq, valid, tail⟩
      · exact False.elim (ae valid)
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨h, ys, _, _, eq, (same _).mp valid, tail⟩
    · rintro ⟨h, ys, (_ | ⟨c, zs⟩), rest, eq, valid, tail⟩
      · exact False.elim (ge valid)
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact ⟨h, ys, _, _, eq, (same _).mpr valid, tail⟩

def truth : Bytes := [116#u8, 114#u8, 117#u8, 101#u8]
def falsity : Bytes := [102#u8, 97#u8, 108#u8, 115#u8, 101#u8]
def null_ : Bytes := [110#u8, 117#u8, 108#u8, 108#u8]

def Atom (xs : Bytes) : Prop :=
  Quoted none xs ∨ xs = truth ∨ xs = falsity ∨ xs = null_ ∨ Decimal End xs

theorem nonempty : ¬Atom [] := by
  simp [Atom, truth, falsity, null_, Quoted, Decimal, Optional, Unsigned, Numbers.One]

/-- info: 'Anna.Atoms.nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nonempty

private theorem initial {b : Std.U8} {xs : Bytes} (h : Decimal End (b :: xs)) :
    b.val = 45 ∨ Digit b := by
  simp [Decimal, Digit, Optional, Unsigned, Numbers.One] at *
  rcases h with (⟨_, _⟩ | ⟨_, _, _⟩) | ⟨_, _⟩ <;> omega

theorem head {b : Std.U8} {xs : Bytes} (h : Atom (b :: xs)) :
    b.val = 34 ∨ b.val = 116 ∨ b.val = 102 ∨ b.val = 110 ∨ b.val = 45 ∨ Digit b := by
  rcases h with s | t | f | n | d
  · exact .inl (by rw [s.1]; rfl)
  · cases t; simp
  · cases f; simp
  · cases n; simp
  · exact .inr (.inr (.inr (.inr (initial d))))

/-- info: 'Anna.Atoms.head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms head

private theorem literal {input : Slice Std.U8} {b : Std.U8} {xs : Bytes}
    (eq : input.val = b :: xs) (word : Slice Std.U8) (ne : word.val ≠ [])
    (same : ∀ ys, Atom (b :: ys) ↔ b :: ys = word.val) :
    ∃ r, anna.prefix.literal word input = ok r ∧ Report (Cat Atom) (b :: xs) r := by
  obtain ⟨r, run, h⟩ := Prefixes.literal_read word input
  rw [eq] at h
  have free : Free (fun ys => ys = word.val) := by
    rintro _ _ rfl rfl _; rfl
  exact ⟨r, run, report_on_head (g := fun ys => ys = word.val) nonempty (fun e => ne e.symm) same
    (read_report free (fun e => ne e.symm) h)⟩

private theorem not_decimal {b : Std.U8} (bad : b.val ≠ 45 ∧ ¬Digit b) (xs : Bytes) :
    ¬ Decimal End (b :: xs) := by
  intro h
  exact (not_or.mpr bad) (initial h)

private theorem empty : Report (Cat Atom) [] (.Err .Cut) := by
  constructor
  · rw [right_unit]
    exact nonempty
  · intro k _ more
    obtain ⟨xs, good, _⟩ := more
    exact iff_true_intro ⟨truth ++ xs, ⟨_, _, rfl, .inr (.inl rfl), good⟩, List.nil_prefix,
      by simp [truth]⟩

theorem after_scalar_exact (input : Slice Std.U8) :
    ∃ r, after_scalar input = ok r ∧ Report (Cat Atom) input.val r := by
  simp only [after_scalar, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : input.val with
  | nil =>
    have no : input.length = 0 := by simp [Slice.length, eq]
    simp only [no, ite_true]
    exact ⟨_, rfl, empty⟩
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨a, read, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : a = b := by simp [val, eq]
    rw [same] at read
    simp only [ne, ite_false, read, bind_tc_ok]
    split
    · obtain ⟨r, run, h⟩ := after_string_exact input input.len none (by simp)
      rw [eq] at h
      refine ⟨r, run, report_on_head nonempty (g := Quoted none) (by simp [Quoted]) ?_
        (read_report (Strings.prefix_free _) (by simp [Quoted]) h)⟩
      intro ys
      change Atom (34#u8 :: ys) ↔ Quoted none (34#u8 :: ys)
      have no := not_decimal (b := 34#u8) (by simp [Digit]) ys
      simp [Atom, truth, falsity, null_, no]
    · simp only [lift, bind_tc_ok]
      apply literal eq _ (by decide)
      intro ys
      change Atom (116#u8 :: ys) ↔ 116#u8 :: ys = truth
      have no := not_decimal (b := 116#u8) (by simp [Digit]) ys
      simp [Atom, Quoted, truth, falsity, null_, no]
    · simp only [lift, bind_tc_ok]
      apply literal eq _ (by decide)
      intro ys
      change Atom (102#u8 :: ys) ↔ 102#u8 :: ys = falsity
      have no := not_decimal (b := 102#u8) (by simp [Digit]) ys
      simp [Atom, Quoted, truth, falsity, null_, no]
    · simp only [lift, bind_tc_ok]
      apply literal eq _ (by decide)
      intro ys
      change Atom (110#u8 :: ys) ↔ 110#u8 :: ys = null_
      have no := not_decimal (b := 110#u8) (by simp [Digit]) ys
      simp [Atom, Quoted, truth, falsity, null_, no]
    · obtain ⟨r, run, rep⟩ := after_number_exact input
      have grammar : Decimal = Cat (Decimal End) := funext decimal_cat
      rw [eq, grammar] at rep
      refine ⟨r, run, report_on_head nonempty ?_ ?_ rep⟩
      · simp [Decimal, Optional, Unsigned, Numbers.One]
      · intro ys
        rename_i q t f n
        change b ≠ 34#u8 at q
        change b ≠ 116#u8 at t
        change b ≠ 102#u8 at f
        change b ≠ 110#u8 at n
        simp [Atom, truth, falsity, null_, Quoted, q, t, f, n]

/-- info: 'Anna.Atoms.after_scalar_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_scalar_exact

end Anna.Atoms
