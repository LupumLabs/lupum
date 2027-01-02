import Anna.Search

/-! An RFC 8259 number followed by the rest of a compact JSON container. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.json anna.prefix Anna.Paths Anna.Search

namespace Anna.Numbers

def Digit (b : Std.U8) : Prop := 48 ≤ b.val ∧ b.val ≤ 57

/-- Zero or more decimal digits before the continuation. -/
inductive Digits (k : Language) : Language
  | stop {xs : Bytes} : k xs → Digits k xs
  | more {b : Std.U8} {xs : Bytes} : Digit b → Digits k xs → Digits k (b :: xs)

def One (p : Std.U8 → Prop) (k : Language) : Language
  | [] => False
  | b :: xs => p b ∧ k xs

def Optional (p : Std.U8 → Prop) (k : Language) : Language :=
  fun xs => k xs ∨ One p k xs

def SomeDigits (k : Language) := One Digit (Digits k)

def Power (k : Language) := Optional (fun b => b.val = 43 ∨ b.val = 45) (SomeDigits k)

def Exponent (k : Language) : Language := fun xs =>
  k xs ∨ One (fun b => b.val = 69 ∨ b.val = 101) (Power k) xs

def Fraction (k : Language) : Language := fun xs =>
  k xs ∨ One (fun b => b.val = 46) (SomeDigits k) xs

def Unsigned (k : Language) : Language := fun xs =>
  One (fun b => b.val = 48) k xs ∨
  One (fun b => 49 ≤ b.val ∧ b.val ≤ 57) (Digits k) xs

/-- Optional minus, zero or nonzero-leading integer, optional fraction
    and optional exponent, then the enclosing grammar `k`. -/
def Decimal (k : Language) := Optional (fun b => b.val = 45)
  (Unsigned (Fraction (Exponent k)))

def Delimited (k : Language) : Prop :=
  ∀ b xs, k (b :: xs) → b.val = 44 ∨ b.val = 93 ∨ b.val = 125

def Suffix : Number → Language → Language
  | .Start, k => Decimal k
  | .Minus, k => Unsigned (Fraction (Exponent k))
  | .Zero, k => Fraction (Exponent k)
  | .Integer, k => Digits (Fraction (Exponent k))
  | .Point, k => SomeDigits (Exponent k)
  | .Fraction, k => Digits (Exponent k)
  | .Marker, k => Power k
  | .Sign, k => SomeDigits k
  | .Exponent, k => Digits k

private theorem digits_cons (k : Language) (b : Std.U8) (xs : Bytes) :
    Digits k (b :: xs) ↔ k (b :: xs) ∨ Digit b ∧ Digits k xs := by
  constructor
  · intro h
    cases h with
    | stop valid => exact .inl valid
    | more digit rest => exact .inr ⟨digit, rest⟩
  · rintro (h | ⟨h, tail⟩)
    · exact .stop h
    · exact .more h tail

def Follow (complete : Bool) (b : Std.U8) (k : Language) (xs : Bytes) : Option Number → Prop
  | none => complete = true ∧ k (b :: xs)
  | some s => Suffix s k xs

set_option maxHeartbeats 1200000 in
/-- Stopping leaves the first non-numeric byte to the enclosing grammar.
    In particular a second digit after a leading zero is not a delimiter. -/
theorem step_exact (s : Number) (b : Std.U8) :
    ∃ next complete, s.step b = ok next ∧ s.complete = ok complete ∧
      ∀ k, Delimited k → ∀ xs, Suffix s k (b :: xs) ↔ Follow complete b k xs next := by
  cases s <;> simp only [Number.step, UScalar.le_equiv, UScalar.eq_equiv] <;> split_ifs
  all_goals
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro k delim xs
    have sep := delim b xs
    simp [Follow, Suffix, Decimal, Unsigned, Fraction, Exponent, Power, Optional,
      SomeDigits, One, digits_cons, Digit] at *
    grind only

/-- info: 'Anna.Numbers.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_exact

def End : Language := fun xs => xs = []

private theorem end_delimited : Delimited End := by
  intro b xs h
  cases h

private theorem nullable (k : Language) : Digits k [] ↔ k [] := by
  constructor
  · intro h; cases h with | stop ok => exact ok
  · exact Digits.stop

private theorem complete (s : Number) : ∃ b, s.complete = ok b ∧
    (b = true ↔ Suffix s End []) := by
  cases s <;> refine ⟨_, rfl, ?_⟩ <;>
    simp [Suffix, Decimal, Unsigned, Fraction, Exponent, Power, Optional, SomeDigits, One,
      nullable, End]

/-- Proper extension as a nonempty suffix instead of a length comparison. -/
theorem strict_iff (k : Language) (xs : Bytes) :
    Strict k xs ↔ ∃ b ys, k (xs ++ b :: ys) := by
  constructor
  · rintro ⟨_, h, ⟨ys, rfl⟩, lt⟩
    cases ys with
    | nil => simp at lt
    | cons b ys => exact ⟨b, ys, h⟩
  · rintro ⟨b, ys, h⟩
    exact ⟨_, h, ⟨b :: ys, rfl⟩, by simp⟩

/-- info: 'Anna.Numbers.strict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms strict_iff

private theorem live (s : Number) {k : Language} (more : Strict k []) :
    Strict (Suffix s k) [] := by
  rw [strict_iff] at more ⊢
  obtain ⟨b, ys, h⟩ := more
  have digit : Digit 48#u8 := ⟨by decide, by decide⟩
  have pow : Exponent k (b :: ys) := .inl h
  have frac : Fraction (Exponent k) (b :: ys) := .inl pow
  have unsigned : Unsigned (Fraction (Exponent k)) (48#u8 :: b :: ys) := .inl ⟨rfl, frac⟩
  cases s with
  | Start => exact ⟨48#u8, _, .inl unsigned⟩
  | Minus => exact ⟨48#u8, _, unsigned⟩
  | Zero => exact ⟨_, _, frac⟩
  | Integer => exact ⟨_, _, .stop frac⟩
  | Point => exact ⟨48#u8, _, digit, .stop pow⟩
  | Fraction => exact ⟨_, _, .stop pow⟩
  | Marker => exact ⟨48#u8, _, .inl ⟨digit, .stop h⟩⟩
  | Sign => exact ⟨48#u8, _, digit, .stop h⟩
  | Exponent => exact ⟨_, _, .stop h⟩

def Continue (k : Language) (xs : Bytes) : Read → Prop
  | .Ok n => Strict k (xs.drop n.val)
  | .Err .Cut => True
  | .Err .Foreign => False

/-- Success consumes a nonempty whole token. A cut and a rejection
    cannot be whole tokens. All cases preserve strict-prefix semantics
    for any viable enclosing delimiter grammar. -/
def Report (g : Language → Language) (xs : Bytes) (r : Read) : Prop :=
  (match r with
   | .Ok n => 0 < n.val ∧ n.val ≤ xs.length ∧ g End (xs.take n.val)
   | .Err _ => ¬g End xs) ∧
  ∀ k, Delimited k → Strict k [] → (Strict (g k) xs ↔ Continue k xs r)

private def At (input : Bytes) (i : Nat) (s : Number) : Prop :=
  ∀ k, Delimited k → ∀ xs, Decimal k (input.take i ++ xs) ↔ Suffix s k xs

private theorem token {input : Bytes} {i : Nat} {s : Number}
    (atPos : At input i s) (yes : s.complete = ok true) :
    0 < i ∧ Decimal End (input.take i) := by
  obtain ⟨b, run, valid⟩ := complete s
  have word := (atPos End end_delimited []).mpr (valid.mp (by rw [yes] at run; cases run; rfl))
  rw [List.append_nil] at word
  refine ⟨?_, word⟩
  by_contra! h
  have zero : i = 0 := by omega
  simp [zero, Decimal, Optional, Unsigned, One] at word

private theorem stopped {input : Bytes} {i : Std.Usize} {s : Number} {b : Std.U8}
    {complete : Bool} (le : i.val < input.length) (bv : b = input[i.val])
    (seen : At input i.val s) (run : s.complete = ok complete)
    (stop : ∀ k, Delimited k → ∀ xs, Suffix s k (b :: xs) ↔ Follow complete b k xs none) :
    Report Decimal input (if complete then .Ok i else .Err .Foreign) := by
  have finish (k : Language) (delim : Delimited k) (xs : Bytes) :
      Decimal k (input ++ xs) ↔ complete = true ∧ k (input.drop i.val ++ xs) := by
    have h := seen k delim (input.drop i.val ++ xs)
    rw [← List.append_assoc, List.take_append_drop] at h
    rw [h, List.drop_eq_getElem_cons le, ← bv, List.cons_append, stop k delim]
    rfl
  cases complete with
  | false =>
    refine ⟨?_, ?_⟩
    · simpa using finish End end_delimited []
    · intro k delim _
      simp only [strict_iff, finish k delim, Bool.false_eq_true, false_and, exists_false]
      exact Iff.rfl
  | true =>
    obtain ⟨pos, good⟩ := token seen run
    refine ⟨⟨pos, le.le, good⟩, ?_⟩
    intro k delim _
    simp only [Continue, strict_iff, finish k delim, true_and, ite_true]

private theorem exhausted {input : Bytes} {i : Std.Usize} {s : Number}
    (last : i.val = input.length) (seen : At input i.val s) :
    ∃ b, s.complete = ok b ∧ Report Decimal input (if b then .Ok i else .Err .Cut) := by
  obtain ⟨b, run, acc⟩ := complete s
  have open_ (k : Language) (d : Delimited k) (h : Strict k []) :
      Strict (Decimal k) input := by
    rw [strict_iff]
    obtain ⟨x, xs, proof⟩ := (strict_iff _ _).mp (live s h)
    refine ⟨x, xs, ?_⟩
    simpa [last] using (seen k d (x :: xs)).mpr proof
  refine ⟨b, run, ?_⟩
  cases b with
  | true =>
    obtain ⟨pos, good⟩ := token seen run
    refine ⟨⟨pos, last.le, good⟩, ?_⟩
    intro k delim more
    simp [open_ k delim more, Continue, last, more]
  | false =>
    refine ⟨?_, ?_⟩
    · intro valid
      have h := (seen End end_delimited []).mp (by simpa [last] using valid)
      cases acc.mpr h
    · intro k delim more
      simp [open_ k delim more, Continue]

/-- A maximal run starts at the supplied cursor. An empty run is valid. -/
theorem past_digits_exact (input : Slice Std.U8) (i : Std.Usize) (start : i.val ≤ input.val.length) :
    ∃ j, past_digits input i = ok j ∧ i.val ≤ j.val ∧ j.val ≤ input.val.length ∧
      (∀ k, i.val ≤ k → k < j.val → ∀ h : k < input.val.length, Digit input.val[k]) ∧
      (∀ h : j.val < input.val.length, ¬Digit input.val[j.val]) := by
  let inv := fun j : Std.Usize =>
    i.val ≤ j.val ∧ j.val ≤ input.val.length ∧
      ∀ k, i.val ≤ k → k < j.val → ∀ h : k < input.val.length, Digit input.val[k]
  suffices run : past_digits input i ⦃ j => inv j ∧
        ∀ h : j.val < input.val.length, ¬Digit input.val[j.val] ⦄ by
    obtain ⟨j, call, ⟨lo, hi, digits⟩, no⟩ := spec_imp_exists run
    exact ⟨j, call, lo, hi, digits, no⟩
  unfold past_digits past_digits_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun j => input.val.length - j.val)
  · intro j kept
    obtain ⟨lo, hi, digits⟩ := kept
    simp only [past_digits_loop.body]
    by_cases more : j < input.len
    · have lt : j.val < input.val.length := by simpa using more
      obtain ⟨b, read, val⟩ := spec_imp_exists (input.index_usize_spec j lt)
      simp only [more, ite_true, read, bind_tc_ok, UScalar.le_equiv]
      by_cases good : Digit b
      · obtain ⟨p, inc, value⟩ := spec_imp_exists
          (UScalar.add_spec (x := j) (y := 1#usize) (by scalar_tac))
        have succ : p.val = j.val + 1 := by simpa using value
        simp only [show (48#u8).val ≤ b.val from good.1,
          show b.val ≤ (57#u8).val from good.2, ite_true, inc, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro k begin_ end_ h
        rcases lt_or_eq_of_le (show k ≤ j.val by omega) with less | rfl
        · exact digits _ begin_ less h
        · exact val ▸ good
      · have last : ∀ h : j.val < input.val.length, ¬Digit input.val[j.val] := by
          intro h
          rwa [← val]
        have bad : ¬ ((48#u8).val ≤ b.val ∧ b.val ≤ (57#u8).val) := good
        split_ifs <;> first | exact (bad ⟨by assumption, by assumption⟩).elim |
          exact (spec_ok _).mpr ⟨⟨lo, hi, digits⟩, last⟩
    · have last : input.val.length ≤ j.val := by simpa using more
      simp only [more, ite_false, spec_ok]
      exact ⟨⟨lo, hi, digits⟩, fun h => (not_lt.mpr last h).elim⟩
  · exact ⟨le_rfl, start, fun _ ge lt => (not_lt.mpr ge lt).elim⟩

/-- info: 'Anna.Numbers.past_digits_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms past_digits_exact

private theorem preserve {input : Bytes} {i j : Nat} {s : Number}
    (runs : s = .Integer ∨ s = .Fraction ∨ s = .Exponent) (le : i ≤ j)
    (safe : j ≤ input.length)
    (digits : ∀ k, i ≤ k → k < j → ∀ h : k < input.length, Digit input[k])
    (prior : At input i s) : At input j s := by
  induction j, le using Nat.le_induction with
  | base => exact prior
  | succ j ge ih =>
    have lt : j < input.length := safe
    have d := digits j ge (Nat.lt_succ_self _) lt
    have prev := ih lt.le (fun k lo hi => digits k lo (by omega))
    have keep : s.step input[j] = ok (some s) := by
      rcases runs with rfl | rfl | rfl <;>
        simp [Number.step, UScalar.le_equiv, d.1, d.2]
    obtain ⟨q, c, step, _, follow⟩ := step_exact s input[j]
    rw [keep] at step
    cases step
    intro k delim xs
    rw [List.take_succ_eq_append_getElem lt, List.append_assoc, List.singleton_append,
      prev k delim, follow k delim]
    rfl

/-- Arbitrarily long exponents need no machine integer conversion. -/
theorem after_number_exact (input : Slice Std.U8) :
    ∃ r, after_number input = ok r ∧ Report Decimal input.val r := by
  let inv := fun st : Number × Std.Usize =>
    st.2.val ≤ input.val.length ∧ At input.val st.2.val st.1
  suffices run : after_number input ⦃ r => Report Decimal input.val r ⦄ from spec_imp_exists run
  unfold after_number after_number_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun st => input.val.length - st.2.val)
  · rintro ⟨s, i⟩ ⟨le, seen⟩
    change i.val ≤ input.val.length at le
    change At input.val i.val s at seen
    simp only [after_number_loop.body]
    by_cases more : i < input.len
    · have lt : i.val < input.val.length := by simpa using more
      obtain ⟨b, read, bv⟩ := spec_imp_exists (input.index_usize_spec i lt)
      obtain ⟨q, c, step, endRun, transition⟩ := step_exact s b
      simp only [more, ite_true, read, step, bind_tc_ok]
      cases q with
      | none =>
        have h := stopped lt bv seen endRun transition
        cases c <;> simp only [endRun, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false,
          spec_ok] <;> exact h
      | some next =>
        obtain ⟨j, inc, value⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
        have succ : j.val = i.val + 1 := by simpa using value
        have safe : j.val ≤ input.val.length := by omega
        have atNext : At input.val j.val next := by
          intro k delim xs
          rw [succ, List.take_succ_eq_append_getElem lt, ← bv, List.append_assoc,
            List.singleton_append, seen k delim, transition k delim]
          rfl
        obtain ⟨p, run, lo, hi, digits, _⟩ := past_digits_exact input j safe
        cases next <;> simp only [inc, bind_tc_ok, Bool.false_eq_true, ite_true, ite_false,
          run, spec_ok]
        all_goals first
          | exact ⟨⟨safe, atNext⟩, by omega⟩
          | exact ⟨⟨hi, preserve (by simp) lo hi digits atNext⟩, by omega⟩
    · have last : i.val = input.val.length := by
        have : input.val.length ≤ i.val := by simpa using more
        omega
      obtain ⟨c, hc, result⟩ := exhausted last seen
      cases c <;> simp only [more, ite_false, hc, bind_tc_ok, Bool.false_eq_true,
        ite_true, spec_ok] <;> exact result
  · simp [inv, At, Suffix]

/-- info: 'Anna.Numbers.after_number_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms after_number_exact

end Anna.Numbers
