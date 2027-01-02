import Anna.Numerals

/-! The shape reader takes the maximal digit run and checks it against
    the writer's integer language. A delimiter belongs to its caller. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.integer Anna.Paths Anna.Numerals
open Anna.Numbers (Digit)

namespace Anna.Integers

abbrev Input := Slice Std.U8
abbrev Reply := core.result.Result (Option Input) anna.json.Foreign

def decimal (b : Std.U8) : Bool := decide (48 ≤ b.val ∧ b.val ≤ 57)

def digits (xs : Bytes) := xs.takeWhile decimal
def suffix (xs : Bytes) := xs.dropWhile decimal

def Report (cut valid : Prop) (rest : Bytes) : Reply → Prop
  | .Ok none => cut
  | .Ok (some tail) => ¬cut ∧ valid ∧ tail.val = rest
  | .Err _ => ¬cut ∧ ¬valid

private theorem digit_yes {b : Std.U8} (yes : decimal b = true) :
    ∃ d, digit b = ok (some d) ∧ d.val = b.val - 48 ∧ d.val ≤ 9 := by
  obtain ⟨lo, hi⟩ : Digit b := by simpa [decimal, Digit] using yes
  obtain ⟨v, sub, diff, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := b) (y := 48#u8) lo)
  have a : 48#u8 ≤ b := lo
  have z : b ≤ 57#u8 := hi
  refine ⟨core.convert.num.FromU64U8.from v, by simp only [digit, a, z, ite_true, sub,
    lift, bind_tc_ok], ?_, ?_⟩
  · simpa using diff
  · simp [diff]; omega

private theorem digit_no {b : Std.U8} (no : decimal b = false) : digit b = ok none := by
  simp [decimal] at no
  simp [digit, UScalar.le_equiv]
  intro lo hi
  exact (not_le_of_gt (no lo) hi).elim

private theorem all_digits (xs : Bytes) : ∀ b ∈ digits xs, Digit b := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    simp only [digits, List.takeWhile_cons]
    split
    · rename_i yes
      exact List.forall_mem_cons.mpr ⟨by simpa [decimal, Digit] using yes, ih⟩
    · simp

/-- The accumulator is the place value preceding the unread digits.
    A zero accumulator can only be the single digit zero. -/
private def Fits (limit n : Nat) (ds : Bytes) : Prop :=
  (n = 0 → ds = []) ∧ n * 10 ^ ds.length + value ds ≤ limit

private theorem first {b : Std.U8} (yes : decimal b = true) (xs : Bytes)
    {limit : Nat} :
    Natural limit (b :: digits xs) ↔ Fits limit (b.val - 48) (digits xs) := by
  have bounds : Digit b := by simpa [decimal, Digit] using yes
  obtain ⟨lo, hi⟩ := bounds
  by_cases zero : b.val = 48
  · have one : b = 48#u8 := by rw [UScalar.eq_equiv]; exact zero
    subst b
    simp [Natural, Positive, Fits]
    intro nil
    simp [nil, value]
  · simp only [Natural, Positive, Fits, List.cons.injEq, value]
    constructor
    · rintro (⟨h, _⟩ | ⟨a, ds, ⟨rfl, rfl⟩, _, _, _, upper⟩)
      · subst b
        simp at zero
      · exact ⟨by omega, upper⟩
    · rintro ⟨_, upper⟩
      exact .inr ⟨b, digits xs, ⟨rfl, rfl⟩, by omega, hi, all_digits xs, upper⟩

private theorem next_digit (limit n : Nat) (b : Std.U8) (ds : Bytes) :
    Fits limit n (b :: ds) ↔ n ≠ 0 ∧ n * 10 + (b.val - 48) ≤ limit ∧
      Fits limit (n * 10 + (b.val - 48)) ds := by
  simp only [Fits, List.length_cons, value, Nat.pow_succ', ← Nat.mul_assoc, Nat.add_mul,
    Nat.add_assoc]
  have lower := Nat.le_mul_of_pos_right (n * 10 + (b.val - 48)) (by positivity : 0 < 10 ^ ds.length)
  rw [Nat.add_mul] at lower
  constructor
  · rintro ⟨h, bound⟩
    have pos : n ≠ 0 := fun eq => List.cons_ne_nil _ _ (h eq)
    exact ⟨pos, by omega, by omega, bound⟩
  · rintro ⟨pos, _, _, bound⟩
    exact ⟨fun h => (pos h).elim, bound⟩

private def Invariant (input : Input) (limit : Std.U64) (s : Std.U64 × Std.Usize) : Prop :=
  s.2.val ≤ input.val.length ∧ s.1.val ≤ limit.val ∧
  (Natural limit.val (digits input.val) ↔
    Fits limit.val s.1.val (digits (input.val.drop s.2.val))) ∧
  suffix input.val = suffix (input.val.drop s.2.val)

private theorem finish {input : Input} {limit n : Std.U64} {i : Std.Usize}
    (inv : Invariant input limit (n, i))
    (done : digits (input.val.drop i.val) = [])
    (rest : suffix (input.val.drop i.val) = input.val.drop i.val) :
    Report False (Natural limit.val (digits input.val)) (suffix input.val)
      (.Ok (some (input.drop i))) := by
  obtain ⟨_, small, eq, same⟩ := inv
  refine ⟨id, eq.mpr ?_, (same.trans rest).symm⟩
  simp [done, Fits, value, small]

/-- After a nonzero first digit the magnitude has at least the value of
    the current decimal place. A twenty-first digit cannot fit a u64. -/
private def Place (n : Std.U64) (i : Std.Usize) : Prop :=
  i.val = 1 ∨ 1 < i.val ∧ 10 ^ (i.val - 1) ≤ n.val

private theorem advance {p n : Std.U64} {i j : Std.Usize} (seen : Place p i)
    (pos : p.val ≠ 0) (mul : p.val * 10 ≤ n.val) (inc : j.val = i.val + 1) :
    Place n j ∧ 20 - j.val < 20 - i.val := by
  have base : 1 ≤ i.val ∧ 10 ^ (i.val - 1) ≤ p.val := by
    rcases seen with one | ⟨two, bound⟩
    · simp [one]; omega
    · exact ⟨two.le, bound⟩
  have next : 10 ^ i.val ≤ n.val := by
    calc
      _ = 10 ^ (i.val - 1) * 10 := by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel base.1]
      _ ≤ _ := le_trans (Nat.mul_le_mul_right 10 base.2) mul
  have small : i.val < 20 := by
    by_contra! ge
    have huge := (Nat.pow_le_pow_right (by decide : 0 < 10) ge).trans next
    have bound : n.val < 2 ^ 64 := n.hBounds
    omega
  exact ⟨.inr ⟨by omega, by simpa [inc] using next⟩, by omega⟩

private theorem scan (input : Input) (limit n : Std.U64) (large : 9 ≤ limit.val)
    (initial : Invariant input limit (n, 1#usize)) :
    ∃ r, magnitude_loop input limit n 1#usize = ok r ∧
      Report False (Natural limit.val (digits input.val)) (suffix input.val) r := by
  suffices run : magnitude_loop input limit n 1#usize ⦃ r =>
      Report False (Natural limit.val (digits input.val)) (suffix input.val) r ⦄ from
    spec_imp_exists run
  unfold magnitude_loop
  apply loop.spec_decr_nat (inv := fun s => Invariant input limit s ∧ Place s.1 s.2)
    (measure := fun s => 20 - s.2.val)
  · rintro ⟨p, i⟩ ⟨inv, place⟩
    have within : i.val ≤ input.val.length := inv.1
    simp only [magnitude_loop.body]
    by_cases lt : i < input.len
    · have good : i.val < input.val.length := by simpa using lt
      obtain ⟨b, index, eq⟩ := spec_imp_exists (input.index_usize_spec i good)
      have head : input.val.drop i.val = b :: input.val.drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons good, eq]
      simp only [lt, ite_true, index, bind_tc_ok]
      cases yes : decimal b with
      | false =>
        simp [digit_no yes, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
        exact finish inv (by simp [head, digits, yes]) (by simp [head, suffix, yes])
      | true =>
        obtain ⟨d, run, val, small⟩ := digit_yes yes
        have exact_ := inv.2.2.1
        change Natural _ _ ↔ Fits _ p.val (digits (input.val.drop i.val)) at exact_
        simp only [head, digits, List.takeWhile_cons, yes, ite_true, next_digit, ← val] at exact_
        simp only [run, bind_tc_ok]
        by_cases zero : p = 0#u64
        · simp only [zero, ite_true, spec_ok]
          exact ⟨id, fun h => (exact_.mp h).1 (by simp [zero])⟩
        obtain ⟨left, minus, diff', _⟩ := spec_imp_exists
          (UScalar.sub_spec (x := limit) (y := d) (by omega))
        obtain ⟨cap, div, bound⟩ := UScalar.div_spec left (y := 10#u64) (by decide)
        have cap_eq : cap.val = (limit.val - d.val) / 10 := by simpa [diff'] using bound
        simp only [zero, ite_false, minus, bind_tc_ok, div]
        by_cases over : p > cap
        · simp only [over, ite_true, spec_ok]
          refine ⟨id, fun h => ?_⟩
          have fits := (exact_.mp h).2.1
          have : p.val > cap.val := over
          omega
        have ok_mul : p.val * 10 + d.val ≤ limit.val := by
          have : p.val ≤ cap.val := le_of_not_gt over
          omega
        have safe : p.val * 10 + d.val ≤ UScalar.max .U64 := by
          rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
          exact le_trans ok_mul (Nat.le_of_lt_succ limit.hBounds)
        obtain ⟨mul, prod, mul_eq⟩ := spec_imp_exists
          (UScalar.mul_spec (x := p) (y := 10#u64) (by
            simpa using le_trans (Nat.le_add_right _ _) safe))
        have mv : mul.val = p.val * 10 := by simpa using mul_eq
        obtain ⟨next, plus, nv⟩ := spec_imp_exists
          (UScalar.add_spec (x := mul) (y := d) (by rw [mv]; exact safe))
        obtain ⟨j, step, jv⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by
            rw [UScalar.max_USize_eq]; exact good.trans_le input.length_ineq))
        have succ : j.val = i.val + 1 := by simpa using jv
        have positive : p.val ≠ 0 := by simpa [UScalar.eq_equiv] using zero
        simp only [over, ite_false, prod, plus, step, bind_tc_ok, spec_ok]
        obtain ⟨grown, progress⟩ := advance (p := p) (n := next) place positive (by omega) succ
        refine ⟨⟨⟨show j.val ≤ input.val.length by omega, show next.val ≤ limit.val by omega,
          ?_, ?_⟩, grown⟩, progress⟩
        · simpa only [nv, mv, succ, digits, positive, ne_eq, not_false_eq_true, ok_mul,
            true_and] using exact_
        · have last := inv.2.2.2
          simpa [head, suffix, yes, succ] using last
    · have end_ : input.val.drop i.val = [] :=
        List.drop_eq_nil_of_le (by simpa using le_of_not_gt lt)
      simp [lt, core.slice.index.SliceIndexRangeFromUsizeSlice.index, within]
      exact finish inv (by simp [end_, digits]) (by simp [end_, suffix])
  · exact ⟨initial, .inl rfl⟩

theorem magnitude_exact (input : Input) (limit : Std.U64) (large : 9 ≤ limit.val) :
    ∃ r, magnitude input limit = ok r ∧ Report (input.val = [])
      (Natural limit.val (digits input.val)) (suffix input.val) r := by
  cases head : input.val with
  | nil =>
    exact ⟨.Ok none, by simp [magnitude, core.slice.Slice.is_empty, head], rfl⟩
  | cons b xs =>
    obtain ⟨x, index, eq⟩ := spec_imp_exists
      (input.index_usize_spec 0#usize (by simp [head]))
    have same : x = b := by simpa [head] using eq
    rw [same] at index
    have start : core.slice.Slice.is_empty input = ok false := by
      simp [core.slice.Slice.is_empty, head]
    simp only [magnitude, start, Bool.false_eq_true, ite_false, index, bind_tc_ok]
    cases yes : decimal b with
    | false =>
      refine ⟨.Err (), by simp [digit_no yes], ?_⟩
      simp [Report, digits, yes, Natural, Positive]
    | true =>
      obtain ⟨n, read, val, small⟩ := digit_yes yes
      have initial : Invariant input limit (n, 1#usize) := by
        refine ⟨by simp [head], small.trans large, ?_, by simp [head, suffix, yes]⟩
        simpa [head, digits, yes, val] using (first yes xs (limit := limit.val))
      obtain ⟨r, run, exact_⟩ := scan input limit n large initial
      refine ⟨r, ?_, ?_⟩
      · simpa only [read, bind_tc_ok] using run
      · simpa [head] using exact_

/-- info: 'Anna.Integers.magnitude_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms magnitude_exact

/-- Include a leading minus only for INT. The suffix starts at the
    first non-digit, even when it is not a legal JSON delimiter. -/
def parts (signed : Bool) (xs : Bytes) : Bytes × Bytes :=
  if signed ∧ xs.head? = some 45#u8 then (45#u8 :: digits xs.tail, suffix xs.tail)
  else (digits xs, suffix xs)

def Reads (signed : Bool) (xs : Bytes) : Reply → Prop :=
  Report (xs = [] ∨ signed = true ∧ xs = [45#u8])
    (Integer signed (parts signed xs).1) (parts signed xs).2

theorem count_exact (input : Input) :
    ∃ r, after_count input = ok r ∧ Reads false input.val r := by
  obtain ⟨r, run, valid⟩ := magnitude_exact input core.num.U64.MAX (by decide)
  exact ⟨r, run, by simpa [Reads, parts, Integer,
    show core.num.U64.MAX.val = 2 ^ 64 - 1 by decide] using valid⟩

/-- info: 'Anna.Integers.count_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms count_exact

private theorem unsigned (xs : Bytes) :
    Integer true (digits xs) ↔ Natural (2 ^ 63 - 1) (digits xs) := by
  refine ⟨?_, Or.inl⟩
  rintro (good | ⟨ds, eq, _⟩)
  · exact good
  · have h := all_digits xs 45#u8 (by rw [eq]; simp)
    simp [Digit] at h

private theorem negative (ds : Bytes) :
    Integer true (45#u8 :: ds) ↔ Positive (2 ^ 63) ds := by
  simp [Integer, Natural, Positive]

private theorem nonnegative (input : Input) (plain : input.val.head? ≠ some 45#u8) :
    ∃ r, magnitude input (IScalar.hcast .U64 core.num.I64.MAX) = ok r ∧ Reads true input.val r := by
  obtain ⟨r, run, valid⟩ := magnitude_exact input
    (IScalar.hcast .U64 core.num.I64.MAX) (by decide)
  have lone : input.val ≠ [45#u8] := by intro eq; apply plain; simp [eq]
  refine ⟨r, run, ?_⟩
  simpa [Reads, parts, plain, lone, unsigned,
    show (IScalar.hcast .U64 core.num.I64.MAX).val = 2 ^ 63 - 1 by decide] using valid

private theorem minus (input : Input) (xs : Bytes) (head : input.val = 45#u8 :: xs)
    (nonzero : xs.head? ≠ some 48#u8) :
    ∃ r, magnitude (input.drop 1#usize) 9223372036854775808#u64 = ok r ∧
      Reads true input.val r := by
  obtain ⟨r, run, valid⟩ := magnitude_exact (input.drop 1#usize)
    9223372036854775808#u64 (by decide)
  have nz : digits xs ≠ [48#u8] := by
    intro eq
    have sub : digits xs <+: xs := List.takeWhile_prefix _
    rw [eq] at sub
    obtain ⟨ys, rfl⟩ := sub
    exact nonzero rfl
  have tail : (input.drop 1#usize).val = xs := by change input.val.drop 1 = xs; rw [head]; rfl
  rw [tail] at valid
  refine ⟨r, run, ?_⟩
  simpa [Reads, parts, head, negative, Natural, nz] using valid

theorem int_exact (input : Input) :
    ∃ r, after_int input = ok r ∧ Reads true input.val r := by
  have shift : (1#u64 <<< 63#i32) = ok 9223372036854775808#u64 := rfl
  cases head : input.val with
  | nil =>
    obtain ⟨r, run, valid⟩ := nonnegative input (by simp [head])
    exact ⟨r, by simp [after_int, core.slice.Slice.is_empty, head, lift, run], head ▸ valid⟩
  | cons b xs =>
    obtain ⟨x, index, eq⟩ := spec_imp_exists (input.index_usize_spec 0#usize (by simp [head]))
    have same : x = b := by simpa [head] using eq
    rw [same] at index
    have start : core.slice.Slice.is_empty input = ok false := by
      simp [core.slice.Slice.is_empty, head]
    simp only [after_int, start, Bool.false_eq_true, ite_false, index, bind_tc_ok]
    by_cases sign : b = 45#u8
    · clear same
      subst b
      have room : (1#usize).val ≤ input.val.length := by simp [head]
      have drop : core.slice.index.SliceIndexRangeFromUsizeSlice.index
          { start := 1#usize } input = ok (input.drop 1#usize) := by
        rw [core.slice.index.SliceIndexRangeFromUsizeSlice.index, if_pos room]
      cases xs with
      | nil =>
        obtain ⟨r, run, valid⟩ := minus input [] head (by simp)
        exact ⟨r, by simp [head, drop, shift, run], head ▸ valid⟩
      | cons c ys =>
        obtain ⟨y, second, cv⟩ := spec_imp_exists
          (input.index_usize_spec 1#usize (by simp [head]))
        have eqc : y = c := by simpa [head] using cv
        rw [eqc] at second
        by_cases zero : c = 48#u8
        · clear eqc
          subst c
          refine ⟨.Err (), by simp [head, second], ?_⟩
          simp [Reads, Report, parts, digits, decimal, negative, Positive]
        · obtain ⟨r, run, valid⟩ := minus input (c :: ys) head (by simpa using zero)
          exact ⟨r, by simp [head, second, zero, drop, shift, run], head ▸ valid⟩
    · obtain ⟨r, run, valid⟩ := nonnegative input (by simp [head, sign])
      exact ⟨r, by simp [sign, lift, run], head ▸ valid⟩

/-- info: 'Anna.Integers.int_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms int_exact

/-- A token may stop before any non-digit. The enclosing shape checks
    whether that byte is an allowed continuation. -/
def Stopped : Bytes → Prop
  | [] => True
  | b :: _ => ¬Digit b

private theorem ends (xs : Bytes) : Stopped (suffix xs) := by
  induction xs with
  | nil => trivial
  | cons b xs ih =>
    cases yes : decimal b with
    | true => simpa [suffix, yes] using ih
    | false => simpa [suffix, yes, Stopped, Digit] using
        (show ¬Digit b by simpa [Digit, decimal] using yes)

private theorem boundary (signed : Bool) (xs : Bytes) :
    (parts signed xs).1 ++ (parts signed xs).2 = xs ∧ Stopped (parts signed xs).2 := by
  cases xs with
  | nil => simp [parts, digits, suffix, Stopped]
  | cons b xs =>
    unfold parts
    split
    · rename_i h
      have eq : b = 45#u8 := Option.some.inj h.2
      subst b
      exact ⟨congrArg (List.cons _) List.takeWhile_append_dropWhile, ends xs⟩
    · exact ⟨List.takeWhile_append_dropWhile, ends _⟩

private theorem run (ds rest : Bytes) (all : ∀ b ∈ ds, Digit b) (stop : Stopped rest) :
    digits (ds ++ rest) = ds ∧ suffix (ds ++ rest) = rest := by
  induction ds with
  | nil =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons b xs =>
      have no : decimal b = false := by simpa [decimal, Digit] using (show ¬Digit b from stop)
      simp [digits, suffix, no]
  | cons b ds ih =>
    have yes : decimal b = true := by simpa [decimal, Digit] using all b (by simp)
    have tail := ih (fun d h => all d (List.mem_cons_of_mem _ h))
    simpa [digits, suffix, yes] using tail

private theorem natural {limit : Nat} {ds rest : Bytes} (signed : Bool)
    (valid : Natural limit ds) (stop : Stopped rest) :
    parts signed (ds ++ rest) = (ds, rest) := by
  obtain ⟨b, xs, rfl, lo, hi, more⟩ :
      ∃ b xs, ds = b :: xs ∧ 48 ≤ b.val ∧ b.val ≤ 57 ∧ ∀ d ∈ xs, Digit d := by
    rcases valid with rfl | ⟨b, xs, eq, lo, hi, more, _⟩
    · exact ⟨_, _, rfl, by decide, by decide, by simp⟩
    · exact ⟨b, xs, eq, by omega, hi, more⟩
  have notMinus : b ≠ 45#u8 := by intro h; subst b; simp at lo
  obtain ⟨w, s⟩ := run (b :: xs) rest (List.forall_mem_cons.mpr ⟨⟨lo, hi⟩, more⟩) stop
  unfold parts
  rw [if_neg (by simp [notMinus])]
  exact Prod.ext w s

private theorem split_word {signed : Bool} {word rest : Bytes}
    (valid : Integer signed word) (stop : Stopped rest) :
    parts signed (word ++ rest) = (word, rest) := by
  cases signed with
  | false => exact natural false (limit := 2 ^ 64 - 1) valid stop
  | true =>
    rcases valid with h | ⟨ds, rfl, pos⟩
    · exact natural true h stop
    have parts_eq := natural false (Or.inr pos) stop
    simp [parts] at parts_eq
    simp [parts, parts_eq.1, parts_eq.2]

theorem Reads.cut_iff {signed : Bool} {xs : Bytes} {r : Reply} (h : Reads signed xs r) :
    r = .Ok none ↔ xs = [] ∨ signed = true ∧ xs = [45#u8] := by
  cases r with
  | Err => exact iff_of_false (by simp) h.1
  | Ok tail =>
    cases tail with
    | none => exact iff_of_true rfl h
    | some => exact iff_of_false (by simp) h.1

/-- info: 'Anna.Integers.Reads.cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reads.cut_iff

theorem Reads.success_iff {signed : Bool} {xs : Bytes} {r : Reply} (h : Reads signed xs r)
    (tail : Input) :
    r = .Ok (some tail) ↔
      ∃ word, Integer signed word ∧ word ++ tail.val = xs ∧ Stopped tail.val := by
  constructor
  · rintro rfl
    obtain ⟨_, valid, eq⟩ := h
    rw [eq]
    exact ⟨_, valid, boundary signed xs⟩
  · rintro ⟨word, valid, rfl, stop⟩
    unfold Reads at h
    rw [split_word valid stop] at h
    cases r with
    | Err => exact (h.2 valid).elim
    | Ok rest =>
      cases rest with
      | none =>
        have bad := split_word valid stop
        have impossible : ¬Integer signed (parts signed (word ++ tail.val)).1 := by
          change word ++ tail.val = [] ∨ signed = true ∧ word ++ tail.val = [45#u8] at h
          rcases h with nil | ⟨rfl, minus⟩
          · rw [nil]; cases signed <;> simp [Integer, Natural, Positive, parts, digits]
          · rw [minus]; simp [Integer, Natural, Positive, parts, digits]
        rw [bad] at impossible
        exact (impossible valid).elim
      | some t => rw [show t = tail from Subtype.ext h.2.2]

/-- info: 'Anna.Integers.Reads.success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reads.success_iff

theorem Reads.whole_iff {signed : Bool} {xs : Bytes} {r : Reply} (h : Reads signed xs r) :
    (∃ tail : Input, r = .Ok (some tail) ∧ tail.val = []) ↔ Integer signed xs := by
  constructor
  · rintro ⟨tail, run, nil⟩
    obtain ⟨word, valid, eq, _⟩ := (h.success_iff tail).mp run
    rw [nil, List.append_nil] at eq
    exact eq ▸ valid
  · intro valid
    let empty : Input := ⟨[], Nat.zero_le _⟩
    exact ⟨empty, (h.success_iff empty).mpr ⟨xs, valid, List.append_nil xs, trivial⟩, rfl⟩

/-- info: 'Anna.Integers.Reads.whole_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Reads.whole_iff

end Anna.Integers
