import Anna.BoxBounds
import Anna.Classes

/-! Exact arithmetic of a single range box, including the top
    64-bit endpoint. All shifts are strictly below the word width. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.boxes anna.wire Anna.Encodings Anna.BoxBounds

namespace Anna.Boxes

variable {w : Word} {lo hi : Std.U64} {d : Nat}

private theorem suffix {s : Std.U32} (digitAt : s.val = 8 * d) (small : d < 8) :
    ∃ m, mask s = ok m ∧ m.val = 256 ^ d - 1 ∧
      ∀ x : Std.U64, (x &&& m).val = x.val % 256 ^ d := by
  have room : s.val < 64 := by omega
  obtain ⟨p, run, val, _⟩ := spec_imp_exists (U64.ShiftLeft_spec 1#u64 s room)
  have eq : p.val = 2 ^ s.val := by
    have fits : 2 ^ s.val < 18446744073709551616 := Nat.pow_lt_pow_right (by decide) room
    rw [val, Nat.shiftLeft_eq, U64.size_eq, show (1#u64).val = 1 by rfl, one_mul,
      Nat.mod_eq_of_lt fits]
  have pos : 0 < p.val := by rw [eq]; positivity
  obtain ⟨m, sub, mv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := p) (y := 1#u64) pos)
  have pow : 256 ^ d = 2 ^ s.val := by rw [digitAt, pow_mul]; rfl
  refine ⟨m, by rw [mask, run, bind_tc_ok, sub], by rw [mv, eq, pow]; rfl, ?_⟩
  intro x
  rw [UScalar.val_and, mv, eq, pow, show (1#u64).val = 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem low {span : Std.U64} (ord : lo.val ≤ hi.val) (distance : span.val = hi.val - lo.val) :
    ∃ shift, low_bits w lo span = ok shift ∧
      ∃ i, shift.val = 8 * i ∧ Selected (width w).val lo.val hi.val i := by
  obtain ⟨get, _, pos, small⟩ := word w
  let inv := fun s : Std.U32 => ∃ i, s.val = 8 * i ∧ i < (width w).val ∧
    lo.val % 256 ^ i = 0 ∧ lo.val + (256 ^ i - 1) ≤ hi.val
  suffices h : low_bits w lo span ⦃ s => ∃ i, s.val = 8 * i ∧
      Selected (width w).val lo.val hi.val i ⦄ from spec_imp_exists h
  unfold low_bits low_bits_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => 64 - s.val)
  · rintro s ⟨i, step, lt, aligned, room⟩
    obtain ⟨t, add, tv⟩ := spec_imp_exists
      (UScalar.add_spec (x := s) (y := 8#u32) (by scalar_tac))
    have next : t.val = 8 * (i + 1) := by simp [tv, step, Nat.mul_add]
    have cast : (UScalar.cast .U32 (width w)).val = (width w).val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    obtain ⟨n, mul, nv⟩ := spec_imp_exists
      (UScalar.mul_spec (x := 8#u32) (y := UScalar.cast .U32 (width w)) (by scalar_tac))
    have bits : n.val = 8 * (width w).val := by simp [nv, cast]
    simp only [low_bits_loop.body, add, get, lift, mul, bind_tc_ok, UScalar.lt_equiv]
    by_cases more : t.val < n.val
    · obtain ⟨m, hm, mv, digits⟩ := suffix next (by omega)
      have test : (lo &&& m != 0#u64) = true ↔ lo.val % 256 ^ (i + 1) ≠ 0 := by
        rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, digits]
        rfl
      simp only [more, ite_true, hm, bind_tc_ok, test]
      by_cases zero : lo.val % 256 ^ (i + 1) = 0
      · simp only [zero, ne_eq, not_true_eq_false, ite_false]
        by_cases enough : span.val < m.val
        · simp only [enough, ite_true, spec_ok]
          exact ⟨i, step, lt, aligned, room, fun _ _ => by omega⟩
        · simp only [enough, ite_false, spec_ok]
          exact ⟨⟨i + 1, next, by omega, zero, by omega⟩, by omega⟩
      · simp only [zero, ne_eq, not_false_eq_true, ite_true, spec_ok]
        exact ⟨i, step, lt, aligned, room, fun _ h => (zero h).elim⟩
    · simp only [more, ite_false, spec_ok]
      exact ⟨i, step, lt, aligned, room, fun h _ => by omega⟩
  · exact ⟨0, rfl, pos, by simpa using Nat.mod_one lo.val, by simpa using ord⟩

private theorem shr (x : Std.U64) {s : Std.U32} (digitAt : s.val = 8 * d) (small : d < 8) :
    ∃ q, x >>> s = ok q ∧ q.val = x.val / 256 ^ d := by
  obtain ⟨q, run, val, _⟩ := spec_imp_exists (U64.ShiftRight_spec x s (by omega))
  exact ⟨q, run, by rw [val, Nat.shiftRight_eq_div_pow, digitAt, pow_mul]; rfl⟩

structure Represents (w : Word) (lo hi : Std.U64) (d : Nat) (box : BoxStep) : Prop where
  valid : Selected (width w).val lo.val hi.val d
  shift : box.shift.val = 8 * d
  first : box.first.val = digit lo.val d
  last : box.last.val = digit lo.val d + extra lo.val hi.val d
  stop : box.«end».val = BoxBounds.last lo.val hi.val d

theorem peel_exact (w : Word) (ord : lo.val ≤ hi.val) :
    ∃ box, BoxStep.peel w lo hi = ok box ∧ ∃ d, Represents w lo hi d box := by
  obtain ⟨span, sub, dist, _⟩ := spec_imp_exists (UScalar.sub_spec (x := hi) (y := lo) ord)
  obtain ⟨s, run, d, shift, sel⟩ := low (w := w) ord dist
  have small := lt_of_lt_of_le sel.small (word w).2.2.2
  obtain ⟨m, hm, mv, _⟩ := suffix shift small
  obtain ⟨q, hq, qv⟩ := shr lo shift small
  let a := UScalar.cast .U8 q
  have first : a.val = digit lo.val d := by
    unfold a
    rw [UScalar.cast_val_eq, qv]
    rfl
  have space : m.val ≤ span.val := by have := sel.room; omega
  obtain ⟨r, cut, rv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := span) (y := m) space)
  obtain ⟨t, ht, tv⟩ := shr r shift small
  obtain ⟨avail, cap, av, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := 255#u8) (y := a) (U8.le_max a))
  obtain ⟨e, least, ev⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_U64.spec t (core.convert.num.FromU64U8.from avail))
  have amount : e.val = extra lo.val hi.val d := by
    simp [extra, ev, tv, rv, dist, mv, av, first]
  have max := U64.le_max hi
  obtain ⟨_, fits, limit⟩ := limits sel
  unfold BoxBounds.last at fits
  obtain ⟨scaled, adjust, val, _⟩ := spec_imp_exists (U64.ShiftLeft_spec e s (by omega))
  have size : scaled.val = extra lo.val hi.val d * 256 ^ d := by
    rw [val, Nat.shiftLeft_eq, U64.size_eq, amount, shift, pow_mul, show 2 ^ 8 = 256 by rfl]
    apply Nat.mod_eq_of_lt
    omega
  obtain ⟨head, inc, headv⟩ := spec_imp_exists
    (UScalar.add_spec (x := lo) (y := scaled) (by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; omega))
  obtain ⟨stop, add, stopv⟩ := spec_imp_exists
    (UScalar.add_spec (x := head) (y := m) (by
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]; omega))
  have cast : (UScalar.cast .U8 e).val = e.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change e.val < 256; omega)
  obtain ⟨z, final, zv⟩ := spec_imp_exists
    (UScalar.add_spec (x := a) (y := UScalar.cast .U8 e)
      (by rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]; omega))
  refine ⟨⟨stop, s, a, z⟩, ?_, d, sel, shift, first, ?_, ?_⟩
  · unfold a at cap final ⊢
    simp only [BoxStep.peel, sub, run, hm, hq, lift, cut, ht, cap, least,
      adjust, inc, add, final, bind_tc_ok]
  · exact zv.trans (by rw [first, cast, amount])
  · exact stopv.trans (by rw [headv, size, mv]; rfl)

/-- info: 'Anna.Boxes.peel_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms peel_exact

open Anna.Classes (Allows)
open Anna.Intervals (value bound)

variable {box : BoxStep} {xs : List Std.U8}

private theorem nth (i : Nat) (lt : i < xs.length) : xs[i].val = digit (value xs) i := by
  induction xs generalizing i with
  | nil => cases lt
  | cons x xs ih =>
    have small : x.val < 256 := x.hBounds
    cases i with
    | zero => simp [digit, value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    | succ i =>
      rw [List.getElem_cons_succ, ih i (by simpa using lt)]
      unfold digit
      rw [pow_succ', ← Nat.div_div_eq_div_mul, value, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt small, zero_add]

private theorem high {x y k n : Nat} (le : k ≤ n) (a : x < 256 ^ n) (b : y < 256 ^ n) :
    x / 256 ^ k = y / 256 ^ k ↔ ∀ i, k ≤ i → i < n → digit x i = digit y i := by
  constructor
  · intro eq i ki lt
    clear lt
    have same : x / 256 ^ i = y / 256 ^ i := by
      induction ki with
      | refl => exact eq
      | step _ ih => rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, Nat.div_div_eq_div_mul]
    exact congrArg (· % 256) same
  · intro digits
    generalize size : n - k = r
    induction r generalizing k with
    | zero =>
      have eq : k = n := by omega
      rw [eq, Nat.div_eq_of_lt a, Nat.div_eq_of_lt b]
    | succ r ih =>
      have next := ih (k := k + 1) (by omega) (fun i ge => digits i (by omega)) (by omega)
      have same := digits k le_rfl (by omega)
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at next
      unfold digit at same
      omega

/-- The driver pushes the byte classes in reverse wire order. -/
def Emits (w : Word) (box : BoxStep) (xs : List Std.U8) : Prop :=
  let ds := Words.digits (little w) xs
  ∀ i, ∀ h : i < ds.length, ∃ bit : Std.U32, ∃ cls, bit.val = 8 * i ∧
    box.at bit = ok cls ∧ Allows cls ds[i]

private theorem at_digit (rep : Represents w lo hi d box) (i : Nat) (lt : i < (width w).val)
    (b : Std.U8) :
    (∃ bit : Std.U32, ∃ cls, bit.val = 8 * i ∧ box.at bit = ok cls ∧ Allows cls b) ↔
    (i = d → digit lo.val d ≤ b.val ∧ b.val ≤ digit lo.val d + extra lo.val hi.val d) ∧
    (d < i → b.val = digit (last lo.val hi.val d) i) := by
  have small := lt_of_lt_of_le lt (word w).2.2.2
  let s := U32.ofNatCore (8 * i) (by change 8 * i < 4294967296; omega)
  have sv : s.val = 8 * i := rfl
  have unique : ∀ bit : Std.U32, bit.val = 8 * i ↔ bit = s := fun bit =>
    (UScalar.eq_equiv bit s).symm
  simp only [unique, exists_and_left, exists_eq_left]
  have shift := rep.shift
  simp only [BoxStep.at, UScalar.lt_equiv, UScalar.eq_equiv, sv, shift]
  rcases lt_trichotomy i d with lt | rfl | gt
  · simp [show 8 * i < 8 * d by omega, Allows, U8.le_max b, lt.ne, lt.not_gt]
  · simp [Allows, rep.first, rep.last]
  · obtain ⟨q, run, val⟩ := shr box.«end» sv small
    have v : (UScalar.cast .U8 q).val = digit (last lo.val hi.val d) i := by
      rw [UScalar.cast_val_eq, val, rep.stop]
      rfl
    simp only [show ¬ 8 * i < 8 * d by omega, show 8 * i ≠ 8 * d by omega,
      ite_false, run, bind_tc_ok, lift, anna.classes.Class.single, Result.ok.injEq]
    constructor
    · rintro ⟨_, rfl, low, high⟩
      omega
    · intro accepted
      exact ⟨_, rfl, by omega, by omega⟩

theorem emitted_exact (rep : Represents w lo hi d box) (fit : hi.val < 256 ^ (width w).val)
    (full : xs.length = (width w).val) :
    Emits w box xs ↔ lo.val ≤ amount w xs ∧ amount w xs ≤ box.«end».val := by
  let ds := Words.digits (little w) xs
  have len : ds.length = (width w).val := by cases h : little w <;> simp [ds, Words.digits, full, h]
  have top := (limits rep.valid).2.1.trans_lt fit
  have ax : value ds < 256 ^ (width w).val := len ▸ bound ds
  unfold amount
  rw [rep.stop, BoxBounds.digits rep.valid, high (k := d + 1) rep.valid.small ax top]
  simp only [Emits]
  constructor
  · intro each
    have pivot := (at_digit rep d rep.valid.small _).mp (each d (by rw [len]; exact rep.valid.small))
    refine ⟨?_, by simpa only [nth] using pivot.1 rfl⟩
    intro i ge lt
    have get := (at_digit rep i lt _).mp (each i (by rwa [len]))
    simpa only [nth] using get.2 ge
  · rintro ⟨above, pivot⟩ i lt
    have le := lt
    rw [len] at le
    apply (at_digit rep i le _).mpr
    rw [nth]
    exact ⟨fun e => by subst i; exact pivot, fun ge => above i ge le⟩

/-- info: 'Anna.Boxes.emitted_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms emitted_exact

/-- Follow only the integer continuation. The byte ranges of
    each box are independent of all subsequent boxes. -/
def boxes (w : Word) (hi : Std.U64) : Nat → Std.U64 → Result (List BoxStep)
  | 0 => fun _ => fail .maximumSizeExceeded
  | n + 1 => fun lo => do
    let step ← BoxStep.peel w lo hi
    let rest ← step.next hi
    match rest with
    | none => ok [step]
    | some next => do
      let tail ← boxes w hi n next
      ok (step :: tail)

def Partition (w : Word) (hi : Nat) : Nat → List BoxStep → Prop
  | lo, [] => hi < lo
  | lo, step :: tail =>
    lo ≤ step.«end».val ∧ step.«end».val ≤ hi ∧
    (∀ bs : List Std.U8, bs.length = (width w).val →
      (Emits w step bs ↔ lo ≤ amount w bs ∧ amount w bs ≤ step.«end».val)) ∧
    Partition w hi (step.«end».val + 1) tail

private theorem divide (fit : hi.val < 256 ^ (width w).val) (n : Nat)
    (ord : lo.val ≤ hi.val) (fuel : Fuel (width w).val lo.val hi.val n) :
    ∃ steps, boxes w hi n lo = ok steps ∧ steps.length ≤ n ∧ Partition w hi.val lo.val steps := by
  induction n generalizing lo with
  | zero => exact (Nat.not_lt_zero _ (positive fuel ord (word w).2.2.1)).elim
  | succ n ih =>
    obtain ⟨step, run, d, rep⟩ := peel_exact w ord
    obtain ⟨low, upper, _⟩ := limits rep.valid
    rw [← rep.stop] at low upper
    by_cases more : step.«end».val < hi.val
    · have safe : step.«end».val + (1#u64).val ≤ UScalar.max .U64 := by
        simpa [U64.max_eq] using Nat.le_trans more (U64.le_max hi)
      obtain ⟨next, add, nv⟩ := spec_imp_exists (UScalar.add_spec safe)
      have eq : next.val = step.«end».val + 1 := nv
      have remaining := progress rep.valid fit fuel
      rw [← rep.stop, ← eq] at remaining
      obtain ⟨tail, follow, len, partition⟩ := ih (lo := next) (by omega) remaining
      refine ⟨step :: tail, ?_, Nat.succ_le_succ len, low, upper,
        fun _ => emitted_exact rep fit, by rwa [← eq]⟩
      simp only [boxes, run, bind_tc_ok, BoxStep.next, UScalar.lt_equiv, more, ite_true,
        add, follow]
    · refine ⟨[step], ?_, Nat.succ_le_succ (Nat.zero_le _), low, upper,
        fun _ => emitted_exact rep fit, ?_⟩
      · simp only [boxes, run, bind_tc_ok, BoxStep.next, UScalar.lt_equiv, more, ite_false]
      · rw [Partition]
        omega

theorem interval_exact (ord : lo.val ≤ hi.val) (fit : hi.val < 256 ^ (width w).val) :
    ∃ steps, boxes w hi (2 * (width w).val) lo = ok steps ∧ steps.length ≤ 2 * (width w).val ∧
      Partition w hi.val lo.val steps :=
  divide fit _ ord (start _ _ _)

/-- info: 'Anna.Boxes.interval_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms interval_exact

end Anna.Boxes
