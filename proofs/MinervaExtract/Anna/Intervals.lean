import Anna.Funs

/-! Exact completions of partial unsigned integers. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP

namespace Anna.Intervals

theorem block {lo hi p s : Nat} (ord : lo ≤ hi) (pos : 0 < s) :
    lo / s ≤ p ∧ p ≤ hi / s ↔
    ∃ tail : Nat, tail < s ∧ lo ≤ p * s + tail ∧ p * s + tail ≤ hi := by
  rw [Nat.div_le_iff_le_mul pos, Nat.le_div_iff_mul_le pos]
  constructor
  · intro h
    exact ⟨lo - p * s, by omega, by omega, by omega⟩
  · rintro ⟨tail, ht, hl, hh⟩
    omega

private def distance (lo p s : Nat) : Nat :=
  if lo % s ≤ p then p - lo % s else s - lo % s + p

private theorem progression {lo hi p s : Nat} (ord : lo ≤ hi) (hp : p < s) :
    distance lo p s ≤ hi - lo ↔
    ∃ tail : Nat, lo ≤ p + s * tail ∧ p + s * tail ≤ hi := by
  have decomp := Nat.mod_add_div lo s
  have rem := Nat.mod_lt lo (by omega : 0 < s)
  unfold distance
  split
  · constructor
    · intro h
      exact ⟨lo / s, by omega, by omega⟩
    · rintro ⟨tail, hl, hh⟩
      have hq : lo / s ≤ tail := by
        by_contra! lt
        have := Nat.mul_le_mul_left s (show tail + 1 ≤ lo / s by omega)
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      have := Nat.mul_le_mul_left s hq
      omega
  · constructor
    · intro h
      refine ⟨lo / s + 1, ?_, ?_⟩ <;> rw [Nat.mul_add, Nat.mul_one] <;> omega
    · rintro ⟨tail, hl, hh⟩
      have hq : lo / s + 1 ≤ tail := by
        by_contra! lt
        have := Nat.mul_le_mul_left s (show tail ≤ lo / s by omega)
        omega
      have := Nat.mul_le_mul_left s hq
      rw [Nat.mul_add, Nat.mul_one] at this
      omega

/-- For BE, the suffix fills a block of size `scale`. -/
theorem big_exact (lo hi p scale : Std.U64) (ord : lo.val ≤ hi.val) (pos : 0 < scale.val) :
    ∃ answer, anna.prefix.big lo hi p scale = ok answer ∧
      (answer = true ↔ ∃ tail : Nat, tail < scale.val ∧ lo.val ≤ p.val * scale.val + tail ∧
        p.val * scale.val + tail ≤ hi.val) := by
  obtain ⟨x, hx, xv⟩ := UScalar.div_spec lo (y := scale) pos.ne'
  obtain ⟨y, hy, yv⟩ := UScalar.div_spec hi (y := scale) pos.ne'
  rw [← block ord pos, anna.prefix.big, hx]
  simp only [bind_tc_ok]
  split
  · rename_i h
    rw [hy]
    refine ⟨_, rfl, ?_⟩
    simp [← xv, ← yv, UScalar.le_equiv] at h ⊢
    exact fun _ => h
  · rename_i h
    refine ⟨false, rfl, ?_⟩
    simp [← xv, UScalar.le_equiv] at h ⊢
    omega

/-- For LE, completions form one congruence class, including across a wrap. -/
theorem little_exact (lo hi p stride : Std.U64) (ord : lo.val ≤ hi.val) (hp : p.val < stride.val) :
    ∃ answer, anna.prefix.little lo hi p stride = ok answer ∧
      (answer = true ↔ ∃ tail : Nat, lo.val ≤ p.val + stride.val * tail ∧
        p.val + stride.val * tail ≤ hi.val) := by
  have pos : 0 < stride.val := by omega
  obtain ⟨r, hr, rv⟩ := spec_imp_exists (UScalar.rem_spec lo (y := stride) pos.ne')
  obtain ⟨gap, hg, gv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := hi) (y := lo) ord)
  rw [← progression ord hp, anna.prefix.little, hr]
  simp only [bind_tc_ok]
  unfold distance
  rw [← rv]
  by_cases hrp : r.val ≤ p.val
  · obtain ⟨d, hd, dv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := p) (y := r) hrp)
    simp only [UScalar.le_equiv, hrp, ite_true, hd, hg, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp [dv, gv]
  · have rlt : r.val < stride.val := rv ▸ Nat.mod_lt lo.val pos
    obtain ⟨x, hx, xv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := stride) (y := r) rlt.le)
    have sum : x.val + p.val ≤ UScalar.max .U64 := by
      have bound := U64.le_max stride
      rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq]
      omega
    obtain ⟨d, hd, dv⟩ := spec_imp_exists (UScalar.add_spec (x := x) (y := p) sum)
    simp only [UScalar.le_equiv, hrp, ite_false, hx, hd, hg, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    simp [dv, xv, gv]

/-- Low byte first. Reversal gives the corresponding BE value. -/
def value : List Std.U8 → Nat
  | [] => 0
  | x :: xs => x.val + 256 * value xs

theorem append (xs ys : List Std.U8) :
    value (xs ++ ys) = value xs + 256 ^ xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

/-- An unsigned value fits its digit count. -/
theorem bound (xs : List Std.U8) : value xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [value]
  | cons b xs ih =>
    have hb := U8.lt_succ_max b
    simp only [value, List.length_cons, pow_succ]
    omega

/-- Every value in range has a spelling of the requested width. -/
theorem encode (n x : Nat) (h : x < 256 ^ n) :
    ∃ bytes : List Std.U8, bytes.length = n ∧ value bytes = x := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero] at h
    exact ⟨[], rfl, by simp [value]; omega⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨xs, hn, hx⟩ := ih (x / 256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
    have hb : x % 256 < 2 ^ UScalarTy.U8.numBits := by
      simpa using Nat.mod_lt x (by decide : 0 < 256)
    refine ⟨U8.ofNatCore (x % 256) hb :: xs, by simp [hn], ?_⟩
    rw [value, U8.ofNatCore_val_eq, hx, Nat.mod_add_div]

/-- Each accepted BE prefix has a concrete suffix of the missing width, and conversely. -/
theorem big_bytes (lo hi p scale : Std.U64) (xs : List Std.U8) (missing : Nat)
    (ord : lo.val ≤ hi.val) (digits : p.val = value xs.reverse)
    (width : scale.val = 256 ^ missing) :
    ∃ answer, anna.prefix.big lo hi p scale = ok answer ∧
      (answer = true ↔ ∃ ys : List Std.U8, ys.length = missing ∧
        lo.val ≤ value (xs ++ ys).reverse ∧ value (xs ++ ys).reverse ≤ hi.val) := by
  obtain ⟨answer, run, spec⟩ := big_exact lo hi p scale ord (by rw [width]; positivity)
  refine ⟨answer, run, spec.trans ?_⟩
  rw [width, digits]
  constructor
  · rintro ⟨tail, ht, hl, hh⟩
    obtain ⟨ys, hn, hv⟩ := encode missing tail ht
    refine ⟨ys.reverse, by simpa using hn, ?_⟩
    rw [List.reverse_append, List.reverse_reverse, append, hn, hv, Nat.mul_comm, Nat.add_comm]
    exact ⟨hl, hh⟩
  · rintro ⟨ys, hn, hl, hh⟩
    have h := bound ys.reverse
    rw [List.length_reverse, hn] at h
    rw [List.reverse_append, append, List.length_reverse, hn, Nat.mul_comm, Nat.add_comm] at hl hh
    exact ⟨_, h, hl, hh⟩

/-- The upper endpoint fits the word. This bounds the high digits of every LE witness. -/
theorem little_bytes (lo hi p stride : Std.U64) (xs : List Std.U8) (missing : Nat)
    (ord : lo.val ≤ hi.val) (digits : p.val = value xs)
    (width : stride.val = 256 ^ xs.length)
    (fits : hi.val < 256 ^ (xs.length + missing)) :
    ∃ answer, anna.prefix.little lo hi p stride = ok answer ∧
      (answer = true ↔ ∃ ys : List Std.U8, ys.length = missing ∧
        lo.val ≤ value (xs ++ ys) ∧ value (xs ++ ys) ≤ hi.val) := by
  obtain ⟨answer, run, spec⟩ := little_exact lo hi p stride ord (by rw [width, digits]; exact bound xs)
  refine ⟨answer, run, spec.trans ?_⟩
  rw [width, digits]
  constructor
  · rintro ⟨tail, hl, hh⟩
    have ht : tail < 256 ^ missing := by
      rw [pow_add] at fits
      by_contra! larger
      have := Nat.mul_le_mul_left (256 ^ xs.length) larger
      omega
    obtain ⟨ys, hn, hv⟩ := encode missing tail ht
    exact ⟨ys, hn, by rw [append, hv]; exact ⟨hl, hh⟩⟩
  · rintro ⟨ys, _, hl, hh⟩
    rw [append] at hl hh
    exact ⟨_, hl, hh⟩

/-- info: 'Anna.Intervals.big_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms big_exact

/-- info: 'Anna.Intervals.little_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms little_exact

/-- info: 'Anna.Intervals.big_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms big_bytes

/-- info: 'Anna.Intervals.little_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms little_bytes

/-- info: 'Anna.Intervals.bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bound

/-- info: 'Anna.Intervals.encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms encode

/-- info: 'Anna.Intervals.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms append

/-- info: 'Anna.Intervals.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block

end Anna.Intervals
