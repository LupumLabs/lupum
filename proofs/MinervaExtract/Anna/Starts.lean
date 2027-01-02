import Anna.Flags

/-! First-byte certificates for bounded wire integers. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP
open anna.first Anna.Intervals Anna.Words

namespace Anna.Starts

/-- A concrete word beginning with the given byte. -/
def Begins (little : Bool) (w lo hi : Nat) (b : Std.U8) : Prop :=
  ∃ ys : List Std.U8, 1 + ys.length = w ∧
    lo ≤ value (digits little (b :: ys)) ∧ value (digits little (b :: ys)) ≤ hi

/-- An interval on the number line projects onto a circular interval of bytes. -/
def Projects (start finish : Nat) (b : Std.U8) : Prop :=
  ∃ n, start ≤ n ∧ n ≤ finish ∧ n % 256 = b.val

private theorem little_first (w lo hi : Nat) (b : Std.U8) (pos : 0 < w)
    (limit : hi < 256 ^ w) :
    Begins true w lo hi b ↔ Projects lo hi b := by
  have small := U8.lt_succ_max b
  constructor
  · rintro ⟨ys, _, l, h⟩
    refine ⟨_, l, h, ?_⟩
    simp [digits, value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
  · rintro ⟨n, l, h, byte⟩
    have bound : n / 256 < 256 ^ (w - 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256), ← pow_succ, Nat.sub_add_cancel pos]
      exact lt_of_le_of_lt h limit
    obtain ⟨ys, len, val⟩ := encode _ _ bound
    refine ⟨ys, by omega, ?_⟩
    simp only [digits, ite_true, value, val, ← byte, Nat.mod_add_div]
    exact ⟨l, h⟩

private theorem big_first (w lo hi : Nat) (b : Std.U8) (pos : 0 < w)
    (ord : lo ≤ hi) (limit : hi < 256 ^ w) :
    Begins false w lo hi b ↔ Projects (lo / 256 ^ (w - 1)) (hi / 256 ^ (w - 1)) b := by
  let stride := 256 ^ (w - 1)
  have positive : 0 < stride := by unfold stride; positivity
  have digit : hi / stride < 256 := by
    rw [Nat.div_lt_iff_lt_mul positive, Nat.mul_comm]
    unfold stride
    rw [← pow_succ, Nat.sub_add_cancel pos]
    exact limit
  have spell : ∀ ys : List Std.U8, ys.length = w - 1 →
      value (digits false (b :: ys)) = b.val * stride + value ys.reverse := by
    intro ys len
    simp [digits, Intervals.append, value, len, stride, Nat.mul_comm, Nat.add_comm]
  constructor
  · rintro ⟨ys, len, l, h⟩
    have count : ys.length = w - 1 := by omega
    rw [spell ys count] at l h
    have small : value ys.reverse < stride := by
      simpa [stride, count] using bound ys.reverse
    obtain ⟨loByte, hiByte⟩ := (Intervals.block ord positive).mpr ⟨_, small, l, h⟩
    exact ⟨b.val, loByte, hiByte, Nat.mod_eq_of_lt (lt_of_le_of_lt hiByte digit)⟩
  · rintro ⟨n, l, h, eq⟩
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt h digit)] at eq
    subst n
    obtain ⟨tail, small, low, high⟩ := (Intervals.block ord positive).mp ⟨l, h⟩
    obtain ⟨ys, len, val⟩ := encode (w - 1) tail small
    refine ⟨ys.reverse, by rw [List.length_reverse]; omega, ?_⟩
    rw [spell _ (by simpa using len), List.reverse_reverse, val]
    exact ⟨low, high⟩

private theorem project (a z : Nat) (b : Std.U8) (ord : a ≤ z) :
    Projects a z b ↔ ∃ i, i ≤ z - a ∧ (a % 256 + i) % 256 = b.val := by
  constructor
  · rintro ⟨x, lo, hi, val⟩
    exact ⟨x - a, by omega, by rw [Nat.mod_add_mod, Nat.add_sub_of_le lo]; exact val⟩
  · rintro ⟨i, len, val⟩
    exact ⟨a + i, by omega, by omega, by rwa [Nat.mod_add_mod] at val⟩

private theorem covers (a z : Nat) (b : Std.U8) (wide : 255 ≤ z - a) : Projects a z b := by
  have small := U8.lt_succ_max b
  rw [project a z b (by omega)]
  by_cases after : a % 256 ≤ b.val
  · exact ⟨b.val - a % 256, by omega, by rw [Nat.add_sub_of_le after, Nat.mod_eq_of_lt small]⟩
  · exact ⟨256 + b.val - a % 256, by omega, by omega⟩

abbrev Table := Aeneas.Std.Array Bool 256#usize

def Marked (set : Table) (b : Std.U8) : Prop := set.val[b.val]? = some true

private theorem inRange (a : Table) (i : Std.Usize) (lt : i.val < 256) :
    ∃ b, a.index_usize i = ok b ∧ a.val[i.val]? = some b := by
  have h : i.val < a.length := by simpa using lt
  obtain ⟨b, read, val⟩ := spec_imp_exists (Aeneas.Std.Array.index_usize_spec a i h)
  exact ⟨b, read, by rw [List.getElem?_eq_getElem, val]⟩

private def Apart (a b : Table) (n : Nat) : Prop :=
  ∀ i < n, a.val[i]? = some true → b.val[i]? ≠ some true

/-- Exhausting the byte alphabet is a necessary and sufficient test for disjoint tables. -/
theorem disjoint_exact (a b : Table) :
    ∃ result, disjoint a b = ok result ∧
      (result = true ↔ ∀ x, Marked a x → ¬ Marked b x) := by
  have iffApart : Apart a b 256 ↔ ∀ x, Marked a x → ¬ Marked b x := by
    constructor
    · intro h x
      exact h x.val (U8.lt_succ_max x)
    · intro h i hi
      have fits : i < 2 ^ UScalarTy.U8.numBits := hi
      simpa only [Marked, U8.ofNatCore_val_eq] using h (U8.ofNatCore i fits)
  rw [← iffApart]
  let inv := fun i : Std.Usize => i.val ≤ 256 ∧ Apart a b i.val
  suffices run : disjoint a b ⦃ r => r = true ↔ Apart a b 256 ⦄ from spec_imp_exists run
  unfold disjoint disjoint_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => 256 - i.val)
  · rintro i ⟨le, seen⟩
    rw [disjoint_loop.body]
    by_cases more : i < 256#usize
    · have lt : i.val < 256 := by simpa [UScalar.lt_equiv] using more
      obtain ⟨x, hx, xv⟩ := inRange a i lt
      obtain ⟨y, hy, yv⟩ := inRange b i lt
      obtain ⟨next, step, nv⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have succ : next.val = i.val + 1 := by simpa using nv
      have advance (no : ¬(x = true ∧ y = true)) :
          inv next ∧ 256 - next.val < 256 - i.val := by
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj
        by_cases earlier : j < i.val
        · exact seen j earlier
        · rw [show j = i.val by omega, xv, yv]
          simpa [not_and] using no
      have hit (both : x = true ∧ y = true) : ¬ Apart a b 256 := by
        intro apart
        exact apart i.val lt (by rw [xv, both.1]) (by rw [yv, both.2])
      cases x <;> cases y <;>
        simp [more, hx, hy, step, spec_ok] <;>
        first | exact advance (by simp) | exact hit (by simp)
    · have last : i.val = 256 := by simp [UScalar.lt_equiv] at more; omega
      simp only [more, ite_false, spec_ok, true_iff]
      rwa [last] at seen
  · simp [inv, Apart]

/-- info: 'Anna.Starts.disjoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disjoint_exact

private def Filled (initial out : Table) (start n : Nat) : Prop :=
  ∀ b : Std.U8, Marked out b ↔ Marked initial b ∨ ∃ i < n, (start + i) % 256 = b.val

private theorem next (initial out : Table) (start n : Nat) (atByte : Std.Usize)
    (index : atByte.val = (start + n) % 256) (filled : Filled initial out start n) :
    Filled initial (out.set atByte true) start (n+1) := by
  intro b
  by_cases same : atByte.val = b.val
  · have written : Marked (out.set atByte true) b := by
      rw [Marked, Aeneas.Std.Array.set_val_eq, same]
      exact List.getElem?_set_self (by simpa using U8.lt_succ_max b)
    exact iff_of_true written (.inr ⟨n, by omega, index.symm.trans same⟩)
  · have other : Marked (out.set atByte true) b ↔ Marked out b := by
      rw [Marked, Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne same, Marked]
    rw [other, filled b]
    apply or_congr_right
    constructor
    · rintro ⟨i, lt, eq⟩
      exact ⟨i, by omega, eq⟩
    · rintro ⟨i, lt, eq⟩
      have ne : i ≠ n := by rintro rfl; exact same (index.trans eq)
      exact ⟨i, by omega, eq⟩

private theorem fill (set : Table) (span : Std.U64) (start : Std.Usize)
    (narrow : span.val < 255) (byte : start.val < 256) :
    ∃ out, mark_first_loop set span start 0#usize = ok out ∧
      Filled set out start.val (span.val + 1) := by
  let inv := fun s : Table × Std.Usize =>
    s.2.val ≤ span.val + 1 ∧ Filled set s.1 start.val s.2.val
  have cast := UScalar.cast_val_mod_pow_of_inBounds_eq .Usize span (by scalar_tac)
  suffices run : mark_first_loop set span start 0#usize
      ⦃ out => Filled set out start.val (span.val + 1) ⦄ from spec_imp_exists run
  unfold mark_first_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => span.val + 1 - s.2.val)
  · rintro ⟨out, i⟩ ⟨bound, filled⟩
    change i.val ≤ span.val + 1 at bound
    change Filled set out start.val i.val at filled
    simp only [mark_first_loop.body, lift, bind_tc_ok, UScalar.le_equiv, cast]
    by_cases more : i.val ≤ span.val
    · obtain ⟨sum, hs, sv⟩ := spec_imp_exists
        (UScalar.add_spec (x := start) (y := i) (by scalar_tac))
      obtain ⟨j, hj, jv⟩ := spec_imp_exists
        (UScalar.rem_spec sum (y := 256#usize) (by decide))
      have index : j.val = (start.val + i.val) % 256 := by simpa [sv] using jv
      have room : j.val < out.length := by simp [index]; omega
      obtain ⟨updated, write, val⟩ := spec_imp_exists
        (Aeneas.Std.Array.update_spec out j true room)
      obtain ⟨k, hk, kv⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have succ : k.val = i.val + 1 := by simpa using kv
      simp only [more, ite_true, hs, hj, write, hk, bind_tc_ok, spec_ok]
      refine ⟨⟨by change k.val ≤ span.val + 1; omega, ?_⟩, by omega⟩
      change Filled set updated start.val k.val
      rw [succ, val]
      exact next _ _ _ _ _ index filled
    · simp only [more, ite_false, spec_ok]
      rwa [show i.val = span.val + 1 by omega] at filled
  · simp [inv, Filled]

/-- Projecting an interval takes a union with the previous table, including
    every low-byte wrap and all 256 values at a span of exactly 255. -/
theorem mark_first_exact (set : Table) (little : Bool) (width : Std.Usize) (lo hi : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) (ord : lo.val ≤ hi.val)
    (limit : hi.val < 256 ^ width.val) :
    ∃ out, mark_first set little width lo hi = ok out ∧
      ∀ b, Marked out b ↔ Marked set b ∨ Begins little width.val lo.val hi.val b := by
  obtain ⟨bits, shift, size, room⟩ :=
    Flags.shift little width 1#usize pos (by decide) small
  obtain ⟨a, ha, av, _⟩ := spec_imp_exists (U64.ShiftRight_spec lo bits room)
  obtain ⟨z, hz, zv, _⟩ := spec_imp_exists (U64.ShiftRight_spec hi bits room)
  have order : a.val ≤ z.val := by
    rw [av, zv, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right ord
  have starts (b : Std.U8) :
      Begins little width.val lo.val hi.val b ↔ Projects a.val z.val b := by
    rw [av, zv, size]
    cases little with
    | true => simpa using little_first width.val lo.val hi.val b pos limit
    | false =>
      simp only [Bool.false_eq_true, ite_false, Nat.shiftRight_eq_div_pow, pow_mul]
      exact big_first _ _ _ b pos ord limit
  obtain ⟨span, hs, sv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := z) (y := a) order)
  simp only [mark_first, shift, ha, hz, hs, bind_tc_ok]
  by_cases wide : span ≥ 255#u64
  · have high : 255 ≤ z.val - a.val := by simpa [UScalar.le_equiv, sv] using wide
    simp only [wide, ite_true]
    refine ⟨_, rfl, fun b => iff_of_true ?_ (.inr ((starts b).mpr (covers _ _ b high)))⟩
    have lt : b.val < 256 := U8.lt_succ_max b
    rw [Marked, Aeneas.Std.Array.repeat_val]
    exact List.getElem?_replicate_of_lt lt
  · have narrow : span.val < 255 := by simp [UScalar.le_equiv] at wide; omega
    let start := UScalar.cast .Usize (UScalar.cast .U8 a)
    have low : start.val = a.val % 256 := by
      unfold start
      rw [UScalar.cast_val_mod_pow_greater_numBits_eq .Usize _
        (by simp), UScalar.cast_val_eq]
      rfl
    obtain ⟨out, run, marked⟩ := fill set span start narrow (by rw [low]; omega)
    simp only [wide, ite_false, lift, bind_tc_ok]
    refine ⟨out, run, fun b => ?_⟩
    rw [marked, starts, project _ _ _ order, sv, low]
    simp

/-- info: 'Anna.Starts.mark_first_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mark_first_exact

/-- Absence from a projected table rules out every spelling with this head. -/
theorem excluded (set out : Table) (little : Bool) (width : Std.Usize) (lo hi : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) (ord : lo.val ≤ hi.val)
    (limit : hi.val < 256 ^ width.val) (run : mark_first set little width lo hi = ok out)
    (b : Std.U8) (absent : ¬ Marked out b) (ys : List Std.U8)
    (len : (b :: ys).length = width.val) :
    ¬ (lo.val ≤ value (digits little (b :: ys)) ∧ value (digits little (b :: ys)) ≤ hi.val) := by
  obtain ⟨table, h, exactMark⟩ := mark_first_exact set little width lo hi pos small ord limit
  rw [run] at h
  cases h
  intro valid
  exact absent ((exactMark b).mpr (.inr ⟨ys, by simp only [List.length_cons] at len; omega, valid⟩))

/-- info: 'Anna.Starts.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms excluded

abbrev Language := List Std.U8 → Prop

def Covers (table : Table) (writes : Language) : Prop :=
  ∀ b xs, writes (b :: xs) → Marked table b

def Admits (writes : Language) (xs : List Std.U8) : Prop :=
  ∃ tail, writes (xs ++ tail)

/-- Prefixes include whole values. A disjoint pair can still share the empty prefix. -/
theorem separate_at_first_byte (a b : Table) (left right : Language)
    (ha : Covers a left) (hb : Covers b right) (run : disjoint a b = ok true)
    (input : List Std.U8) (ne : input ≠ []) :
    ¬ (Admits left input ∧ Admits right input) := by
  obtain ⟨r, h, apart⟩ := disjoint_exact a b
  rw [run] at h
  cases h
  obtain _ | ⟨x, xs⟩ := input
  · exact False.elim (ne rfl)
  rintro ⟨⟨u, vu⟩, ⟨v, vv⟩⟩
  exact apart.mp rfl x (ha x (xs ++ u) vu) (hb x (xs ++ v) vv)

/-- info: 'Anna.Starts.separate_at_first_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separate_at_first_byte

end Anna.Starts
