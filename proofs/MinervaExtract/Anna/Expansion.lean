import Anna.Routes

/-! In-place expansion of the size intervals used for first-byte projection. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result ControlFlow WP
open anna.paths anna.prefix Anna.Budgets Anna.Routes

namespace Anna.Expansion

abbrev Sizes := Slice Size

/-- A half-open interval of changed cells. All other cells are untouched. -/
def Window (src out : Sizes) (lo hi : Nat) (p : Nat → Option Size → Prop) : Prop :=
  out.length = src.length ∧
  (∀ i, lo ≤ i → i < hi → p i out.val[i]?) ∧
  ∀ i, i < lo ∨ hi ≤ i → out.val[i]? = src.val[i]?

private theorem extend {src out : Sizes} {lo : Nat} {p : Nat → Option Size → Prop}
    (i : Std.Usize) (x : Size) (inside : i.val < out.length)
    (before : Window src out lo i.val p) (pos : lo ≤ i.val) (cell : p i.val (some x)) :
    Window src (out.set i x) lo (i.val + 1) p := by
  refine ⟨(Slice.set_length _ _ _).trans before.1, ?_, ?_⟩
  · intro j hj lt
    by_cases same : i.val = j
    · rw [← same, Slice.set_val_eq, List.getElem?_set_self inside]
      exact cell
    · rw [Slice.set_val_eq, List.getElem?_set_ne same]
      exact before.2.1 j hj (by omega)
  · intro j hj
    rw [Slice.set_val_eq, List.getElem?_set_ne (by omega : i.val ≠ j)]
    exact before.2.2 _ (by omega)

private theorem read (s : Sizes) (i : Std.Usize) (inside : i.val < s.length) :
    ∃ x, s.index_usize i = ok x ∧ s.val[i.val]? = some x := by
  obtain ⟨x, run, eq⟩ := spec_imp_exists (s.index_usize_spec i inside)
  exact ⟨x, run, by rw [List.getElem?_eq_getElem inside, eq]⟩

theorem block_exact (count : Std.Usize) (radix : Std.U32)
    (fits : count.val * radix.val ≤ UScalar.max .Usize) :
    ∃ n, block count radix = ok n ∧ n.val = count.val * radix.val := by
  have cast := UScalar.cast_val_mod_pow_greater_numBits_eq .Usize radix
    (by simp)
  obtain ⟨n, run, val⟩ := spec_imp_exists
    (UScalar.mul_spec (x := count) (y := UScalar.cast .Usize radix) (by rwa [cast]))
  exact ⟨n, run, by rwa [cast] at val⟩

/-- info: 'Anna.Expansion.block_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms block_exact

def Copies (src : Sizes) (start dest i : Nat) (cell : Option Size) : Prop :=
  cell = src.val[start + (i - dest)]?

private theorem copy (src : Sizes) (start count dest : Std.Usize)
    (apart : start = dest ∨ start.val + count.val ≤ dest.val)
    (space : dest.val + count.val ≤ src.length) :
    ∃ out, seed_case_loop src start count dest 0#usize = ok out ∧
      Window src out dest.val (dest.val + count.val) (Copies src start.val dest.val) := by
  let p := Copies src start.val dest.val
  let inv := fun s : Sizes × Std.Usize =>
    s.2.val ≤ count.val ∧ Window src s.1 dest.val (dest.val + s.2.val) p
  suffices run : seed_case_loop src start count dest 0#usize
      ⦃ out => Window src out dest.val (dest.val + count.val) p ⦄ from spec_imp_exists run
  unfold seed_case_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => count.val - s.2.val)
  · rintro ⟨out, j⟩ ⟨le, window⟩
    change j.val ≤ count.val at le
    change Window src out dest.val (dest.val + j.val) p at window
    have len := window.1
    have lim : src.length ≤ UScalar.max .Usize := by scalar_tac
    have source : start.val ≤ dest.val := by rcases apart with rfl | h <;> omega
    simp only [seed_case_loop.body, UScalar.lt_equiv]
    by_cases more : j.val < count.val
    · obtain ⟨a, ha, av⟩ := spec_imp_exists (UScalar.add_spec (x := start) (y := j) (by omega))
      obtain ⟨x, hx, xv⟩ := read out a (by omega)
      obtain ⟨b, hb, bv⟩ := spec_imp_exists (UScalar.add_spec (x := dest) (y := j) (by omega))
      have inside : b.val < out.length := by omega
      obtain ⟨fresh, hw, w⟩ := spec_imp_exists (out.update_spec b x inside)
      obtain ⟨k, hk, kv⟩ := spec_imp_exists
        (UScalar.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      have succ : k.val = j.val + 1 := by simpa using kv
      have saved := window.2.2 a.val (by rcases apart with rfl | h <;> omega)
      have cell : p b.val (some x) := by
        unfold p Copies
        rwa [bv, Nat.add_sub_cancel_left, ← av, ← saved, eq_comm]
      simp only [more, ite_true, ha, hx, hb, hw, hk, bind_tc_ok, spec_ok]
      refine ⟨⟨by change k.val ≤ count.val; omega, ?_⟩, by omega⟩
      change Window src fresh dest.val (dest.val + k.val) p
      rw [w, succ, ← Nat.add_assoc, ← bv]
      rw [← bv] at window
      exact extend _ _ inside window (by omega) cell
    · simp only [more, ite_false, spec_ok]
      rwa [show j.val = count.val by omega] at window
  · simp [inv, Window]; intros; omega

/-- Reverse case order preserves the input block. On the final case the
    source and destination coincide, so even that copy is well-defined. -/
theorem seed_exact (src : Sizes) (start stop count : Std.Usize) (radix : Std.U32)
    (earlier : Nat) (pos : 0 < radix.val)
    (endAt : stop.val = start.val + count.val * (earlier + radix.val))
    (space : stop.val ≤ src.length) :
    ∃ dest out, seed_case src start stop count radix = ok (dest, out) ∧
      dest.val = start.val + count.val * earlier ∧
      Window src out dest.val (dest.val + count.val) (Copies src start.val dest.val) := by
  rw [Nat.mul_add] at endAt
  have lim : stop.val ≤ UScalar.max .Usize := by scalar_tac
  obtain ⟨n, run, nv⟩ := block_exact count radix (by omega)
  obtain ⟨d, sub, dv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := stop) (y := n) (by omega))
  have atBlock : d.val = start.val + count.val * earlier := by omega
  have apart : start = d ∨ start.val + count.val ≤ d.val := by
    cases earlier with
    | zero => left; rw [UScalar.eq_equiv]; simpa using atBlock.symm
    | succ k => rw [Nat.mul_succ] at atBlock; omega
  have included : count.val ≤ count.val * radix.val := Nat.le_mul_of_pos_right _ pos
  obtain ⟨out, action, window⟩ := copy src start count d apart (by omega)
  exact ⟨d, out, by simp [seed_case, run, sub, action], atBlock, window⟩

/-- info: 'Anna.Expansion.seed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seed_exact

def Added (src : Sizes) (common : Size) (i : Nat) (cell : Option Size) : Prop :=
  ∃ a b, src.val[i]? = some a ∧ cell = some b ∧ Bounded b ∧
    b.min.val = a.min.val + common.min.val ∧ b.max.val = a.max.val + common.max.val ∧
    ∀ n, Contains b n ↔ ∃ x y, Contains a x ∧ Contains common y ∧ n = x + y

/-- A shared field shifts each path once and leaves every other block intact. -/
theorem add_exact (src : Sizes) (start stop : Std.Usize) (common : Size)
    (interval : start.val ≤ stop.val) (space : stop.val ≤ src.length)
    (good : Bounded common)
    (fits : ∀ i, start.val ≤ i → i < stop.val → ∀ a, src.val[i]? = some a →
      Bounded a ∧ a.max.val + common.max.val ≤ sliceMax.val) :
    ∃ out, add_common src start stop common = ok out ∧
      Window src out start.val stop.val (Added src common) := by
  let inv := fun s : Sizes × Std.Usize =>
    start.val ≤ s.2.val ∧ s.2.val ≤ stop.val ∧ Window src s.1 start.val s.2.val (Added src common)
  suffices run : add_common src start stop common
      ⦃ out => Window src out start.val stop.val (Added src common) ⦄ from spec_imp_exists run
  unfold add_common add_common_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => stop.val - s.2.val)
  · rintro ⟨out, i⟩ ⟨lower, upper, window⟩
    change start.val ≤ i.val at lower
    change i.val ≤ stop.val at upper
    change Window src out start.val i.val (Added src common) at window
    have len := window.1
    simp only [add_common_loop.body, UScalar.lt_equiv]
    by_cases more : i.val < stop.val
    · have inside : i.val < out.length := by omega
      obtain ⟨x, hx, xv⟩ := read out i inside
      rw [window.2.2 _ (.inr le_rfl)] at xv
      obtain ⟨old, room⟩ := fits i.val lower more x xv
      obtain ⟨y, hy, info⟩ := plus_exact x common old good room
      obtain ⟨fresh, hw, w⟩ := spec_imp_exists (out.update_spec i y inside)
      obtain ⟨j, hj, jv⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have succ : j.val = i.val + 1 := by simpa using jv
      simp only [more, ite_true, hx, hy, hw, hj, bind_tc_ok, spec_ok]
      refine ⟨⟨by change start.val ≤ j.val; omega, by change j.val ≤ stop.val; omega, ?_⟩,
        by omega⟩
      change Window src fresh start.val j.val (Added src common)
      rw [w, succ]
      exact extend _ _ inside window lower ⟨x, y, xv, rfl, info⟩
    · simp only [more, ite_false, spec_ok]
      rwa [show i.val = stop.val by omega] at window
  · simp [inv, Window, interval]; intros; omega

/-- info: 'Anna.Expansion.add_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms add_exact

def Cell (table : Sizes) (i k : Nat) : Prop :=
  ∃ s, table.val[i]? = some s ∧ Contains s k

/-- Input j for child path p occupies slot start + j + count * p. -/
def Expanded (src out : Sizes) (start count paths : Nat) (widths : Attains) : Prop :=
  out.length = src.length ∧
  (∀ i, i < start ∨ start + count * paths ≤ i → out.val[i]? = src.val[i]?) ∧
  ∀ p, p < paths → ∀ j, j < count → ∀ k,
    Cell out (start + j + count * p) k ↔
    ∃ x y, Cell src (start + j) x ∧ widths p y ∧ k = x + y

theorem one_path {src out : Sizes} {start count : Nat} {common : Size}
    (shift : Window src out start (start + count) (Added src common)) :
    Expanded src out start count 1 (fun p k => p = 0 ∧ Contains common k) := by
  refine ⟨shift.1, by simpa using shift.2.2, ?_⟩
  intro p hp j hj k
  obtain ⟨a, b, ha, hb, _, _, _, add⟩ := shift.2.1 (start + j) (by omega) (by omega)
  simp [Cell, show p = 0 by omega, ha, hb, add]

/-- info: 'Anna.Expansion.one_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_path

/-- Sums and products here are in mathematical naturals. The flat buffer
    operations above establish the corresponding machine bounds. -/
theorem product {src middle out : Sizes} {start count m n : Nat} {a b : Attains}
    (positiveTail : 0 < n) (first : Expanded src middle start count m a)
    (second : Expanded middle out start (count * m) n b) :
    Expanded src out start count (m * n)
      (recordSizes m n a b) := by
  refine ⟨second.1.trans first.1, ?_, ?_⟩
  · intro i hi
    rw [second.2.1 _ (by simpa [Nat.mul_assoc] using hi)]
    have le := Nat.mul_le_mul_left count (Nat.le_mul_of_pos_right m positiveTail)
    exact first.2.1 _ (by omega)
  intro p hp j hj k
  unfold recordSizes
  have positive : 0 < m := Nat.pos_of_mul_pos_right (by omega : 0 < m * n)
  let i := p % m
  let q := p / m
  have il : i < m := Nat.mod_lt _ positive
  have ql : q < n := (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [Nat.mul_comm])
  have split : p = i + m * q := (Nat.mod_add_div p m).symm
  have child : j + count * i < count * m := by
    have hi := Nat.mul_le_mul_left count (show i + 1 ≤ m by omega)
    rw [Nat.mul_succ] at hi
    omega
  have offset : start + j + count * p = start + (j + count * i) + count * m * q := by
    calc
      _ = start + j + count * (i + m * q) := by rw [← split]
      _ = _ := by ring
  rw [offset, second.2.2 q ql _ child, ← Nat.add_assoc]
  constructor
  · rintro ⟨l, y, h, hy, rfl⟩
    obtain ⟨w, x, hw, hx, rfl⟩ := (first.2.2 i il j hj l).mp h
    exact ⟨w, x + y, hw, ⟨i, q, x, y, il, ql, split, hx, hy, rfl⟩, by omega⟩
  · rintro ⟨w, z, hw, ⟨u, v, x, y, small, _, eq, hx, hy, rfl⟩, rfl⟩
    have ui : i = u := by unfold i; rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]
    have vq : q = v := by
      unfold q
      rw [eq, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt small, zero_add]
    rw [← ui] at hx
    rw [← vq] at hy
    exact ⟨w + x, y, (first.2.2 i il j hj _).mpr ⟨w, x, hw, hx, rfl⟩, hy, by omega⟩

/-- info: 'Anna.Expansion.product' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms product

/-- A final copy from the base address to itself changes no cell. -/
theorem same_block {src out : Sizes} {start count : Nat}
    (copied : Window src out start (start + count) (Copies src start start)) : out = src := by
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases inside : start ≤ i ∧ i < start + count
  · have h := copied.2.1 i inside.1 inside.2
    rwa [Copies, Nat.add_sub_of_le inside.1] at h
  exact copied.2.2 _ (by omega)

/-- info: 'Anna.Expansion.same_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_block

/-- The later case receives the original inputs, and expanding the earlier
    case last cannot clobber it. No intervening tag block is reachable. -/
theorem union {src seeded later out : Sizes} {start count m n : Nat} {a b : Attains}
    (early : 0 < m) (late : 0 < n)
    (seed : Window src seeded (start + count * m) (start + count * m + count)
      (Copies src start (start + count * m)))
    (right : Expanded seeded later (start + count * m) count n b)
    (left : Expanded later out start count m a) :
    Expanded src out start count (m + n)
      (caseSizes m a b) := by
  have le := Nat.le_mul_of_pos_right count early
  have width := Nat.le_mul_of_pos_right count late
  refine ⟨left.1.trans (right.1.trans seed.1), ?_, ?_⟩
  · intro i hi
    rw [Nat.mul_add] at hi
    rw [left.2.1 _ (by omega), right.2.1 _ (by omega), seed.2.2 _ (by omega)]
  intro p hp j hj k
  unfold caseSizes
  by_cases earlier : p < m
  · have input (x : Nat) : Cell later (start + j) x ↔ Cell src (start + j) x := by
      unfold Cell
      rw [right.2.1 _ (by omega), seed.2.2 _ (by omega)]
    rw [left.2.2 p earlier j hj]
    simp only [input, earlier, true_and]
    refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
    exact and_congr (or_iff_left (by rintro ⟨i, e, _⟩; omega)).symm Iff.rfl
  let q := p - m
  have pq : p = m + q := by unfold q; omega
  have pos : start + count * m ≤ start + j + count * p := by
    have := Nat.mul_le_mul_left count (by omega : m ≤ p)
    omega
  have offset : start + j + count * p = start + count * m + j + count * q := by
    rw [pq, Nat.mul_add]
    omega
  have input (x : Nat) : Cell seeded (start + count * m + j) x ↔ Cell src (start + j) x := by
    have h := seed.2.1 (start + count * m + j) (by omega) (by omega)
    rw [Copies, Nat.add_sub_cancel_left] at h
    unfold Cell
    rw [h]
  have saved : Cell out (start + j + count * p) k ↔ Cell later (start + j + count * p) k := by
    unfold Cell
    rw [left.2.1 _ (.inr pos)]
  rw [saved, offset, right.2.2 q (by omega) j hj]
  simp only [input, earlier, false_and, false_or]
  refine exists_congr fun x => exists_congr fun y => and_congr_right fun _ => ?_
  refine and_congr ⟨fun h => ⟨q, pq, h⟩, ?_⟩ Iff.rfl
  rintro ⟨i, eq, h⟩
  rwa [show q = i by omega]

/-- info: 'Anna.Expansion.union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms union

theorem unique {out : Sizes} {i : Nat} {s : Size}
    (good : Bounded s) (same : ∀ k, Cell out i k ↔ Contains s k) :
    out.val[i]? = some s := by
  obtain ⟨t, slot, low⟩ := (same s.min.val).mpr ⟨le_rfl, good.1⟩
  have eq (k : Nat) : Contains t k ↔ Contains s k := by
    simpa [Cell, slot] using same k
  have ordered : t.min.val ≤ t.max.val := low.1.trans low.2
  have high := (eq s.max.val).mpr ⟨good.1, le_rfl⟩
  have a := (eq t.min.val).mp ⟨le_rfl, ordered⟩
  have b := (eq t.max.val).mp ⟨ordered, le_rfl⟩
  have minimum := (UScalar.eq_equiv _ _).mpr (Nat.le_antisymm low.1 a.1)
  have maximum := (UScalar.eq_equiv _ _).mpr (Nat.le_antisymm b.2 high.2)
  rw [slot]
  cases t
  cases s
  congr

/-- info: 'Anna.Expansion.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique

/-- The strided slot holds the exact interval sum, including both endpoints.
    This also covers a partially expanded record with more than one input. -/
theorem extend_at {src out : Sizes} {start count paths peak : Nat} {index : Index}
    {a : Attains} (family : Family index paths peak a)
    (expanded : Expanded src out start count paths a)
    (path : Std.U32) (inside : path.val < paths)
    (j : Nat) (offset : j < count) (base : Size) (slot : src.val[start + j]? = some base)
    (good : Bounded base) (fits : base.max.val + peak ≤ sliceMax.val) :
    ∃ s sum, index path = ok s ∧ base.plus s = ok sum ∧
      out.val[start + j + count * path.val]? = some sum := by
  obtain ⟨s, run, bounded, hi, sizes⟩ := size_on family path inside
  obtain ⟨sum, add, valid, _, _, totals⟩ := plus_exact base s good bounded (by omega)
  refine ⟨s, sum, run, add, unique valid ?_⟩
  intro k
  rw [expanded.2.2 path.val inside j offset, totals]
  simp [Cell, slot, sizes]

/-- info: 'Anna.Expansion.extend_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extend_at

/-- With the empty record in the first cell, each final slot denotes
    exactly the sizes that the runtime scanner uses on the same path. -/
theorem extend_sizes {src out : Sizes} {index : Index} {count peak : Nat} {a : Attains}
    (family : Family index count peak a)
    (init : ∀ k, Cell src 0 k ↔ k = 0) (expanded : Expanded src out 0 1 count a)
    (path : Std.U32) (bound : path.val < count) :
    ∃ s, index path = ok s ∧ Bounded s ∧
      ∀ k, Cell out path.val k ↔ Contains s k := by
  obtain ⟨s, run, good, _, exactSize⟩ := size_on family path bound
  refine ⟨s, run, good, ?_⟩
  intro k
  have cell := expanded.2.2 path.val bound 0 (by decide) k
  simpa [init, exactSize] using cell

/-- info: 'Anna.Expansion.extend_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extend_sizes

end Anna.Expansion
