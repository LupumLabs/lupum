import Anna.Budgets

/-! A tagged union concatenates its branches. A record takes the Cartesian
    product with the first field as its least significant digit. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix anna.paths Anna.Budgets

namespace Anna.Routes

theorem split_exact (path radix : Std.U32) (n : Nat) (positive : 0 < radix.val)
    (bound : path.val < radix.val * n) :
    ∃ digit rest, anna.paths.split path radix = ok (digit, rest) ∧
      digit.val < radix.val ∧ rest.val < n ∧ path.val = digit.val + radix.val * rest.val ∧
      ∀ d k : Nat, d < radix.val → path.val = d + radix.val * k → d = digit.val ∧ k = rest.val := by
  obtain ⟨digit, digitRun, dv⟩ := spec_imp_exists (UScalar.rem_spec path (y := radix) positive.ne')
  obtain ⟨rest, restRun, rv⟩ := UScalar.div_spec path (y := radix) positive.ne'
  refine ⟨digit, rest, by simp [anna.paths.split, digitRun, restRun], ?_, ?_, ?_, ?_⟩
  · rw [dv]; exact Nat.mod_lt _ positive
  · rw [rv, Nat.div_lt_iff_lt_mul positive, Nat.mul_comm]; exact bound
  · rw [dv, rv, Nat.mod_add_div]
  · intro d k small v
    rw [dv, rv, v, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.add_mul_div_left _ _ positive,
      Nat.div_eq_of_lt small, zero_add]
    exact ⟨rfl, rfl⟩

/-- info: 'Anna.Routes.split_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms split_exact

/-- Fold the extracted routing decision over consecutive tag path counts. -/
def branch : List Std.U32 → Std.U32 → Result (Option (Nat × Std.U32))
  | [], _ => ok none
  | count :: counts, path => do
    let step ← route path count
    match step with
    | .Here child => ok (some (0, child))
    | .Later next =>
      let tail ← branch counts next
      ok (tail.map fun (i, child) => (i+1, child))

def total (counts : List Std.U32) : Nat := (counts.map UScalar.val).sum

/-- Any in-bounds path is the unique digit of its case, after all earlier blocks. -/
theorem branch_exact (counts : List Std.U32) (path : Std.U32) :
    ∃ answer, branch counts path = ok answer ∧
      (answer = none ↔ total counts ≤ path.val) ∧
      ∀ i child, answer = some (i, child) ↔
        ∃ n, counts[i]? = some n ∧ child.val < n.val ∧
          path.val = total (counts.take i) + child.val := by
  induction counts generalizing path with
  | nil => simp [branch, total]
  | cons n ns ih =>
    have plus : total (n :: ns) = n.val + total ns := by simp [total]
    have succ (i : Nat) : total ((n :: ns).take (i+1)) = n.val + total (ns.take i) :=
      by simp [total]
    by_cases first : path < n
    · have lt := (UScalar.lt_equiv _ _).mp first
      refine ⟨some (0, path), by simp [branch, route, first], by simp [plus]; omega, ?_⟩
      rintro (_ | i) child
      · simp [total]
        rw [UScalar.eq_equiv]
        omega
      · rw [succ]
        simp
        intros
        omega
    · have past : n.val ≤ path.val := by rw [UScalar.lt_equiv] at first; omega
      obtain ⟨q, run, qv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := path) (y := n) past)
      obtain ⟨tail, hr, miss, hit⟩ := ih q
      refine ⟨tail.map (fun (i, p) => (i+1, p)), by simp [branch, route, first, run, hr], ?_, ?_⟩
      · simp [miss, plus]
        omega
      · rintro (_ | i) child
        · simp [total]
          omega
        · have shift : tail.map (fun (j, p) => (j + 1, p)) = some (i+1, child) ↔
              tail = some (i, child) := by rcases tail with _ | ⟨j, x⟩ <;> simp
          rw [shift, hit, succ, List.getElem?_cons_succ]
          apply exists_congr
          intro m
          apply and_congr_right
          intro _
          apply and_congr_right
          intro _
          omega

/-- info: 'Anna.Routes.branch_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms branch_exact

def sliceMax : Std.Usize := IScalar.hcast .Usize core.num.Isize.MAX

theorem slice_max : sliceMax.val = 2 ^ (System.Platform.numBits - 1) - 1 := by
  simp only [sliceMax, IScalar.hcast_val_eq, core.num.Isize.MAX, IScalar.ofInt_val_eq,
    Isize.max, Isize.numBits, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq <;> simp_all

/-- info: 'Anna.Routes.slice_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms slice_max

def Bounded (s : Size) : Prop := s.min.val ≤ s.max.val ∧ s.max.val ≤ sliceMax.val

theorem fixed_exact (n : Std.Usize) (fits : n.val ≤ sliceMax.val) :
    ∃ s, Size.fixed n = ok s ∧ Bounded s ∧ ∀ k, Contains s k ↔ k = n.val := by
  refine ⟨⟨n, n⟩, ?_, ⟨le_rfl, fits⟩, ?_⟩
  · unfold sliceMax at fits
    simp only [Size.fixed, lift, bind_tc_ok, massert, UScalar.le_equiv, fits, ite_true]
  · intro k
    simp only [Contains]
    omega

/-- info: 'Anna.Routes.fixed_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixed_exact

theorem plus_exact (a b : Size) (ha : Bounded a) (hb : Bounded b)
    (fits : a.max.val + b.max.val ≤ sliceMax.val) :
    ∃ s, a.plus b = ok s ∧ Bounded s ∧ s.min.val = a.min.val + b.min.val ∧
      s.max.val = a.max.val + b.max.val ∧
      ∀ n, Contains s n ↔ ∃ x y, Contains a x ∧ Contains b y ∧ n = x + y := by
  obtain ⟨al, _⟩ := ha
  obtain ⟨bl, _⟩ := hb
  have bound : sliceMax.val ≤ UScalar.max .Usize := by scalar_tac
  obtain ⟨room, roomRun, roomVal, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := sliceMax) (y := a.max) (by omega))
  obtain ⟨lo, hlo, lv⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.min) (y := b.min) (by omega))
  obtain ⟨hi, hhi, hv⟩ := spec_imp_exists
    (UScalar.add_spec (x := a.max) (y := b.max) (by omega))
  refine ⟨⟨lo, hi⟩, ?_, ⟨by dsimp; omega, by dsimp; omega⟩, lv, hv, ?_⟩
  · have le : b.max ≤ room := by rw [UScalar.le_equiv]; omega
    unfold sliceMax at roomRun
    simp only [Size.plus, lift, bind_tc_ok, roomRun, massert, le, ite_true, hlo, hhi]
  · intro n
    simp only [Contains]
    constructor
    · intro h
      exact ⟨max a.min.val (n - b.max.val), n - max a.min.val (n - b.max.val), by omega⟩
    · rintro ⟨x, y, h, h', eq⟩
      omega

/-- info: 'Anna.Routes.plus_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plus_exact

abbrev Index := Std.U32 → Result Size
abbrev Attains := Nat → Nat → Prop

def recordSizes (m n : Nat) (a b : Attains) : Attains :=
  fun p k => ∃ i j x y, i < m ∧ j < n ∧ p = i + m * j ∧
    a i x ∧ b j y ∧ k = x + y

def caseSizes (m : Nat) (a b : Attains) : Attains :=
  fun p k => (p < m ∧ a p k) ∨ ∃ j, p = m + j ∧ b j k

/-- One-path fields contribute a shared interval. They may be added after
    branching fields without changing the numbering or any attainable size. -/
theorem defer (n : Nat) (a b : Attains) :
    recordSizes 1 n a b = recordSizes n 1 b a := by
  funext p k
  apply propext
  constructor
  · rintro ⟨i, j, x, y, il, jl, rfl, ax, by', rfl⟩
    have zero : i = 0 := by omega
    exact ⟨j, i, y, x, jl, il, by simp [zero], by', ax, Nat.add_comm _ _⟩
  · rintro ⟨i, j, x, y, il, jl, rfl, bx, ay, rfl⟩
    have zero : j = 0 := by omega
    exact ⟨j, i, y, x, jl, il, by simp [zero], ay, bx, Nat.add_comm _ _⟩

/-- info: 'Anna.Routes.defer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms defer

/-- A union concatenates case blocks. A product enumerates all sizes of
    the first field before advancing the suffix. Fixed headers are fields
    with one path and one size. -/
inductive Family : Index → Nat → Nat → Attains → Prop where
  | field (s : Size) (bound : Bounded s) :
      Family (fun _ => ok s) 1 s.max.val (fun i k => i = 0 ∧ Contains s k)
  | union {a b : Index} {m n x y : Nat} {u v : Attains}
      (left : Family a m x u) (right : Family b n y v) (count : Std.U32)
      (exactCount : count.val = m) :
      Family (fun p => do
        let selected ← route p count
        match selected with
        | .Here child => a child
        | .Later rest => b rest)
        (m + n) (max x y)
        (caseSizes m u v)
  | product {a b : Index} {m n x y : Nat} {u v : Attains}
      (head : Family a m x u) (tail : Family b n y v) (radix : Std.U32)
      (exactRadix : radix.val = m) (fits : x + y ≤ sliceMax.val) :
      Family (fun p => do
        let (child, rest) ← anna.paths.split p radix
        let first ← a child
        let after ← b rest
        first.plus after)
        (m * n) (x + y)
        (recordSizes m n u v)

/-- On every in-bounds path the scanner's interval is gap-free. Endpoints
    are exact even if the union across different tags contains holes. -/
theorem size_on {index : Index} {count peak : Nat} {attains : Attains}
    (family : Family index count peak attains) (path : Std.U32) (bound : path.val < count) :
    ∃ s, index path = ok s ∧ Bounded s ∧ s.max.val ≤ peak ∧
      ∀ k, Contains s k ↔ attains path.val k := by
  induction family generalizing path with
  | field s well =>
    exact ⟨s, rfl, well, le_rfl, fun _ => (and_iff_right (by omega)).symm⟩
  | @union a b m n x y u v left right c eq iha ihb =>
    by_cases first : path < c
    · have lt : path.val < m := by rw [UScalar.lt_equiv] at first; omega
      obtain ⟨s, hs, good, hi, exactSize⟩ := iha path lt
      refine ⟨s, by simp [route, first, hs], good, hi.trans (le_max_left _ _), ?_⟩
      intro k
      rw [exactSize, caseSizes]
      exact ⟨fun h => .inl ⟨lt, h⟩, fun h => h.elim And.right (by rintro ⟨j, offset, _⟩; omega)⟩
    · have past : c.val ≤ path.val := by rw [UScalar.lt_equiv] at first; omega
      obtain ⟨r, hr, rv, _⟩ := spec_imp_exists (UScalar.sub_spec (x := path) (y := c) past)
      obtain ⟨s, hs, good, hi, exactSize⟩ := ihb r (by omega)
      refine ⟨s, by simp [route, first, hr, hs], good, hi.trans (le_max_right _ _), ?_⟩
      intro k
      rw [exactSize, caseSizes]
      refine ⟨fun h => .inr ⟨r.val, by omega, h⟩, ?_⟩
      rintro (⟨lt, _⟩ | ⟨j, offset, h⟩)
      · omega
      · rwa [show r.val = j by omega]
  | @product a b m n x y u v head tail radix eq fits iha ihb =>
    subst m
    have pos : 0 < radix.val := Nat.pos_of_mul_pos_right (by omega : 0 < radix.val * n)
    obtain ⟨i, j, run, il, jl, pathEq, unique⟩ := split_exact path radix n pos bound
    obtain ⟨s, hs, sb, sh, exactS⟩ := iha i il
    obtain ⟨t, ht, tb, th, exactT⟩ := ihb j jl
    obtain ⟨out, add, good, _, hi, exactSize⟩ := plus_exact s t sb tb (by omega)
    refine ⟨out, by simp [run, hs, ht, add], good, by omega, ?_⟩
    intro k
    rw [exactSize, recordSizes]
    constructor
    · rintro ⟨l, r, sl, tr, eq⟩
      exact ⟨_, _, _, _, il, jl, pathEq, (exactS _).mp sl, (exactT _).mp tr, eq⟩
    · rintro ⟨d, q, l, r, small, _, path', sl, tr, eq⟩
      obtain ⟨rfl, rfl⟩ := unique d q small path'
      exact ⟨_, _, (exactS _).mpr sl, (exactT _).mpr tr, eq⟩

/-- info: 'Anna.Routes.size_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms size_on

end Anna.Routes
