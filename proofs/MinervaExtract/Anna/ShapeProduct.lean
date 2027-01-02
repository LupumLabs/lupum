import Anna.Pairing

/-! The initial candidate is a common null, if present. The nested
    loops then visit each pair once, row by row. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.common anna.pair Anna.Paths Anna.Pairs Anna.Pairing
open Anna.Alternatives (Progress more)
open Anna.Search (Language)

namespace Anna.ShapeProduct

variable {T : Type}

abbrev Visit (T : Type) := Option (T × T)
abbrev Compare (T : Type) := T × T → Result Common

def nullWord : Bytes := [110#u8, 117#u8, 108#u8, 108#u8]

private def output (writes : T → Language) : Visit T → Outputs
  | none => fixed nullWord
  | some (x, y) => both (writes x) (writes y)

private def row (x : T) (ys : List T) : List (Visit T) := ys.map fun y => some (x, y)

private def pairs (shared : Bool) (xs ys : List T) : List (Visit T) :=
  (if shared then [none] else []) ++ xs.flatMap (fun x => row x ys)

def Covers (writes : T → Language) (shared : Bool) (xs ys : List T) : Outputs := fun a b =>
  (shared = true ∧ fixed nullWord a b) ∨
    ∃ x ∈ xs, ∃ y ∈ ys, writes x a ∧ writes y b

variable {xs ys : Slice T} {writes : T → Language} {shared : Bool} {compare : Compare T}

private theorem union (a b : Bytes) : Covers writes shared xs.val ys.val a b ↔
    Alternatives.Union (output writes) (pairs shared xs.val ys.val) a b := by
  simp only [Covers, Alternatives.Union, pairs, List.mem_append, List.mem_flatMap, row, List.mem_map]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨x, p, y, q, one, two⟩)
    · exact ⟨none, .inl (by simp), h⟩
    · exact ⟨_, .inr ⟨x, p, y, q, rfl⟩, one, two⟩
  · rintro ⟨v, h | ⟨x, p, y, q, rfl⟩, good⟩
    · cases shared <;> simp at h
      subst v
      exact .inl ⟨rfl, good⟩
    · exact .inr ⟨x, p, y, q, good⟩

def Compares (writes : T → Language) (xs ys : Slice T) (compare : Compare T) :=
  ∀ x ∈ xs.val, ∀ y ∈ ys.val, Summarizes (compare (x, y)) (both (writes x) (writes y))

private theorem along (each : Compares writes xs ys compare) (i : Std.Usize)
    (bound : i.val < xs.val.length) (prior : List (Visit T)) (best : Common)
    (before : Progress (output writes) prior best) :
    ∃ c, product_loop0_loop0 (BuiltinFnMut _ _) xs ys compare best i 0#usize = ok (compare, c) ∧
      Progress (output writes) (prior ++ row xs.val[i.val] ys.val) c := by
  let inv := fun p : Compare T × Common × Std.Usize =>
    p.1 = compare ∧ p.2.2.val ≤ ys.val.length ∧
      Progress (output writes) (prior ++ row xs.val[i.val] (ys.val.take p.2.2.val)) p.2.1
  suffices run : product_loop0_loop0 (BuiltinFnMut _ _) xs ys compare best i 0#usize
      ⦃ next c => next = compare ∧ Progress (output writes) (prior ++ row xs.val[i.val] ys.val) c ⦄ by
    obtain ⟨⟨_, c⟩, run, rfl, good⟩ := spec_imp_exists run
    exact ⟨c, run, good⟩
  unfold product_loop0_loop0
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => ys.val.length - p.2.2.val)
  · rintro ⟨cmp, current, j⟩ state
    dsimp only [inv] at state
    obtain ⟨rfl, le, seen⟩ := state
    simp only [product_loop0_loop0.body, BuiltinFnMut]
    by_cases lt : j < ys.len
    · have valid : j.val < ys.val.length := by simpa using lt
      obtain ⟨x, left, xval⟩ := spec_imp_exists (xs.index_usize_spec i bound)
      obtain ⟨y, right, yval⟩ := spec_imp_exists (ys.index_usize_spec j valid)
      obtain ⟨c, read, impl⟩ := each x (xval ▸ List.getElem_mem _) y (yval ▸ List.getElem_mem _)
      obtain ⟨out, combine, extended⟩ := more (x := some (x, y)) seen impl
      obtain ⟨k, inc, step⟩ := spec_imp_exists
        (UScalar.add_spec (x := j) (y := 1#usize)
          (by rw [UScalar.max_USize_eq]; exact valid.trans_le ys.length_ineq))
      have succ : k.val = j.val + 1 := by simpa using step
      simp only [lt, ite_true, left, right, read, combine, inc, uncurry, bind_tc_ok, spec_ok]
      dsimp only [inv]
      refine ⟨⟨rfl, by omega, ?_⟩, by omega⟩
      rw [succ, List.take_succ_eq_append_getElem valid, ← yval, ← xval]
      simpa [row, List.append_assoc, ← xval] using extended
    · have done : ys.val.length ≤ j.val := by simpa using lt
      simp only [lt, ite_false, spec_ok]
      exact ⟨rfl, by simpa [List.take_of_length_le done] using seen⟩
  · exact ⟨rfl, Nat.zero_le _, by simpa [row]⟩

private theorem across (each : Compares writes xs ys compare) (best : Common)
    (before : Progress (output writes) (pairs shared [] ys.val) best) :
    ∃ c, product_loop0 (BuiltinFnMut _ _) xs ys compare best 0#usize = ok c ∧
      Progress (output writes) (pairs shared xs.val ys.val) c := by
  let inv := fun p : Compare T × Common × Std.Usize =>
    p.1 = compare ∧ p.2.2.val ≤ xs.val.length ∧
      Progress (output writes) (pairs shared (xs.val.take p.2.2.val) ys.val) p.2.1
  suffices run : product_loop0 (BuiltinFnMut _ _) xs ys compare best 0#usize
      ⦃ c => Progress (output writes) (pairs shared xs.val ys.val) c ⦄ from spec_imp_exists run
  unfold product_loop0
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => xs.val.length - p.2.2.val)
  · rintro ⟨cmp, current, i⟩ state
    dsimp only [inv] at state
    obtain ⟨rfl, le, seen⟩ := state
    simp only [product_loop0.body]
    by_cases lt : i < xs.len
    · have valid : i.val < xs.val.length := by simpa using lt
      obtain ⟨out, read, extended⟩ := along each i valid _ _ seen
      obtain ⟨k, inc, step⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize)
          (by rw [UScalar.max_USize_eq]; exact valid.trans_le xs.length_ineq))
      have succ : k.val = i.val + 1 := by simpa using step
      simp only [lt, ite_true, read, inc, uncurry, bind_tc_ok, spec_ok]
      dsimp only [inv]
      refine ⟨⟨rfl, by omega, ?_⟩, by omega⟩
      rw [succ, List.take_succ_eq_append_getElem valid]
      simpa only [pairs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc] using extended
    · have done : xs.val.length ≤ i.val := by simpa using lt
      simp only [lt, ite_false, spec_ok]
      simpa [List.take_of_length_le done] using seen
  · exact ⟨rfl, Nat.zero_le _, by simpa⟩

private theorem seed (writes : T → Language) (shared : Bool) (ys : List T) :
    ∃ c, (if shared then Common.equal 4#usize else Common.diverge 0#usize) = ok c ∧
      Progress (output writes) (pairs shared [] ys) c := by
  cases shared with
  | false => exact ⟨_, rfl, (Overlap.sat_val 0#usize).symm, rfl⟩
  | true =>
    obtain ⟨c, run, stored⟩ := Overlap.equal_exact (Overlap.sat_val 4#usize).symm
    refine ⟨c, run, ?_⟩
    change Implements (Alternatives.Union (output writes) [none]) c
    exact ⟨_, stored, (literal nullWord).congr (by simp [Alternatives.Union, output])⟩

abbrev read (xs ys : Slice T) (shared : Bool) (compare : Compare T) :=
  product (BuiltinFnMut _ _) xs ys shared compare

theorem product_exact (left : xs.val ≠ []) (right : ys.val ≠ [])
    (each : Compares writes xs ys compare) (shared : Bool) :
    Summarizes (read xs ys shared compare) (Covers writes shared xs.val ys.val) := by
  obtain ⟨start, init, valid⟩ := seed writes shared ys.val
  obtain ⟨c, run, seen⟩ := across each start valid
  have live : pairs shared xs.val ys.val ≠ [] := by
    obtain ⟨x, xs', eq⟩ := List.exists_cons_of_ne_nil left
    obtain ⟨y, ys', eq'⟩ := List.exists_cons_of_ne_nil right
    simp [pairs, eq, eq', row]
  simp [Progress, live] at seen
  obtain ⟨n, stored, exact_⟩ := seen
  exact ⟨c, by simp only [read, product, init, bind_tc_ok, run],
    n, stored, exact_.congr union⟩

/-- info: 'Anna.ShapeProduct.product_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms product_exact

end Anna.ShapeProduct
