import Anna.ShapeChoices
import Anna.RecordPairs
import Anna.ShapeDriver
import Anna.Work

/-! The uncharged JSON branch of horizon. A common prefix is
    measured against the admissions of the two constructed shapes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common anna.budget Anna.Paths Anna.Spellings Anna.ShapeConstruction
open Anna.Pairs Anna.Pairing Anna.RecordPairs Anna.ShapeProduct Anna.ShapeChoices
open Anna.Routes (sliceMax)

namespace Anna.ShapeHorizon

variable {S F : Type} {src : Source S F} {c : Cache S} {a b : S}

private theorem matches_null {z w : Bytes} (built : Built src b) (someByte : z ≠ [])
    (l : z <+: nullWord) (r : z <+: w) (word : src.writes b w) : w = nullWord := by
  cases z with
  | nil => contradiction
  | cons head tail =>
    obtain ⟨more, rfl⟩ := r
    have eq : head = 110#u8 := (List.cons_prefix_cons.mp l).1
    subst head
    exact only_null built word

-- The product omits pairs with just one null. They can share no byte.
private theorem complete {xs ys : List S} {shared : Bool} {m : Common}
    (ma : Made src c a) (mb : Made src c b)
    (ls : Expanded src c a xs) (rs : Expanded src c b ys)
    (nulls : shared = true ↔ both (src.writes a) (src.writes b) nullWord nullWord)
    (seen : Implements (Covers src.writes shared xs ys) m) :
    Implements (both (src.writes a) (src.writes b)) m := by
  have includePair : ∀ u v, Covers src.writes shared xs ys u v →
      both (src.writes a) (src.writes b) u v := by
    rintro u v (⟨yes, rfl, rfl⟩ | ⟨x, xmem, y, ymem, wx, wy⟩)
    · exact nulls.mp yes
    · exact ⟨(ls.member x xmem).2.2.2 u wx, (rs.member y ymem).2.2.2 v wy⟩
  have select : ∀ u v, both (src.writes a) (src.writes b) u v →
      (u = nullWord ↔ v = nullWord) → Covers src.writes shared xs ys u v := by
    intro u v pair iff
    by_cases n : u = nullWord
    · have eq := iff.mp n
      subst u v
      exact .inl ⟨nulls.mpr pair, rfl, rfl⟩
    · obtain ⟨x, xm, wx⟩ := (ls.cover u pair.1).resolve_left n
      obtain ⟨y, ym, wy⟩ := (rs.cover v pair.2).resolve_left (mt iff.mpr n)
      exact .inr ⟨x, xm, y, ym, wx, wy⟩
  obtain ⟨x, stored, h⟩ := seen
  refine ⟨x, stored, ?_, ?_, ?_, ?_⟩
  · intro u v z pair l r
    by_cases empty : z = []
    · simp [empty]
    · apply h.upper (select u v pair ?_) l r
      exact ⟨fun e => matches_null (checked mb).built empty (e ▸ l) r pair.2,
        fun e => matches_null (checked ma).built empty (e ▸ r) l pair.1⟩
  · obtain ⟨u, v, z, pair, tail⟩ := h.attained
    exact ⟨u, v, z, includePair u v pair, tail⟩
  · exact fun pair => h.whole (select _ _ pair Iff.rfl)
  · intro n eq
    obtain ⟨w, pair, len⟩ := h.common eq
    exact ⟨w, includePair w w pair, len⟩

/-- The cache only avoids repeated calls. The abstract driver
    computes the same pair again on a cache hit. -/
def score (src : Source S F) : Nat → CompareShapes S
  | 0 => fun _ _ => fail .maximumSizeExceeded
  | n + 1 => fun x y => do
    let left ← (anna.first.Rule.Json (src.cached x)).accepts 110#u8
    let shared ← if left then (anna.first.Rule.Json (src.cached y)).accepts 110#u8 else ok false
    let ys ← choices src y
    let xs ← choices src x
    ShapeProduct.read xs ys shared (fun p => pair src (score src n) p.1 p.2)

theorem compare_exact (src : Source S F) (c : Cache S) (n : Nat) :
    Smaller src c n (score src n) := by
  induction n with
  | zero => intro a b ma mb da db; omega
  | succ n ih =>
    intro a b ma mb da db
    obtain ⟨na, left, ha⟩ := null_exact ma
    obtain ⟨nb, right, hb⟩ := null_exact mb
    obtain ⟨xs, getxs, ls⟩ := choices_exact ma
    obtain ⟨ys, getys, rs⟩ := choices_exact mb
    have each : Compares src.writes xs ys (fun p => pair src (score src n) p.1 p.2) := by
      intro x xm y ym
      obtain ⟨mx, dx, lx, _⟩ := ls.member x xm
      obtain ⟨my, dy, ly, _⟩ := rs.member y ym
      exact pair_exact mx my dx dy (lt_of_le_of_lt lx da) (lt_of_le_of_lt ly db) ih
    obtain ⟨m, run, valid⟩ := product_exact ls.live rs.live each (na && nb)
    refine ⟨m, ?_, complete ma mb ls rs ?_ valid⟩
    · cases na <;> simp [score, left, right, getxs, getys] at run ⊢ <;> exact run
    · simp only [both, Bool.and_eq_true, ha, hb]

/-- info: 'Anna.ShapeHorizon.compare_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms compare_exact

def shared_prefix (src : Source S F) (a b : S) : Result Std.Usize := do
  let best ← score src 128 a b
  best.capped

/-- Count whole values too. A Rust byte slice cannot exceed isize::MAX. -/
def Maximum (src : Source S F) (c : Cache S) (a b : S) (k : Std.Usize) : Prop :=
  k.val ≤ sliceMax.val ∧
    (∀ input : Integers.Input, input.val.length ≤ sliceMax.val →
      ShapeDriver.admits src c a input = ok true →
      ShapeDriver.admits src c b input = ok true → input.val.length ≤ k.val) ∧
    ∃ input : Integers.Input, input.val.length = k.val ∧
      ShapeDriver.admits src c a input = ok true ∧ ShapeDriver.admits src c b input = ok true

private theorem admitted (made : Made src c a) (input : Integers.Input) :
    ShapeDriver.admits src c a input = ok true ↔ Search.Admits (src.writes a) input.val := by
  obtain ⟨yes, run, iff⟩ := ShapeDriver.admits_exact made input
  rw [run, Result.ok.injEq, iff]

theorem shared_prefix_exact (ma : Made src c a) (mb : Made src c b) :
    ∃ k, shared_prefix src a b = ok k ∧ Maximum src c a b k := by
  obtain ⟨m, run, valid⟩ := compare_exact src c 128 a b ma mb
    (Nat.lt_succ_of_le (checked ma).budget.valid.depth)
    (Nat.lt_succ_of_le (checked mb).budget.valid.depth)
  obtain ⟨k, cap, size, upper, witness⟩ := tight valid
  refine ⟨k, by rw [shared_prefix, run, bind_tc_ok, cap], size, ?_, ?_⟩
  · intro input fit left right
    obtain ⟨u, wu, l⟩ := (admitted ma input).mp left
    obtain ⟨v, wv, r⟩ := (admitted mb input).mp right
    exact upper u v _ ⟨wu, wv⟩ l r fit
  · obtain ⟨u, v, z, pair, l, r, len⟩ := witness
    have fit : z.length ≤ Usize.max := by
      rw [len, ← UScalar.max_USize_eq, UScalar.max]
      exact Nat.le_sub_one_of_lt k.hBounds
    let input : Integers.Input := ⟨z, fit⟩
    exact ⟨input, len, (admitted ma input).mpr ⟨u, pair.1, l⟩,
      (admitted mb input).mpr ⟨v, pair.2, r⟩⟩

/-- info: 'Anna.ShapeHorizon.shared_prefix_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shared_prefix_exact

def horizon (src : Source S F) (a b : S) (units : Std.Usize) : Result Work.Verdict := do
  let budget ← Budget.new units
  let k ← shared_prefix src a b
  budget.finish (.Ok k)

theorem horizon_exact (ma : Made src c a) (mb : Made src c b) (units : Std.Usize) :
    ∃ k, horizon src a b units = ok (.Ok (.Finite k)) ∧ Maximum src c a b k := by
  obtain ⟨k, run, valid⟩ := shared_prefix_exact ma mb
  exact ⟨k, by rw [horizon, run]; rfl, valid⟩

/-- info: 'Anna.ShapeHorizon.horizon_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms horizon_exact

end Anna.ShapeHorizon
