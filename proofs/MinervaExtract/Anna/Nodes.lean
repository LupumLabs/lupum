import Anna.Records
import Anna.Encodings

/-! The recursive driver supplies a shallow kind and its constructor
    bounds. No correctness of the read or size dispatch is assumed. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.paths anna.prefix anna.wire
open Anna.Paths Anna.Search Anna.Records Anna.Budgets

namespace Anna.Nodes

/-- The three projections delegated by the Rust implementation of Scan. -/
structure View {S : Type} (ops : Scan S) (s : S) (kind : Kind S) (size : Size)
    (count : Std.U32) : Prop where
  paths : ops.path_count s = ok count
  sizes : ∀ p, ops.size_on s p = kind.size_on ops size count p
  read : ∀ pass p b x, ops.scan s pass p b x = kind.scan ops size count pass p b x

/-- The singleton fast path uses the cached extrema as its own interval. -/
structure Bounds (size total : Size) (count : Std.U32) : Prop where
  low : total.min.val ≤ size.min.val
  high : size.max.val ≤ total.max.val
  cached : count.val = 1 → size = total

/-- Relate a runtime node to its grammar and cached bounds. -/
abbrev Description (S : Type) := S → Layout → Size → Std.U32 → Prop

/-- A certificate is compositional. In particular, a parent may use
    any length inside a child's path interval, even in the locate pass. -/
structure Certified {S : Type} (ops : Scan S) (s : S) (l : Layout) (total : Size)
    (count : Std.U32) : Prop where
  paths : ops.path_count s = ok count
  positive : 0 < count.val
  bounded : Routes.Bounded total
  complete : ∀ p xs, Encodes l true p xs → p < count.val
  path : ∀ p : Std.U32, p.val < count.val →
    ∃ size, ops.size_on s p = ok (.Ok size) ∧ Bounds size total count ∧
      Spans (Encodes l true p.val) size ∧ Scans ops s l p size

theorem pass_spans {l : Layout} {p : Nat} {size : Size} (pass : Pass)
    (span : Spans (Encodes l true p) size) : Spans (Encodes l (checks pass) p) size := by
  cases pass with
  | Verify => exact span
  | Locate =>
    refine ⟨span.1, fun n => (span.2 n).trans ?_⟩
    constructor
    · rintro ⟨xs, h, rfl⟩
      exact ⟨xs, erase _ _ _ h, rfl⟩
    · rintro ⟨xs, h, rfl⟩
      exact fill _ _ _ h

/-- info: 'Anna.Nodes.pass_spans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms pass_spans

theorem pass_free (l : Layout) (p : Nat) (pass : Pass) :
    Free (Encodes l (checks pass) p) := by
  intro x y left right pre
  cases pass with
  | Locate => exact (unique_encoding _ _ _ _ _ left right pre).2
  | Verify => exact (unique_encoding _ _ _ _ _ (erase _ _ _ left) (erase _ _ _ right) pre).2

/-- info: 'Anna.Nodes.pass_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pass_free

theorem Certified.search {S : Type} {ops : Scan S} {s : S} {l : Layout} {total : Size}
    {count : Std.U32} (valid : Certified ops s l total count) : Bounded ops s l count := by
  refine ⟨valid.paths, valid.complete, ?_⟩
  intro p h
  obtain ⟨size, call, _, span, scan⟩ := valid.path p h
  exact ⟨_, call, span.1, fun xs ok => (span.2 _).mpr ⟨xs, ok, rfl⟩, scan⟩

/-- info: 'Anna.Nodes.Certified.search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Certified.search

/-- This supplies the local premises of the two-pass theorem, including
    the single-path shortcut and every possible input ceiling. -/
theorem Certified.within {S : Type} {ops : Scan S} {s : S} {l : Layout} {total : Size}
    {count : Std.U32} (valid : Certified ops s l total count)
    (input : Slice Std.U8) (cap : Std.Usize) :
    ∃ answer, anna.paths.within ops s input cap = ok answer ∧
      Exact (Values l cap.val) input.val answer := by
  exact within_exact ops s l count valid.search input cap

/-- info: 'Anna.Nodes.Certified.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Certified.within

def fixed (n : Std.Usize) : Size := ⟨n, n⟩

theorem fixed_eq {n : Std.Usize} (fit : n.val ≤ Routes.sliceMax.val) :
    Size.fixed n = ok (fixed n) := by
  have le : n ≤ Routes.sliceMax := (UScalar.le_equiv _ _).mpr fit
  unfold Routes.sliceMax at le
  simp only [Size.fixed, lift, bind_tc_ok, massert, le, ite_true, fixed]

/-- info: 'Anna.Nodes.fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixed_eq

theorem interval_eq {b s : Size} (low : b.min.val = s.min.val) (high : b.max.val = s.max.val) :
    b = s := by
  have l := (UScalar.eq_equiv _ _).mpr low
  have h := (UScalar.eq_equiv _ _).mpr high
  cases b
  cases s
  congr

/-- info: 'Anna.Nodes.interval_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms interval_eq

end Anna.Nodes
