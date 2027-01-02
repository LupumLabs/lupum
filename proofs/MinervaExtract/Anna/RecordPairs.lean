import Anna.RecordOverlap
import Anna.ShapeConstruction

/-! Orient the scratch row along the shorter record and discharge
    the two container cases of the shallow Rust selector. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.kind anna.common Anna.Spellings Anna.Pairing Anna.RecordMembers
open Anna.ShapeConstruction Anna.Pairs Anna.RecordRows
open Anna.Routes (sliceMax slice_max)

namespace Anna.RecordPairs

variable {S F : Type} {src : Source S F} {c : Cache S} {a b : S} {xs ys : Slice F}

abbrev CompareShapes (S : Type) := S → S → Result Common

private def empty : Entry := ⟨⟨0#usize, none⟩, ⟨0#usize, none⟩⟩

private def initialized (n : Nat) (fits : n ≤ sliceMax.val) : Row :=
  ⟨List.replicate (n + 1) empty, by
    rw [List.length_replicate, ← UScalar.max_USize_eq]
    rw [slice_max] at fits
    rw [UScalar.max, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp [*] at * <;> omega⟩

private def fields (src : Source S F) (compare : CompareShapes S) : Compare F :=
  fun p => compare (src.field p.1) (src.field p.2)

private def table (src : Source S F) (compare : CompareShapes S)
    (xs ys : Slice F) : Result Common :=
  if fits : ys.val.length ≤ sliceMax.val then do
    let out ← RecordOverlap.records src xs ys (initialized _ fits) (fields src compare)
    ok out.1
  else fail .maximumSizeExceeded

def calls (src : Source S F) (compare : CompareShapes S) : Calls S F where
  item := compare
  records xs ys := if xs.len < ys.len then table src compare ys xs else table src compare xs ys

def Smaller (src : Source S F) (c : Cache S) (n : Nat) (compare : CompareShapes S) : Prop :=
  ∀ x y, Made src c x → Made src c y →
    (c.cost x).depth.val < n → (c.cost y).depth.val < n →
    Summarizes (compare x y) (both (src.writes x) (src.writes y))

variable {n : Nat} {compare : CompareShapes S}

private theorem smaller {s : S} {k : Kind S F} (made : Made src c s)
    (same : src.kind s = k) (level : Writers.level k = 1) (room : (c.cost s).depth.val < n + 1)
    {v : S} (mem : Child src k v) : (c.cost v).depth.val < n := by
  have bounds := (checked made).budget
  rw [same] at bounds
  have depth := (bounds.below v mem).1
  rw [level] at depth
  omega

private theorem valid (made : Made src c a) (decl : src.kind a = .Record xs) :
    Valid src xs.val := by
  have plain := (checked made).keys
  rw [decl] at plain
  have member (f : F) (h : f ∈ xs.val) := children made decl (src.field f) ⟨f, h, rfl⟩
  refine ⟨plain, ?_, fun f h => Writers.elements (src := view src c) (limits src c) (built (member f h))⟩
  intro f h
  obtain ⟨d, ds, w⟩ := (sound (checked (member f h)).built).1
  exact ⟨d :: ds, w⟩

private theorem table_exact (left : Made src c a) (right : Made src c b)
    (one : src.kind a = .Record xs) (two : src.kind b = .Record ys)
    (lhs : (c.cost a).depth.val < n + 1) (rhs : (c.cost b).depth.val < n + 1)
    (child : Smaller src c n compare) :
    Summarizes (table src compare xs ys) (both (Values src (.Record xs)) (Values src (.Record ys))) := by
  have fits := field_bound right two
  have values : RecordCells.Children src (fields src compare) xs.val ys.val := by
    intro x mem y hit
    exact child (src.field x) (src.field y)
      (children left one _ ⟨x, mem, rfl⟩) (children right two _ ⟨y, hit, rfl⟩)
      (smaller left one rfl lhs ⟨x, mem, rfl⟩) (smaller right two rfl rhs ⟨y, hit, rfl⟩)
  obtain ⟨v, _, run, good⟩ := RecordOverlap.records_exact (valid left one) (valid right two)
    values (initialized _ fits) (by simp [initialized])
  exact ⟨v, by simp only [table, dif_pos fits, run, bind_tc_ok], good⟩

private theorem required (left : Made src c a) (right : Made src c b)
    (lhs : (c.cost a).depth.val < n + 1) (rhs : (c.cost b).depth.val < n + 1)
    (child : Smaller src c n compare) :
    Needed (view src c) (calls src compare) (src.kind a) (src.kind b) := by
  cases one : src.kind a <;> cases two : src.kind b <;> try trivial
  case List.List m x k y =>
    intro _
    exact child x y (children left one _ rfl) (children right two _ rfl)
      (smaller left one rfl lhs rfl) (smaller right two rfl rhs rfl)
  case Record.Record xs ys =>
    simp only [Needed, values, calls]
    split
    · obtain ⟨v, run, exact_⟩ := table_exact right left two one rhs lhs child
      exact ⟨v, run, Alternatives.swap exact_⟩
    · exact table_exact left right one two lhs rhs child

abbrev pair (src : Source S F) (compare : CompareShapes S) (a b : S) :=
  anna.pair.select (src.kind a) (src.kind b) >>= resolve (calls src compare)

theorem pair_exact (left : Made src c a) (right : Made src c b)
    (x : Writers.Direct (src.kind a)) (y : Writers.Direct (src.kind b))
    (lhs : (c.cost a).depth.val < n + 1) (rhs : (c.cost b).depth.val < n + 1)
    (child : Smaller src c n compare) :
    Summarizes (pair src compare a b) (both (src.writes a) (src.writes b)) := by
  have need := required left right lhs rhs child
  rw [← kind left, ← kind right] at need
  have done := Writers.pair (limits src c) (calls src compare) (built left) (built right)
    (by rwa [kind left]) (by rwa [kind right]) need
  rw [kind left, kind right] at done
  exact done

/-- info: 'Anna.RecordPairs.pair_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_exact

end Anna.RecordPairs
