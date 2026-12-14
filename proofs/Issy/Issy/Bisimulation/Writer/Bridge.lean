import Issy.Bisimulation.Writer.Layout
import Issy.Bisimulation.NativeExact
import Issy.Bisimulation.QuotientBounds

/-! The writer and the checker extract the same Rust challenge into separate types.
The conversion preserves the order of records and of every reply window. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std

def nativeRow (c : Row) : Native.Chal where
  left := c.left
  right := c.right
  label := c.label
  from_left := c.from_left
  target := c.target
  replies_start := c.replies_start
  replies_len := c.replies_len
  depth := c.depth

def challenges (s : Graph) : Slice Native.Chal :=
  ⟨s.challenges.val.map nativeRow, by rw [List.length_map]; exact Slice.length_ineq _⟩

def graph (s : Graph) := Native.toGraph (challenges s).val s.replies.val s.root

private theorem challenges_length (s : Graph) : (challenges s).length = s.challenges.length :=
  List.length_map nativeRow

/-- The record at each writer index denotes the corresponding checker record. -/
theorem graph_row (s : Graph) (i : ℕ) (h : i < s.challenges.length) :
    ∃ hi : i < (graph s).records.length,
      (graph s).records[i] = Native.toRecord s.replies.val (nativeRow s.challenges.val[i]) := by
  have hi : i < (challenges s).length := by rw [challenges_length]; exact h
  refine ⟨by rw [graph, Native.toGraph_length]; exact hi, ?_⟩
  simp only [graph, Native.toGraph, challenges, List.getElem_map]

/-- Traversing valid offsets in order reconstructs the entire checker window. -/
theorem window_eq (s : Graph) (c : Row)
    (bound : c.replies_start.val + c.replies_len.val ≤ s.replies.length) :
    Native.window s.replies.val (nativeRow c) =
      (List.range c.replies_len.val).map
        (fun k => (s.replies.val.getD (c.replies_start.val + k) 0#usize).val) := by
  change c.replies_start.val + c.replies_len.val ≤ s.replies.val.length at bound
  simp only [Native.window, nativeRow]
  apply List.ext_getElem
  · rw [List.length_map, List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  · intro k _ hk
    rw [List.length_map, List.length_range] at hk
    have h : c.replies_start.val + k < s.replies.val.length := by omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The checker's unique bounded pairs and replies supply both writer capacity bounds.
The wire also ensures that every citation names an earlier record. -/
theorem shape_of_wire {s : Graph} {left right : Slice Native.Rel} {ls rs : Std.Usize}
    (wire : Native.StrongWire left right (challenges s) s.replies s.root ls rs) : Shape s := by
  have len : (graph s).records.length = s.challenges.length :=
    (Native.toGraph_length _ _ _).trans (challenges_length s)
  have record (i : ℕ) (hi : i < s.challenges.length) :
      Native.WireRecord left.val right.val (challenges s).val s.replies.val ls.val rs.val i
        (nativeRow s.challenges.val[i]) := by
    have r := wire.record i (by rw [challenges_length]; exact hi)
    simpa only [challenges, List.getElem_map] using r
  have bounds : Quotient.PairsInBounds (graph s) 64 64 := by
    intro i hi
    have h : i < s.challenges.length := by rwa [len] at hi
    rw [(graph_row s i h).choose_spec]
    exact ⟨lt_of_lt_of_le (record i h).left_lt wire.shape.ls_le,
      lt_of_lt_of_le (record i h).right_lt wire.shape.rs_le⟩
  have exactGraph : Quotient.Exact (Native.machine left.val) (Native.machine right.val) (graph s) :=
    wire.exact
  constructor
  · have h := wire.shape.root_lt
    rwa [Slice.len_val, challenges_length] at h
  · rw [← len]
    exact exactGraph.records_length_le bounds
  · intro i hi
    obtain ⟨hg, eq⟩ := graph_row s i hi
    have width := exactGraph.replies_length_le bounds i hg
    rw [eq] at width
    have count : (Native.window s.replies.val (nativeRow s.challenges.val[i])).length ≤ 64 := by
      apply le_trans width
      split <;> exact le_rfl
    rwa [window_eq s _ (record i hi).window_le, List.length_map, List.length_range] at count
  · intro i hi
    exact (record i hi).window_le
  · intro i hi k hk bound
    have prior := (record i hi).cited_prior k hk
    rw [Native.cite_eq bound] at prior
    exact prior

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.graph_row' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.graph_row

/-- info: 'Issy.Bisimulation.Writer.window_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.window_eq

/-- info: 'Issy.Bisimulation.Writer.shape_of_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.shape_of_wire
