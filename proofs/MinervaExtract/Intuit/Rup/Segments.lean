import Intuit.Rup.Literal

/-! Flat evidence spans retain their absolute positions and decoded literals. -/

namespace Intuit.Rup

open Aeneas Aeneas.Std Result intuit MinervaOrder.Intuitionistic.Finite

def selected (proof : rup.RupProof) : rup.replay.Source → Slice cnf.Literal
  | .Base => proof.encoding.literals
  | .Learned => proof.literals

def segment (literals : Slice cnf.Literal) (start stop : ℕ) : List CNF.Rup.Lit :=
  ((literals.val.drop start).take (stop - start)).map Cnf.decode

theorem segment_empty (literals : Slice cnf.Literal) (start : ℕ) : segment literals start start = [] := by
  simp [segment]

theorem segment_length (literals : Slice cnf.Literal) (start stop : ℕ)
    (capacity : stop ≤ literals.val.length) : (segment literals start stop).length = stop - start := by
  simp only [segment, List.length_map, List.length_take, List.length_drop]
  omega

theorem segment_cons (literals : Slice cnf.Literal) (position stop : ℕ)
    (inside : position < stop) (capacity : stop ≤ literals.val.length) :
    segment literals position stop = Cnf.decode (literals.val.getD position (.Positive 0#usize)) ::
      segment literals (position + 1) stop := by
  have active : position < literals.val.length := by omega
  have length : stop - position = (stop - (position + 1)) + 1 := by omega
  unfold segment
  rw [List.drop_eq_getElem_cons active, length, List.take_succ_cons, List.map_cons]
  simp only [List.getD, List.getElem?_eq_getElem active, Option.getD_some]

theorem segment_step (literals : Slice cnf.Literal) (start position : ℕ)
    (ordered : start ≤ position) (inside : position < literals.val.length) :
    segment literals start (position + 1) = segment literals start position ++
      [Cnf.decode (literals.val.getD position (.Positive 0#usize))] := by
  have next : position + 1 - start = position - start + 1 := by omega
  have dropped : position - start < (literals.val.drop start).length := by simp only [List.length_drop]; omega
  unfold segment
  rw [next, List.take_succ_eq_append_getElem dropped, List.map_append]
  simp only [List.map_cons, List.map_nil, List.getElem_drop]
  have index : start + (position - start) = position := by omega
  simp only [index, List.getD, List.getElem?_eq_getElem inside, Option.getD_some]

theorem segment_member (literals : Slice cnf.Literal) (start stop position : ℕ)
    (ordered : start ≤ position) (inside : position < stop) (capacity : stop ≤ literals.val.length) :
    Cnf.decode (literals.val.getD position (.Positive 0#usize)) ∈ segment literals start stop := by
  apply List.mem_map.mpr
  refine ⟨literals.val.getD position (.Positive 0#usize), ?_, rfl⟩
  have bounded : position - start < ((literals.val.drop start).take (stop - start)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have member := List.getElem_mem bounded
  have index : start + (position - start) = position := by omega
  simpa only [List.getElem_take, List.getElem_drop, index, List.getD,
    List.getElem?_eq_getElem (show position < literals.val.length from by omega), Option.getD_some] using member

theorem literal_read (proof : rup.RupProof) (source : rup.replay.Source) (position : Std.Usize)
    (inside : position.val < (selected proof source).val.length) :
    rup.replay.literal proof source position =
      ok ((selected proof source).val.getD position.val (.Positive 0#usize)) := by
  cases source <;> simp only [selected, rup.replay.literal, cnf.Cnf.impl.literals, bind_tc_ok] at inside ⊢ <;>
    exact slice_index _ _ _ inside

theorem segment_decoded_member {literals : Slice cnf.Literal} {start stop : ℕ} {literal : cnf.Literal}
    (member : Cnf.decode literal ∈ segment literals start stop) : literal ∈ literals.val := by
  obtain ⟨raw, member, same⟩ := List.mem_map.mp member
  cases decode_injective same
  exact List.mem_of_mem_drop (List.mem_of_mem_take member)

end Intuit.Rup

/-- info: 'Intuit.Rup.segment_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.segment_length

/-- info: 'Intuit.Rup.segment_cons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.segment_cons

/-- info: 'Intuit.Rup.segment_empty' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Rup.segment_empty

/-- info: 'Intuit.Rup.segment_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.segment_step

/-- info: 'Intuit.Rup.segment_member' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.segment_member

/-- info: 'Intuit.Rup.literal_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.literal_read

/-- info: 'Intuit.Rup.segment_decoded_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Rup.segment_decoded_member
