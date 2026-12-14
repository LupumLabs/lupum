import Minerva.Verification.Intuit.BoundaryFormula.Representation
import Intuit.Memory

/-! Positional writes retain every cell outside the completed circuit region. -/

namespace Minerva.Verification.Intuit.BoundaryFormula

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

structure Filled (gates : List Gate) (before after : Slice formula.Node)
    (start finish : Nat) : Prop where
  length : after.val.length = before.val.length
  cells : ∀ i, start ≤ i → i < finish →
    decode (after.val.getD i .Bottom) = gates.getD i .bot
  frame : ∀ i, i < start ∨ finish ≤ i →
    after.val.getD i .Bottom = before.val.getD i .Bottom

theorem Filled.empty (gates : List Gate) (storage : Slice formula.Node) (start : Nat) :
    Filled gates storage storage start start :=
  ⟨rfl, by omega, by intros; rfl⟩

theorem Filled.trans {gates : List Gate} {before middle after : Slice formula.Node}
    {start split finish : Nat} (left : Filled gates before middle start split)
    (right : Filled gates middle after split finish) (ordered : start ≤ split)
    (later : split ≤ finish) :
    Filled gates before after start finish := by
  refine ⟨right.length.trans left.length, ?_, ?_⟩
  · intro i lower upper
    by_cases earlier : i < split
    · rw [right.frame i (Or.inl earlier)]
      exact left.cells i lower earlier
    · exact right.cells i (by omega) upper
  · intro i outside
    rw [right.frame i (by omega), left.frame i (by omega)]

theorem Filled.update {gates : List Gate} {before storage : Slice formula.Node}
    {start finish : Nat} (filled : Filled gates before storage start finish)
    (ordered : start ≤ finish) (index : Std.Usize) (position : index.val = finish)
    (room : finish < storage.val.length) (node : formula.Node)
    (gate : decode node = gates.getD finish .bot) :
    ∃ after, Slice.update storage index node = ok after ∧
      Filled gates before after start (finish + 1) := by
  refine ⟨storage.setAtNat index.val node,
    Intuit.slice_update storage index node (by omega), ?_⟩
  have updated : ∀ i, (storage.setAtNat index.val node).val.getD i .Bottom =
      if index.val = i then node else storage.val.getD i .Bottom := by
    intro i
    simp only [Slice.setAtNat, List.getD, List.getElem?_set, show index.val < storage.val.length from by omega,
      ite_true]
    split <;> simp_all
  refine ⟨by simp only [Slice.setAtNat, List.length_set]; exact filled.length, ?_, ?_⟩
  · intro i lower upper
    rw [updated]
    by_cases same : index.val = i
    · subst i
      simpa only [position, ite_true] using gate
    · simp only [same, ite_false]
      exact filled.cells i lower (by omega)
  · intro i outside
    rw [updated, if_neg (by omega)]
    exact filled.frame i (by omega)

theorem Filled.prefix {gates : List Gate} {before after : Slice formula.Node}
    (filled : Filled gates before after 0 gates.length)
    (room : gates.length ≤ before.val.length) :
    (after.val.take gates.length).map decode = gates := by
  apply List.ext_getElem
  · simp [filled.length, room]
  · intro i hi hj
    have actual := filled.cells i (by omega) hj
    have inside : i < after.val.length := by rw [filled.length]; omega
    simpa [List.getD, inside, hj] using actual

end Minerva.Verification.Intuit.BoundaryFormula

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Filled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Filled

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Filled.empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Filled.empty

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Filled.trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Filled.trans

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Filled.update' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Filled.update

/-- info: 'Minerva.Verification.Intuit.BoundaryFormula.Filled.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Intuit.BoundaryFormula.Filled.prefix
