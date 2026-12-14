import Intuit.Dense.Predicates

/-! Raw local-law checks cover every explicit implication without collapsing shared operands. -/

namespace Intuit.Dense.Locality

open Aeneas Aeneas.Std intuit
open MinervaOrder.Intuitionistic.Finite

def obeys (values : Slice Bool) (position : ℕ) : formula.Node → Bool
  | .Imp left right =>
      !values.val.getD position false || !values.val.getD left.val false || values.val.getD right.val false
  | _ => true

def Prefix (nodes : Slice formula.Node) (values : Slice Bool) (stop : ℕ) : Prop :=
  ∀ position < stop, obeys values position (nodes.val.getD position .Bottom) = true

theorem obeys_implication (values : Slice Bool) (position : ℕ) (left right : Std.Usize) :
    obeys values position (.Imp left right) = true ↔
      values.val.getD position false = true → values.val.getD left.val false = true →
        values.val.getD right.val false = true := by
  simp only [obeys]
  cases values.val.getD position false <;> cases values.val.getD left.val false <;>
    cases values.val.getD right.val false <;> decide

theorem implication_obeys {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (values : Slice Bool)
    (i : (Intuit.Formula.program nodes valid nodes.val.length le_rfl).Implications) :
    let code := Intuit.Formula.program nodes valid nodes.val.length le_rfl
    obeys values (code.implicationAt i).position.val
      (nodes.val.getD (code.implicationAt i).position.val .Bottom) = true ↔
      values.val.getD (code.implicationAt i).position.val false = true →
      values.val.getD (code.implicationAt i).antecedent.val false = true →
      values.val.getD (code.implicationAt i).consequent.val false = true := by
  dsimp only
  obtain ⟨left, right, node, antecedent, consequent⟩ := program_operands nodes valid nodes.val.length le_rfl i
  rw [node, obeys_implication, antecedent, consequent]

theorem prefix_iff_implications {atoms : ℕ} (nodes : Slice formula.Node)
    (valid : Intuit.Formula.Valid atoms nodes) (values : Slice Bool) :
    let code := Intuit.Formula.program nodes valid nodes.val.length le_rfl
    Prefix nodes values nodes.val.length ↔ ∀ i : code.Implications,
      values.val.getD (code.implicationAt i).position.val false = true →
      values.val.getD (code.implicationAt i).antecedent.val false = true →
      values.val.getD (code.implicationAt i).consequent.val false = true := by
  dsimp only
  constructor
  · intro checked i
    exact (implication_obeys nodes valid values i).mp
      (checked _ ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).implicationAt i).position.isLt)
  · intro checked position inside
    cases node : nodes.val.getD position .Bottom with
    | Imp left right =>
      have entry : nodes.val[position] = .Imp left right := by
        simpa only [List.getD_eq_getElem (hn := inside)] using node
      let raw : ImplicationPosition nodes := ⟨⟨position, inside⟩, by simp only [entry, isImplication]⟩
      let i := (implicationPositions nodes valid).symm raw
      have same : ((Intuit.Formula.program nodes valid nodes.val.length le_rfl).implicationAt i).position =
          ⟨position, inside⟩ :=
        (implication_position nodes valid i).symm.trans
          (congrArg Subtype.val ((implicationPositions nodes valid).apply_symm_apply raw))
      have law := (implication_obeys nodes valid values i).mpr (checked i)
      simpa only [same, node] using law
    | _ => rfl

end Intuit.Dense.Locality

/-- info: 'Intuit.Dense.Locality.obeys_implication' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.obeys_implication

/-- info: 'Intuit.Dense.Locality.implication_obeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.implication_obeys

/-- info: 'Intuit.Dense.Locality.prefix_iff_implications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Locality.prefix_iff_implications
