import Minerva.Verification.Belle.Program
import Minerva.Issy.Syntax

/-! Literal postorder storage with the actual bounded scalar operands. -/

namespace Minerva.Verification.Belle.NamedFormula

open Aeneas Aeneas.Std

/-- Every source occurrence occupies its own slot. Implication operands are the
last roots of its contiguous left and right subprograms. No scalar is fabricated. -/
inductive Postorder {atoms : Nat} (nodes : Slice intuit.formula.Node) :
    Nat → Minerva.Issy.Formula (Fin atoms) → Nat → Prop where
  | atom {start : Nat} {position : Fin atoms} (actual : Usize)
      (positionEqual : actual.val = position.val)
      (stored : nodes.val[start]? = some (.Atom actual)) :
      Postorder nodes start (.atom position) (start + 1)
  | implication {start split stop : Nat} {left right : Minerva.Issy.Formula (Fin atoms)}
      (leftLayout : Postorder nodes start left split)
      (rightLayout : Postorder nodes split right stop)
      (leftRoot rightRoot : Usize)
      (leftIndex : leftRoot.val + 1 = split) (rightIndex : rightRoot.val + 1 = stop)
      (stored : nodes.val[stop]? = some (.Imp leftRoot rightRoot)) :
      Postorder nodes start (.imp left right) (stop + 1)

theorem postorder_order {atoms : Nat} {nodes : Slice intuit.formula.Node}
    {start stop : Nat} {target : Minerva.Issy.Formula (Fin atoms)}
    (layout : Postorder nodes start target stop) : start < stop := by
  induction layout with
  | atom => omega
  | implication _ _ _ _ _ _ _ left right => omega

theorem postorder_preserved {atoms : Nat} {before after : Slice intuit.formula.Node}
    {start stop : Nat} {target : Minerva.Issy.Formula (Fin atoms)}
    (layout : Postorder before start target stop)
    (unchanged : ∀ index, index < stop → after.val[index]? = before.val[index]?) :
    Postorder after start target stop := by
  induction layout with
  | @atom start position actual positionEqual stored =>
    exact .atom actual positionEqual ((unchanged start (by omega)).trans stored)
  | @implication start split stop left right leftLayout rightLayout leftRoot rightRoot leftIndex rightIndex stored leftIH rightIH =>
    have rightOrder := postorder_order rightLayout
    refine .implication (leftIH ?_) (rightIH ?_) leftRoot rightRoot leftIndex rightIndex ?_
    · intro index bound
      exact unchanged index (by omega)
    · intro index bound
      exact unchanged index (by omega)
    · exact (unchanged stop (by omega)).trans stored

theorem postorder_outside {atoms : Nat} {before after : Slice intuit.formula.Node}
    {start stop endPosition : Nat} {target : Minerva.Issy.Formula (Fin atoms)}
    (layout : Postorder before start target stop) (preserved : Outside before after stop endPosition) :
    Postorder after start target stop :=
  postorder_preserved layout (fun index bound => preserved.2 index (Or.inl bound))

end Minerva.Verification.Belle.NamedFormula

/-- info: 'Minerva.Verification.Belle.NamedFormula.postorder_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.postorder_order
/-- info: 'Minerva.Verification.Belle.NamedFormula.postorder_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.postorder_preserved
/-- info: 'Minerva.Verification.Belle.NamedFormula.postorder_outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Belle.NamedFormula.postorder_outside
