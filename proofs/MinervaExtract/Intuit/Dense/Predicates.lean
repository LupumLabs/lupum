import Intuit.Dense.Inclusion

/-! Returned signature values expose local implication laws and witness operands separately. -/

namespace Intuit.Dense.Predicates

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem local_values (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (values : Slice Bool)
    (meaning : ∀ i : Fin selected.layout.subject.query.formula.nodes.val.length, values.val.getD i.val false =
      Signature.values (BoundaryCoverage.program selected.layout.subject checked)
        ((StorageNumbering.signatureIndex (BoundaryCoverage.program selected.layout.subject checked)).symm
          (Access.signatureIndex selected valid checked)) i) :
    let code := BoundaryCoverage.program selected.layout.subject checked
    let key := (StorageNumbering.signatureIndex code).symm (Access.signatureIndex selected valid checked)
    Signature.Local code key ↔ ∀ reason : code.Implications,
      values.val.getD (code.implicationAt reason).position.val false = true →
      values.val.getD (code.implicationAt reason).antecedent.val false = true →
      values.val.getD (code.implicationAt reason).consequent.val false = true := by
  dsimp only
  simp only [meaning, Signature.implication_value, Signature.local_iff_implications]

theorem witness_values (layout : dense.DenseLayout) (checked : Frontier.Query.Valid layout.subject)
    (sourceIndex targetIndex : Std.Usize)
    (sourceValid : Access.ValidSignature ⟨layout, sourceIndex⟩)
    (targetValid : Access.ValidSignature ⟨layout, targetIndex⟩)
    (reason : (BoundaryCoverage.program layout.subject checked).Implications)
    (values : Slice Bool)
    (meaning : ∀ i : Fin layout.subject.query.formula.nodes.val.length, values.val.getD i.val false =
      Signature.values (BoundaryCoverage.program layout.subject checked)
        ((StorageNumbering.signatureIndex (BoundaryCoverage.program layout.subject checked)).symm
          (Access.signatureIndex ⟨layout, targetIndex⟩ targetValid checked)) i) :
    let code := BoundaryCoverage.program layout.subject checked
    Signature.Witness code
      ((StorageNumbering.signatureIndex code).symm (Access.signatureIndex ⟨layout, sourceIndex⟩ sourceValid checked))
      reason
      ((StorageNumbering.signatureIndex code).symm (Access.signatureIndex ⟨layout, targetIndex⟩ targetValid checked)) ↔
      sourceIndex &&& targetIndex = sourceIndex ∧
        values.val.getD (code.implicationAt reason).antecedent.val false = true ∧
        values.val.getD (code.implicationAt reason).consequent.val false = false := by
  dsimp only
  rw [Signature.Witness]
  apply and_congr
  · exact Inclusion.numbered _ sourceIndex targetIndex
      (Access.signatureIndex ⟨layout, sourceIndex⟩ sourceValid checked).isLt
      (Access.signatureIndex ⟨layout, targetIndex⟩ targetValid checked).isLt
  · simp only [meaning]

theorem local_returned (selected : dense.access.DenseSignature) (valid : Access.ValidSignature selected)
    (checked : Frontier.Query.Valid selected.layout.subject) (scratch after : Slice Bool)
    (limits : error.Limits) (decoded : dense.decode.DenseValues)
    (accepted : intuit_dense_decode_extraction_root selected scratch limits = ok (.Ok decoded, after)) :
    let code := BoundaryCoverage.program selected.layout.subject checked
    let key := (StorageNumbering.signatureIndex code).symm (Access.signatureIndex selected valid checked)
    Signature.Local code key ↔ ∀ reason : code.Implications,
      decoded.values.val.getD (code.implicationAt reason).position.val false = true →
      decoded.values.val.getD (code.implicationAt reason).antecedent.val false = true →
      decoded.values.val.getD (code.implicationAt reason).consequent.val false = true := by
  dsimp only
  obtain ⟨_, _, meaning⟩ := Decode.returned_semantic selected valid checked scratch after limits decoded accepted
  exact local_values selected valid checked decoded.values meaning

theorem witness_returned (layout : dense.DenseLayout) (checked : Frontier.Query.Valid layout.subject)
    (sourceIndex targetIndex : Std.Usize)
    (sourceValid : Access.ValidSignature ⟨layout, sourceIndex⟩)
    (targetValid : Access.ValidSignature ⟨layout, targetIndex⟩)
    (reason : (BoundaryCoverage.program layout.subject checked).Implications)
    (scratch after : Slice Bool) (limits : error.Limits) (decoded : dense.decode.DenseValues)
    (accepted : intuit_dense_decode_extraction_root ⟨layout, targetIndex⟩ scratch limits = ok (.Ok decoded, after)) :
    let code := BoundaryCoverage.program layout.subject checked
    Signature.Witness code
      ((StorageNumbering.signatureIndex code).symm (Access.signatureIndex ⟨layout, sourceIndex⟩ sourceValid checked))
      reason
      ((StorageNumbering.signatureIndex code).symm (Access.signatureIndex ⟨layout, targetIndex⟩ targetValid checked)) ↔
      sourceIndex &&& targetIndex = sourceIndex ∧
        decoded.values.val.getD (code.implicationAt reason).antecedent.val false = true ∧
        decoded.values.val.getD (code.implicationAt reason).consequent.val false = false := by
  dsimp only
  obtain ⟨_, _, meaning⟩ := Decode.returned_semantic ⟨layout, targetIndex⟩ targetValid checked
    scratch after limits decoded accepted
  exact witness_values layout checked sourceIndex targetIndex sourceValid targetValid reason decoded.values meaning

end Intuit.Dense.Predicates

/-- info: 'Intuit.Dense.Predicates.local_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Predicates.local_returned

/-- info: 'Intuit.Dense.Predicates.witness_returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Predicates.witness_returned

/-- info: 'Intuit.Dense.Predicates.local_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Predicates.local_values

/-- info: 'Intuit.Dense.Predicates.witness_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Predicates.witness_values
