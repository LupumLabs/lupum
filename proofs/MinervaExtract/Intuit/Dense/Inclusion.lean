import Intuit.Dense.Decode

/-! Actual signature selections share one subject and retain the complete inclusion coordinates. -/

namespace Intuit.Dense.Inclusion

open Aeneas Aeneas.Std Result intuit
open MinervaOrder.Intuitionistic.Finite

theorem numbered {a k : ℕ} (code : Program (Fin a) k) (source target : Std.Usize)
    (sourceBound : source.val < 2 ^ (a + code.impCount))
    (targetBound : target.val < 2 ^ (a + code.impCount)) :
    Signature.Includes code ((StorageNumbering.signatureIndex code).symm ⟨source.val, sourceBound⟩)
        ((StorageNumbering.signatureIndex code).symm ⟨target.val, targetBound⟩) ↔
      source &&& target = source := by
  rw [StorageNumbering.signature_includes_iff_bitand]
  constructor
  · intro contained
    exact UScalar.eq_of_val_eq (by simpa only [UScalar.val_and] using contained)
  · intro contained
    exact (congrArg (fun word : Std.Usize => word.val) contained : _)

theorem constructed (P : presentation.Presentation) (valid : Presentation.Valid P)
    (F : formula.Formula) (nodes : Intuit.Formula.Valid F.atoms.val F.nodes)
    (nonempty : F.nodes.val.length ≠ 0) (world : Std.Usize) (Q : frontier.FrontierQuery)
    (queried : frontier.Presentation.frontier_query P F world = ok (.Ok Q))
    (sizing : error.Limits) (layout : dense.DenseLayout)
    (sized : dense.FrontierQuery.dense_layout Q sizing = ok (.Ok layout))
    (sourceIndex targetIndex : Std.Usize) (source target : dense.access.DenseSignature)
    (sourceSelected : dense.access.DenseLayout.signature layout sourceIndex = ok (some source))
    (targetSelected : dense.access.DenseLayout.signature layout targetIndex = ok (some target)) :
    source.layout = layout ∧ target.layout = layout ∧ layout.subject = Q ∧
      intuit_dense_signature_index_extraction_root source = ok sourceIndex ∧
      intuit_dense_signature_index_extraction_root target = ok targetIndex ∧
      ∃ checked : Frontier.Query.Valid Q,
      ∃ sourceWord targetWord : Fin (2 ^ (Q.observation.atoms.val + (BoundaryCoverage.program Q checked).impCount)),
        sourceWord.val = sourceIndex.val ∧ targetWord.val = targetIndex.val ∧
          (Signature.Includes (BoundaryCoverage.program Q checked)
            ((StorageNumbering.signatureIndex (BoundaryCoverage.program Q checked)).symm sourceWord)
            ((StorageNumbering.signatureIndex (BoundaryCoverage.program Q checked)).symm targetWord) ↔
              sourceIndex &&& targetIndex = sourceIndex) := by
  obtain ⟨_, _, checked⟩ := Frontier.Query.valid_of_construction P valid F nodes nonempty world Q queried
  have matched := (layout_sound Q sizing layout sized).1
  have selfMatched : Matches layout.subject layout := by rw [matched.retained]; exact matched
  obtain ⟨sourceLayout, sourceValue, sourceValid⟩ := Access.selected_signature layout selfMatched sourceIndex source sourceSelected
  obtain ⟨targetLayout, targetValue, targetValid⟩ := Access.selected_signature layout selfMatched targetIndex target targetSelected
  have sourceBound : sourceIndex.val < 2 ^ (Q.observation.atoms.val + (BoundaryCoverage.program Q checked).impCount) := by
    rw [signature_width Q checked, ← matched.signatures, ← sourceLayout, ← sourceValue]
    exact sourceValid.2
  have targetBound : targetIndex.val < 2 ^ (Q.observation.atoms.val + (BoundaryCoverage.program Q checked).impCount) := by
    rw [signature_width Q checked, ← matched.signatures, ← targetLayout, ← targetValue]
    exact targetValid.2
  have sourceRead := (Access.signature_index source).2
  have targetRead := (Access.signature_index target).2
  rw [sourceValue] at sourceRead
  rw [targetValue] at targetRead
  exact ⟨sourceLayout, targetLayout, matched.retained, sourceRead, targetRead, checked,
    ⟨sourceIndex.val, sourceBound⟩, ⟨targetIndex.val, targetBound⟩, rfl, rfl,
    numbered (BoundaryCoverage.program Q checked) sourceIndex targetIndex sourceBound targetBound⟩

theorem decoded_values (source target : dense.access.DenseSignature)
    (sourceValid : Access.ValidSignature source) (targetValid : Access.ValidSignature target)
    (sameLayout : target.layout = source.layout) (checked : Frontier.Query.Valid source.layout.subject)
    (sourceScratch sourceAfter targetScratch targetAfter : Slice Bool) (sourceLimits targetLimits : error.Limits)
    (sourceValues targetValues : dense.decode.DenseValues)
    (sourceReturned : dense.decode.DenseSignature.decode source sourceScratch sourceLimits = ok (.Ok sourceValues, sourceAfter))
    (targetReturned : dense.decode.DenseSignature.decode target targetScratch targetLimits = ok (.Ok targetValues, targetAfter))
    (contained : source.index &&& target.index = source.index) :
    ∀ i : Fin source.layout.subject.query.formula.nodes.val.length,
      sourceValues.values.val.getD i.val false = true → targetValues.values.val.getD i.val false = true := by
  rcases source with ⟨layout, sourceIndex⟩
  rcases target with ⟨targetLayout, targetIndex⟩
  cases sameLayout
  let sourceWord := Access.signatureIndex ⟨layout, sourceIndex⟩ sourceValid checked
  let targetWord := Access.signatureIndex ⟨layout, targetIndex⟩ targetValid checked
  have included := (numbered (BoundaryCoverage.program layout.subject checked) sourceIndex targetIndex
    sourceWord.isLt targetWord.isLt).mpr contained
  obtain ⟨_, _, sourceMeaning⟩ := Decode.returned_semantic ⟨layout, sourceIndex⟩ sourceValid checked
    sourceScratch sourceAfter sourceLimits sourceValues sourceReturned
  obtain ⟨_, _, targetMeaning⟩ := Decode.returned_semantic ⟨layout, targetIndex⟩ targetValid checked
    targetScratch targetAfter targetLimits targetValues targetReturned
  intro i present
  rw [sourceMeaning i] at present
  rw [targetMeaning i]
  exact included.2 i present

end Intuit.Dense.Inclusion

/-- info: 'Intuit.Dense.Inclusion.numbered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Inclusion.numbered

/-- info: 'Intuit.Dense.Inclusion.constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Inclusion.constructed

/-- info: 'Intuit.Dense.Inclusion.decoded_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Dense.Inclusion.decoded_values
