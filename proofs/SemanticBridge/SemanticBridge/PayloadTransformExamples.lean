import SemanticBridge.PayloadTransformNative

namespace SemanticBridge.PayloadTransform.Examples

open Aeneas Aeneas.Std Result dependent_payload CategoryTheory
open MinervaOrder.FutureEvidence.Polynomial.Coefficients
open DependentPayload.Transform

private def world (present : Bool) : Slice Bool := ⟨[present], by scalar_tac⟩
private def top : Region := ⟨⟨[⟨⟨[], by simp⟩⟩], by scalar_tac⟩⟩
private def named : Region := ⟨⟨[⟨⟨[0#usize], by scalar_tac⟩⟩], by scalar_tac⟩⟩
private def index : Index := ⟨named, top⟩
private def payload : Payload := ⟨top, ⟨[true, false], by scalar_tac⟩⟩
private def first : Record := ⟨world false, index, payload, .UpperInput⟩
private def record : Record := ⟨world true, index, payload, .Lower⟩
private def ends : Slice Usize := ⟨[99#usize, 99#usize, 99#usize], by scalar_tac⟩
private def atoms : Slice Usize := ⟨[99#usize, 99#usize], by scalar_tac⟩
private def bits : Slice Bool := ⟨[true, true, true], by scalar_tac⟩

private theorem checked : PayloadClient.CallAt (world false) (world true) index payload 21#usize
    (Payload.encodeInput (world false) index payload 21#usize)
    (Payload.encodeReturn (.Ok first, 15#usize)) [1] (Payload.encodeReturn (.Ok record, 9#usize)) :=
  (PayloadClient.checkAt_iff _ _ _ _ _ _ _ _ _).mp rfl

theorem completed : ∃ value buffers rest,
    run (world false) (world true) index payload ends atoms bits 21#usize = ok (.Ok value, buffers, rest) ∧
      decodedClauses value = [[0#usize], []] ∧ value.bits.val.take value.written.bits.val = [false, true] ∧
        rest.val = 1 ∧ value.world = world true ∧ value.tag = .Lower := by
  obtain ⟨value, buffers, rest, returned⟩ := completes (ends := ends) (atoms := atoms) (bits := bits)
    checked (by decide) (by decide) (by decide) (by decide)
  have transformed := returned_success checked returned
  have contract := DependentPayload.Transform.returned_success transformed
  refine ⟨value, buffers, rest, returned, returned_clauses transformed, returned_bits transformed,
    ?_, contract.1, contract.2.2.1⟩
  have work := success_work checked returned
  change 21 = rest.val + (6 + 6) + 8 at work
  omega

theorem suffixes_and_work {out : Output}
    (returned : run (world false) (world true) index payload ends atoms bits 21#usize = ok out) :
    (outputState out).ends.drop (outputState out).clauses = [99, 99, 99].drop (outputState out).clauses ∧
      (outputState out).atoms.drop (outputState out).usedAtoms = atoms.val.drop (outputState out).usedAtoms ∧
      (outputState out).bits.drop (outputState out).usedBits = bits.val.drop (outputState out).usedBits ∧
      out.2.2.val ≤ 21 := by
  have frame := returned_frame returned
  exact ⟨frame.endsFrame, frame.atomsFrame, frame.bitsFrame, returned_bound returned⟩

private def layout : Layout Nat 1 0 ∅ where
  names := ⟨Sum.elim Fin.val Fin.elim0, by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Fin.eq_of_val_eq h)
      | inr b => exact Fin.elim0 b
    | inr a => exact Fin.elim0 a⟩
  outside _ := by simp

private def scope : (∅ : Finset Nat) ⟶ {0} := homOfLE (Finset.empty_subset {0})
private theorem agrees : DependentPayload.WorldAgrees (world true) layout {0} := by
  intro i; fin_cases i; rfl

theorem completed_native : ∃ value buffers rest,
    run (world false) (world true) index payload ends atoms bits 21#usize = ok (.Ok value, buffers, rest) ∧
      ∃ valid : DependentPayload.ValidRegion 1 (decodedRegion value).clauses.val,
        ((DependentPayload.regionFormula 1 (decodedRegion value).clauses.val valid).native layout).restrict scope =
          (PayloadClient.nativeRecord checked layout scope agrees).decode.transform.input ∧
          value.bits.val.take value.written.bits.val =
            (PayloadClient.nativeRecord checked layout scope agrees).decode.transform.bits ∧ rest.val = 1 := by
  obtain ⟨value, buffers, rest, returned, _, _, cost, _⟩ := completed
  have native := native_transform checked returned layout scope agrees
  exact ⟨value, buffers, rest, returned, _, native.1, native.2, cost⟩

end SemanticBridge.PayloadTransform.Examples

/-- info: 'SemanticBridge.PayloadTransform.Examples.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.Examples.completed

/-- info: 'SemanticBridge.PayloadTransform.Examples.suffixes_and_work' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.Examples.suffixes_and_work

/-- info: 'SemanticBridge.PayloadTransform.Examples.completed_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SemanticBridge.PayloadTransform.Examples.completed_native
