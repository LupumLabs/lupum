import Helly.Alma.Extracted.Funs
import Minerva.Verification.Helly.Array

open Aeneas Aeneas.Std Result
open alma.collab.shared_text

namespace Minerva.Verification.Helly.Alma

local instance : DecidableEq DocumentBindingKind := by
  intro a b
  cases a <;> cases b <;>
    first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance {n : Std.Usize} : DecidableEq (Std.Array Std.U8 n) := by
  unfold Std.Array
  infer_instance

abbrev DocumentAgrees (known incoming : DocumentBinding) : Prop :=
  known.kind = incoming.kind ∧ known.digest = incoming.digest

theorem cursor_comparison (known incoming : Std.Array Std.U8 32#usize) :
    validate_cursor_binding_maps.closure.Insts.CoreOpsFunctionFnOnceTupleSharedArrayU832Bool.call_once
      incoming known = ok (decide (known ≠ incoming)) :=
  Minerva.Verification.Helly.byte_array_ne known incoming

theorem document_comparison (known incoming : DocumentBinding) :
    validate_document_binding_maps.closure.Insts.CoreOpsFunctionFnOnceTupleSharedDocumentBindingBool.call_once
      incoming known = ok (decide (¬ DocumentAgrees known incoming)) := by
  cases known with
  | mk kk kd kg =>
    cases incoming with
    | mk ik id ig =>
      cases kk <;> cases ik <;>
        simp [validate_document_binding_maps.closure.Insts.CoreOpsFunctionFnOnceTupleSharedDocumentBindingBool.call_once,
          core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
          DocumentBindingKind.Insts.CoreCmpPartialEqDocumentBindingKind.eq,
          DocumentBindingKind.read_discriminant, Minerva.Verification.Helly.byte_array_ne,
          DocumentAgrees]

theorem glyph_comparison (known incoming : Char) :
    validate_glyph_maps.closure.Insts.CoreOpsFunctionFnOnceTupleSharedCharBool.call_once
      incoming known = ok (decide (known ≠ incoming)) := by
  unfold validate_glyph_maps.closure.Insts.CoreOpsFunctionFnOnceTupleSharedCharBool.call_once
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq]

abbrev Inventory :=
  alloc.collections.btree.map.BTreeMap minerva.metis.dot.Dot DocumentBinding Global ×
  alloc.collections.btree.map.BTreeMap minerva.metis.dot.Dot (Std.Array Std.U8 32#usize) Global

theorem inventory_chronology (known incoming : Inventory) :
    validate_binding_inventories known incoming =
      (do let result ← validate_document_binding_maps known.1 incoming.1
          match result with
          | .Ok _ => validate_cursor_binding_maps known.2 incoming.2
          | .Err error => ok (.Err error)) := by
  cases known with
  | mk kd kc =>
    cases incoming with
    | mk id ic =>
      change (do let result ← validate_document_binding_maps kd id
                 let flow ← core.result.Result.Insts.CoreOpsTry.branch result
                 match flow with
                 | core.ops.control_flow.ControlFlow.Continue _ => validate_cursor_binding_maps kc ic
                 | core.ops.control_flow.ControlFlow.Break residual =>
                   core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                     Unit (core.convert.FromSame CollabDeliveryError) residual) = _
      generalize validate_document_binding_maps kd id = result
      cases result with
      | ok result => cases result <;> rfl
      | fail error => rfl
      | div => rfl

end Minerva.Verification.Helly.Alma

/-- info: 'Minerva.Verification.Helly.Alma.cursor_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.cursor_comparison
/-- info: 'Minerva.Verification.Helly.Alma.document_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.document_comparison
/-- info: 'Minerva.Verification.Helly.Alma.glyph_comparison' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.glyph_comparison

/-- info: 'Minerva.Verification.Helly.Alma.inventory_chronology' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.Alma.inventory_chronology
