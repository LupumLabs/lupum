-- Generated from the complete admitted LLBC caller by Horatio.
-- Syntactic routing only; opaque summary and native adequacy remain explicit.
import Minerva.Verification.DependentPayload.WriterCallRoute

namespace Minerva.Verification.DependentPayload.WriterCallRoute.Retained

def evidence : Evidence where
  caller := 1
  accessorDeclaration := 7
  producerDeclaration := 0
  writerDeclaration := 2
  resultDeclaration := 3
  slots := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  links := [⟨288, ⟨.reserved, .dereference 5, 7⟩⟩,
    ⟨301, ⟨.copy, .local 1, 9⟩⟩,
    ⟨303, ⟨.copy, .local 2, 10⟩⟩,
    ⟨305, ⟨.copy, .local 3, 11⟩⟩,
    ⟨307, ⟨.reserved, .dereference 4, 12⟩⟩,
    ⟨309, ⟨.reserved, .dereference 6, 13⟩⟩,
    ⟨325, ⟨.move, .payload 8 3 0 0, 14⟩⟩,
    ⟨328, ⟨.move, .local 14, 16⟩⟩,
    ⟨407, ⟨.move, .payload 8 3 1 0, 17⟩⟩,
    ⟨409, ⟨.move, .local 17, 18⟩⟩]
  accessor := ⟨296, 7, [7], 6, [29, 30, 32], [0, 1, 2]⟩
  producer := ⟨317, 0, [9, 10, 11, 12, 13], 8, [35, 36], []⟩
  writer := ⟨360, 2, [16], 15, [42], []⟩
  resultMatch := ⟨456, 8, [0, 1], false⟩
  aggregates := [⟨362, ⟨0, 3, 0, [15]⟩⟩,
    ⟨410, ⟨0, 3, 1, [18]⟩⟩]
  regionNames := [2, 4, 11, 12, 13, 15, 16, 17, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 35, 36, 41, 42, 47, 48, 61, 62, 58, 57, 49, 52, 53, 65, 66, 38, 39, 44, 43, 71, 70]
  boundBodyRegions := 72
  shapeSha256 := "6d66ae2d9563682ed3dba3845bd163616c68a8745c3faa01532b4087876932ef"

theorem accepted : Accepted evidence := by decide

end Minerva.Verification.DependentPayload.WriterCallRoute.Retained

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Retained.accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Retained.accepted

namespace Minerva.Verification.DependentPayload.WriterCallRoute.Examples

open Retained

/-- Equal runtime scalar arguments cannot authorize a different operand order. -/
theorem argument_order_rejected :
    ¬ Accepted { evidence with producer :=
      { evidence.producer with arguments := [9, 11, 10, 12, 13] } } := by decide

/-- Another reference expression is rejected without inspecting any cell contents. -/
theorem other_reference_rejected :
    ¬ Accepted { evidence with
      links := evidence.links.set 5 ⟨309, ⟨.reserved, .dereference 19, 13⟩⟩ } := by decide

theorem alternate_payload_rejected :
    ¬ Accepted { evidence with
      links := evidence.links.set 6 ⟨325, ⟨.move, .payload 8 3 1 0, 14⟩⟩ } := by decide

theorem alternate_callee_rejected :
    ¬ Accepted { evidence with writer := { evidence.writer with callee := 3 } } := by decide

theorem changed_err_continuation_rejected :
    ¬ Accepted { evidence with
      aggregates := evidence.aggregates.set 1 ⟨410, ⟨0, 3, 1, [17]⟩⟩ } := by decide

theorem fallback_rejected :
    ¬ Accepted { evidence with resultMatch :=
      { evidence.resultMatch with hasFallback := true } } := by decide

theorem region_operand_rejected :
    ¬ Accepted { evidence with writer := { evidence.writer with regions := [35] } } := by decide

theorem region_alias_rejected :
    ¬ Accepted { evidence with
      regionNames := evidence.regionNames.set 23 35
      writer := { evidence.writer with regions := [35] } } := by decide

theorem empty_region_domain_rejected :
    ¬ Accepted { evidence with regionNames := [] } := by decide

theorem type_argument_order_rejected :
    ¬ Accepted { evidence with accessor :=
      { evidence.accessor with typeArguments := [0, 2, 1] } } := by decide

theorem unreviewed_shape_rejected :
    ¬ Accepted { evidence with shapeSha256 := "" } := by decide

/-- Consistent injective renaming preserves region dependencies and remains accepted. -/
theorem coherent_region_renaming_accepted :
    Accepted { evidence with
      regionNames := evidence.regionNames.map (· + 100)
      accessor := { evidence.accessor with regions := evidence.accessor.regions.map (· + 100) }
      producer := { evidence.producer with regions := evidence.producer.regions.map (· + 100) }
      writer := { evidence.writer with regions := evidence.writer.regions.map (· + 100) }
      boundBodyRegions := 200 } := by decide

end Minerva.Verification.DependentPayload.WriterCallRoute.Examples

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.argument_order_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.argument_order_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.other_reference_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.other_reference_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.alternate_payload_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.alternate_payload_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.alternate_callee_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.alternate_callee_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.changed_err_continuation_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.changed_err_continuation_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.fallback_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.fallback_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.region_operand_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.region_operand_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.region_alias_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.region_alias_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.empty_region_domain_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.empty_region_domain_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.type_argument_order_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.type_argument_order_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.unreviewed_shape_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.unreviewed_shape_rejected

/-- info: 'Minerva.Verification.DependentPayload.WriterCallRoute.Examples.coherent_region_renaming_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterCallRoute.Examples.coherent_region_renaming_accepted
