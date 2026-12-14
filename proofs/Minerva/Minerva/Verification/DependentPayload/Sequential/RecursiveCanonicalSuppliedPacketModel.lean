import Minerva.Verification.DependentPayload.Sequential.RecursivePacketOccurrences
import Minerva.Verification.DependentPayload.Sequential.RecursiveSuppliedPacketModel

/-! Canonical supplied tokens are the existing source occurrences at the same
actual Packet snapshot. Their ordered answers reach the existing model without
choosing a replacement witness from support. Later answers remain logical. -/

namespace Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel

open Aeneas Aeneas.Std Result CategoryTheory MinervaOrder FunctorToTypesSlice
open Minerva.Affect.DependentCode Minerva.Affect.ScheduleBank
open FutureEvidence Refinement
open scoped Classical

def canonicalTokenEquiv (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    RecursivePacketOccurrences.Witness program packet ≃
      (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)).Token where
  toFun witness := Nested.Supplied.canonicalEquiv program.formed
    (CompletedPacketContext.snapshot packet) witness.trace
  invFun token := ⟨(Nested.Supplied.canonicalEquiv program.formed
    (CompletedPacketContext.snapshot packet)).symm token⟩
  left_inv witness := by
    cases witness with
    | mk trace =>
        exact congrArg (fun trace => (⟨trace⟩ : RecursivePacketOccurrences.Witness program packet))
          ((Nested.Supplied.canonicalEquiv program.formed
            (CompletedPacketContext.snapshot packet)).symm_apply_apply trace)
  right_inv token := (Nested.Supplied.canonicalEquiv program.formed
    (CompletedPacketContext.snapshot packet)).apply_symm_apply token

def canonicalTaggedEquiv (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    (ClosedContinuation.Packet × RecursivePacketOccurrences.Witness program packet) ≃
      (ClosedContinuation.Packet ×
        (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)).Token) :=
  Equiv.prodCongr (Equiv.refl _) (canonicalTokenEquiv program packet)

theorem canonical_bank (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet) :
    Bank.map (canonicalTaggedEquiv program packet) (RecursivePacketOccurrences.run program packet) =
      RecursiveSuppliedPacketModel.run packet
        (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)) := by
  rw [RecursivePacketOccurrences.run, RecursiveSuppliedPacketModel.run,
    ← Nested.Supplied.canonical_bank]
  simp only [Nested.occurrences, Bank.map_map]
  rfl

theorem canonical_query (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (endpoint : Nat) :
    ((RecursivePacketOccurrences.run program packet).query endpoint).map (canonicalTaggedEquiv program packet) =
      (RecursiveSuppliedPacketModel.run packet
        (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet))).query endpoint := by
  rw [← Bank.query_map, canonical_bank]

theorem canonical_erase (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (answer : ClosedContinuation.Packet × RecursivePacketOccurrences.Witness program packet) :
    RecursiveSuppliedPacketModel.erase
        (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet))
        (canonicalTaggedEquiv program packet answer) = RecursivePacketOccurrences.erase answer :=
  Prod.ext rfl (Nested.Supplied.canonical_final program.formed
    (CompletedPacketContext.snapshot packet) answer.2.trace)

theorem canonical_prefix (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : RecursivePacketOccurrences.Witness program packet) (depth : Nat) :
    (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)).prefixSnapshot
        (canonicalTokenEquiv program packet witness) depth = witness.prefix depth :=
  Nested.Supplied.canonical_prefix program.formed (CompletedPacketContext.snapshot packet) witness.trace depth

theorem canonical_release (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : RecursivePacketOccurrences.Witness program packet) :
    (Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)).release
        (canonicalTokenEquiv program packet witness) = witness.trace.release :=
  Nested.Supplied.canonical_release program.formed (CompletedPacketContext.snapshot packet) witness.trace

/-- The given occurrence, its whole prefixes and original caller survive the exact ordered map. -/
theorem canonical_given_token (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (witness : RecursivePacketOccurrences.Witness program packet) (endpoint : Nat)
    (member : (packet, witness) ∈ (RecursivePacketOccurrences.run program packet).query endpoint) :
    let supplied := Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)
    let token := canonicalTokenEquiv program packet witness
    (packet, token) ∈ (RecursiveSuppliedPacketModel.run packet supplied).query endpoint ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, token) = (packet, witness.final) ∧
      (∀ depth, supplied.prefixSnapshot token depth = witness.prefix depth) ∧
      supplied.release token = witness.trace.release ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  refine ⟨?_, canonical_erase program packet (packet, witness),
    canonical_prefix program packet witness, canonical_release program packet witness, packet.program_return⟩
  rw [← canonical_query]
  exact List.mem_map.mpr ⟨(packet, witness), member, rfl⟩

/-- Model membership follows this transported token, not a token recovered from support. -/
theorem canonical_model_given_token {A : Nat ⥤ Type}
    (program : RecursivePacketContinuation.Program) (packet : ClosedContinuation.Packet)
    (outer : Minerva.Affect.Formation.Tail A)
    {first last : (totalFunctor outer.context).Elements} (arrow : first ⟶ last)
    (witness : RecursivePacketOccurrences.Witness program packet)
    (member : (packet, witness) ∈ (RecursivePacketOccurrences.run program packet).query last.1) :
    let supplied := Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)
    let token := canonicalTokenEquiv program packet witness
    RecursiveSuppliedPacketModel.erase supplied (packet, token) = (packet, witness.final) ∧
      RecursiveSuppliedPacketModel.erase supplied (packet, token) ∈
        (RecursivePacketModel.profile program outer first packet).app arrow ∧
      dependent_sequential.Program.run packet.call.program packet.call.head packet.call.before =
        ok (.Ok packet.completion, packet.after) := by
  let supplied := Nested.Supplied.canonical program.formed (CompletedPacketContext.snapshot packet)
  let token := canonicalTokenEquiv program packet witness
  have transported := (canonical_given_token program packet witness last.1 member).1
  have tokenMember : token ∈ supplied.bank.query last.1 := by
    simpa only [RecursiveSuppliedPacketModel.ordered_query, List.mem_map, Prod.mk.injEq,
      true_and, exists_eq_right] using transported
  have supported := RecursiveSuppliedPacketModel.token_model_support program outer arrow packet
    supplied token tokenMember
  exact ⟨canonical_erase program packet (packet, witness), supported.1, supported.2⟩

end Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonicalTokenEquiv

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonicalTaggedEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonicalTaggedEquiv

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_bank

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_query

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_erase

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_prefix

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_release

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_given_token

/-- info: 'Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_model_given_token' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.Sequential.RecursiveCanonicalSuppliedPacketModel.canonical_model_given_token
