import Minerva.Verification.DescPacket

namespace Minerva.Verification.DescPacketExamples

open Aeneas Aeneas.Std Result
open affectio
open Minerva.Process.Packet
open _root_.Desc _root_.Desc.RunResult _root_.Desc.DependentResult
open Minerva.Verification.DescPacket

def repackBody : ResourceCode Key Key 2 :=
  .owner (.first (.var 0)) (.first (.second (.var 0)))

def repack : Value Key Key 1 1 :=
  .packet observationType repackBody (.var 0) (.var 0)

theorem repack_formed :
    Continuation.Formed Fin.elim0 Fin.elim0 observationType ownerCode repack packetCode := by
  refine ⟨packet_code_formed, ⟨?_, ?_⟩, ?_⟩
  · exact .packet rfl ⟨rfl, rfl⟩ (.var 0 ⟨rfl, rfl⟩)
  · simp [repack, Value.uses]
  · simp [repack, Value.uses]

private theorem empty_realizes :
    Context.Realizes (Key := Key) (Name := Key) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · intro i
    exact Fin.elim0 i
  · simp [ResourceEnvironment.names, ResourceEnvironment.occurrences]

/-- A checked repack preserves the actual observation and renewed native claim. -/
theorem actual_repack {request : Request} {origin : Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin [] before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after)) :
    repack.bindReturned Fin.elim0 Fin.elim0 (.returned (packet actual.1)) = some (packet actual.1) ∧
      packetCode.Matches Fin.elim0 (packet actual.1) ∧
      Represents after [actual.1.claim] (packet actual.1) := by
  have inventory : ResourceEnvironment.occurrences
      (Key := Key) (Name := Key) (m := 0) Fin.elim0 =
      ([] : List Claim).map association := by
    simp [ResourceEnvironment.occurrences]
  have complete : repack.uses = (Finset.univ : Finset (Fin 1)).val := by
    simp [repack, Value.uses]
  obtain ⟨value, bound, matched, related⟩ := returned_substitution judgment rule returned
    repack_formed empty_realizes inventory complete
  have same : repack.bindReturned Fin.elim0 Fin.elim0 (.returned (packet actual.1)) =
      some (packet actual.1) := rfl
  rw [same] at bound
  cases bound
  exact ⟨same, matched, related⟩

end Minerva.Verification.DescPacketExamples

/-- info: 'Minerva.Verification.DescPacketExamples.repack_formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketExamples.repack_formed

/-- info: 'Minerva.Verification.DescPacketExamples.actual_repack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacketExamples.actual_repack
