import Minerva.Verification.DependentPayload.WriterBorrowRestoration
import Minerva.Verification.DependentPayload.WriterHandoff

/-! Receipt initialization retains the inherited choice-bearing producer boundary.
The receipt supplies historical packet/phase evidence; current loan realization
is still an independent premise. Outer failure/divergence supplies no receipt. -/

namespace Minerva.Verification.DependentPayload.WriterBorrowRestorationCompatibility

open Aeneas Aeneas.Std Result
open Minerva.Verification.Issy BorrowLoans
open Minerva.Verification.DependentPayload WriterBorrowRestoration

/-- Join the actual producer return to the supplied current context without
selecting or manufacturing a replacement realization. -/
theorem write_from_receipt
    {input : dependent_payload.collection.Input} {capacity index remaining : Usize}
    {before : U32} (receipt : WriterHandoff.Receipt input capacity index remaining before)
    (binding : WriterHandoff.Binding) (tracked : Minerva.Process.Scoped.Origin × LoanId)
    (frame current : Context U32) (compatible : Compatible tracked.2 frame)
    (associated : binding.packetAt tracked.1 = some receipt.owner.packet)
    (current_eq : current = active tracked.2 before frame) :
    ∃ next back after,
      dependent_writer.Produced.write receipt.owner = ok (.Written next, back) ∧
      WriterCorrespondence.WrittenValid next ∧ next.packet = receipt.owner.packet ∧
      WriterModel.Checked input next.packet ∧ next.packet.index = index ∧
      WriterModel.Step (.pending receipt.owner.packet before) (.write receipt.owner.packet)
        (.written next.packet) ∧
      LifecycleLoans.writeThrough 0 (.atom next.writer.resource) current = some after ∧
      Realizes binding tracked frame (.written next.packet) after ∧
      after.roots = .loan tracked.2 :: frame.roots ∧
      (back (.Written next)).writer.resource = next.writer.resource := by
  have laws := receipt.laws
  have realized : Realizes binding tracked frame
      (.pending receipt.owner.packet receipt.owner.writer.resource) current := by
    refine ⟨associated, ?_⟩
    change current = active tracked.2 receipt.owner.writer.resource frame
    rw [laws.2.1]
    exact current_eq
  have strict := write_agrees receipt.owner laws.1 binding tracked frame current compatible realized
  simp only [laws.2.1] at strict
  obtain ⟨next, back, after, equation, valid, packet, step, write, afterRealized,
    roots, restore⟩ := strict
  refine ⟨next, back, after, equation, valid, packet, ?_, ?_, step, write,
    afterRealized, roots, restore⟩
  · rw [packet]
    exact laws.2.2.1
  · rw [packet]
    exact laws.2.2.2.1

end Minerva.Verification.DependentPayload.WriterBorrowRestorationCompatibility

/-- info: 'Minerva.Verification.DependentPayload.WriterBorrowRestorationCompatibility.write_from_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterBorrowRestorationCompatibility.write_from_receipt
