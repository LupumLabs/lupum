import Minerva.Verification.DependentPayload.WriterGrantedEntry
import Minerva.Verification.DependentPayload.WriterRetiringCallerLoans

/-! Contact with the actual generated retiring-owner caller. The caller equation
and incarnation association are explicit premises; they do not realize acquisition.
The generated release callback in the entry is identified with the caller's actual
callback before applying the existing ordered loan-restoration theorem. -/

namespace Minerva.Verification.DependentPayload.WriterGrantedEntryRetiring

open Aeneas Aeneas.Std Result
open dependent_writer (WriteOutcome)
open dependent_payload.collection (Input)
open issy_lifecycle.runtime (Retiring)
open issy_lifecycle.release.borrowed (Borrowed)
open Minerva.Verification.Issy BorrowLoans
open WriterGrantedEntry WriterRetiringCallerLoans

universe u v w

/-- The entry's exact release result restores the actual retiring owner's complete
frame. The native incarnation is related explicitly to the adapter's supplied epoch. -/
theorem retiring_contact {R : Type u} {A : Type v} {input : Input}
    {capacity index remaining : Usize} {before : U32}
    {returned : WriterEnvironment.Return R input capacity index remaining before}
    {epoch : U32} {policy : Policy.{u, v, w, 0} R A U32}
    (entry : Entry returned epoch policy)
    {S X : Type} {owner : Retiring S (Borrowed U32 X)} {after : Usize}
    {viewBack : core.result.Result WriteOutcome dependent_payload.continuation.Error →
      Retiring S (Borrowed U32 X)}
    {ownerBack : Retiring S (Borrowed U32 X) → Retiring S (Borrowed U32 X)}
    (contact : dependent_writer.write_from_retiring input capacity index remaining owner =
      ok (.Ok (.Written entry.result.response), viewBack, ownerBack, after))
    (sameResource : owner.release.resource = before) (sameEpoch : epoch = owner.incarnation)
    (n : Nat) (frame : Context (Atom S X)) (allowed : LifecycleLoanFrames.FrameOK n frame) :
    policy.grantEpoch entry.acquisition.grant = owner.incarnation ∧
      entry.result.restoration.epoch = owner.incarnation ∧
      let finalOwner := ownerBack (viewBack (.Ok (.Written
        (entry.result.releaseBack (.Released returned.receipt.owner.packet)))))
      let restored := LifecycleLoanFrames.restored n
        (Atom.scalar finalOwner.incarnation) (Atom.state finalOwner.state)
        (Atom.scalar finalOwner.release.resource) (Atom.capability finalOwner.release.capability)
        (Atom.brand finalOwner.brand) frame
      finalOwner = WriterRetiringCaller.restoreResource owner entry.result.restoration.value ∧
      ((((run LifecycleLoans.accessorCalls
          [.call 0 Issy.Lifecycle.ReferenceBodies.retiringDeclaration 1 3 []]
          (LifecycleLoanFrames.entry n (Atom.scalar owner.incarnation) (Atom.state owner.state)
            (Atom.scalar before) (Atom.capability owner.release.capability)
            (Atom.brand owner.brand) frame)).bind
        (LifecycleLoans.writeThrough 3 (.atom (Atom.scalar entry.result.response.writer.resource)))).bind
        (endBorrow (LifecycleLoanFrames.loan n 6))).bind
        (restore (LifecycleLoanFrames.parentContinuation n))) = some restored ∧
      restored.roots = [encodeOwner n finalOwner, .loan (LifecycleLoanFrames.loan n 1)] ++ frame.roots ∧
      restored.locals.drop 2 = frame.locals ∧ restored.callers = frame.callers ∧
      restored.dummies.drop 13 = frame.dummies ∧ restored.roots.drop 2 = frame.roots ∧
      endBorrow (LifecycleLoanFrames.loan n 6) restored = none := by
  obtain ⟨releaseBack, released, laws⟩ :=
    WriterRetiringCallerLoans.release_restores contact n frame allowed
  rw [entry.completed.packet] at released
  have sameRelease : entry.result.releaseBack = releaseBack := congrArg Prod.snd
    (Result.ok.inj (entry.completed.release.symm.trans released))
  rw [← sameRelease, entry.completed.packet] at laws
  have scalar : entry.result.response.writer.resource = entry.result.restoration.value :=
    entry.response_valid.2.trans
      ((congrArg (fun packet => WriterModel.numeral packet.completion)
        entry.completed.packet).trans entry.restoration_value.symm)
  refine ⟨entry.admission.epoch.trans sameEpoch,
    entry.completed.sameEpoch.trans sameEpoch, ?_⟩
  dsimp only at laws ⊢
  obtain ⟨final, ran, roots, locals, callers, dummies, tails, _, rejected⟩ := laws
  exact ⟨final.trans (congrArg (WriterRetiringCaller.restoreResource owner) scalar),
    by simpa only [sameResource] using ran, roots, locals, callers, dummies, tails, rejected⟩

end Minerva.Verification.DependentPayload.WriterGrantedEntryRetiring

/-- info: 'Minerva.Verification.DependentPayload.WriterGrantedEntryRetiring.retiring_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DependentPayload.WriterGrantedEntryRetiring.retiring_contact
