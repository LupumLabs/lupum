import Minerva.Verification.DotFunCausalMerge

open Aeneas Aeneas.Std Result
open minerva metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.PeerRelativeMerge

open DotFunCausalMerge

local instance : LinearOrder Dot := dotOrder
local notation "readEntry" => DotFunCausalMergeEntries.read

/-- The old seen bit is required on each incoming payload dot absent from the receiver. -/
def SeenAgreesOnIncoming {V : Type} (receiver incoming : Store V)
    (firstContext secondContext : metis.dot_set.DotSet) : Prop :=
  ∀ dot, readEntry dot receiver.entries.entries = none →
    readEntry dot incoming.entries.entries ≠ none →
    contextRead firstContext dot = contextRead secondContext dot

/-- M1 for the captured in-place `DotFun` merge. For fixed payloads and
incoming context, equality of the complete successful returns is equivalent to
agreement on the required old seen bits. `context_read_exact` ties each bit to
the generated context membership call. The theorem concerns the payload effect
at the point of delivery. -/
theorem causal_merge_from_eq_iff {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (receiver incoming : Store V)
    (firstContext secondContext incomingContext : metis.dot_set.DotSet)
    (receiverCanonical : Canonical receiver) (incomingCanonical : Canonical incoming) :
    causal_merge_from clone receiver firstContext incoming incomingContext =
        causal_merge_from clone receiver secondContext incoming incomingContext ↔
      SeenAgreesOnIncoming receiver incoming firstContext secondContext := by
  obtain ⟨firstOutput, firstReturn, _, firstOrdered, firstRead⟩ :=
    merge_payload_spec clone normal receiver incoming firstContext incomingContext
      receiverCanonical incomingCanonical
  obtain ⟨secondOutput, secondReturn, _, secondOrdered, secondRead⟩ :=
    merge_payload_spec clone normal receiver incoming secondContext incomingContext
      receiverCanonical incomingCanonical
  rw [firstReturn, secondReturn]
  constructor
  · intro same dot absent offered
    have sameRead := congrArg (fun output : Store V => readEntry dot output.entries.entries)
      (Result.ok.inj same)
    rw [firstRead, secondRead, absent] at sameRead
    cases incomingRead : readEntry dot incoming.entries.entries with
    | none => exact (offered incomingRead).elim
    | some value =>
        cases firstSeen : contextRead firstContext dot <;>
          cases secondSeen : contextRead secondContext dot <;>
          simp [firstSeen, secondSeen, incomingRead] at sameRead ⊢
  · intro agrees
    have sameEntries := DotFunCausalMergeEntries.ext firstOrdered secondOrdered (by
      intro dot
      rw [firstRead, secondRead]
      cases held : readEntry dot receiver.entries.entries with
      | some value => rfl
      | none =>
          cases offered : readEntry dot incoming.entries.entries with
          | none => simp
          | some value => rw [agrees dot held (by simp [offered])])
    exact congrArg (fun entries => ok ({ entries := { entries } } : Store V)) sameEntries

/-- The same criterion for the captured pure `DotFun` merge. -/
theorem causal_merge_eq_iff {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    (receiver incoming : Store V)
    (firstContext secondContext incomingContext : metis.dot_set.DotSet)
    (receiverCanonical : Canonical receiver) (incomingCanonical : Canonical incoming) :
    causal_merge clone receiver firstContext incoming incomingContext =
        causal_merge clone receiver secondContext incoming incomingContext ↔
      SeenAgreesOnIncoming receiver incoming firstContext secondContext := by
  rw [← merge_from_eq_pure clone normal receiver incoming firstContext incomingContext
    receiverCanonical incomingCanonical,
    ← merge_from_eq_pure clone normal receiver incoming secondContext incomingContext
      receiverCanonical incomingCanonical]
  exact causal_merge_from_eq_iff clone normal receiver incoming firstContext secondContext
    incomingContext receiverCanonical incomingCanonical

end Minerva.Verification.PeerRelativeMerge

/-- info: 'Minerva.Verification.PeerRelativeMerge.causal_merge_from_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PeerRelativeMerge.causal_merge_from_eq_iff
/-- info: 'Minerva.Verification.PeerRelativeMerge.causal_merge_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PeerRelativeMerge.causal_merge_eq_iff
