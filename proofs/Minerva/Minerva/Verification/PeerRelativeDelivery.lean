import Minerva.Verification.DotFunCausalMerge
import Minerva.Verification.DotSetInplace
import Minerva.Verification.PeerRelativeSummary
import Station.Observations

/-! A delivery interpreted through its actual payload and context returns. -/

open Aeneas Aeneas.Std Result ControlFlow
open minerva metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.PeerRelativeDelivery

open DotFunCausalMerge PeerRelativeSummary Station

local instance : LinearOrder Dot := dotOrder
local notation "readEntry" => DotFunCausalMergeEntries.read

def stateOf {V : Type} (payload : Store V) (context : WholeState) : PeerRelativeSummary.State Dot :=
  fun dot =>
    if (readEntry dot payload.entries.entries).isSome then .present
    else if contextRead context dot then .removed
    else .unseen

def effectOf {V : Type} (payload : Store V) (context : WholeState) : Effect Dot :=
  fun dot =>
    if (readEntry dot payload.entries.entries).isSome then .offer
    else if contextRead context dot then .cover
    else .silent

/-- Context covers every dot in the live payload. -/
def Covered {V : Type} (payload : Store V) (context : WholeState) : Prop :=
  ∀ dot, (readEntry dot payload.entries.entries).isSome → contextRead context dot = true

/-- All observed values belong to their immutable dot identities. -/
def PayloadBound {V : Type} (meaning : Dot → V) (payload : Store V) : Prop :=
  ∀ dot value, readEntry dot payload.entries.entries = some value → value = meaning dot

private theorem context_bit {context : WholeState} (canonical : WholeCanonical context) (dot : Dot) :
    contextRead context dot = decide (taggedDot dot ∈ (denoteWhole context).dots) := by
  have exactBit := dot_set_contains_exact context canonical dot
  unfold metis.dot_set.dot_set_contains_extraction_root at exactBit
  rw [context_read_exact, bind_tc_ok] at exactBit
  exact congrArg Prod.snd (Result.ok.inj exactBit)

private theorem returned_union_bits {left right joined : WholeState}
    (leftCanonical : WholeCanonical left) (rightCanonical : WholeCanonical right)
    (returned : metis.dot_set.algebra.dot_set_merge_from_extraction_root left right = ok joined) :
    WholeCanonical joined ∧ ∀ dot, contextRead joined dot = (contextRead left dot || contextRead right dot) := by
  have post := DotSetInplace.merge_from_spec left right leftCanonical rightCanonical
  rw [returned, WP.spec_ok] at post
  refine ⟨post.1, fun dot => ?_⟩
  rw [context_bit post.1, context_bit leftCanonical, context_bit rightCanonical, post.2]
  simp [pure.FrameSupport.merge]

/-- The two captured returns realize one observed-remove effect. The theorem
consumes both returns and uses the original contexts for the payload merge. -/
theorem delivery_state_exact {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    {left right received : Store V} {leftContext rightContext joined : WholeState}
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (leftContextCanonical : WholeCanonical leftContext)
    (rightContextCanonical : WholeCanonical rightContext)
    (leftCovered : Covered left leftContext) (rightCovered : Covered right rightContext)
    (payloadReturn : causal_merge_from clone left leftContext right rightContext = ok received)
    (contextReturn : metis.dot_set.algebra.dot_set_merge_from_extraction_root leftContext rightContext =
      ok joined) :
    Canonical received ∧ WholeCanonical joined ∧ Covered received joined ∧
      ∀ dot, stateOf received joined dot = (stateOf left leftContext dot).merge
        (effectOf right rightContext dot) := by
  obtain ⟨actual, payload, _, canonical, pointwise⟩ := merge_payload_spec clone normal left right
    leftContext rightContext leftCanonical rightCanonical
  have same : actual = received := Result.ok.inj (payload.symm.trans payloadReturn)
  subst actual
  obtain ⟨contextCanonical, unionBits⟩ :=
    returned_union_bits leftContextCanonical rightContextCanonical contextReturn
  refine ⟨canonical, contextCanonical, ?_⟩
  suffices ∀ dot, ((readEntry dot received.entries.entries).isSome → contextRead joined dot = true) ∧
      stateOf received joined dot = (stateOf left leftContext dot).merge (effectOf right rightContext dot) by
    exact ⟨fun dot => (this dot).1, fun dot => (this dot).2⟩
  intro dot
  have coveredLeft := leftCovered dot
  have coveredRight := rightCovered dot
  have seen := unionBits dot
  have read := pointwise dot
  cases retained : readEntry dot left.entries.entries <;>
    cases offered : readEntry dot right.entries.entries <;>
    cases seenLeft : contextRead leftContext dot <;>
    cases seenRight : contextRead rightContext dot <;>
      simp_all [stateOf, effectOf, DotState.merge, keep]

/-- An actual merge preserves a shared interpretation of the input payloads. -/
theorem delivery_preserves_identity {V : Type} (clone : core.clone.Clone V)
    (normal : ∀ value, clone.clone value = ok value)
    {left right received : Store V} {leftContext rightContext : WholeState} {meaning : Dot → V}
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (leftBound : PayloadBound meaning left) (rightBound : PayloadBound meaning right)
    (returned : causal_merge_from clone left leftContext right rightContext = ok received) :
    PayloadBound meaning received := by
  obtain ⟨actual, payload, _, _, pointwise⟩ := merge_payload_spec clone normal left right
    leftContext rightContext leftCanonical rightCanonical
  have same : actual = received := Result.ok.inj (payload.symm.trans returned)
  subst actual
  intro dot value observed
  have spec := pointwise dot
  rw [observed] at spec
  cases held : readEntry dot left.entries.entries with
  | none =>
    cases seen : contextRead leftContext dot
    · exact rightBound dot value (by simpa [held, seen] using spec.symm)
    · simp [held, seen] at spec
  | some kept =>
    cases keepHeld : keep right rightContext dot
    · simp [held, keepHeld] at spec
    · have equal : value = kept := Option.some.inj (by simpa [held, keepHeld] using spec)
      exact equal.trans (leftBound dot kept held)

private theorem visible_stateOf {V : Type} (payload : Store V) (context : WholeState) (dot : Dot) :
    (stateOf payload context dot).visible = (readEntry dot payload.entries.entries).isSome := by
  unfold stateOf
  cases readEntry dot payload.entries.entries <;>
    cases contextRead context dot <;> rfl

/-- Equal visible dots determine literal payload equality under fixed identities. -/
theorem same_payload_of_visible_agreement {V : Type} {left right : Store V}
    {leftContext rightContext : WholeState} {meaning : Dot → V}
    (leftCanonical : Canonical left) (rightCanonical : Canonical right)
    (leftBound : PayloadBound meaning left) (rightBound : PayloadBound meaning right)
    (same : ∀ dot, (stateOf left leftContext dot).visible = (stateOf right rightContext dot).visible) :
    left = right := by
  have entries := DotFunCausalMergeEntries.ext leftCanonical rightCanonical (by
    intro dot
    have sameDot := same dot
    rw [visible_stateOf, visible_stateOf] at sameDot
    cases l : readEntry dot left.entries.entries <;>
      cases r : readEntry dot right.entries.entries <;> simp_all
    rename_i a b
    exact (leftBound dot a l).trans (rightBound dot b r).symm)
  exact congrArg (fun entries => ({ entries := { entries } } : Store V)) entries

/-- info: 'Minerva.Verification.PeerRelativeDelivery.delivery_state_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms delivery_state_exact

/-- info: 'Minerva.Verification.PeerRelativeDelivery.delivery_preserves_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms delivery_preserves_identity

/-- info: 'Minerva.Verification.PeerRelativeDelivery.same_payload_of_visible_agreement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms same_payload_of_visible_agreement

end Minerva.Verification.PeerRelativeDelivery
