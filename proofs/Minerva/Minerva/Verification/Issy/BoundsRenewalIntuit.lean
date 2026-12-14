import Minerva.Verification.Issy.BoundsObservation
import Minerva.Integration.IssyIntuit

/-! Historical renewal evidence. Logical indices supply no native identity or invocation authority. -/

namespace Minerva.Verification.Issy.BoundsRenewalIntuit

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed

universe u

/-- One modeled call retains the entire return, including borrow restoration. -/
structure CallIndex (X : Type) where
  owner : Borrowed Bounds X
  lower : U32
  upper : U32
  policy : Bool
  returned : BoundsObservation.Returned X

inductive Atom where
  | checkedContract
  | historicalCall
  | completeLaw
  | orderedReturn

/-- Contract meaning names the imported generated definition, not a revision tag. -/
def Meaning {X : Type} (call : CallIndex X) : Atom → Prop
  | .checkedContract =>
      ∀ (owner : Borrowed Bounds X) (lower upper : U32) (policy : Bool),
        observe_update_observe owner lower upper policy =
          .ok (BoundsObservation.complete owner lower upper policy)
  | .historicalCall =>
      BoundsObservation.Valid call.owner.resource ∧
        observe_update_observe call.owner call.lower call.upper call.policy = .ok call.returned
  | .completeLaw =>
      BoundsObservation.Valid call.owner.resource ∧
        call.returned = BoundsObservation.complete call.owner call.lower call.upper call.policy
  | .orderedReturn =>
      BoundsObservation.Ordered call.returned.1.before ∧
        BoundsObservation.Ordered call.returned.1.after

/-- Worlds do not stand for mutable resources. All atoms concern fixed historical subjects. -/
def model {X : Type} {W : Type u} [Preorder W] (call : CallIndex X) :
    MinervaOrder.Intuitionistic.Model W Atom where
  valuation atom :=
    { carrier := fun _ => Meaning call atom
      lower' := fun _ _ _ historical => historical }

def premises : List (Issy.Formula Atom) :=
  [ .imp (.atom .checkedContract) (.imp (.atom .historicalCall) (.atom .completeLaw)),
    .imp (.atom .completeLaw) (.atom .orderedReturn),
    .atom .checkedContract,
    .atom .historicalCall ]

def deduction : Issy.Derivation premises (.atom .orderedReturn) :=
  .eliminate (.hypothesis (.there .here))
    (.eliminate
      (.eliminate (.hypothesis .here) (.hypothesis (.there (.there .here))))
      (.hypothesis (.there (.there (.there .here)))))

theorem atom_realizes {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (world : W) (atom : Atom) :
    (model call).Forces world (.atom atom) ↔ Meaning call atom := Iff.rfl

theorem checked_contract_realized {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (world : W) :
    (model call).Forces world (.atom .checkedContract) :=
  BoundsObservation.caller_exact

theorem contract_law_realized {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (world : W) :
    (model call).Forces world
      (.imp (.atom .checkedContract) (.imp (.atom .historicalCall) (.atom .completeLaw))) := by
  intro _ _ contract _ _ historical
  change Meaning call .checkedContract at contract
  change Meaning call .historicalCall at historical
  change Meaning call .completeLaw
  rcases historical with ⟨valid, actual⟩
  rw [contract call.owner call.lower call.upper call.policy] at actual
  exact ⟨valid, Result.ok.inj actual.symm⟩

theorem law_ordered_realized {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (world : W) :
    (model call).Forces world (.imp (.atom .completeLaw) (.atom .orderedReturn)) := by
  intro _ _ complete
  change Meaning call .completeLaw at complete
  change Meaning call .orderedReturn
  rcases complete with ⟨valid, returned⟩
  exact BoundsObservation.renewed_ordered call.owner valid call.lower call.upper call.policy
    call.returned (by rw [returned]; exact BoundsObservation.caller_exact _ _ _ _)

theorem historical_call_realized {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (valid : BoundsObservation.Valid call.owner.resource)
    (actual : observe_update_observe call.owner call.lower call.upper call.policy = .ok call.returned)
    (world : W) : (model call).Forces world (.atom .historicalCall) := ⟨valid, actual⟩

theorem premises_realized {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (valid : BoundsObservation.Valid call.owner.resource)
    (actual : observe_update_observe call.owner call.lower call.upper call.policy = .ok call.returned)
    (world : W) :
    ∀ formula ∈ premises, (model call).Forces world (Integration.IssyIntuit.embed formula) := by
  intro formula member
  simp only [premises, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact contract_law_realized call world
  · exact law_ordered_realized call world
  · exact checked_contract_realized call world
  · exact historical_call_realized call valid actual world

/-- Soundness yields a proposition about the returned snapshots, never a capability. -/
theorem renewal_sound {X : Type} {W : Type u} [Preorder W]
    (call : CallIndex X) (valid : BoundsObservation.Valid call.owner.resource)
    (actual : observe_update_observe call.owner call.lower call.upper call.policy = .ok call.returned)
    (world : W) :
    BoundsObservation.Ordered call.returned.1.before ∧
      BoundsObservation.Ordered call.returned.1.after :=
  (atom_realizes call world .orderedReturn).mp
    (Integration.IssyIntuit.sound deduction (model call) world
      (premises_realized call valid actual world))

private def sampleOwner : Borrowed Bounds Unit := ⟨⟨⟨1#u32, 5#u32⟩⟩, ()⟩

private def acceptedCall : CallIndex Unit :=
  ⟨sampleOwner, 2#u32, 6#u32, true,
    BoundsObservation.complete sampleOwner 2#u32 6#u32 true⟩

private def refusedCall : CallIndex Unit :=
  ⟨sampleOwner, 6#u32, 2#u32, false,
    BoundsObservation.complete sampleOwner 6#u32 2#u32 false⟩

theorem accepted_instantiation :
    Bounds.new 1#u32 5#u32 = .ok (.Ok sampleOwner.resource) ∧
      observe_update_observe acceptedCall.owner acceptedCall.lower acceptedCall.upper
        acceptedCall.policy = .ok acceptedCall.returned ∧
      acceptedCall.returned.1.outcome = .Ok 1#u32 ∧
      (model acceptedCall).Forces (0 : Nat) (.atom .orderedReturn) := by
  have actual := BoundsObservation.caller_exact sampleOwner 2#u32 6#u32 true
  exact ⟨rfl, actual, rfl,
    renewal_sound acceptedCall (by change (1#u32 : U32) ≤ 5#u32; decide) actual 0⟩

theorem refused_instantiation :
    Bounds.new 1#u32 5#u32 = .ok (.Ok sampleOwner.resource) ∧
      observe_update_observe refusedCall.owner refusedCall.lower refusedCall.upper
        refusedCall.policy = .ok refusedCall.returned ∧
      refusedCall.returned.1.outcome = .Err ⟨1#u32⟩ ∧
      refusedCall.returned.2.1 = sampleOwner ∧
      (model refusedCall).Forces (0 : Nat) (.atom .orderedReturn) := by
  have actual := BoundsObservation.caller_exact sampleOwner 6#u32 2#u32 false
  exact ⟨rfl, actual, rfl, rfl,
    renewal_sound refusedCall (by change (1#u32 : U32) ≤ 5#u32; decide) actual 0⟩

end Minerva.Verification.Issy.BoundsRenewalIntuit

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.CallIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.CallIndex

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.Atom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.Atom

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.Meaning' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.Meaning

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.model' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.model

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.premises' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.premises

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.deduction' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.deduction

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.atom_realizes' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.atom_realizes

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.checked_contract_realized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.checked_contract_realized

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.contract_law_realized' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.contract_law_realized

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.law_ordered_realized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.law_ordered_realized

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.historical_call_realized' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.historical_call_realized

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.premises_realized' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.premises_realized

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.renewal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.renewal_sound

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.accepted_instantiation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.accepted_instantiation

/-- info: 'Minerva.Verification.Issy.BoundsRenewalIntuit.refused_instantiation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsRenewalIntuit.refused_instantiation
