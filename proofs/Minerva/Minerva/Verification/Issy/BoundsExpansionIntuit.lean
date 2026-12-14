import Minerva.Verification.Issy.BoundsExpansion
import Minerva.Integration.IssyIntuit
import MinervaOrder.IntuitionisticSpine

/-! Membership forcing along complete generated expansion returns. -/

namespace Minerva.Verification.Issy.BoundsExpansionIntuit

open Aeneas Aeneas.Std issy_lifecycle bounds release.borrowed

/-- Each occurrence retains its request and complete actual returned tuple. -/
abbrev Label := (U32 × U32 × Bool) × BoundsObservation.Returned Unit

def calls : MinervaOrder.Spine.LTS (Borrowed Bounds Unit) Label :=
  ⟨fun source event target =>
    expand_observe source event.1.1 event.1.2.1 event.1.2.2 = .ok event.2 ∧
      target = event.2.2.1⟩

theorem step_of_return (owner : Borrowed Bounds Unit) (lower upper : U32)
    (policy : Bool) (returned : BoundsObservation.Returned Unit)
    (actual : expand_observe owner lower upper policy = .ok returned) :
    calls.step owner ((lower, upper, policy), returned) returned.2.1 := ⟨actual, rfl⟩

theorem step_complete {source target : Borrowed Bounds Unit} {event : Label}
    (step : calls.step source event target) :
    event.2 = BoundsObservation.complete source event.1.1 event.1.2.1
      (BoundsExpansion.expansionPolicy source.resource event.1.1 event.1.2.1 event.1.2.2) :=
  BoundsExpansion.returned_exact _ _ _ _ _ step.1

theorem step_readback {source target : Borrowed Bounds Unit} {event : Label}
    (step : calls.step source event target) :
    event.2.1.after = BoundsObservation.snapshot target.resource ∧
      target.capability = source.capability ∧
      event.2.2.2 target = target := by
  rw [step.2]
  exact BoundsExpansion.returned_readback _ _ _ _ _ step.1

theorem step_restoration {source target : Borrowed Bounds Unit} {event : Label}
    (step : calls.step source event target) (later : Borrowed Bounds Unit) :
    event.2.2.2 later = ⟨later.resource, source.capability⟩ :=
  BoundsExpansion.restoration_exact _ _ _ _ _ step.1 later

theorem member_step {source target : Borrowed Bounds Unit} {event : Label}
    (step : calls.step source event target) (index : U32)
    (issued : BoundsExpansion.Member source.resource index) :
    BoundsExpansion.Member target.resource index := by
  rw [step.2]
  exact BoundsExpansion.member_preserved _ _ _ _ _ issued _ step.1

theorem member_persistent (index : U32) :
    calls.Persistent (fun owner => BoundsExpansion.Member owner.resource index) := by
  intro source target reachable issued
  induction reachable with
  | refl => exact issued
  | tail _ move retained =>
    obtain ⟨event, step⟩ := move
    exact member_step step index retained

/-- Worlds include all raw owners; atomic truth carries actual-path persistence. -/
def model : MinervaOrder.Intuitionistic.Model
    (MinervaOrder.Intuitionistic.SpineFrame.World calls) U32 :=
  MinervaOrder.Intuitionistic.SpineFrame.model calls
    (fun index owner => BoundsExpansion.Member owner.resource index) member_persistent

theorem atom_iff (owner : Borrowed Bounds Unit) (index : U32) :
    model.Forces ⟨owner⟩ (.atom index) ↔ BoundsExpansion.Member owner.resource index :=
  MinervaOrder.Intuitionistic.SpineFrame.atom_iff calls _ member_persistent owner index

theorem readback_atom_iff (owner : Borrowed Bounds Unit) (observed : Bounds)
    (renewed : Borrowed Bounds Unit)
    (restore : Borrowed Bounds Unit → Borrowed Bounds Unit)
    (actual : observe owner = .ok (observed, renewed, restore)) (index : U32) :
    model.Forces ⟨owner⟩ (.atom index) ↔ BoundsExpansion.Member observed index := by
  rw [BoundsObservation.observe_exact] at actual
  have same := congrArg (fun value : Bounds × Borrowed Bounds Unit ×
    (Borrowed Bounds Unit → Borrowed Bounds Unit) => value.1) (Result.ok.inj actual)
  change owner.resource = observed at same
  rw [atom_iff, same]

theorem returned_atom_iff {source target : Borrowed Bounds Unit} {event : Label}
    (step : calls.step source event target) (index : U32) :
    model.Forces ⟨target⟩ (.atom index) ↔
      event.2.1.after.lower ≤ index ∧ index ≤ event.2.1.after.upper := by
  rw [atom_iff, (step_readback step).1]
  rfl

theorem path_member {events : List Label} {source target : Borrowed Bounds Unit}
    (path : calls.Path events source target) (index : U32)
    (issued : BoundsExpansion.Member source.resource index) :
    BoundsExpansion.Member target.resource index := member_persistent index path.reach issued

/-- Mathematical issuance is supplied; native brand and live-endpoint association are separate. -/
theorem path_endpoint {events : List Label} {source target : Borrowed Bounds Unit}
    (path : calls.Path events source target) (index : U32)
    (issued : BoundsExpansion.Member source.resource index) :
    model.Forces ⟨target⟩ (.atom index) ∧ BoundsExpansion.Member target.resource index := by
  have retained := path_member path index issued
  exact ⟨(atom_iff target index).mpr retained, retained⟩

theorem deduction_at_endpoint {Γ : List (Issy.Formula U32)} {formula : Issy.Formula U32}
    (deduction : Issy.Derivation Γ formula) {events : List Label}
    {source target : Borrowed Bounds Unit} (path : calls.Path events source target)
    (issued : ∀ premise ∈ Γ,
      model.Forces ⟨source⟩ (Integration.IssyIntuit.embed premise)) :
    model.Forces ⟨target⟩ (Integration.IssyIntuit.embed formula) :=
  model.forces_mono _ path.reach
    (Integration.IssyIntuit.sound deduction model ⟨source⟩ issued)

theorem not_reachable_of_lost_member (source target : Borrowed Bounds Unit) (index : U32)
    (issued : BoundsExpansion.Member source.resource index)
    (absent : ¬ BoundsExpansion.Member target.resource index) : ¬ calls.Reach source target :=
  fun reachable => absent (member_persistent index reachable issued)

end Minerva.Verification.Issy.BoundsExpansionIntuit

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.Label' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.Label

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.calls' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.calls

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.step_of_return' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.step_of_return

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.step_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.step_complete

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.step_readback' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.step_readback

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.step_restoration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.step_restoration

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.member_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.member_step

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.member_persistent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.member_persistent

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.model

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.atom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.atom_iff

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.readback_atom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.readback_atom_iff

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.returned_atom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.returned_atom_iff

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.path_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.path_member

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.path_endpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.path_endpoint

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.deduction_at_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.deduction_at_endpoint

/-- info: 'Minerva.Verification.Issy.BoundsExpansionIntuit.not_reachable_of_lost_member' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Issy.BoundsExpansionIntuit.not_reachable_of_lost_member
