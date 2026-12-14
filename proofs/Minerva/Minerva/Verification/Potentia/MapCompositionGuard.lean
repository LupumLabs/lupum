import Minerva.Verification.Potentia.MapComposition
import Minerva.Verification.KripkeQuiver.CarrierIdentity

/-! Conditional native-identity contact for the actual generated composition
helper. Rust's public `then` supplies its `ptr::eq` result to this helper. The
pinned translator still rejects that raw-pointer conversion; validity, targeting,
address comparison and faithful carrier payloads remain explicit native premises. -/
namespace Minerva.Verification.Potentia
open Aeneas Aeneas.Std Result potentia path_mapping
open Minerva.Verification.KripkeQuiver

/-- Under the existing native identity contract, owner equality replaces the
supplied guard without changing any generated result channel. -/
theorem composition_guard_refines {T U X Owner Ref Location : Type} [DecidableEq Owner]
    {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    {firstRef nextRef : Ref} {firstOwner nextOwner : Owner}
    (firstTarget : CarrierIdentity.Targets world native firstRef firstOwner)
    (nextTarget : CarrierIdentity.Targets world native nextRef nextOwner)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT) :
    PathMap.then_checked OUTPUT first next (native.guard firstRef nextRef) =
      PathMap.then_checked OUTPUT first next (decide (firstOwner = nextOwner)) := by
  rw [CarrierIdentity.guard_eq_owner world native firstTarget nextTarget]

/-- Distinct native owners refuse before every image expansion and vertex read,
including when the generated carrier payloads happen to be equal. -/
theorem composition_foreign_refuses {T U X Owner Ref Location : Type}
    {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    {firstRef nextRef : Ref} {firstOwner nextOwner : Owner}
    (firstTarget : CarrierIdentity.Targets world native firstRef firstOwner)
    (nextTarget : CarrierIdentity.Targets world native nextRef nextOwner)
    (foreign : firstOwner ≠ nextOwner)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT) :
    PathMap.then_checked OUTPUT first next (native.guard firstRef nextRef) = ok (.Err (.Map .WrongQuiv)) := by
  rw [(CarrierIdentity.guard_false_iff world native firstTarget nextTarget).mpr foreign]
  exact then_checked_false OUTPUT first next

/-- One owner snapshot grounds both intermediate payloads; accepted native
identity then supplies the carrier equation required for generated completion. -/
theorem composition_guard_complete {T U X Owner Ref Location : Type}
    {V A W B IMAGE Z C NEXT : Std.Usize} (OUTPUT : Std.Usize)
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    (contents : Owner → quiver.Quiv U W B)
    {firstRef nextRef : Ref} {firstOwner nextOwner : Owner}
    (firstTarget : CarrierIdentity.Targets world native firstRef firstOwner)
    (nextTarget : CarrierIdentity.Targets world native nextRef nextOwner)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstPayload : contents firstOwner = first.target) (nextPayload : contents nextOwner = next.source)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next)
    (owners : firstOwner = nextOwner) (fits : MapCompositionFits OUTPUT first next) :
    ∃ output, PathMap.then_checked OUTPUT first next (native.guard firstRef nextRef) = ok (.Ok output) ∧
      MapCompositionWitness first next output := by
  have accepted := (CarrierIdentity.guard_true_iff world native firstTarget nextTarget).mpr owners
  have carriers : first.target = next.source := firstPayload.symm.trans ((congrArg contents owners).trans nextPayload)
  rw [accepted]
  exact then_checked_complete OUTPUT first next firstValid nextValid carriers fits

/-- A successful helper call with an adequate native guard proves shared owner
identity as well as the exact generated composition witness. -/
theorem composition_guard_success {T U X Owner Ref Location : Type}
    {V A W B IMAGE Z C NEXT OUTPUT : Std.Usize}
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    {firstRef nextRef : Ref} {firstOwner nextOwner : Owner}
    (firstTarget : CarrierIdentity.Targets world native firstRef firstOwner)
    (nextTarget : CarrierIdentity.Targets world native nextRef nextOwner)
    (first : PathMap T U V A W B IMAGE) (next : PathMap U X W B Z C NEXT)
    (firstValid : PathMapWitness first) (nextValid : PathMapWitness next)
    (output : PathMap T X V A Z C OUTPUT)
    (returned : PathMap.then_checked OUTPUT first next (native.guard firstRef nextRef) = ok (.Ok output)) :
    firstOwner = nextOwner ∧ MapCompositionFits OUTPUT first next ∧ MapCompositionWitness first next output := by
  have evidence := then_checked_success first next firstValid nextValid _ output returned
  exact ⟨(CarrierIdentity.guard_true_iff world native firstTarget nextTarget).mp evidence.1, evidence.2⟩

end Minerva.Verification.Potentia

/-- info: 'Minerva.Verification.Potentia.composition_guard_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composition_guard_refines
/-- info: 'Minerva.Verification.Potentia.composition_foreign_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composition_foreign_refuses
/-- info: 'Minerva.Verification.Potentia.composition_guard_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composition_guard_complete
/-- info: 'Minerva.Verification.Potentia.composition_guard_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.composition_guard_success
