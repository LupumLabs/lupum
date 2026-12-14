import Minerva.Verification.Potentia.MapCutLift
import Minerva.Verification.Potentia.NerveOwnerContact

/-! Selected occurrence cuts for a successful helper run under the existing
native owner guard and faithful loaded snapshots. -/
namespace Minerva.Verification.Potentia.NerveOwnerContact
open Aeneas Aeneas.Std Result potentia nerve path_mapping
open Minerva.Verification.KripkeQuiver
open Minerva.Verification.Potentia.OwnerContact
open _root_.Potentia.OwnerContact

/-- A successful native-guarded helper supplies the selected exact occurrence
prefixes. The owner conclusion uses live targeting and pointer comparison. -/
theorem grounded_selected_cut_lifts {State MapRef NerveRef Ref T U Owner Location : Type}
    {V A W B IMAGE POINTS INPUT OUTPUT : Usize}
    (state : State) (loadMap : State → MapRef → Option (MapRecord Ref))
    (loadNerve : State → NerveRef → Option (NerveRecord Ref POINTS INPUT))
    (sourceDecode : State → Ref → Option (quiver.Quiv T V A))
    (targetDecode : State → Ref → Option (quiver.Quiv U W B))
    (mapRef : MapRef) (nerveRef : NerveRef)
    (mapObserved : MapRecord Ref) (nerveObserved : NerveRecord Ref POINTS INPUT)
    (map : PathMap T U V A W B IMAGE) (input : Nerve T V A POINTS INPUT)
    (mapRelated : RelatedMap state loadMap sourceDecode targetDecode mapRef mapObserved map)
    (nerveRelated : RelatedNerve state loadNerve sourceDecode nerveRef nerveObserved input)
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    (contents : Owner → quiver.Quiv T V A)
    (snapshot : SourceSnapshot state sourceDecode world native contents)
    {sourceOwner carrierOwner : Owner}
    (sourceTarget : CarrierIdentity.Targets world native mapObserved.source sourceOwner)
    (carrierTarget : CarrierIdentity.Targets world native nerveObserved.carrier carrierOwner)
    (mapValid : PathMapWitness map) (targetValid : QuiverValid map.target)
    (inputValid : StoredNerveValid input) (output : Nerve U W B POINTS OUTPUT)
    (returned : PathMap.map_nerve_checked OUTPUT map input
      (native.guard mapObserved.source nerveObserved.carrier) = ok (.Ok output)) :
    sourceOwner = carrierOwner ∧ NerveMappingWitness map input output ∧
      ∀ i, i < POINTS.val → ExactCutLift map.substitution input.path output.path
        (nerveCut input.cuts i).val (nerveCut output.cuts i).val := by
  have accepted : native.guard mapObserved.source nerveObserved.carrier = true := by
    cases guard : native.guard mapObserved.source nerveObserved.carrier with
    | false => rw [guard, map_nerve_wrong_guard] at returned; cases returned
    | true => rfl
  have owners := (CarrierIdentity.guard_true_iff world native sourceTarget carrierTarget).mp accepted
  have aligned := related_carriers_equal state loadMap loadNerve sourceDecode targetDecode
    mapRef nerveRef mapObserved nerveObserved map input mapRelated nerveRelated
    world native contents snapshot sourceTarget carrierTarget owners
  have mapped := (map_nerve_success map mapValid targetValid input inputValid aligned _ output returned).2
  exact ⟨owners, mapped, mapped.selectedCutLift mapValid inputValid⟩

end Minerva.Verification.Potentia.NerveOwnerContact

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.grounded_selected_cut_lifts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.grounded_selected_cut_lifts
