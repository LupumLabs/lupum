import Minerva.Verification.Potentia.OwnerContact
import Minerva.Verification.Potentia.MapNerve
import Potentia.OwnerContact.NerveFragment

/-! Complete operand snapshots for the native nerve guard. Reference validity,
decoding, primitive comparison and frame preservation remain explicit premises. -/
namespace Minerva.Verification.Potentia.NerveOwnerContact
open Aeneas Aeneas.Std Result potentia path_mapping nerve
open Minerva.Verification.KripkeQuiver
open Minerva.Verification.Potentia.OwnerContact
open _root_.Potentia.OwnerContact

/-- Native field observations include the full stored buffer, not just its word. -/
structure NerveRecord (Ref : Type) (POINTS INPUT : Usize) where
  carrier : Ref
  source : Usize
  target : Usize
  word : Array Usize INPUT
  length : Usize
  cuts : Array Usize POINTS

def RelatedNerve {State NerveRef Ref T : Type} {V A POINTS INPUT : Usize}
    (state : State) (load : State → NerveRef → Option (NerveRecord Ref POINTS INPUT))
    (decode : State → Ref → Option (quiver.Quiv T V A))
    (reference : NerveRef) (observed : NerveRecord Ref POINTS INPUT)
    (generated : Nerve T V A POINTS INPUT) : Prop :=
  load state reference = some observed ∧
  decode state observed.carrier = some generated.path.quiv ∧
  observed.source = generated.path.source ∧
  observed.target = generated.path.target ∧
  observed.word = generated.path.word ∧
  observed.length = generated.path.length ∧
  observed.cuts = generated.cuts

/-- Each live targeted source reference decodes through one owner snapshot. -/
def SourceSnapshot {State Ref Owner Location T : Type} {V A : Usize}
    (state : State) (decode : State → Ref → Option (quiver.Quiv T V A))
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    (contents : Owner → quiver.Quiv T V A) : Prop :=
  ∀ reference owner, CarrierIdentity.Targets world native reference owner →
    decode state reference = some (contents owner)

/-- The native owner law refines the complete generated computation. -/
theorem guard_refines {T U Owner Ref Location : Type} [DecidableEq Owner]
    {V A W B IMAGE POINTS INPUT : Usize} (OUTPUT : Usize)
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    {sourceRef carrierRef : Ref} {sourceOwner carrierOwner : Owner}
    (sourceTarget : CarrierIdentity.Targets world native sourceRef sourceOwner)
    (carrierTarget : CarrierIdentity.Targets world native carrierRef carrierOwner)
    (map : PathMap T U V A W B IMAGE) (input : Nerve T V A POINTS INPUT) :
    PathMap.map_nerve_checked OUTPUT map input (native.guard sourceRef carrierRef) =
      PathMap.map_nerve_checked OUTPUT map input (decide (sourceOwner = carrierOwner)) := by
  rw [CarrierIdentity.guard_eq_owner world native sourceTarget carrierTarget]

/-- Foreign owners refuse before cut access and aggregate expansion. -/
theorem foreign_refuses {T U Owner Ref Location : Type}
    {V A W B IMAGE POINTS INPUT : Usize} (OUTPUT : Usize)
    (world : CarrierIdentity.World Owner Location) (native : CarrierIdentity.Native Ref Location)
    {sourceRef carrierRef : Ref} {sourceOwner carrierOwner : Owner}
    (sourceTarget : CarrierIdentity.Targets world native sourceRef sourceOwner)
    (carrierTarget : CarrierIdentity.Targets world native carrierRef carrierOwner)
    (foreign : sourceOwner ≠ carrierOwner)
    (map : PathMap T U V A W B IMAGE) (input : Nerve T V A POINTS INPUT) :
    PathMap.map_nerve_checked OUTPUT map input (native.guard sourceRef carrierRef) =
      ok (.Err (.Map .WrongQuiv)) := by
  rw [(CarrierIdentity.guard_false_iff world native sourceTarget carrierTarget).mpr foreign]
  exact map_nerve_wrong_guard OUTPUT map input

/-- Shared owner identity yields payload equality only through faithful decoding. -/
theorem related_carriers_equal {State MapRef NerveRef Ref T U Owner Location : Type}
    {V A W B IMAGE POINTS INPUT : Usize}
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
    (owners : sourceOwner = carrierOwner) : input.path.quiv = map.source := by
  have sourcePayload : map.source = contents sourceOwner :=
    Option.some.inj (mapRelated.2.1.symm.trans (snapshot _ _ sourceTarget))
  have carrierPayload : input.path.quiv = contents carrierOwner :=
    Option.some.inj (nerveRelated.2.1.symm.trans (snapshot _ _ carrierTarget))
  exact carrierPayload.trans ((congrArg contents owners.symm).trans sourcePayload.symm)

/-- Complete snapshots and accepted native identity feed the actual nerve theorem. -/
theorem grounded_complete {State MapRef NerveRef Ref T U Owner Location : Type}
    {V A W B IMAGE POINTS INPUT : Usize} (OUTPUT : Usize)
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
    (owners : sourceOwner = carrierOwner)
    (mapValid : PathMapWitness map) (targetValid : QuiverValid map.target)
    (inputValid : StoredNerveValid input)
    (fits : expandedLength map.substitution (storedPathWord input.path) ≤ OUTPUT.val) :
    ∃ output, PathMap.map_nerve_checked OUTPUT map input
        (native.guard mapObserved.source nerveObserved.carrier) = ok (.Ok output) ∧
      NerveMappingWitness map input output := by
  have aligned := related_carriers_equal state loadMap loadNerve sourceDecode targetDecode
    mapRef nerveRef mapObserved nerveObserved map input mapRelated nerveRelated
    world native contents snapshot sourceTarget carrierTarget owners
  rw [(CarrierIdentity.guard_true_iff world native sourceTarget carrierTarget).mpr owners]
  exact map_nerve_complete OUTPUT map mapValid targetValid input inputValid aligned fits

/-- Structural forwarding and grounded guard refinement remain separate evidence. -/
theorem grounded_contact {State MapRef NerveRef Ref T U Owner Location : Type}
    [DecidableEq Owner] {V A W B IMAGE POINTS INPUT : Usize} (OUTPUT : Usize)
    (program : _root_.Potentia.OwnerContact.NerveFragment.Program)
    (frontier : _root_.Potentia.OwnerContact.NerveFragment.Frontier)
    (contact : _root_.Potentia.OwnerContact.NerveFragment.Contact program frontier)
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
    {sourceOwner carrierOwner : Owner}
    (sourceTarget : CarrierIdentity.Targets world native mapObserved.source sourceOwner)
    (carrierTarget : CarrierIdentity.Targets world native nerveObserved.carrier carrierOwner) :
    _root_.Potentia.OwnerContact.NerveFragment.observe program =
        some (_root_.Potentia.OwnerContact.NerveFragment.expected frontier) ∧
      loadMap state mapRef = some mapObserved ∧
      loadNerve state nerveRef = some nerveObserved ∧
      PathMap.map_nerve_checked OUTPUT map input
          (native.guard mapObserved.source nerveObserved.carrier) =
        PathMap.map_nerve_checked OUTPUT map input (decide (sourceOwner = carrierOwner)) := by
  exact ⟨contact, mapRelated.1, nerveRelated.1,
    guard_refines OUTPUT world native sourceTarget carrierTarget map input⟩

end Minerva.Verification.Potentia.NerveOwnerContact

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.NerveRecord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.NerveRecord

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.RelatedNerve' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.RelatedNerve

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.SourceSnapshot' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.SourceSnapshot

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.guard_refines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.guard_refines

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.foreign_refuses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.foreign_refuses

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.related_carriers_equal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.related_carriers_equal

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.grounded_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.grounded_complete

/-- info: 'Minerva.Verification.Potentia.NerveOwnerContact.grounded_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Potentia.NerveOwnerContact.grounded_contact
