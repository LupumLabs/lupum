/- Operational ownership for source-linked `DotSet` producers. -/
import HaveSetSession.Reachability
import HaveSetAdapter.Completeness
import HaveSetAdapter.Range
import Station.Observations

open Aeneas Aeneas.Std Result
open minerva

namespace HaveSetSession

/-- One independently owned client value. Equal values remain distinguishable. -/
structure HeldValue where
  handle : Nat
  value : State

/-- Capability to observe one value owned by a specific session ledger. -/
structure HeldRef (next : Nat) (held : List HeldValue) where
  entry : HeldValue
  present : entry ∈ held

/-- The handle discipline carried by every reachable session. -/
def HandlesWellFormed (next : Nat) (held : List HeldValue) : Prop :=
  (held.map HeldValue.handle).Nodup ∧
    ∀ entry ∈ held, entry.handle < next

/-- Finite client executions over the admitted producer surface. Constructors
    allocate fresh handles, shared reads retain their operands, insertion
    updates one held value, and selection can only drop entries. -/
inductive SessionReachable : Nat → List HeldValue → Prop where
  | empty : SessionReachable 0 []
  | select {next : Nat} {held selected : List HeldValue}
      (session : SessionReachable next held)
      (drops : selected.Sublist held) : SessionReachable next selected
  | reorder {next : Nat} {held reordered : List HeldValue}
      (session : SessionReachable next held)
      (order : reordered.Perm held) : SessionReachable next reordered
  | decoded {next : Nat} {held : List HeldValue} {dots : State}
      (session : SessionReachable next held)
      (origin : HaveSetAdapter.DecodedReachable dots) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | decodePrefix {next : Nat} {held : List HeldValue}
      {bytes tail : Slice Std.U8} {dots : State}
      (session : SessionReachable next held)
      (step :
        minerva.metis.dot_set.wire.dot_set_from_prefix_extraction_root bytes =
          ok (.Ok (dots, tail))) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | decodeBytesWithBudget {next : Nat} {held : List HeldValue}
      {bytes : Slice Std.U8} {budget : HaveSetAdapter.PublicBudget}
      {dots : State} (session : SessionReachable next held)
      (step :
        minerva.metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
            bytes budget = ok (.Ok dots)) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | decodeBytes {next : Nat} {held : List HeldValue}
      {bytes : Slice Std.U8} {dots : State}
      (session : SessionReachable next held)
      (step :
        minerva.metis.dot_set.wire.dot_set_from_bytes_extraction_root bytes =
          ok (.Ok dots)) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | new {next : Nat} {held : List HeldValue} {dots : State}
      (session : SessionReachable next held)
      (step : minerva.metis.dot_set.dot_set_new_extraction_root = ok dots) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | default {next : Nat} {held : List HeldValue} {dots : State}
      (session : SessionReachable next held)
      (step : minerva.metis.dot_set.dot_set_default_extraction_root = ok dots) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | witnessed {next : Nat} {held : List HeldValue}
      {cut : WitnessedCut} {dots : State}
      (session : SessionReachable next held)
      (step :
        minerva.metis.dot_set.dot_set_from_witnessed_extraction_root cut.value =
          ok (cut.value, dots)) :
      SessionReachable (next + 1) (⟨next, dots⟩ :: held)
  | cloned {next : Nat} {held : List HeldValue} {after : State}
      (session : SessionReachable next held) (source : HeldValue)
      (holds : source ∈ held)
      (step : minerva.metis.dot_set.dot_set_clone_extraction_root source.value =
        ok after) :
      SessionReachable (next + 1) (⟨next, after⟩ :: held)
  | insert {next : Nat} {earlier later : List HeldValue}
      {source : HeldValue} {after : State} {dot : minerva.metis.dot.Dot}
      {inserted : Bool}
      (session : SessionReachable next (earlier ++ source :: later))
      (step :
        minerva.metis.dot_set.dot_set_insert_extraction_root source.value dot =
          ok (after, inserted)) :
      SessionReachable next
        (earlier ++ { source with value := after } :: later)
  | restrict {next : Nat} {held : List HeldValue} {after : State}
      {schedule : List Std.U32}
      (session : SessionReachable next held) (source : HeldValue)
      (holds : source ∈ held)
      (step : Station.restrictSchedule source.value schedule = ok after) :
      SessionReachable (next + 1) (⟨next, after⟩ :: held)
  | merge {next : Nat} {held : List HeldValue} {result : State}
      (session : SessionReachable next held) (left right : HeldValue)
      (holdsLeft : left ∈ held) (holdsRight : right ∈ held)
      (step :
        minerva.metis.dot_set.algebra.dot_set_merge_extraction_root
            left.value right.value = ok result) :
      SessionReachable (next + 1) (⟨next, result⟩ :: held)
  | intersect {next : Nat} {held : List HeldValue} {result : State}
      (session : SessionReachable next held) (left right : HeldValue)
      (holdsLeft : left ∈ held) (holdsRight : right ∈ held)
      (step :
        minerva.metis.dot_set.algebra.dot_set_intersect_extraction_root
            left.value right.value = ok result) :
      SessionReachable (next + 1) (⟨next, result⟩ :: held)

/-- Every owned value in an operational session has exact producer provenance. -/
theorem sessionReachable_held {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) :
    ∀ entry ∈ held, ProductionReachable entry.value := by
  induction session with
  | empty => simp
  | select session drops ih =>
      intro entry member
      exact ih entry (drops.subset member)
  | reorder session order ih =>
      intro entry member
      exact ih entry (order.subset member)
  | decoded session origin ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .decoded origin
      · exact ih entry inHeld
  | decodePrefix session step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .decodePrefix step
      · exact ih entry inHeld
  | decodeBytesWithBudget session step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .decodeBytesWithBudget step
      · exact ih entry inHeld
  | decodeBytes session step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .decodeBytes step
      · exact ih entry inHeld
  | new session step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .new step
      · exact ih entry inHeld
  | default session step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .default step
      · exact ih entry inHeld
  | witnessed session step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .witnessed step
      · exact ih entry inHeld
  | cloned session source holds step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .cloned (ih source holds) step
      · exact ih entry inHeld
  | @insert next earlier later source after dot inserted session step ih =>
      intro entry member
      rcases List.mem_append.mp member with inEarlier | inRest
      · exact ih entry (List.mem_append_left _ inEarlier)
      · rcases List.mem_cons.mp inRest with rfl | inLater
        · exact .insert (ih source (by simp)) step
        · exact ih entry
            (List.mem_append_right earlier (List.mem_cons_of_mem source inLater))
  | restrict session source holds step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .restrict (ih source holds) step
      · exact ih entry inHeld
  | merge session left right holdsLeft holdsRight step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .merge (ih left holdsLeft) (ih right holdsRight) step
      · exact ih entry inHeld
  | intersect session left right holdsLeft holdsRight step ih =>
      intro entry member
      rcases List.mem_cons.mp member with rfl | inHeld
      · exact .intersect (ih left holdsLeft) (ih right holdsRight) step
      · exact ih entry inHeld

private theorem HandlesWellFormed.fresh {next : Nat} {held : List HeldValue}
    (valid : HandlesWellFormed next held) (value : State) :
    HandlesWellFormed (next + 1) (⟨next, value⟩ :: held) := by
  constructor
  · rw [List.map_cons, List.nodup_cons]
    constructor
    · intro reused
      have below : next < next := by
        rcases List.mem_map.mp reused with ⟨entry, member, rfl⟩
        exact valid.2 entry member
      exact (Nat.lt_irrefl next) below
    · exact valid.1
  · intro entry member
    rcases List.mem_cons.mp member with rfl | inHeld
    · exact Nat.lt_succ_self next
    · exact (valid.2 entry inHeld).trans_le (Nat.le_succ next)

/-- Reachable sessions never reuse a handle and never expose an unallocated one. -/
theorem sessionReachable_handles {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) : HandlesWellFormed next held := by
  induction session with
  | empty => simp [HandlesWellFormed]
  | select session drops ih =>
      exact ⟨(drops.map HeldValue.handle).nodup ih.1,
        fun entry member => ih.2 entry (drops.subset member)⟩
  | reorder session order ih =>
      exact ⟨(order.map HeldValue.handle).symm.nodup ih.1,
        fun entry member => ih.2 entry (order.subset member)⟩
  | decoded session origin ih => exact ih.fresh _
  | decodePrefix session step ih => exact ih.fresh _
  | decodeBytesWithBudget session step ih => exact ih.fresh _
  | decodeBytes session step ih => exact ih.fresh _
  | new session step ih => exact ih.fresh _
  | default session step ih => exact ih.fresh _
  | witnessed session step ih => exact ih.fresh _
  | cloned session source holds step ih => exact ih.fresh _
  | @insert next earlier later source after dot inserted session step ih =>
      constructor
      · simpa [HandlesWellFormed] using ih.1
      · intro entry member
        rcases List.mem_append.mp member with inEarlier | inRest
        · exact ih.2 entry (List.mem_append_left _ inEarlier)
        · rcases List.mem_cons.mp inRest with rfl | inLater
          · exact ih.2 source (by simp)
          · exact ih.2 entry
              (List.mem_append_right earlier
                (List.mem_cons_of_mem source inLater))
  | restrict session source holds step ih => exact ih.fresh _
  | merge session left right holdsLeft holdsRight step ih => exact ih.fresh _
  | intersect session left right holdsLeft holdsRight step ih => exact ih.fresh _

/-- Every value held by an operational session has canonical station rows. -/
theorem sessionReachable_canonical {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) {entry : HeldValue}
    (holds : entry ∈ held) : Station.WholeCanonical entry.value :=
  productionReachable_canonical (sessionReachable_held session entry holds)

/-- Checked encoding and whole-frame decoding preserve one held value exactly. -/
def CheckedCodec {next : Nat} {held : List HeldValue}
    (owned : HeldRef next held) : Prop :=
  ∀ _admissible :
      Station.EncoderPlan.Admissible owned.entry.value.stations.entries,
    minerva.metis.dot_set.wire.DotSet.encode_v1 owned.entry.value
      ⦃ encodedResult =>
        ∃ encoded,
          encodedResult = .Ok encoded ∧
            minerva.metis.dot_set.wire.dot_set_from_bytes_with_budget_extraction_root
                (alloc.vec.Vec.deref encoded.bytes) encoded.required_budget =
              ok (.Ok owned.entry.value) ⦄

/-- Every operationally held value has the checked codec round trip. -/
theorem HeldRef.codecRoundTrip {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held) :
    CheckedCodec owned := by
  intro admissible
  exact HaveSetAdapter.checkedFrame_fromBytes_exact owned.entry.value
    (sessionReachable_canonical session owned.present) admissible

/-- Public whole-frame acceptance is exactly the held value's checked byte range. -/
def CheckedCodecRange {next : Nat} {held : List HeldValue}
    (owned : HeldRef next held) : Prop :=
  ∀ _admissible :
      Station.EncoderPlan.Admissible owned.entry.value.stations.entries,
    ∀ bytes : Slice Std.U8,
      HaveSetAdapter.AcceptedWhole bytes owned.entry.value ↔
        HaveSetAdapter.InCheckedRange owned.entry.value bytes

/-- Every operationally held value has an exact checked codec byte domain. -/
theorem HeldRef.codecRangeExact {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held) :
    CheckedCodecRange owned := by
  intro admissible bytes
  exact HaveSetAdapter.acceptedWhole_iff_inCheckedRange owned.entry.value bytes
    (sessionReachable_canonical session owned.present) admissible

/-- Whole-frame acceptance for a held value is equality with its canonical bytes. -/
theorem HeldRef.codecBytesExact {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held)
    (admissible :
      Station.EncoderPlan.Admissible owned.entry.value.stations.entries)
    (bytes : Slice Std.U8) :
    HaveSetAdapter.AcceptedWhole bytes owned.entry.value ↔
      bytes.val =
        (Station.canonicalFrame owned.entry.value
          (sessionReachable_canonical session owned.present)).encodedBytes :=
  HaveSetAdapter.acceptedWhole_iff_canonicalBytes owned.entry.value bytes
    (sessionReachable_canonical session owned.present) admissible

/-- A whole frame accepted for two held values identifies the same map. -/
theorem HeldRef.acceptedStateUnique {next : Nat} {held : List HeldValue}
    (left right : HeldRef next held)
    (bytes : Slice Std.U8)
    (leftAccepted : HaveSetAdapter.AcceptedWhole bytes left.entry.value)
    (rightAccepted : HaveSetAdapter.AcceptedWhole bytes right.entry.value) :
    left.entry.value = right.entry.value :=
  HaveSetAdapter.acceptedWhole_state_unique
    left.entry.value right.entry.value bytes leftAccepted rightAccepted

/-- Membership is exact for an operationally held value. -/
theorem HeldRef.containsExact {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held)
    (dot : minerva.metis.dot.Dot) :
    minerva.metis.dot_set.dot_set_contains_extraction_root owned.entry.value dot =
      ok (owned.entry.value,
        decide (Station.taggedDot dot ∈
          (Station.denoteWhole owned.entry.value).dots)) :=
  Station.dot_set_contains_exact owned.entry.value
    (sessionReachable_canonical session owned.present) dot

/-- Floor is exact for an operationally held value and preserves its receiver. -/
theorem HeldRef.floorExact {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held) :
    minerva.metis.dot_set.dot_set_floor_extraction_root owned.entry.value
      ⦃ result => result.1 = owned.entry.value ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            match Station.lookupRow station
                owned.entry.value.stations.entries with
            | none => 0
            | some row => row.floor.val ⦄ :=
  Station.dot_set_floor_lookup_exact owned.entry.value
    (sessionReachable_canonical session owned.present)

/-- High water is exact for an operationally held value and preserves its receiver. -/
theorem HeldRef.highWaterExact {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held) :
    minerva.metis.dot_set.dot_set_high_water_extraction_root owned.entry.value
      ⦃ result => result.1 = owned.entry.value ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            match Station.lookupRow station
                owned.entry.value.stations.entries with
            | none => 0
            | some row => (Station.highWaterWord row).val ⦄ :=
  Station.dot_set_high_water_lookup_exact owned.entry.value
    (sessionReachable_canonical session owned.present)

/-- A held row's floor is its exact contiguous received prefix boundary. -/
theorem HeldRef.floorPrefix {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held)
    {station : Std.U32} {row : Station.State}
    (rowMember : (station, row) ∈ owned.entry.value.stations.entries) :
    (∀ counter, 1 ≤ counter → counter ≤ row.floor.val →
      counter ∈ Station.denote row) ∧
    (row.floor.val < Std.U64.max →
      row.floor.val + 1 ∉ Station.denote row) := by
  have canonical :=
    (sessionReachable_canonical session owned.present).2 (station, row) rowMember
  exact ⟨fun counter positive below =>
      Station.present_at_or_below_floor row counter positive below,
    Station.first_beyond_floor_absent row canonical.1⟩

/-- A held row's high water is its represented maximum, or zero if empty. -/
theorem HeldRef.highWaterMaximum {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held)
    {station : Std.U32} {row : Station.State}
    (rowMember : (station, row) ∈ owned.entry.value.stations.entries) :
    (∀ counter ∈ Station.denote row,
      counter ≤ (Station.highWaterWord row).val) ∧
    ((Station.highWaterWord row).val = 0 ∨
      (Station.highWaterWord row).val ∈ Station.denote row) ∧
    row.floor.val ≤ (Station.highWaterWord row).val := by
  have canonical :=
    (sessionReachable_canonical session owned.present).2 (station, row) rowMember
  exact ⟨(Station.highWaterWord_spec row canonical.1).1,
    (Station.highWaterWord_spec row canonical.1).2,
    Station.floor_le_highWaterWord row canonical.1⟩

/-- Exact public observations available through one held-value capability. -/
structure ExactObservations {next : Nat} {held : List HeldValue}
    (owned : HeldRef next held) : Prop where
  contains : ∀ dot,
    minerva.metis.dot_set.dot_set_contains_extraction_root
        owned.entry.value dot =
      ok (owned.entry.value,
        decide (Station.taggedDot dot ∈
          (Station.denoteWhole owned.entry.value).dots))
  floor :
    minerva.metis.dot_set.dot_set_floor_extraction_root owned.entry.value
      ⦃ result => result.1 = owned.entry.value ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            match Station.lookupRow station
                owned.entry.value.stations.entries with
            | none => 0
            | some row => row.floor.val ⦄
  highWater :
    minerva.metis.dot_set.dot_set_high_water_extraction_root owned.entry.value
      ⦃ result => result.1 = owned.entry.value ∧
        ∀ station,
          VersionVector.denoteNat result.2.counters.entries station =
            match Station.lookupRow station
                owned.entry.value.stations.entries with
            | none => 0
            | some row => (Station.highWaterWord row).val ⦄
  floorPrefix : ∀ {station row},
    (station, row) ∈ owned.entry.value.stations.entries →
      (∀ counter, 1 ≤ counter → counter ≤ row.floor.val →
        counter ∈ Station.denote row) ∧
      (row.floor.val < Std.U64.max →
        row.floor.val + 1 ∉ Station.denote row)
  highWaterMaximum : ∀ {station row},
    (station, row) ∈ owned.entry.value.stations.entries →
      (∀ counter ∈ Station.denote row,
        counter ≤ (Station.highWaterWord row).val) ∧
      ((Station.highWaterWord row).val = 0 ∨
        (Station.highWaterWord row).val ∈ Station.denote row) ∧
      row.floor.val ≤ (Station.highWaterWord row).val

/-- Every operationally held value carries the exact observation package. -/
theorem HeldRef.observationsExact {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) (owned : HeldRef next held) :
    ExactObservations owned :=
  ⟨owned.containsExact session,
    owned.floorExact session,
    owned.highWaterExact session,
    fun rowMember => owned.floorPrefix session rowMember,
    fun rowMember => owned.highWaterMaximum session rowMember⟩

/-- Ownership, provenance, representation, and observations for one session. -/
structure Contract (next : Nat) (held : List HeldValue) : Prop where
  handles : HandlesWellFormed next held
  provenance : ∀ owned : HeldRef next held,
    ProductionReachable owned.entry.value
  representation : ∀ owned : HeldRef next held,
    ∃ frame : pure.CanonicalFrame,
      Station.RefinesFrame owned.entry.value frame
  observations : ∀ owned : HeldRef next held, ExactObservations owned
  codec : ∀ owned : HeldRef next held, CheckedCodec owned

/-- Every reachable session satisfies the complete held-value contract. -/
theorem sessionReachable_contract {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) : Contract next held :=
  ⟨sessionReachable_handles session,
    fun owned => sessionReachable_held session owned.entry owned.present,
    fun owned =>
      (sessionReachable_held session owned.entry owned.present).refinesFrame,
    fun owned => owned.observationsExact session,
    fun owned => owned.codecRoundTrip session⟩

/-- The public session invariant: every held value refines a canonical frame. -/
theorem sessionReachable_refinesFrame {next : Nat} {held : List HeldValue}
    (session : SessionReachable next held) {entry : HeldValue}
    (holds : entry ∈ held) :
    ∃ frame : pure.CanonicalFrame, Station.RefinesFrame entry.value frame :=
  (sessionReachable_held session entry holds).refinesFrame

end HaveSetSession

/-! Operational session closure adds no axioms beyond executable collection models. -/

/-- info: 'HaveSetSession.sessionReachable_held' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.sessionReachable_held

/-- info: 'HaveSetSession.sessionReachable_handles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.sessionReachable_handles

/-- info: 'HaveSetSession.sessionReachable_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.sessionReachable_canonical

/-- info: 'HaveSetSession.HeldRef.containsExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.containsExact

/-- info: 'HaveSetSession.HeldRef.floorExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.floorExact

/-- info: 'HaveSetSession.HeldRef.highWaterExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.highWaterExact

/-- info: 'HaveSetSession.HeldRef.floorPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.floorPrefix

/-- info: 'HaveSetSession.HeldRef.highWaterMaximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.highWaterMaximum

/-- info: 'HaveSetSession.HeldRef.observationsExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.observationsExact

/-- info: 'HaveSetSession.HeldRef.codecRoundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.codecRoundTrip

/-- info: 'HaveSetSession.HeldRef.codecRangeExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.codecRangeExact

/-- info: 'HaveSetSession.HeldRef.codecBytesExact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.codecBytesExact

/-- info: 'HaveSetSession.HeldRef.acceptedStateUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.HeldRef.acceptedStateUnique

/-- info: 'HaveSetSession.sessionReachable_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.sessionReachable_contract

/-- info: 'HaveSetSession.sessionReachable_refinesFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HaveSetSession.sessionReachable_refinesFrame
