import Minerva.Verification.DotFunObserved

/-! Nat storage bounds for an assignment's observed-support context plus one event.
This composes captured observer, insertion and in-place merge returns. It does not
establish the complete assignment caller, native readers or peak allocation. -/

namespace Minerva.Verification.Rhapsody.EditEnvelope

open Aeneas Aeneas.Std
open minerva Station
open Minerva.Verification.Rhapsody.Context

private theorem row_exceptions_le_card (row : State) (canonical : Canonical row) :
    row.above.entries.length ≤ (denote row).card := by
  have ordered : (row.above.entries.map UScalar.val).Pairwise (· < ·) :=
    canonical.2.map _ (fun _ _ less => less)
  have nodup : (row.above.entries.map UScalar.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact ordered.imp Nat.ne_of_lt
  calc
    row.above.entries.length = (exceptionDots row.above.entries).card := by
      change row.above.entries.length = (row.above.entries.map UScalar.val).toFinset.card
      simp [List.toFinset_card_of_nodup nodup]
    _ ≤ (denote row).card := Finset.card_le_card Finset.subset_union_right

private theorem tagged_card (station : U32) (row : State) :
    (taggedRow station row).dots.card = (denote row).card := by
  exact Finset.card_map _

private theorem rows_counts_le_card (entries : List (U32 × State))
    (ordered : RowsOrdered entries)
    (valid : ∀ entry ∈ entries, Canonical entry.2 ∧ (denote entry.2).Nonempty) :
    entries.length ≤ (denoteRows entries).dots.card ∧
      (entries.map fun entry => entry.2.above.entries.length).sum ≤
        (denoteRows entries).dots.card := by
  induction entries with
  | nil => simp [denoteRows, pure.FrameSupport.empty]
  | cons entry rest ih =>
      rcases entry with ⟨station, row⟩
      have headValid := valid (station, row) (by simp)
      have order :
          (∀ other ∈ rest, station.val < other.1.val) ∧ RowsOrdered rest := by
        change (station.val :: rest.map (fun entry => entry.1.val)).Pairwise (· < ·) at ordered
        have parts := List.pairwise_cons.mp ordered
        refine ⟨?_, parts.2⟩
        intro other member
        exact parts.1 other.1.val (List.mem_map.mpr ⟨other, member, rfl⟩)
      have tailValid : ∀ entry ∈ rest, Canonical entry.2 ∧ (denote entry.2).Nonempty :=
        fun entry member => valid entry (by simp [member])
      obtain ⟨tailStations, tailExceptions⟩ := ih order.2 tailValid
      have disjoint : Disjoint (taggedRow station row).dots (denoteRows rest).dots := by
        rw [Finset.disjoint_left]
        intro key inHead inTail
        obtain ⟨other, otherRow, member, sameStation, _⟩ := mem_denoteRows_iff.mp inTail
        have headStation := (mem_taggedRow_iff.mp inHead).1
        have separated := order.1 (other, otherRow) member
        have equal : station.val = other.val := headStation.symm.trans sameStation
        change station.val < other.val at separated
        omega
      have headStations : 1 ≤ (taggedRow station row).dots.card := by
        rw [tagged_card]
        exact Finset.card_pos.mpr headValid.2
      have headExceptions : row.above.entries.length ≤ (taggedRow station row).dots.card := by
        rw [tagged_card]
        exact row_exceptions_le_card row headValid.1
      have unionCard : (denoteRows ((station, row) :: rest)).dots.card =
          (taggedRow station row).dots.card + (denoteRows rest).dots.card := by
        change ((taggedRow station row).dots ∪ (denoteRows rest).dots).card = _
        exact Finset.card_union_of_disjoint disjoint
      simp only [unionCard, List.length_cons, List.map_cons, List.sum_cons]
      constructor <;> omega

/-- Canonical nonempty rows and duplicate-free station/exception carriers charge
both stored counts to distinct represented dots. Compact prefixes are not run. -/
theorem stored_counts_le_card (context : WholeState) (canonical : WholeCanonical context) :
    storedStations context ≤ (denoteWhole context).dots.card ∧
      storedExceptions context ≤ (denoteWhole context).dots.card :=
  rows_counts_le_card context.stations.entries canonical.1 canonical.2

private theorem rows_station_image (entries : List (U32 × State))
    (inhabited : ∀ entry ∈ entries, (denote entry.2).Nonempty) :
    (denoteRows entries).dots.image Prod.fst =
      (entries.map fun entry => entry.1.val).toFinset := by
  ext station
  constructor
  · intro member
    obtain ⟨key, keyMember, rfl⟩ := Finset.mem_image.mp member
    obtain ⟨source, row, inRows, sameStation, _⟩ := mem_denoteRows_iff.mp keyMember
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(source, row), inRows, sameStation.symm⟩)
  · intro member
    obtain ⟨⟨source, row⟩, inRows, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    obtain ⟨counter, counterMember⟩ := inhabited (source, row) inRows
    exact Finset.mem_image.mpr ⟨(source.val, counter),
      mem_denoteRows_iff.mpr ⟨source, row, inRows, rfl, counterMember⟩, rfl⟩

/-- In a canonical context each stored row contributes exactly one distinct
station to the denotation's station projection. -/
theorem stored_stations_eq_station_card (context : WholeState) (canonical : WholeCanonical context) :
    storedStations context = ((denoteWhole context).dots.image Prod.fst).card := by
  have nodup : (context.stations.entries.map fun entry => entry.1.val).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact canonical.1.imp Nat.ne_of_lt
  change context.stations.entries.length =
    ((denoteRows context.stations.entries).dots.image Prod.fst).card
  rw [rows_station_image context.stations.entries (fun entry member => (canonical.2 entry member).2),
    List.toFinset_card_of_nodup nodup, List.length_map]

/-- No canonical payload-map premise is needed for this inequality: duplicate
keys can only reduce finite support cardinality relative to entry length. -/
theorem support_card_le_entries {V : Type} (store : DotFunObserved.Store V) :
    (DotFunObserved.support store).card ≤ store.entries.entries.length := by
  simpa [DotFunObserved.support, DotFunObserved.keys] using
    List.toFinset_card_le (store.entries.entries.map fun entry => taggedDot entry.1)

/-- Final emitted representation and its two independent Nat entry bounds. -/
structure Envelope {V : Type} (store : DotFunObserved.Store V) (dot : metis.dot.Dot)
    (emitted : WholeState) : Prop where
  canonical : WholeCanonical emitted
  support_eq : (denoteWhole emitted).dots = insert (taggedDot dot) (DotFunObserved.support store)
  stations_le_support : storedStations emitted ≤ (DotFunObserved.support store).card + 1
  exceptions_le_support : storedExceptions emitted ≤ (DotFunObserved.support store).card + 1
  stations_le_entries : storedStations emitted ≤ store.entries.entries.length + 1
  exceptions_le_entries : storedExceptions emitted ≤ store.entries.entries.length + 1

/-- Exact finite support suffices for the envelope even without freshness. -/
theorem envelope_of_support {V : Type} (store : DotFunObserved.Store V) (dot : metis.dot.Dot)
    (emitted : WholeState) (canonical : WholeCanonical emitted)
    (meaning : (denoteWhole emitted).dots = insert (taggedDot dot) (DotFunObserved.support store)) :
    Envelope store dot emitted := by
  obtain ⟨stations, exceptions⟩ := stored_counts_le_card emitted canonical
  have cardinal : (denoteWhole emitted).dots.card ≤ (DotFunObserved.support store).card + 1 := by
    rw [meaning]
    exact Finset.card_insert_le _ _
  have entries := support_card_le_entries store
  exact ⟨canonical, meaning, by omega, by omega, by omega, by omega⟩

/-- Coverage bounds emitted writers by the held writer count plus one event.
Exception counts need their separate live-support bound; they are not monotone. -/
theorem stations_le_held_add_one {V : Type} {store : DotFunObserved.Store V}
    {dot : metis.dot.Dot} {emitted held : WholeState} (envelope : Envelope store dot emitted)
    (canonical : WholeCanonical held)
    (covered : DotFunObserved.support store ⊆ (denoteWhole held).dots) :
    storedStations emitted ≤ storedStations held + 1 := by
  have subset : (denoteWhole emitted).dots.image Prod.fst ⊆
      insert dot.station.val ((denoteWhole held).dots.image Prod.fst) := by
    intro station member
    obtain ⟨key, inEmitted, same⟩ := Finset.mem_image.mp member
    rw [envelope.support_eq] at inEmitted
    rcases Finset.mem_insert.mp inEmitted with rfl | inStore
    · exact Finset.mem_insert.mpr (Or.inl same.symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨key, covered inStore, same⟩)
  rw [stored_stations_eq_station_card emitted envelope.canonical]
  calc
    _ ≤ (insert dot.station.val ((denoteWhole held).dots.image Prod.fst)).card :=
      Finset.card_le_card subset
    _ ≤ ((denoteWhole held).dots.image Prod.fst).card + 1 := Finset.card_insert_le _ _
    _ = storedStations held + 1 := by rw [← stored_stations_eq_station_card held canonical]

/-- Supplied input ceilings yield final emitted ceilings with one event of slack.
These Nat bounds neither enforce outgoing caps nor model native representability. -/
theorem input_ceilings {V : Type} {store : DotFunObserved.Store V} {dot : metis.dot.Dot}
    {emitted held : WholeState} (envelope : Envelope store dot emitted)
    (canonical : WholeCanonical held)
    (covered : DotFunObserved.support store ⊆ (denoteWhole held).dots)
    (liveLimit stationLimit : Nat) (liveBound : store.entries.entries.length ≤ liveLimit)
    (stationBound : storedStations held ≤ stationLimit) :
    storedStations emitted ≤ stationLimit + 1 ∧ storedExceptions emitted ≤ liveLimit + 1 := by
  have stations := stations_le_held_add_one envelope canonical covered
  have exceptions := envelope.exceptions_le_entries
  constructor <;> omega

/-- Consuming actual return equations identifies the literal retained payload
input and bounds the actual inserted context; no caller execution is assumed. -/
theorem returned_envelope (store retained : DotFunObserved.Store U8)
    (observed emitted : WholeState) (dot : metis.dot.Dot) (novel : Bool)
    (observedCall : metis.dot_fun.dot_fun_observed_extraction_root store = .ok (retained, observed))
    (insertCall : metis.dot_set.DotSet.insert observed dot = .ok (novel, emitted)) :
    retained = store ∧ Envelope store dot emitted := by
  obtain ⟨same, canonical, meaning⟩ := DotFunObserved.returned_store store retained observed observedCall
  have checked := dot_set_insert_method_spec observed dot canonical
  have post : WholeCanonical emitted ∧
      (denoteWhole emitted).dots = insert (taggedDot dot) (denoteWhole observed).dots := by
    simpa only [insertCall, WP.spec_ok] using checked
  exact ⟨same, envelope_of_support store dot emitted post.1 (by rw [post.2, meaning])⟩

/-- Constructive normal observer/insertion returns satisfy the envelope. The
observer packet retains the literal pre-store, including its payload values. -/
theorem complete (store : DotFunObserved.Store U8) (dot : metis.dot.Dot) :
    ∃ observed novel emitted,
      metis.dot_fun.dot_fun_observed_extraction_root store = .ok (store, observed) ∧
      metis.dot_set.DotSet.insert observed dot = .ok (novel, emitted) ∧
      WholeCanonical observed ∧ Envelope store dot emitted := by
  obtain ⟨observed, observedCall, canonical, _⟩ := DotFunObserved.complete store
  obtain ⟨⟨novel, emitted⟩, insertCall, _⟩ :=
    WP.spec_imp_exists (dot_set_insert_method_spec observed dot canonical)
  exact ⟨observed, novel, emitted, observedCall, insertCall, canonical,
    (returned_envelope store store observed emitted dot novel observedCall insertCall).2⟩

/-- Freshness strengthens the upper bound to exact finite denotation size;
stored rows and exceptions can still be strictly smaller due to prefixes. -/
theorem fresh_card {V : Type} {store : DotFunObserved.Store V} {dot : metis.dot.Dot}
    {emitted : WholeState} (envelope : Envelope store dot emitted)
    (fresh : taggedDot dot ∉ DotFunObserved.support store) :
    (denoteWhole emitted).dots.card = (DotFunObserved.support store).card + 1 := by
  rw [envelope.support_eq, Finset.card_insert_of_notMem fresh]

/-- The actual captured observer, two insertions and in-place merge construct an
emitted envelope while retaining the old-context/preflight representation equality.
Coverage and freshness are explicit; full assign/Composer execution is separate. -/
theorem context_complete (store : DotFunObserved.Store U8) (held : WholeState) (dot : metis.dot.Dot)
    (canonical : WholeCanonical held)
    (covered : DotFunObserved.support store ⊆ (denoteWhole held).dots)
    (fresh : taggedDot dot ∉ DotFunObserved.support store) :
    ∃ observed projectedNovel projected emittedNovel emitted merged,
      metis.dot_fun.dot_fun_observed_extraction_root store = .ok (store, observed) ∧
      metis.dot_set.DotSet.insert held dot = .ok (projectedNovel, projected) ∧
      metis.dot_set.DotSet.insert observed dot = .ok (emittedNovel, emitted) ∧
      metis.dot_set.algebra.dot_set_merge_from_extraction_root held emitted = .ok merged ∧
      WholeCanonical observed ∧ WholeCanonical projected ∧ WholeCanonical merged ∧
      Envelope store dot emitted ∧
      storedStations emitted ≤ storedStations held + 1 ∧
      (denoteWhole emitted).dots.card = (DotFunObserved.support store).card + 1 ∧
      merged = projected := by
  obtain ⟨observed, projectedNovel, projected, emittedNovel, emitted, merged,
      observedCall, projectedCall, emittedCall, mergedCall, observedCanonical,
      projectedCanonical, _, mergedCanonical, same⟩ :=
    DotFunObserved.context_complete store held dot canonical covered
  have envelope := (returned_envelope store store observed emitted dot emittedNovel observedCall emittedCall).2
  exact ⟨observed, projectedNovel, projected, emittedNovel, emitted, merged,
    observedCall, projectedCall, emittedCall, mergedCall, observedCanonical,
    projectedCanonical, mergedCanonical, envelope, stations_le_held_add_one envelope canonical covered,
    fresh_card envelope fresh, same⟩

end Minerva.Verification.Rhapsody.EditEnvelope

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.stored_counts_le_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.stored_counts_le_card

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.stored_stations_eq_station_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.stored_stations_eq_station_card

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.support_card_le_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.support_card_le_entries

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.envelope_of_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.envelope_of_support

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.stations_le_held_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.stations_le_held_add_one

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.returned_envelope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.returned_envelope

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.complete

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.fresh_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.fresh_card

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.context_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.context_complete

/-- info: 'Minerva.Verification.Rhapsody.EditEnvelope.input_ceilings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Rhapsody.EditEnvelope.input_ceilings
