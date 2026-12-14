/- Resource-bound inheritance for generated version-vector operations. -/
import VersionVector.Reachability

open Aeneas Aeneas.Std Result WP
open minerva

namespace VersionVector

/-- A positive zero-defaulting read witnesses membership of its key. -/
theorem key_mem_of_getValue_positive (key : Key)
    (entries : List (Key × Value))
    (positive : 0 < (getValue key entries).val) :
    key ∈ entries.map Prod.fst :=
  MinervaExtract.OrderedEntries.key_mem_of_get_positive key entries positive

/-- Insertion adds at most its named key to the key support. -/
theorem mem_keys_insertValue_iff (key query : Key) (value : Value)
    (entries : List (Key × Value)) :
    query ∈ (insertValue key value entries).map Prod.fst ↔
      query = key ∨ query ∈ entries.map Prod.fst :=
  MinervaExtract.OrderedEntries.mem_keys_insert_iff key query value entries

/-- Strictly ordered entries carry no duplicate keys. -/
theorem ordered_keys_nodup (entries : List (Key × Value))
    (ordered : Ordered entries) : (entries.map Prod.fst).Nodup :=
  MinervaExtract.OrderedEntries.ordered_keys_nodup entries ordered

private theorem observe_keys_closed {P : Key → Prop}
    (key : Key) (value : Value) (entries : List (Key × Value))
    (existing : ∀ query ∈ entries.map Prod.fst, P query)
    (inserted :
      (getValue key entries).val < value.val → P key) :
    ∀ query ∈ (observePure key value entries).map Prod.fst, P query := by
  change ∀ query ∈
    (MinervaExtract.OrderedEntries.observe key value entries).map Prod.fst,
    P query
  unfold MinervaExtract.OrderedEntries.observe
  split
  · rename_i advances
    intro query membership
    rw [mem_keys_insertValue_iff] at membership
    rcases membership with rfl | held_mem
    · exact inserted advances
    · exact existing query held_mem
  · exact existing

/-- One meet step retains only keys present in the right input. -/
private theorem meetStep_keys_subset (otherEntries held : List (Key × Value))
    (pair : Key × Value)
    (held_subset : (held.map Prod.fst).Subset (otherEntries.map Prod.fst)) :
    ((meetStep otherEntries held pair).map Prod.fst).Subset
      (otherEntries.map Prod.fst) := by
  rcases pair with ⟨station, counter⟩
  unfold meetStep
  change ((MinervaExtract.OrderedEntries.observe station _ held).map
    Prod.fst).Subset _
  apply observe_keys_closed
  · exact held_subset
  · intro advances
    apply key_mem_of_getValue_positive
    simp only [core.cmp.impls.OrdU64.min_val] at advances
    omega

/-- The pure generated meet fold retains only keys from its right input. -/
theorem meetFold_keys_subset (otherEntries schedule acc : List (Key × Value))
    (acc_subset : (acc.map Prod.fst).Subset (otherEntries.map Prod.fst)) :
    ((meetFold otherEntries schedule acc).map Prod.fst).Subset
      (otherEntries.map Prod.fst) := by
  induction schedule generalizing acc with
  | nil => simpa [meetFold] using acc_subset
  | cons pair rest ih =>
      change ((meetFold otherEntries rest
        (meetStep otherEntries acc pair)).map Prod.fst).Subset _
      exact ih _ (meetStep_keys_subset otherEntries acc pair acc_subset)

/-- The generated meet result has no more entries than its right input. -/
theorem length_meetFold_right (otherEntries schedule : List (Key × Value)) :
    (meetFold otherEntries schedule []).length ≤ otherEntries.length := by
  let result := meetFold otherEntries schedule []
  have result_ordered : Ordered result := by
    exact ordered_meetFold otherEntries schedule [] (by simp [Ordered])
  have key_nodup := ordered_keys_nodup result result_ordered
  have key_subset : (result.map Prod.fst).toFinset ⊆
      (otherEntries.map Prod.fst).toFinset := by
    have empty_subset : (([] : List (Key × Value)).map Prod.fst).Subset
        (otherEntries.map Prod.fst) := by
      intro key membership
      simp at membership
    intro key membership
    simp only [List.mem_toFinset] at membership ⊢
    exact meetFold_keys_subset otherEntries schedule []
      empty_subset membership
  calc
    result.length = (result.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup key_nodup]
      simp
    _ ≤ (otherEntries.map Prod.fst).toFinset.card :=
      Finset.card_le_card key_subset
    _ ≤ (otherEntries.map Prod.fst).length :=
      List.toFinset_card_le (otherEntries.map Prod.fst)
    _ = otherEntries.length := by simp

end VersionVector

namespace VersionVector.Wire

/-- Meet inherits encoder capacity from its right input. -/
theorem meet_preserves_representable_of_right (left right : Vector)
    (representable : EncoderRepresentable right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => EncoderRepresentable result ⦄ := by
  step with VersionVector.meet_fold_exact
  unfold EncoderRepresentable EncoderCountRepresentable at representable ⊢
  rw [result_post]
  have bound := VersionVector.length_meetFold_right
    right.counters.entries left.counters.entries
  omega

/-- Meet inherits encoder capacity from either input. -/
theorem meet_preserves_representable_of_either (left right : Vector)
    (representable :
      EncoderRepresentable left ∨ EncoderRepresentable right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => EncoderRepresentable result ⦄ :=
  representable.elim
    (meet_preserves_representable_of_left left right)
    (meet_preserves_representable_of_right left right)

/-- Meet inherits complete encoder admissibility from either input's
capacity; semantic well-formedness is unconditional. -/
theorem meet_preserves_admissible_of_either (left right : Vector)
    (representable :
      EncoderRepresentable left ∨ EncoderRepresentable right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ result => EncoderAdmissible result ⦄ := by
  apply WP.spec_mono (MinervaExtract.ResultModel.spec_and
    (meet_preserves_representable_of_either left right representable)
    (meet_preserves_wellFormed left right))
  intro result inherited
  simpa [EncoderAdmissible] using inherited

/-- A meet round-trips when either input supplies encoder capacity. -/
theorem meet_encoder_round_trip_of_either (left right : Vector)
    (representable :
      EncoderRepresentable left ∨ EncoderRepresentable right) :
    minerva.metis.version_vector.lattice.version_vector_meet_extraction_root
        left right
      ⦃ met =>
        minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
            met
          ⦃ encoded =>
            match encoded with
            | core.result.Result.Ok bytes =>
                minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                    (vecSlice bytes)
                  ⦃ decoded => decoded = core.result.Result.Ok met ⦄
            | core.result.Result.Err _ => False ⦄ ⦄ := by
  step with (meet_preserves_admissible_of_either left right representable)
  exact encoder_round_trip met met_post

/-- A roster whose cardinality bounds any vector rebuilt from its schedule. -/
def RestrictRosterRepresentable (schedule : List Key) : Prop :=
  EncoderCountRepresentable schedule.toFinset.card

private theorem restrictStep_keys_subset {vector acc next : Vector}
    {station : Key} (allowed : Finset Key)
    (acc_subset : (acc.counters.entries.map Prod.fst).toFinset ⊆ allowed)
    (station_mem : station ∈ allowed)
    (step : restrictStep vector acc station = ok next) :
    (next.counters.entries.map Prod.fst).toFinset ⊆ allowed := by
  unfold restrictStep at step
  unfold minerva.metis.version_vector.version_vector_observe_extraction_root at step
  rw [VersionVector.get_eq_pure] at step
  simp only [bind_tc_ok] at step
  rw [VersionVector.observe_eq_pure] at step
  simp only [ok.injEq] at step
  subst next
  change ((MinervaExtract.OrderedEntries.observe station _
    acc.counters.entries).map Prod.fst).toFinset ⊆ allowed
  intro query membership
  apply VersionVector.observe_keys_closed station _ acc.counters.entries
  · intro held held_mem
    exact acc_subset (by simpa using held_mem)
  · intro _
    exact station_mem
  · simpa using membership

private theorem restrictFold_keys_subset (vector : Vector) (schedule : List Key)
    (allowed : Finset Key) :
    ∀ {acc result : Vector},
      (acc.counters.entries.map Prod.fst).toFinset ⊆ allowed →
      (∀ station ∈ schedule, station ∈ allowed) →
      List.foldlM (restrictStep vector) acc schedule = ok result →
      (result.counters.entries.map Prod.fst).toFinset ⊆ allowed := by
  induction schedule with
  | nil =>
      intro acc result acc_subset _ run
      simp only [List.foldlM_nil] at run
      cases run
      exact acc_subset
  | cons station rest ih =>
      intro acc result acc_subset schedule_subset run
      simp only [List.foldlM_cons] at run
      cases step_eq : restrictStep vector acc station with
      | fail error => rw [step_eq] at run; simp at run
      | div => rw [step_eq] at run; simp at run
      | ok next =>
          rw [step_eq] at run
          simp only [bind_tc_ok] at run
          have station_mem := schedule_subset station (by simp)
          have next_subset := restrictStep_keys_subset allowed acc_subset
            station_mem step_eq
          apply ih next_subset
          · intro key membership
            exact schedule_subset key (by simp [membership])
          · exact run

/-- Restriction output keys are contained in the finite roster. -/
theorem restrictSchedule_keys_subset (vector : Vector) (schedule : List Key)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    (result.counters.entries.map Prod.fst).toFinset ⊆ schedule.toFinset := by
  unfold restrictSchedule at run
  cases new_eq :
      minerva.metis.version_vector.version_vector_new_extraction_root with
  | fail error => rw [new_eq] at run; simp at run
  | div => rw [new_eq] at run; simp at run
  | ok empty =>
      rw [new_eq] at run
      simp only [bind_tc_ok] at run
      have empty_eq : empty = ⟨⟨[]⟩⟩ := by
        unfold minerva.metis.version_vector.version_vector_new_extraction_root
          minerva.metis.version_vector.VersionVector.new
          alloc.collections.btree.map.BTreeMapKVGlobal.new at new_eq
        simpa only [bind_tc_ok, ok.injEq] using new_eq.symm
      subst empty
      apply restrictFold_keys_subset vector schedule schedule.toFinset
        (acc := ⟨⟨[]⟩⟩) (result := result)
      · intro key membership
        simp at membership
      · simp
      · exact run

/-- A restriction result has at most one entry per distinct roster key. -/
theorem restrictSchedule_length (vector : Vector) (schedule : List Key)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    result.counters.entries.length ≤ schedule.toFinset.card := by
  have well_formed := restrictSchedule_wellFormed vector schedule run
  have key_nodup := VersionVector.ordered_keys_nodup
    result.counters.entries well_formed.2
  calc
    result.counters.entries.length =
        (result.counters.entries.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup key_nodup]
      simp
    _ ≤ schedule.toFinset.card :=
      Finset.card_le_card (restrictSchedule_keys_subset vector schedule run)

/-- Restriction inherits encoder capacity from the roster schedule. -/
theorem restrictSchedule_preserves_representable (vector : Vector)
    (schedule : List Key) (roster : RestrictRosterRepresentable schedule)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    EncoderRepresentable result := by
  unfold RestrictRosterRepresentable EncoderCountRepresentable at roster
  unfold EncoderRepresentable EncoderCountRepresentable
  have bound := restrictSchedule_length vector schedule run
  omega

/-- Restriction inherits complete encoder admissibility from its roster. -/
theorem restrictSchedule_preserves_admissible (vector : Vector)
    (schedule : List Key) (roster : RestrictRosterRepresentable schedule)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    EncoderAdmissible result :=
  ⟨restrictSchedule_preserves_representable vector schedule roster run,
    restrictSchedule_wellFormed vector schedule run⟩

/-- A roster-bounded restriction result round-trips through the V1 codec. -/
theorem restrictSchedule_encoder_round_trip (vector : Vector)
    (schedule : List Key) (roster : RestrictRosterRepresentable schedule)
    {result : Vector} (run : restrictSchedule vector schedule = ok result) :
    minerva.metis.version_vector.wire.version_vector_encoder_extraction_root
        result
      ⦃ encoded =>
        match encoded with
        | core.result.Result.Ok bytes =>
            minerva.metis.version_vector.wire.version_vector_decoder_extraction_root
                (vecSlice bytes)
              ⦃ decoded => decoded = core.result.Result.Ok result ⦄
        | core.result.Result.Err _ => False ⦄ :=
  encoder_round_trip result
    (restrictSchedule_preserves_admissible vector schedule roster run)

end VersionVector.Wire

/-- info: 'VersionVector.key_mem_of_getValue_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.key_mem_of_getValue_positive

/-- info: 'VersionVector.mem_keys_insertValue_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.mem_keys_insertValue_iff

/-- info: 'VersionVector.ordered_keys_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.ordered_keys_nodup

/-- info: 'VersionVector.meetFold_keys_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.meetFold_keys_subset

/-- info: 'VersionVector.length_meetFold_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.length_meetFold_right

/-- info: 'VersionVector.Wire.meet_preserves_representable_of_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.meet_preserves_representable_of_right

/-- info: 'VersionVector.Wire.meet_preserves_representable_of_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.meet_preserves_representable_of_either

/-- info: 'VersionVector.Wire.meet_preserves_admissible_of_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.meet_preserves_admissible_of_either

/-- info: 'VersionVector.Wire.meet_encoder_round_trip_of_either' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.meet_encoder_round_trip_of_either

/-- info: 'VersionVector.Wire.restrictSchedule_keys_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.restrictSchedule_keys_subset

/-- info: 'VersionVector.Wire.restrictSchedule_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.restrictSchedule_length

/-- info: 'VersionVector.Wire.restrictSchedule_preserves_representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.restrictSchedule_preserves_representable

/-- info: 'VersionVector.Wire.restrictSchedule_preserves_admissible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.restrictSchedule_preserves_admissible

/-- info: 'VersionVector.Wire.restrictSchedule_encoder_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Wire.restrictSchedule_encoder_round_trip
