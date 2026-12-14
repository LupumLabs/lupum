/-
Generated VersionVector observation at the causal-label boundary.

The pure lower bound lives in `MinervaOrder.CausalLabels`. This module relates
its threshold observation to source-derived `VersionVector` operations and
constructs every bounded frontier through extracted `new` and `observe` roots.
Explicit schedules retain generated reachability, canonical storage, and exact
roster reads independently of enumeration order. Kairos event-history
realizability remains a separate obligation.
-/
import MinervaOrder.CausalLabels
import OrderedEntries
import VersionVector.Preservation

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace VersionVector

namespace CausalLabels

open MinervaOrder.CausalLabels

abbrev Vector := minerva.metis.version_vector.VersionVector

/-- A fixed roster embedded without collision into production station IDs. -/
structure RosterEmbedding (Author : Type) where
  station : Author ↪ VersionVector.Key
  stationNonzero : ∀ author, (station author).val ≠ 0

/-- A generated vector denotes the selected cross-author prefix lengths. -/
def RepresentsCrossFrontier {Author : Type} (roster : RosterEmbedding Author)
    {p : Author} {m : Nat} (frontier : CrossFrontier p m)
    (vector : Vector) : Prop :=
  ∀ q, (VersionVector.getValue (roster.station q.1)
    vector.counters.entries).val = (frontier q).val

private theorem getValue_observePure (station query : VersionVector.Key)
    (counter : VersionVector.Value)
    (entries : List (VersionVector.Key × VersionVector.Value)) :
    VersionVector.getValue query
        (VersionVector.observePure station counter entries) =
      if query.val = station.val then
        if (VersionVector.getValue station entries).val < counter.val then
          counter
        else VersionVector.getValue query entries
      else VersionVector.getValue query entries :=
  MinervaExtract.OrderedEntries.get_observe station query counter entries

/-- A bounded abstract prefix represented as the production `u64` counter. -/
def prefixValue {m : Nat} (fits : m < 2 ^ 64) (bounded : Prefix m) :
    VersionVector.Value :=
  ⟨bounded.val, by
    simp only [UScalarTy.numBits]
    omega⟩

@[simp]
theorem prefixValue_val {m : Nat} (fits : m < 2 ^ 64)
    (bounded : Prefix m) : (prefixValue fits bounded).val = bounded.val := rfl

/-- Apply one generated observation for each author in an explicit schedule. -/
def observeSchedule {Author : Type} (roster : RosterEmbedding Author)
    {p : Author} {m : Nat} (fits : m < 2 ^ 64)
    (frontier : CrossFrontier p m) : List (OtherAuthor p) → Vector → Result Vector
  | [], vector => ok vector
  | q :: rest, vector => do
      let next ←
        minerva.metis.version_vector.version_vector_observe_extraction_root
          vector (roster.station q.1) (prefixValue fits (frontier q))
      observeSchedule roster fits frontier rest next

/-- Pure entry-list meaning of `observeSchedule`. -/
def observeEntries {Author : Type} (roster : RosterEmbedding Author)
    {p : Author} {m : Nat} (fits : m < 2 ^ 64)
    (frontier : CrossFrontier p m) :
    List (OtherAuthor p) → List (VersionVector.Key × VersionVector.Value) →
      List (VersionVector.Key × VersionVector.Value)
  | [], entries => entries
  | q :: rest, entries =>
      observeEntries roster fits frontier rest
        (VersionVector.observePure (roster.station q.1)
          (prefixValue fits (frontier q)) entries)

theorem observeSchedule_eq_pure {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) (vector : Vector) :
    observeSchedule roster fits frontier schedule vector =
      ok ⟨⟨observeEntries roster fits frontier schedule
        vector.counters.entries⟩⟩ := by
  induction schedule generalizing vector with
  | nil => rfl
  | cons q rest ih =>
      simp only [observeSchedule]
      unfold
        minerva.metis.version_vector.version_vector_observe_extraction_root
      rw [VersionVector.observe_eq_pure]
      simp only [bind_tc_ok, observeEntries]
      exact ih _

private theorem station_val_ne {Author : Type}
    (roster : RosterEmbedding Author) {left right : Author}
    (different : left ≠ right) :
    (roster.station left).val ≠ (roster.station right).val := by
  intro same
  apply different
  exact roster.station.injective (UScalar.eq_of_val_eq same)

private theorem observeEntries_preserves_absent {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) (query : OtherAuthor p)
    (entries : List (VersionVector.Key × VersionVector.Value))
    (absent : query ∉ schedule) :
    VersionVector.getValue (roster.station query.1)
        (observeEntries roster fits frontier schedule entries) =
      VersionVector.getValue (roster.station query.1) entries := by
  induction schedule generalizing entries with
  | nil => rfl
  | cons current rest ih =>
      have currentNeQuery : current ≠ query := by
        intro same
        exact absent (same ▸ List.mem_cons_self)
      have authorNe : query.1 ≠ current.1 := by
        intro same
        exact currentNeQuery (Subtype.ext same.symm)
      simp only [observeEntries]
      rw [ih _ (by
        intro inRest
        exact absent (List.mem_cons_of_mem current inRest))]
      rw [getValue_observePure]
      simp [station_val_ne roster authorNe]

private theorem observeEntries_sets_member {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) (query : OtherAuthor p)
    (entries : List (VersionVector.Key × VersionVector.Value))
    (unique : schedule.Nodup) (member : query ∈ schedule)
    (initial : VersionVector.getValue (roster.station query.1) entries = 0#u64) :
    VersionVector.getValue (roster.station query.1)
        (observeEntries roster fits frontier schedule entries) =
      prefixValue fits (frontier query) := by
  induction schedule generalizing entries with
  | nil => simp at member
  | cons current rest ih =>
      have currentAbsent : current ∉ rest := List.nodup_cons.mp unique |>.1
      have restUnique : rest.Nodup := List.nodup_cons.mp unique |>.2
      simp only [observeEntries]
      by_cases same : current = query
      · subst current
        rw [observeEntries_preserves_absent roster fits frontier rest query _
          currentAbsent]
        rw [getValue_observePure]
        apply UScalar.eq_of_val_eq
        simp only [initial, prefixValue_val]
        have zeroValue : (0#u64 : VersionVector.Value).val = 0 := by simp
        rw [zeroValue]
        by_cases positive : 0 < (frontier query).val
        · simp [positive]
        · have frontierZero : (frontier query).val = 0 :=
            Nat.eq_zero_of_not_pos positive
          simp [frontierZero]
      · have queryInRest : query ∈ rest := by
          rcases List.mem_cons.mp member with queryCurrent | inRest
          · exact (same queryCurrent.symm).elim
          · exact inRest
        have authorNe : query.1 ≠ current.1 := by
          intro authorsEqual
          exact same (Subtype.ext authorsEqual.symm)
        apply ih _ restUnique queryInRest
        rw [getValue_observePure]
        simp [station_val_ne roster authorNe, initial]

/-- Every non-distinguished author appears exactly once. -/
noncomputable def rosterSchedule {Author : Type} [Fintype Author]
    [DecidableEq Author] (p : Author) : List (OtherAuthor p) :=
  (Finset.univ : Finset (OtherAuthor p)).toList

/-- Pure encoding for an explicit author schedule. -/
def encodeFrontierWithSchedule {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) : Vector :=
  ⟨⟨observeEntries roster fits frontier schedule []⟩⟩

/-- Permuting a duplicate-free schedule preserves every roster-coordinate
observation. -/
theorem observeEntries_getValue_perm {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    {left right : List (OtherAuthor p)} (permutation : left.Perm right)
    (leftUnique : left.Nodup) (query : OtherAuthor p) :
    VersionVector.getValue (roster.station query.1)
        (observeEntries roster fits frontier left []) =
      VersionVector.getValue (roster.station query.1)
        (observeEntries roster fits frontier right []) := by
  have rightUnique : right.Nodup := permutation.nodup_iff.mp leftUnique
  by_cases member : query ∈ left
  · have rightMember : query ∈ right := permutation.mem_iff.mp member
    rw [observeEntries_sets_member roster fits frontier left query []
      leftUnique member rfl]
    rw [observeEntries_sets_member roster fits frontier right query []
      rightUnique rightMember rfl]
  · have rightAbsent : query ∉ right := by
      rwa [← permutation.mem_iff]
    rw [observeEntries_preserves_absent roster fits frontier left query [] member]
    rw [observeEntries_preserves_absent roster fits frontier right query []
      rightAbsent]

/-- Every duplicate-free complete roster enumeration represents the same
frontier, independently of its order. -/
theorem encodeFrontierWithSchedule_represents {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) (unique : schedule.Nodup)
    (complete : ∀ q, q ∈ schedule) :
    RepresentsCrossFrontier roster frontier
      (encodeFrontierWithSchedule roster fits frontier schedule) := by
  intro query
  unfold encodeFrontierWithSchedule
  rw [observeEntries_sets_member roster fits frontier schedule query []
    unique (complete query) rfl]
  exact prefixValue_val fits (frontier query)

/-- Complete duplicate-free roster enumerations have identical semantic reads. -/
theorem completeSchedules_getValue_eq {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (left right : List (OtherAuthor p))
    (leftUnique : left.Nodup) (rightUnique : right.Nodup)
    (leftComplete : ∀ q, q ∈ left) (rightComplete : ∀ q, q ∈ right)
    (query : OtherAuthor p) :
    VersionVector.getValue (roster.station query.1)
        (encodeFrontierWithSchedule roster fits frontier left).counters.entries =
      VersionVector.getValue (roster.station query.1)
        (encodeFrontierWithSchedule roster fits frontier right).counters.entries := by
  apply UScalar.eq_of_val_eq
  rw [(encodeFrontierWithSchedule_represents roster fits frontier left
    leftUnique leftComplete) query]
  rw [(encodeFrontierWithSchedule_represents roster fits frontier right
    rightUnique rightComplete) query]

/-- The pure vector obtained by observing the complete fixed roster. -/
noncomputable def encodeFrontier {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) : Vector :=
  encodeFrontierWithSchedule roster fits frontier (rosterSchedule p)

/-- The same construction expressed only through extracted production roots. -/
noncomputable def generatedEncodeFrontier {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64)
    (frontier : CrossFrontier p m) : Result Vector := do
  let empty ← minerva.metis.version_vector.version_vector_new_extraction_root
  observeSchedule roster fits frontier (rosterSchedule p) empty

private theorem generated_new_eq :
    minerva.metis.version_vector.version_vector_new_extraction_root =
      ok (⟨⟨[]⟩⟩ : Vector) := by
  rfl

/-- The extracted `new` and `observe` pipeline returns the pure encoding. -/
theorem generatedEncodeFrontier_eq {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) :
    generatedEncodeFrontier roster p fits frontier =
      ok (encodeFrontier roster p fits frontier) := by
  unfold generatedEncodeFrontier encodeFrontier encodeFrontierWithSchedule
  rw [generated_new_eq]
  simp only [bind_tc_ok]
  exact observeSchedule_eq_pure roster fits frontier (rosterSchedule p) _

/-- The complete generated construction represents every frontier coordinate. -/
theorem encodeFrontier_represents {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) :
    RepresentsCrossFrontier roster frontier
      (encodeFrontier roster p fits frontier) := by
  unfold encodeFrontier
  exact encodeFrontierWithSchedule_represents roster fits frontier
    (rosterSchedule p) (Finset.nodup_toList _) (by simp [rosterSchedule])

private theorem observeSchedule_reachable {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) :
    ∀ {before after : Vector}, VersionVector.Wire.ConstructorReachable before →
      observeSchedule roster fits frontier schedule before = ok after →
      VersionVector.Wire.ConstructorReachable after := by
  induction schedule with
  | nil =>
      intro before after reachable run
      simp only [observeSchedule] at run
      cases run
      exact reachable
  | cons q rest ih =>
      intro before after reachable run
      simp only [observeSchedule] at run
      cases stepEq :
          minerva.metis.version_vector.version_vector_observe_extraction_root
            before (roster.station q.1) (prefixValue fits (frontier q)) with
      | fail error => rw [stepEq] at run; simp at run
      | div => rw [stepEq] at run; simp at run
      | ok next =>
          rw [stepEq] at run
          simp only [bind_tc_ok] at run
          exact ih (.observe reachable stepEq) run

/-- Every explicit observation schedule is reached by exact extracted
constructor steps. -/
theorem encodeFrontierWithSchedule_reachable {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) :
    VersionVector.Wire.ConstructorReachable
      (encodeFrontierWithSchedule roster fits frontier schedule) := by
  apply observeSchedule_reachable roster fits frontier schedule
    (.new generated_new_eq)
  exact observeSchedule_eq_pure roster fits frontier schedule _

/-- Every explicit observation schedule preserves canonical semantic storage. -/
theorem encodeFrontierWithSchedule_wellFormed {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (frontier : CrossFrontier p m)
    (schedule : List (OtherAuthor p)) :
    VersionVector.Wire.EncoderWellFormed
      (encodeFrontierWithSchedule roster fits frontier schedule) :=
  VersionVector.Wire.constructorReachable_wellFormed _
    (encodeFrontierWithSchedule_reachable roster fits frontier schedule)

/-- Every fixed-roster encoding is reached by exact extracted constructor
steps, independently of any Kairos event-history interpretation. -/
theorem encodeFrontier_reachable {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) :
    VersionVector.Wire.ConstructorReachable
      (encodeFrontier roster p fits frontier) := by
  unfold encodeFrontier
  exact encodeFrontierWithSchedule_reachable roster fits frontier
    (rosterSchedule p)

/-- Every fixed-roster encoding has positive, strictly ordered storage. -/
theorem encodeFrontier_wellFormed {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) :
    VersionVector.Wire.EncoderWellFormed
      (encodeFrontier roster p fits frontier) :=
  VersionVector.Wire.constructorReachable_wellFormed _
    (encodeFrontier_reachable roster p fits frontier)

/-- The generated production read returns the semantic threshold coordinate.
The representation premise is the explicit transfer seam. -/
theorem generated_get_decides_threshold {Author : Type}
    (roster : RosterEmbedding Author) {p : Author} {m : Nat}
    (encode : CrossFrontier p m → Vector)
    (represents : ∀ frontier,
      RepresentsCrossFrontier roster frontier (encode frontier))
    (frontier : CrossFrontier p m) (q : OtherAuthor p) (k : Fin m) :
    let counter := VersionVector.getValue (roster.station q.1)
      (encode frontier).counters.entries
    minerva.metis.version_vector.VersionVector.get
          (encode frontier) (roster.station q.1) = ok counter ∧
      (k.val < counter.val ↔ thresholdBefore frontier q k) := by
  dsimp
  constructor
  · exact VersionVector.get_eq_pure _ _
  · rw [represents frontier q]
    rfl

/-- Evidence returned by one complete generated frontier construction. -/
structure GeneratedFrontierResult {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) where
  vector : Vector
  run : generatedEncodeFrontier roster p fits frontier = ok vector
  reachable : VersionVector.Wire.ConstructorReachable vector
  wellFormed : VersionVector.Wire.EncoderWellFormed vector
  represents : RepresentsCrossFrontier roster frontier vector
  exactReads : ∀ q k,
    let counter := VersionVector.getValue (roster.station q.1)
      vector.counters.entries
    minerva.metis.version_vector.VersionVector.get vector
          (roster.station q.1) = ok counter ∧
      (k.val < counter.val ↔ thresholdBefore frontier q k)

/-- Construct the generated result and all semantic evidence in one value. -/
noncomputable def generatedFrontierResult {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    {m : Nat} (fits : m < 2 ^ 64) (frontier : CrossFrontier p m) :
    GeneratedFrontierResult roster p fits frontier where
  vector := encodeFrontier roster p fits frontier
  run := generatedEncodeFrontier_eq roster p fits frontier
  reachable := encodeFrontier_reachable roster p fits frontier
  wellFormed := encodeFrontier_wellFormed roster p fits frontier
  represents := encodeFrontier_represents roster p fits frontier
  exactReads := generated_get_decides_threshold roster
    (encodeFrontier roster p fits) (encodeFrontier_represents roster p fits)
    frontier

/-- A represented generated vector family instantiates the abstract
common-probe contract. -/
def exactProbeFamily {Author : Type} (roster : RosterEmbedding Author)
    (p : Author) (m : Nat) (encode : CrossFrontier p m → Vector)
    (represents : ∀ frontier,
      RepresentsCrossFrontier roster frontier (encode frontier)) :
    ExactProbeFamily p m Vector (OtherAuthor p × Fin m) where
  distinguishedLabel := encode
  probeView q k := (q, k)
  before probe vector :=
    ∃ counter,
      minerva.metis.version_vector.VersionVector.get vector
          (roster.station probe.1.1) = ok counter ∧
        probe.2.val < counter.val
  exact frontier q k := by
    let counter := VersionVector.getValue (roster.station q.1)
      (encode frontier).counters.entries
    have observed := generated_get_decides_threshold roster encode represents
      frontier q k
    change (∃ read,
      minerva.metis.version_vector.VersionVector.get (encode frontier)
          (roster.station q.1) = ok read ∧ k.val < read.val) ↔ _
    constructor
    · rintro ⟨read, readEq, holds⟩
      rw [observed.1] at readEq
      cases readEq
      exact observed.2.mp holds
    · intro holds
      exact ⟨counter, observed.1, observed.2.mpr holds⟩

/-- The extracted fixed-roster construction discharges the representation
premise of the common-probe theorem. -/
noncomputable def generatedExactProbeFamily {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    (m : Nat) (fits : m < 2 ^ 64) :
    ExactProbeFamily p m Vector (OtherAuthor p × Fin m) :=
  exactProbeFamily roster p m (encodeFrontier roster p fits)
    (encodeFrontier_represents roster p fits)

/-- Generated fixed-roster encodings are distinct for distinct frontiers. -/
theorem generated_frontier_injective {Author : Type} [Fintype Author]
    [DecidableEq Author] (roster : RosterEmbedding Author) (p : Author)
    (m : Nat) (fits : m < 2 ^ 64) :
    Function.Injective (encodeFrontier roster p fits) :=
  (generatedExactProbeFamily roster p m fits).distinguishedLabel_injective

/-- Exact generated frontier representations are injective. This conclusion
uses no claim that every abstract frontier is producer-reachable. -/
theorem encoded_frontier_injective {Author : Type}
    (roster : RosterEmbedding Author) (p : Author) (m : Nat)
    (encode : CrossFrontier p m → Vector)
    (represents : ∀ frontier,
      RepresentsCrossFrontier roster frontier (encode frontier)) :
    Function.Injective encode :=
  (exactProbeFamily roster p m encode represents).distinguishedLabel_injective

/-- info: 'VersionVector.CausalLabels.prefixValue_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.prefixValue_val

/-- info: 'VersionVector.CausalLabels.observeSchedule_eq_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.observeSchedule_eq_pure

/-- info: 'VersionVector.CausalLabels.generated_get_decides_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.generated_get_decides_threshold

/-- info: 'VersionVector.CausalLabels.encoded_frontier_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encoded_frontier_injective

/-- info: 'VersionVector.CausalLabels.generatedEncodeFrontier_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.generatedEncodeFrontier_eq

/-- info: 'VersionVector.CausalLabels.encodeFrontier_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encodeFrontier_represents

/-- info: 'VersionVector.CausalLabels.encodeFrontier_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encodeFrontier_reachable

/-- info: 'VersionVector.CausalLabels.generated_frontier_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.generated_frontier_injective

/-- info: 'VersionVector.CausalLabels.observeEntries_getValue_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.observeEntries_getValue_perm

/-- info: 'VersionVector.CausalLabels.encodeFrontierWithSchedule_represents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encodeFrontierWithSchedule_represents

/-- info: 'VersionVector.CausalLabels.completeSchedules_getValue_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.completeSchedules_getValue_eq

/-- info: 'VersionVector.CausalLabels.encodeFrontierWithSchedule_reachable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encodeFrontierWithSchedule_reachable

/-- info: 'VersionVector.CausalLabels.encodeFrontierWithSchedule_wellFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encodeFrontierWithSchedule_wellFormed

/-- info: 'VersionVector.CausalLabels.encodeFrontier_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.encodeFrontier_wellFormed

/-- info: 'VersionVector.CausalLabels.generatedFrontierResult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.CausalLabels.generatedFrontierResult

end CausalLabels

end VersionVector
