/-
Dependent fixed-identity composition for independent-prefix frontiers.

Each branch is one exact receipt run over a joint producer state. A receipt key
selects both the generated VersionVector observation and the remote HLC input;
the vector and clock histories therefore cannot describe different events.
-/
import Hlc.PackedTrace
import MinervaOrder.IndependentPrefixHistory
import VersionVector.CausalLabels

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Hlc.FrontierFamily

open MinervaOrder.CausalLabels
open VersionVector.CausalLabels

/-- The immutable identity of one common foreign probe. -/
abbrev ProbeKey {Author : Type} (p : Author) (m : Nat) :=
  OtherAuthor p × Fin m

/-- The fixed, author-major full-prefix receipt schedule for one frontier. -/
noncomputable def selectedProbeKeys {Author : Type} [Fintype Author]
    [DecidableEq Author] (p : Author) (m : Nat)
    (frontier : CrossFrontier p m) : List (ProbeKey p m) := by
  classical
  exact (rosterSchedule p).flatMap fun q =>
    (List.finRange m).filterMap fun k =>
      if thresholdBefore frontier q k then some (q, k) else none

/-- The schedule contains exactly the probes selected by the frontier. -/
theorem mem_selectedProbeKeys {Author : Type} [Fintype Author]
    [DecidableEq Author] (p : Author) (m : Nat)
    (frontier : CrossFrontier p m) (q : OtherAuthor p) (k : Fin m) :
    (q, k) ∈ selectedProbeKeys p m frontier ↔
      thresholdBefore frontier q k := by
  classical
  simp [selectedProbeKeys, rosterSchedule]

/-- The frontier selecting every foreign probe. -/
def maximumFrontier {Author : Type} (p : Author) (m : Nat) :
    CrossFrontier p m :=
  fun _ => Fin.last m

/-- The maximum frontier executes every probe in author-major order. -/
theorem selectedProbeKeys_maximum {Author : Type} [Fintype Author]
    [DecidableEq Author] (p : Author) (m : Nat) :
    selectedProbeKeys p m (maximumFrontier p m) =
      (rosterSchedule p).flatMap fun q =>
        (List.finRange m).map fun k => (q, k) := by
  classical
  simp [selectedProbeKeys, maximumFrontier, thresholdBefore]

/-- Generated foreign probe prefixes sharing one normalized packed seed. -/
structure CommonProbes {Author : Type} (p : Author) (m : Nat)
    (target : Std.U64) (seed : Hlc.PackedTrace.Seed target) where
  sends : OtherAuthor p →
    Hlc.PackedTrace.SendPrefix seed.admittedStep.position m

/-- The immutable remote position identified by a common probe key. -/
def CommonProbes.remote {Author : Type} {p : Author} {m : Nat}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) (key : ProbeKey p m) :
    Hlc.MachineCapacity.BelowReset target :=
  (common.sends key.1).positionAt key.2

/-- Common probe ranks are derived from their exact generated send traces. -/
theorem CommonProbes.rank_remote {Author : Type} {p : Author} {m : Nat}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) (key : ProbeKey p m) :
    Hlc.MachineCapacity.rank (common.remote key).pair =
      Hlc.MachineCapacity.rank seed.admittedStep.position.pair +
        key.2.val + 1 :=
  (common.sends key.1).rank_positionAt key.2

/-- Packed ranks of the remote probes in execution order. -/
def probeRanks {Author : Type} {p : Author} {m : Nat} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) (keys : List (ProbeKey p m)) :
    List Nat :=
  keys.map fun key => Hlc.MachineCapacity.rank (common.remote key).pair

/-- Generated maximum-frontier ranks are repeated translated prefixes. -/
theorem CommonProbes.probeRanks_maximum
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {p : Author} {m : Nat} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) :
    probeRanks common (selectedProbeKeys p m (maximumFrontier p m)) =
      (rosterSchedule p).flatMap fun _ =>
        Hlc.RankCapacity.translateRanks
          (Hlc.MachineCapacity.rank seed.admittedStep.position.pair)
          (Hlc.RankCapacity.prefixRanks m) := by
  classical
  rw [selectedProbeKeys_maximum]
  unfold probeRanks
  generalize rosterSchedule p = authors
  induction authors with
  | nil => rfl
  | cons author rest ih =>
      simp only [List.flatMap_cons, List.map_append]
      congr 1
      · simp only [Hlc.RankCapacity.translateRanks,
          Hlc.RankCapacity.prefixRanks]
        rw [← List.map_coe_finRange_eq_range]
        simp only [List.map_map, common.rank_remote]
        apply List.map_congr_left
        intro key _
        simp [Function.comp_def, Nat.add_assoc]

/-- Producer state indexed by the station whose local role owns it. -/
structure ProducerState {Author : Type} (roster : RosterEmbedding Author)
    (owner : Author) where
  vector : Vector
  clock : Option (Std.U64 × Std.U16)

/-- The producer state after its exact earlier authored-event prefix. -/
def prefixedState {Author : Type} (roster : RosterEmbedding Author)
    (owner : Author) {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target} {earlierCount : Nat}
    (earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount) :
    ProducerState roster owner where
  vector := ⟨⟨[]⟩⟩
  clock := some earlier.final.pair

/-- The source counter carried by a one-based probe. -/
def probeCounter {Author : Type} {p : Author} {m : Nat}
    (fits : m < 2 ^ 64) (key : ProbeKey p m) : VersionVector.Value :=
  prefixValue fits ⟨key.2.val + 1, by omega⟩

/-- One successful receipt. The same common key drives both state components. -/
structure ReceiveStep {Author : Type} {p owner : Author} {m : Nat}
    (roster : RosterEmbedding Author) (fits : m < 2 ^ 64)
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed)
    (before : ProducerState roster owner)
    (key : ProbeKey p m) where
  vectorAfter : Vector
  vectorStep :
    minerva.metis.version_vector.version_vector_observe_extraction_root
        before.vector (roster.station key.1.1) (probeCounter fits key) =
      ok vectorAfter
  current : Hlc.MachineCapacity.BelowReset target
  currentEq : before.clock = some current.pair
  clockStep : Hlc.PackedTrace.AdmittedStep target (some current.pair)
  remoteEq : clockStep.remote = some (common.remote key).pair
  readingLow : clockStep.reading.val ≤
    max current.pair.1.val (common.remote key).pair.1.val

/-- The post-state determined by a successful receipt. -/
def ReceiveStep.after {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed}
    {before : ProducerState roster owner}
    {key : ProbeKey p m}
    (step : ReceiveStep roster fits common before key) :
    ProducerState roster owner where
  vector := step.vectorAfter
  clock := some step.clockStep.position.pair

/-- The generated low-reading fold derives the packed rank law. -/
theorem ReceiveStep.rankStep {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed}
    {before : ProducerState roster owner} {key : ProbeKey p m}
    (step : ReceiveStep roster fits common before key) :
    Hlc.MachineCapacity.rank step.clockStep.position.pair =
      Hlc.RankCapacity.receiveStep
        (Hlc.MachineCapacity.rank step.current.pair)
        (Hlc.MachineCapacity.rank (common.remote key).pair) := by
  exact step.clockStep.rank_eq_receiveStep_of_low
    step.current.toCommitted (common.remote key).toCommitted
    step.remoteEq step.readingLow

/-- A state-indexed execution of the exact listed receipt keys. -/
inductive JointRun {Author : Type} {p owner : Author} {m : Nat}
    (roster : RosterEmbedding Author) (fits : m < 2 ^ 64)
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) :
    ProducerState roster owner → List (ProbeKey p m) →
      ProducerState roster owner → Type
  | nil (state : ProducerState roster owner) :
      JointRun roster fits common state [] state
  | cons {before after : ProducerState roster owner}
      {key : ProbeKey p m} {keys : List (ProbeKey p m)}
      (step : ReceiveStep roster fits common before key)
      (rest : JointRun roster fits common step.after keys after) :
      JointRun roster fits common before (key :: keys) after

/-- Exact generated vector reachability projects from a joint receipt run. -/
theorem JointRun.vectorReachable {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed}
    {before after : ProducerState roster owner}
    {keys : List (ProbeKey p m)}
    (run : JointRun roster fits common before keys after)
    (reachable : VersionVector.Wire.ConstructorReachable before.vector) :
    VersionVector.Wire.ConstructorReachable after.vector := by
  induction run with
  | nil => exact reachable
  | cons step rest ih =>
      exact ih (.observe reachable step.vectorStep)

/-- Exact generated fold reachability projects from the same receipt run. -/
theorem JointRun.clockReachable {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed}
    {before after : ProducerState roster owner}
    {keys : List (ProbeKey p m)}
    (run : JointRun roster fits common before keys after)
    (reachable : Hlc.SequentialTrace.Reachable before.clock) :
    Hlc.SequentialTrace.Reachable after.clock := by
  induction run with
  | nil => exact reachable
  | cons step rest ih =>
      apply ih
      rw [step.currentEq] at reachable
      change Hlc.SequentialTrace.Reachable
        (some step.clockStep.position.pair)
      rw [← step.clockStep.after_eq_position]
      exact Hlc.SequentialTrace.Reachable.next reachable
        step.clockStep.reading step.clockStep.remote
        step.clockStep.advance step.clockStep.folded

/-- A joint run over a committed seed follows the packed receive recurrence. -/
theorem JointRun.rank_eq_receiveMany
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed}
    {before after : ProducerState roster owner}
    {keys : List (ProbeKey p m)}
    (run : JointRun roster fits common before keys after)
    {initial final : Std.U64 × Std.U16}
    (before_eq : before.clock = some initial)
    (after_eq : after.clock = some final) :
    Hlc.MachineCapacity.rank final =
      Hlc.RankCapacity.receiveMany
        (Hlc.MachineCapacity.rank initial) (probeRanks common keys) := by
  induction run generalizing initial final with
  | nil =>
      have equal : initial = final :=
        Option.some.inj (before_eq.symm.trans after_eq)
      simp [probeRanks, Hlc.RankCapacity.receiveMany, equal]
  | cons step rest ih =>
      have currentEq : initial = step.current.pair :=
        Option.some.inj (before_eq.symm.trans step.currentEq)
      subst initial
      have first := step.rankStep
      have suffix := ih (before_eq := rfl) (after_eq := after_eq)
      simpa [probeRanks, Hlc.RankCapacity.receiveMany, first] using suffix

/-- One frontier's exact full-prefix receipts and final pre-mint state. -/
structure Branch {Author : Type} [Fintype Author] [DecidableEq Author]
    (roster : RosterEmbedding Author) (p : Author) {m : Nat}
    (fits : m < 2 ^ 64) {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) {earlierCount : Nat}
    (earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount)
    (frontier : CrossFrontier p m) where
  beforeFinal : ProducerState roster p
  clockPosition : Hlc.MachineCapacity.BelowReset target
  receipts : JointRun roster fits common (prefixedState roster p earlier)
    (selectedProbeKeys p m frontier) beforeFinal
  clockEq : beforeFinal.clock = some clockPosition.pair
  represents : RepresentsCrossFrontier roster frontier beforeFinal.vector

/-- A branch's typed rank bound implies final-reading headroom. -/
theorem Branch.priorBefore {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier) :
    Hlc.BelowReading branch.beforeFinal.clock target := by
  rw [branch.clockEq]
  exact branch.clockPosition.physical_lt

/-- The full source-packed identity minted after this branch's receipts. -/
def Branch.stamp {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier)
    (kairotic : Std.U16) : Result Std.U128 :=
  minerva.kairos.clock.clock_mint_fold_extraction_root
    branch.beforeFinal.clock target (roster.station p) kairotic

/-- The branch endpoint is reached by exact generated vector operations. -/
theorem Branch.vectorReachable {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier) :
    VersionVector.Wire.ConstructorReachable branch.beforeFinal.vector := by
  exact branch.receipts.vectorReachable (.new rfl)

/-- The branch endpoint is reached by the generated HLC fold on the same calls. -/
theorem Branch.clockReachable {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier) :
    Hlc.SequentialTrace.Reachable branch.beforeFinal.clock := by
  apply branch.receipts.clockReachable
  exact earlier.reachable (by
    rw [← seed.admittedStep.after_eq_position]
    exact Hlc.SequentialTrace.Reachable.next .empty
      seed.admittedStep.reading seed.admittedStep.remote
      seed.admittedStep.advance seed.admittedStep.folded)

/-- The branch's final rank is the exact fold of its selected remote ranks. -/
theorem Branch.rank_eq_receiveMany {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier) :
    Hlc.MachineCapacity.rank branch.clockPosition.pair =
      Hlc.RankCapacity.receiveMany
        (Hlc.MachineCapacity.rank earlier.final.pair)
    (probeRanks common (selectedProbeKeys p m frontier)) := by
  exact branch.receipts.rank_eq_receiveMany rfl branch.clockEq

/-- The generated maximum branch attains the general full-prefix demand. -/
theorem Branch.rank_eq_base_add_fullDemand_maximum
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    (branch : Branch roster p fits common earlier (maximumFrontier p m))
    (probes_pos : 0 < m)
    (foreign_pos : 0 < Fintype.card (OtherAuthor p)) :
    Hlc.MachineCapacity.rank branch.clockPosition.pair =
      Hlc.MachineCapacity.rank seed.admittedStep.position.pair +
        Hlc.RankCapacity.fullDemand
          (Fintype.card (OtherAuthor p)) m earlierCount := by
  let base := Hlc.MachineCapacity.rank seed.admittedStep.position.pair
  let authors := rosterSchedule p
  have translated :
      authors.flatMap (fun _ =>
        Hlc.RankCapacity.translateRanks base
          (Hlc.RankCapacity.prefixRanks m)) =
      Hlc.RankCapacity.translateRanks base
        (authors.flatMap fun _ => Hlc.RankCapacity.prefixRanks m) := by
    induction authors with
    | nil => rfl
    | cons author rest ih =>
        simp only [List.flatMap_cons, Hlc.RankCapacity.translateRanks,
          List.map_append] at ih ⊢
        rw [ih]
  rw [branch.rank_eq_receiveMany, common.probeRanks_maximum]
  have authors_length : authors.length = Fintype.card (OtherAuthor p) := by
    simp [authors, rosterSchedule]
  calc
    _ = Hlc.RankCapacity.receiveMany (base + earlierCount)
        (Hlc.RankCapacity.translateRanks base
          (authors.flatMap fun _ => Hlc.RankCapacity.prefixRanks m)) := by
      rw [earlier.rank_final]
      exact congrArg
        (Hlc.RankCapacity.receiveMany (base + earlierCount)) translated
    _ = base + Hlc.RankCapacity.receiveMany earlierCount
        (authors.flatMap fun _ => Hlc.RankCapacity.prefixRanks m) := by
      exact Hlc.RankCapacity.receiveMany_translateRanks base earlierCount
          (authors.flatMap fun _ => Hlc.RankCapacity.prefixRanks m)
    _ = base + Hlc.RankCapacity.receiveAuthors
        earlierCount m authors.length := by
      rw [Hlc.RankCapacity.receiveMany_authorPrefixes]
    _ = base + Hlc.RankCapacity.fullDemand
        (Fintype.card (OtherAuthor p)) m earlierCount := by
      rw [authors_length]
      rw [Hlc.RankCapacity.receiveAuthors_eq_fullDemand_of_pos
        earlierCount m (Fintype.card (OtherAuthor p))
        probes_pos foreign_pos]

/-- The branch's generated dependency reads recover its causal thresholds. -/
theorem Branch.exactHistory {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier)
    (q : OtherAuthor p) (k : Fin m) :
    let counter := VersionVector.getValue (roster.station q.1)
      branch.beforeFinal.vector.counters.entries
    minerva.metis.version_vector.VersionVector.get
          branch.beforeFinal.vector (roster.station q.1) = ok counter ∧
      (k.val < counter.val ↔
        (IndependentPrefixHistory.ofFrontier frontier).causalLt
          (.probe q k) .distinguished) := by
  dsimp
  constructor
  · exact VersionVector.get_eq_pure _ _
  · rw [branch.represents q]
    exact (IndependentPrefixHistory.probe_lt_distinguished_iff
      (IndependentPrefixHistory.ofFrontier frontier) q k).symm

/-- The branch stamp is canonical at the common final reading. -/
theorem Branch.stamp_eq_packed {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : CrossFrontier p m}
    (branch : Branch roster p fits common earlier frontier)
    (kairotic : Std.U16) :
    branch.stamp kairotic =
      minerva.kairos.stamp.Kairos.new
        minerva.U16.Insts.MinervaKairosStampToU16
        target 0#u16 (roster.station p) kairotic :=
  Hlc.mint_eq_packed branch.beforeFinal.clock target
    (roster.station p) kairotic branch.priorBefore

/-- Every frontier is realized from one common probe table by a joint run. -/
structure Family {Author : Type} [Fintype Author] [DecidableEq Author]
    (roster : RosterEmbedding Author) (p : Author) (m : Nat)
    (fits : m < 2 ^ 64) {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    (common : CommonProbes p m target seed) (earlierCount : Nat)
    (earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount) where
  branch : ∀ frontier : CrossFrontier p m,
    Branch roster p fits common earlier frontier

/-- All distinguished branches mint one identical complete packed identity. -/
theorem Family.stamp_invariant {Author : Type} [Fintype Author]
    [DecidableEq Author] {roster : RosterEmbedding Author} {p : Author}
    {m : Nat} {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : CommonProbes p m target seed} {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    (family : Family roster p m fits common earlierCount earlier)
    (kairotic : Std.U16)
    (left right : CrossFrontier p m) :
    (family.branch left).stamp kairotic =
      (family.branch right).stamp kairotic := by
  rw [(family.branch left).stamp_eq_packed kairotic]
  rw [(family.branch right).stamp_eq_packed kairotic]

/-! This composition adds no axioms beyond its imported proof layers. -/

/-- info: 'Hlc.FrontierFamily.mem_selectedProbeKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mem_selectedProbeKeys

/-- info: 'Hlc.FrontierFamily.selectedProbeKeys_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms selectedProbeKeys_maximum

/-- info: 'Hlc.FrontierFamily.CommonProbes.rank_remote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CommonProbes.rank_remote

/-- info: 'Hlc.FrontierFamily.CommonProbes.probeRanks_maximum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CommonProbes.probeRanks_maximum

/-- info: 'Hlc.FrontierFamily.ReceiveStep.rankStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ReceiveStep.rankStep

/-- info: 'Hlc.FrontierFamily.JointRun.vectorReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JointRun.vectorReachable

/-- info: 'Hlc.FrontierFamily.JointRun.clockReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JointRun.clockReachable

/-- info: 'Hlc.FrontierFamily.JointRun.rank_eq_receiveMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JointRun.rank_eq_receiveMany

/-- info: 'Hlc.FrontierFamily.Branch.priorBefore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Branch.priorBefore

/-- info: 'Hlc.FrontierFamily.Branch.exactHistory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Branch.exactHistory

/-- info: 'Hlc.FrontierFamily.Branch.vectorReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Branch.vectorReachable

/-- info: 'Hlc.FrontierFamily.Branch.clockReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Branch.clockReachable

/-- info: 'Hlc.FrontierFamily.Branch.rank_eq_receiveMany' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Branch.rank_eq_receiveMany

/-- info: 'Hlc.FrontierFamily.Branch.rank_eq_base_add_fullDemand_maximum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Branch.rank_eq_base_add_fullDemand_maximum

/-- info: 'Hlc.FrontierFamily.Branch.stamp_eq_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Branch.stamp_eq_packed

/-- info: 'Hlc.FrontierFamily.Family.stamp_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Family.stamp_invariant

end Hlc.FrontierFamily
