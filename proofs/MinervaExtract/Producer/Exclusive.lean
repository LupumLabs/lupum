/- Exclusive-owned first-attempt refinement over the atomic boundary.

   The modeled environment is diagnostic-quiet: the metric words carry only
   the call's own writes, which each attempt records exactly, and the
   windows carry the environment's primary-word writes inside each
   load-to-comparison span. The load-bearing rely therefore covers the
   whole owned atomic carrier: a write-free window for the packed state
   word, and no foreign write to the skew or attempt maxima. By-value
   syntax, field privacy, and ordering strength never substitute for it.
   Under the rely the retry branch is unreachable, and the composition
   derives every transition and endpoint through that universal theorem
   from per-occurrence exclusive conformance bridges, each conditional on
   its own opaque return; no alignment premise survives, and the mint's
   denotational stamp agreement is derived from its bridge packing.
   Premises bind single occurrences and never quantify one clock over
   readings or snapshots. Discharge of the bridges is the recorded
   exclusive-window ledger assumption; deriving them from safe Rust
   ownership is assumed, never proved. A shared-diagnostics
   generalization with monotone foreign metric interference belongs to a
   shared-caller lane and is deliberately not modeled here. -/
import Producer.Frontier

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Producer.Atomic

/-- Environment writes to the primary word inside one attempt's
load-to-comparison window, in commit order. The diagnostic words are quiet
by construction: `Attempt.metricsRecorded` fixes them to the call's own
writes, so foreign `fetch_max` traffic is outside this model. -/
abbrev Window := List Position

/-- The primary value at the comparison point under one window. -/
def observedUnder (loaded : Position) : Window → Position
  | [] => loaded
  | written :: rest => observedUnder written rest

/-- Total rank for the abstract primary state, with initialization as bottom. -/
def positionRank : Position → Nat
  | none => 0
  | some position => Hlc.MachineCapacity.rank position + 1

/-- Every write in the window strictly advances the abstract primary rank. -/
inductive RankIncreasingWindow : Position → Window → Prop
  | nil (loaded : Position) : RankIncreasingWindow loaded []
  | cons {loaded written : Position} {rest : Window}
      (strict : positionRank loaded < positionRank written)
      (tail : RankIncreasingWindow written rest) :
      RankIncreasingWindow loaded (written :: rest)

/-- Every primary write in the window remains below one reading. -/
def WindowBelowReading (reading : Std.U64) (window : Window) : Prop :=
  ∀ position ∈ window, Hlc.BelowReading position reading

/-- Every primary window in a run remains below one reading. -/
def WindowsBelowReading (reading : Std.U64) (windows : List Window) : Prop :=
  ∀ window ∈ windows, WindowBelowReading reading window

/-- The primary half of the carrier rely: the window holds no environment
write. The diagnostic half is structural in the windowed relation. -/
abbrev StablePrimary (window : Window) : Prop := window = []

/-- The closed-world carrier premise over the diagnostic-quiet environment:
every primary window is write-free. -/
def ExclusiveWindows (windows : List Window) : Prop :=
  ∀ window ∈ windows, StablePrimary window

/-- A rank-increasing window cannot restore its loaded value. -/
theorem RankIncreasingWindow.rank_le_observed {loaded : Position}
    {window : Window} (increasing : RankIncreasingWindow loaded window) :
    positionRank loaded ≤ positionRank (observedUnder loaded window) := by
  induction increasing with
  | nil => rfl
  | cons strict tail ih =>
      exact Nat.le_trans (Nat.le_of_lt strict) ih

/-- Every nonempty rank-increasing window strictly advances its observation. -/
theorem RankIncreasingWindow.rank_lt_observed {loaded : Position}
    {window : Window} (increasing : RankIncreasingWindow loaded window)
    (written : window ≠ []) :
    positionRank loaded < positionRank (observedUnder loaded window) := by
  cases increasing with
  | nil => exact absurd rfl written
  | cons strict tail =>
      exact Nat.lt_of_lt_of_le strict tail.rank_le_observed

/-- Under strict rank growth, comparison agreement is exactly window silence. -/
theorem RankIncreasingWindow.observed_eq_iff_stable {loaded : Position}
    {window : Window} (increasing : RankIncreasingWindow loaded window) :
    observedUnder loaded window = loaded ↔ StablePrimary window := by
  constructor
  · intro observed
    by_contra written
    have growth := increasing.rank_lt_observed written
    rw [observed] at growth
    exact (Nat.lt_irrefl _ growth)
  · intro stable
    rw [stable]
    rfl

/-- A bounded window leaves the comparison observation below the reading. -/
theorem observedUnder_belowReading {loaded : Position} {reading : Std.U64}
    {window : Window} (loadedBelow : Hlc.BelowReading loaded reading)
    (bounded : WindowBelowReading reading window) :
    Hlc.BelowReading (observedUnder loaded window) reading := by
  induction window generalizing loaded with
  | nil => exact loadedBelow
  | cons written rest ih =>
      apply ih
      · exact bounded written (by simp)
      · intro position member
        exact bounded position (by simp [member])

/-- Observing the expected value forces the strong comparison to succeed. -/
theorem StrongCas.won_of_expected {expected desired observed : Position}
    {won : Bool} {after : Position}
    (cas : StrongCas expected desired observed won after)
    (same : observed = expected) : won = true := by
  cases cas with
  | success _ => rfl
  | failure different => exact absurd same different

/-- A failed strong comparison leaves the observed primary state in place. -/
theorem StrongCas.unchanged_of_failure
    {expected desired observed : Position} {won : Bool} {after : Position}
    (cas : StrongCas expected desired observed won after)
    (failure : won = false) : after = observed := by
  cases cas <;> simp_all

/-- A successful strong comparison certifies silence in a strict-rank window. -/
theorem StrongCas.stable_of_rankIncreasing
    {expected desired observed : Position} {won : Bool} {after : Position}
    {window : Window}
    (cas : StrongCas expected desired observed won after)
    (scheduled : observed = observedUnder expected window)
    (increasing : RankIncreasingWindow expected window)
    (success : won = true) : StablePrimary window := by
  have same : observed = expected := by
    cases cas with
    | success equal => exact equal
    | failure different => simp at success
  apply increasing.observed_eq_iff_stable.mp
  exact scheduled.symm.trans same

/-- The unique snapshot committed by an attempt that wins at `number`. -/
def committedSnapshot (before : Snapshot)
    (advance : minerva.kairos.clock.fold.Advance) (number : Std.U32) :
    Snapshot where
  position := desired advance
  metrics := {
    maxForwardSkew :=
      recordU64 before.metrics.maxForwardSkew advance.forward_skew
    maxBackwardSkew :=
      recordU64 before.metrics.maxBackwardSkew advance.backward_skew
    peakAttempts := recordU32 before.metrics.peakAttempts number
  }

private theorem Snapshot.ext' {left right : Snapshot}
    (positions : left.position = right.position)
    (metrics : left.metrics = right.metrics) : left = right := by
  cases left
  cases right
  cases positions
  cases metrics
  rfl

/-- A winning attempt commits the unique post-snapshot. -/
theorem Attempt.committed_eq {before after : Snapshot} {reading : Std.U64}
    {remote : Position} {number : Std.U32}
    (attempt : Attempt before after reading remote number)
    (won : attempt.won = true) :
    after = committedSnapshot before attempt.advance number :=
  Snapshot.ext' (attempt.cas.committed won)
    (by simp [attempt.metricsRecorded, won, committedSnapshot])

/-- The uncontended winning attempt determined by one successful fold. -/
def commitAttempt {before : Snapshot} {reading : Std.U64} {remote : Position}
    {advance : minerva.kairos.clock.fold.Advance} (number : Std.U32)
    (folded : minerva.kairos.clock.fold.advance before.position reading
      remote = ok advance) :
    Attempt before (committedSnapshot before advance number) reading remote
      number where
  advance := advance
  folded := folded
  observed := before.position
  won := true
  cas := StrongCas.success rfl
  metricsRecorded := by simp [committedSnapshot]

/-- One successful fold realizes the one-attempt kernel trace to the unique
post-snapshot. -/
theorem commitTrace {before : Snapshot} {reading : Std.U64}
    {remote : Position} {advance : minerva.kairos.clock.fold.Advance}
    (number : Std.U32)
    (folded : minerva.kairos.clock.fold.advance before.position reading
      remote = ok advance) :
    Trace reading remote before number (committedSnapshot before advance
      number) (advance.physical, advance.logical) :=
  Trace.commit (commitAttempt number folded) rfl

/-- Finite normal-return runs with one explicit interference window per
attempt. The kernel `Trace` erases the windows; the windowed run makes the
environment's writes part of the statement. -/
inductive WindowedTrace (reading : Std.U64) (remote : Position) :
    Snapshot → Std.U32 → List Window → Snapshot → (Std.U64 × Std.U16) → Prop
  | commit {before after : Snapshot} {number : Std.U32} {window : Window}
      (attempt : Attempt before after reading remote number)
      (scheduled : attempt.observed = observedUnder before.position window)
      (won : attempt.won = true) :
      WindowedTrace reading remote before number [window] after
        (attempt.advance.physical, attempt.advance.logical)
  | retry {before middle final : Snapshot} {number : Std.U32}
      {window : Window} {windows : List Window}
      {output : Std.U64 × Std.U16}
      (attempt : Attempt before middle reading remote number)
      (scheduled : attempt.observed = observedUnder before.position window)
      (lost : attempt.won = false)
      (rest : WindowedTrace reading remote middle (nextAttempt number)
        windows final output) :
      WindowedTrace reading remote before number (window :: windows) final
        output

/-- Window erasure recovers the kernel relation. -/
theorem WindowedTrace.trace {reading : Std.U64} {remote : Position}
    {before after : Snapshot} {number : Std.U32} {windows : List Window}
    {output : Std.U64 × Std.U16}
    (run : WindowedTrace reading remote before number windows after output) :
    Trace reading remote before number after output := by
  induction run with
  | commit attempt _ won => exact Trace.commit attempt won
  | retry attempt _ lost _ ih => exact Trace.retry attempt lost ih

/-- Bounded interference cannot change a dominating fold's committed endpoint. -/
theorem WindowedTrace.absorbsBelowReading {reading : Std.U64}
    {remote : Position} {before after : Snapshot} {number : Std.U32}
    {windows : List Window} {output : Std.U64 × Std.U16}
    (run : WindowedTrace reading remote before number windows after output)
    (beforeBelow : Hlc.BelowReading before.position reading)
    (remoteBelow : Hlc.BelowReading remote reading)
    (bounded : WindowsBelowReading reading windows) :
    output = (reading, 0#u16) ∧ after.position = some (reading, 0#u16) := by
  induction run with
  | commit attempt scheduled won =>
      let fresh : Hlc.SequentialTrace.FreshStep _ := {
        reading := reading
        remote := remote
        priorBefore := beforeBelow
        remoteBefore := remoteBelow
      }
      have normalized :
          attempt.advance = Hlc.SequentialTrace.normalizedAdvance reading := by
        exact Result.ok.inj
          (attempt.folded.symm.trans fresh.fold_eq_normalized)
      constructor
      · simp [normalized, Hlc.SequentialTrace.normalizedAdvance]
      · simpa [desired, normalized, Hlc.SequentialTrace.normalizedAdvance]
          using attempt.cas.committed won
  | retry attempt scheduled lost rest ih =>
      rename_i current middle final currentNumber currentWindow restWindows result
      have windowBounded : WindowBelowReading reading currentWindow :=
        bounded currentWindow (by simp)
      have observedBelow :
          Hlc.BelowReading
            (observedUnder current.position currentWindow) reading :=
        observedUnder_belowReading beforeBelow windowBounded
      have middleObserved : middle.position = attempt.observed :=
        attempt.cas.unchanged_of_failure lost
      have middleBelow : Hlc.BelowReading middle.position reading := by
        rw [middleObserved, scheduled]
        exact observedBelow
      have restBounded : WindowsBelowReading reading restWindows := by
        intro nextWindow member
        exact bounded nextWindow (by simp [member])
      exact ih middleBelow restBounded

/-- One successful fold realizes the write-free one-window run: the
stable branch of the windowed relation is inhabited wherever the generated
fold succeeds. -/
theorem commitWindowedTrace {before : Snapshot} {reading : Std.U64}
    {remote : Position} {advance : minerva.kairos.clock.fold.Advance}
    (number : Std.U32)
    (folded : minerva.kairos.clock.fold.advance before.position reading
      remote = ok advance) :
    WindowedTrace reading remote before number [[]] (committedSnapshot
      before advance number) (advance.physical, advance.logical) ∧
      ExclusiveWindows [[]] := by
  constructor
  · exact WindowedTrace.commit (commitAttempt number folded) rfl rfl
  · intro window mem
    simp only [List.mem_singleton] at mem
    exact mem

/-- Under the carrier rely, with the diagnostic-quiet environment
structural and the first primary window write-free, every admissible run is
the one-attempt run: no retry, the exact generated fold commit, and the
unique post-snapshot. This is the universal strengthening of the
constructive `firstAttemptSuccess` witness. The exact-metrics conjunct
spends the diagnostic half of the rely; the position and output conjuncts
spend only the primary half. -/
theorem WindowedTrace.spec_of_stablePrimary {reading : Std.U64}
    {remote : Position} {before after : Snapshot} {number : Std.U32}
    {window : Window} {windows : List Window} {output : Std.U64 × Std.U16}
    (run : WindowedTrace reading remote before number (window :: windows)
      after output)
    (stable : StablePrimary window) :
    ∃ advance,
      minerva.kairos.clock.fold.advance before.position reading remote =
          ok advance ∧
        windows = [] ∧
        output = (advance.physical, advance.logical) ∧
        after = committedSnapshot before advance number := by
  cases run with
  | commit attempt scheduled won =>
      exact ⟨attempt.advance, attempt.folded, rfl, rfl,
        attempt.committed_eq won⟩
  | retry attempt scheduled lost rest =>
      have same : attempt.observed = before.position := by
        rw [scheduled, stable]
        rfl
      have won := attempt.cas.won_of_expected same
      rw [lost] at won
      exact absurd won (by simp)

/-- The exclusive corollary: an interference-free run is the one-attempt run. -/
theorem WindowedTrace.spec_of_exclusive {reading : Std.U64}
    {remote : Position} {before after : Snapshot} {number : Std.U32}
    {windows : List Window} {output : Std.U64 × Std.U16}
    (run : WindowedTrace reading remote before number windows after output)
    (exclusive : ExclusiveWindows windows) :
    ∃ advance,
      minerva.kairos.clock.fold.advance before.position reading remote =
          ok advance ∧
        output = (advance.physical, advance.logical) ∧
        after = committedSnapshot before advance number := by
  cases run with
  | commit attempt scheduled won =>
      exact ⟨attempt.advance, attempt.folded, rfl, attempt.committed_eq won⟩
  | retry attempt scheduled lost rest =>
      have stable : StablePrimary _ := exclusive _ List.mem_cons_self
      have same : attempt.observed = before.position := by
        rw [scheduled, stable]
        rfl
      have won := attempt.cas.won_of_expected same
      rw [lost] at won
      exact absurd won (by simp)

/-- The diagnostic component frames the commit: stable runs from equal
positions commit equal outputs, independently of their metric components. -/
theorem WindowedTrace.output_agrees_of_stablePrimary {reading : Std.U64}
    {remote : Position} {left right leftAfter rightAfter : Snapshot}
    {leftNumber rightNumber : Std.U32} {leftWindow rightWindow : Window}
    {leftRest rightRest : List Window}
    {leftOutput rightOutput : Std.U64 × Std.U16}
    (leftRun : WindowedTrace reading remote left leftNumber
      (leftWindow :: leftRest) leftAfter leftOutput)
    (rightRun : WindowedTrace reading remote right rightNumber
      (rightWindow :: rightRest) rightAfter rightOutput)
    (positions : left.position = right.position)
    (leftStable : StablePrimary leftWindow)
    (rightStable : StablePrimary rightWindow) :
    leftOutput = rightOutput := by
  rcases leftRun.spec_of_stablePrimary leftStable with
    ⟨leftAdvance, leftFolded, -, leftOutputEq, -⟩
  rcases rightRun.spec_of_stablePrimary rightStable with
    ⟨rightAdvance, rightFolded, -, rightOutputEq, -⟩
  rw [positions] at leftFolded
  have same := leftFolded.symm.trans rightFolded
  simp only [Result.ok.injEq] at same
  rw [leftOutputEq, rightOutputEq, same]

/-! ### The rely is load-bearing

Value agreement at the comparison point is strictly weaker than the rely,
and without the rely the failure branch is genuinely reachable. -/

/-- A write pair can restore the loaded value: the ABA schedule. -/
theorem observed_restored_without_stablePrimary :
    ∃ (loaded : Position) (window : Window),
      observedUnder loaded window = loaded ∧ ¬ StablePrimary window := by
  refine ⟨none, [some (1#u64, 0#u16), none], ?_, ?_⟩
  · rfl
  · simp

private def restingMetrics : Metrics where
  maxForwardSkew := 0#u64
  maxBackwardSkew := 0#u64
  peakAttempts := 0#u32

private def contendedStart : Snapshot where
  position := none
  metrics := restingMetrics

private def interferedWord : Position := some (0#u64, 0#u16)

private theorem interfered_below : Hlc.BelowReading interferedWord 1#u64 := by
  show (0#u64).val < (1#u64).val
  decide

private def contendedFresh :
    Hlc.SequentialTrace.FreshStep contendedStart.position where
  reading := 1#u64
  remote := none
  priorBefore := True.intro
  remoteBefore := True.intro

private def middleMetrics : Metrics where
  maxForwardSkew := recordU64 contendedStart.metrics.maxForwardSkew
    (Hlc.SequentialTrace.normalizedAdvance 1#u64).forward_skew
  maxBackwardSkew := recordU64 contendedStart.metrics.maxBackwardSkew
    (Hlc.SequentialTrace.normalizedAdvance 1#u64).backward_skew
  peakAttempts := contendedStart.metrics.peakAttempts

private def contendedMiddle : Snapshot where
  position := interferedWord
  metrics := middleMetrics

private def losingAttempt :
    Attempt contendedStart contendedMiddle 1#u64 none 1#u32 where
  advance := Hlc.SequentialTrace.normalizedAdvance 1#u64
  folded := contendedFresh.fold_eq_normalized
  observed := interferedWord
  won := false
  cas := StrongCas.failure (by simp [interferedWord, contendedStart])
  metricsRecorded := by simp [contendedMiddle, middleMetrics]

private def recoveryFresh :
    Hlc.SequentialTrace.FreshStep contendedMiddle.position where
  reading := 1#u64
  remote := none
  priorBefore := interfered_below
  remoteBefore := True.intro

private def winningAttempt :
    Attempt contendedMiddle
      (committedSnapshot contendedMiddle
        (Hlc.SequentialTrace.normalizedAdvance 1#u64) (nextAttempt 1#u32))
      1#u64 none (nextAttempt 1#u32) where
  advance := Hlc.SequentialTrace.normalizedAdvance 1#u64
  folded := recoveryFresh.fold_eq_normalized
  observed := contendedMiddle.position
  won := true
  cas := StrongCas.success rfl
  metricsRecorded := by simp [committedSnapshot]

private def contendedRetryRun :
    WindowedTrace 1#u64 none contendedStart 1#u32
      [[interferedWord], []]
      (committedSnapshot contendedMiddle
        (Hlc.SequentialTrace.normalizedAdvance 1#u64) (nextAttempt 1#u32))
      (1#u64, 0#u16) :=
  WindowedTrace.retry losingAttempt rfl rfl
    (WindowedTrace.commit winningAttempt rfl rfl)

/-- One environment write in the first window forces a reachable retry. -/
theorem retry_reachable_without_stablePrimary :
    ∃ (window : Window) (rest : List Window) (after : Snapshot)
      (output : Std.U64 × Std.U16),
      WindowedTrace 1#u64 none contendedStart 1#u32 (window :: rest) after
          output ∧
        ¬ StablePrimary window ∧ rest ≠ [] := by
  refine ⟨[interferedWord], [[]], _, _, contendedRetryRun, ?_, ?_⟩
  · simp
  · simp

/-- A reachable retry still commits the normalized endpoint under bounded writes. -/
theorem bounded_retry_reachable_and_absorbed :
    ∃ (windows : List Window) (after : Snapshot),
      windows ≠ [[]] ∧
      WindowedTrace 1#u64 none contendedStart 1#u32 windows after
        (1#u64, 0#u16) ∧
      WindowsBelowReading 1#u64 windows ∧
      after.position = some (1#u64, 0#u16) := by
  let after := committedSnapshot contendedMiddle
    (Hlc.SequentialTrace.normalizedAdvance 1#u64) (nextAttempt 1#u32)
  have bounded : WindowsBelowReading 1#u64 [[interferedWord], []] := by
    simp [WindowsBelowReading, WindowBelowReading, interferedWord,
      Hlc.BelowReading]
  have absorbed := contendedRetryRun.absorbsBelowReading
    (by simp [contendedStart, Hlc.BelowReading])
    (by simp [Hlc.BelowReading]) bounded
  exact ⟨[[interferedWord], []], after, by simp, contendedRetryRun,
    bounded, absorbed.2⟩

end Producer.Atomic

namespace Producer.Frontier

open VersionVector.CausalLabels

/-- Per-occurrence exclusive receipt conformance: a successful opaque
observe return from this snapshot at this reading realizes an
interference-free windowed run. This is the bridge from the opaque call to
the atomic relation; its discharge is the recorded exclusive-window ledger
assumption, never ownership syntax, and it is never quantified over one
clock's readings or snapshots. -/
structure ExclusiveObservationConformance (clock : OwnedClock)
    (before : Atomic.Snapshot) (reading : Std.U64)
    (remote : Std.U64 × Std.U16) : Prop where
  observe : ∀ stamp,
    Atomic.StampPosition stamp remote →
    minerva.kairos.clock.Clock.observe
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      clock stamp = ok () →
    ∃ windows after output,
      Atomic.WindowedTrace reading (some remote) before 1#u32 windows after
          output ∧
        Atomic.ExclusiveWindows windows

/-- Per-occurrence exclusive mint conformance: station identity plus the
bridge that a successful opaque mint return realizes an interference-free
windowed run whose committed output packs into the returned stamp. -/
structure ExclusiveClockConformance (clock : OwnedClock)
    (before : Atomic.Snapshot) (reading : Std.U64) (station : Std.U32) :
    Prop where
  mint : ∀ kairotic stamp,
    minerva.kairos.clock.Clock.now
      minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
      minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp →
    ∃ windows after output,
      Atomic.WindowedTrace reading none before 1#u32 windows after output ∧
        Atomic.ExclusiveWindows windows ∧
        minerva.kairos.stamp.Kairos.new
          minerva.U16.Insts.MinervaKairosStampToU16
          output.1 output.2 station kairotic = ok stamp

/-- The exclusive receipt bridge refines observation conformance. -/
theorem ExclusiveObservationConformance.conformance {clock : OwnedClock}
    {before : Atomic.Snapshot} {reading : Std.U64}
    {remote : Std.U64 × Std.U16}
    (laws : ExclusiveObservationConformance clock before reading remote) :
    ∀ stamp,
      Atomic.StampPosition stamp remote →
      minerva.kairos.clock.Clock.observe
        minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
        clock stamp = ok () →
      ∃ after, Atomic.ObserveRel before after reading remote := by
  intro stamp packed returned
  rcases laws.observe stamp packed returned with
    ⟨windows, after, output, run, exclusive⟩
  rcases run.spec_of_exclusive exclusive with ⟨advance, -, outputEq, -⟩
  exact ⟨after, advance, outputEq ▸ run.trace⟩

/-- The exclusive mint bridge yields the conditional atomic mint relation. -/
theorem ExclusiveClockConformance.conformance {clock : OwnedClock}
    {before : Atomic.Snapshot} {reading : Std.U64} {station : Std.U32}
    (laws : ExclusiveClockConformance clock before reading station) :
    ∀ kairotic stamp,
      minerva.kairos.clock.Clock.now
        minerva.metis.producer.ExtractionTimeSource.Insts.MinervaKairosTimeTimeSource
        minerva.U16.Insts.MinervaKairosStampToU16 clock kairotic = ok stamp →
      ∃ after, Atomic.MintRel before after reading station kairotic stamp := by
  intro kairotic stamp returned
  rcases laws.mint kairotic stamp returned with
    ⟨windows, after, output, run, exclusive, packed⟩
  rcases run.spec_of_exclusive exclusive with ⟨advance, -, outputEq, -⟩
  rw [outputEq] at packed
  exact ⟨after, advance, outputEq ▸ run.trace, packed⟩

/-- Build an aligned receipt from the per-occurrence exclusive bridge. The
atomic transition and endpoint are derived through the universal
write-free-window theorem and the admitted generated fold; no alignment
premise remains. -/
theorem Observation.ofExclusive
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before : Hlc.FrontierFamily.ProducerState roster owner}
    {key : Hlc.FrontierFamily.ProbeKey p m}
    (step : Hlc.FrontierFamily.ReceiveStep roster fits common before key)
    (sourceBefore sourceAfter : OwnedProducer)
    (atomicBefore : Atomic.Snapshot) (event : UnitEvent)
    (sourceBeforeKnowledge : sourceBefore.knowledge = before.vector)
    (sourceAfterKnowledge : sourceAfter.knowledge = step.vectorAfter)
    (atomicBeforePosition : atomicBefore.position = before.clock)
    (stampPosition : Atomic.StampPosition event.stamp
      (common.remote key).pair)
    (returned :
      minerva.metis.producer.producer_clock_observe_extraction_root
        sourceBefore event = ok (sourceAfter, event))
    (laws : ExclusiveObservationConformance sourceBefore.clock atomicBefore
      step.clockStep.reading (common.remote key).pair) :
    ∃ atomicAfter,
      Observation step event sourceBefore sourceAfter atomicBefore
        atomicAfter := by
  rcases laws.observe event.stamp stampPosition
      (observe_returns sourceBefore sourceAfter event returned) with
    ⟨windows, atomicAfter, output, run, exclusive⟩
  rcases run.spec_of_exclusive exclusive with
    ⟨advance, folded, outputEq, afterEq⟩
  have stepFolded := step.clockStep.folded
  rw [step.remoteEq] at stepFolded
  rw [atomicBeforePosition, step.currentEq, stepFolded] at folded
  simp only [Result.ok.injEq] at folded
  refine ⟨atomicAfter, {
    sourceBeforeKnowledge
    sourceAfterKnowledge
    atomicBeforePosition
    returned
    stampPosition
    transition := ⟨advance, outputEq ▸ run.trace⟩
    atomicAfterPosition := ?_
  }⟩
  rw [afterEq, ← folded]
  rfl

/-- Build the final mint from the per-occurrence exclusive bridge. The
atomic transition, the canonical endpoint, and the denotational stamp
agreement are derived through the universal write-free-window theorem, the
fresh generated fold, and the bridge's packing; no alignment premise
remains. -/
theorem Mint.ofExclusive
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    (sourceBefore sourceAfter : OwnedProducer)
    (atomicBefore : Atomic.Snapshot) (kairotic : Std.U16)
    (event : UnitEvent)
    (sourceBeforeKnowledge : sourceBefore.knowledge = branch.beforeFinal.vector)
    (atomicBeforePosition : atomicBefore.position = branch.beforeFinal.clock)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      sourceBefore kairotic = ok (sourceAfter, event))
    (laws : ExclusiveClockConformance sourceBefore.clock atomicBefore target
      (roster.station p)) :
    ∃ atomicAfter,
      Mint branch sourceBefore sourceAfter atomicBefore atomicAfter kairotic
        event := by
  rcases laws.mint kairotic event.stamp
      (produce_returns sourceBefore sourceAfter kairotic event returned) with
    ⟨windows, atomicAfter, output, run, exclusive, packed⟩
  rcases run.spec_of_exclusive exclusive with
    ⟨advance, folded, outputEq, afterEq⟩
  have freshFolded :=
    (⟨target, none, branch.priorBefore, True.intro⟩ :
      Hlc.SequentialTrace.FreshStep branch.beforeFinal.clock).fold_eq_normalized
  rw [atomicBeforePosition, freshFolded] at folded
  simp only [Result.ok.injEq] at folded
  rw [outputEq] at packed
  refine ⟨atomicAfter, {
    sourceBeforeKnowledge
    atomicBeforePosition
    returned
    branchStamp := ?_
    transition := ⟨advance, outputEq ▸ run.trace, packed⟩
    atomicAfterPosition := ?_
  }⟩
  · rw [branch.stamp_eq_packed kairotic]
    rw [← folded] at packed
    exact packed
  · rw [afterEq, ← folded]
    rfl

/-- Source-side receipt data along one admitted schedule: the generated
events, returns, post-knowledge agreements, and stamp positions. Atomic
snapshots are not supplied; the exclusive construction derives them. -/
inductive Deliveries
    {Author : Type} {p owner : Author} {m : Nat}
    (roster : RosterEmbedding Author) (fits : m < 2 ^ 64)
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    (common : Hlc.FrontierFamily.CommonProbes p m target seed) :
    {before after : Hlc.FrontierFamily.ProducerState roster owner} →
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)} →
    Hlc.FrontierFamily.JointRun roster fits common before keys after →
    OwnedProducer → OwnedProducer → Type
  | nil (state : Hlc.FrontierFamily.ProducerState roster owner)
      (source : OwnedProducer) :
      Deliveries roster fits common (.nil state) source source
  | cons
      {before after : Hlc.FrontierFamily.ProducerState roster owner}
      {key : Hlc.FrontierFamily.ProbeKey p m}
      {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
      {step : Hlc.FrontierFamily.ReceiveStep roster fits common before key}
      {rest : Hlc.FrontierFamily.JointRun roster fits common
        step.after keys after}
      {sourceBefore sourceMiddle sourceAfter : OwnedProducer}
      (event : UnitEvent)
      (returned :
        minerva.metis.producer.producer_clock_observe_extraction_root
          sourceBefore event = ok (sourceMiddle, event))
      (knowledge : sourceMiddle.knowledge = step.vectorAfter)
      (stampPosition : Atomic.StampPosition event.stamp
        (common.remote key).pair)
      (laws : ∀ atomicBefore : Atomic.Snapshot,
        atomicBefore.position = before.clock →
        ExclusiveObservationConformance sourceBefore.clock atomicBefore
          step.clockStep.reading (common.remote key).pair)
      (tail : Deliveries roster fits common rest sourceMiddle sourceAfter) :
      Deliveries roster fits common (.cons step rest) sourceBefore
        sourceAfter

/-- Derive the aligned source-and-atomic run from deliveries. The atomic
snapshots are constructed, not assumed. -/
noncomputable def Deliveries.toRun
    {Author : Type} {p owner : Author} {m : Nat}
    {roster : RosterEmbedding Author} {fits : m < 2 ^ 64}
    {target : Std.U64} {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {before after : Hlc.FrontierFamily.ProducerState roster owner}
    {keys : List (Hlc.FrontierFamily.ProbeKey p m)}
    {joint : Hlc.FrontierFamily.JointRun roster fits common before keys after}
    {sourceBefore sourceAfter : OwnedProducer}
    (deliveries : Deliveries roster fits common joint sourceBefore
      sourceAfter)
    (atomicBefore : Atomic.Snapshot)
    (initialKnowledge : sourceBefore.knowledge = before.vector)
    (initialPosition : atomicBefore.position = before.clock) :
    Σ' atomicAfter : Atomic.Snapshot,
      Run roster fits common joint sourceBefore atomicBefore sourceAfter
        atomicAfter := by
  induction deliveries generalizing atomicBefore with
  | nil state source =>
      exact ⟨atomicBefore,
        Run.nil state source atomicBefore initialKnowledge initialPosition⟩
  | cons event returned knowledge stampPosition laws tail ih =>
      rename_i step rest sourceHead sourceMiddle sourceTail
      have observed := (Observation.ofExclusive step sourceHead sourceMiddle
        atomicBefore event initialKnowledge knowledge initialPosition
        stampPosition returned (laws atomicBefore initialPosition))
      have observation := observed.choose_spec
      have restRun := ih observed.choose knowledge
        observation.atomicAfterPosition
      exact ⟨restRun.1,
        Run.cons step rest event observation restRun.2⟩

/-- Construct the complete branch execution through the universal
write-free-window theorem. The initial knowledge and position agreements,
the per-receipt and final-produce normal returns, the denotational stamp
agreement, and the occurrence-specific realization premises remain explicit
data; interference freedom never follows from ownership syntax. -/
noncomputable def BranchExecution.ofExclusive
    {Author : Type} [Fintype Author] [DecidableEq Author]
    {roster : RosterEmbedding Author} {p : Author} {m : Nat}
    {fits : m < 2 ^ 64} {target : Std.U64}
    {seed : Hlc.PackedTrace.Seed target}
    {common : Hlc.FrontierFamily.CommonProbes p m target seed}
    {earlierCount : Nat}
    {earlier : Hlc.PackedTrace.SendPrefix
      seed.admittedStep.position earlierCount}
    {frontier : MinervaOrder.CausalLabels.CrossFrontier p m}
    (branch : Hlc.FrontierFamily.Branch roster p fits common earlier frontier)
    {sourceInitial sourceBeforeMint sourceAfterMint : OwnedProducer}
    (deliveries : Deliveries roster fits common branch.receipts sourceInitial
      sourceBeforeMint)
    (atomicInitial : Atomic.Snapshot) (kairotic : Std.U16)
    (event : UnitEvent)
    (initialKnowledge : sourceInitial.knowledge =
      (Hlc.FrontierFamily.prefixedState roster p earlier).vector)
    (initialPosition : atomicInitial.position =
      (Hlc.FrontierFamily.prefixedState roster p earlier).clock)
    (returned : minerva.metis.producer.producer_clock_produce_extraction_root
      sourceBeforeMint kairotic = ok (sourceAfterMint, event))
    (laws : ∀ atomicBeforeMint : Atomic.Snapshot,
      atomicBeforeMint.position = branch.beforeFinal.clock →
      ExclusiveClockConformance sourceBeforeMint.clock atomicBeforeMint
        target (roster.station p)) :
    Σ' (atomicBeforeMint atomicAfterMint : Atomic.Snapshot),
      BranchExecution branch sourceInitial sourceBeforeMint sourceAfterMint
        atomicInitial atomicBeforeMint atomicAfterMint kairotic := by
  rcases deliveries.toRun atomicInitial initialKnowledge initialPosition with
    ⟨atomicBeforeMint, receipts⟩
  have minted := (Mint.ofExclusive branch sourceBeforeMint sourceAfterMint
    atomicBeforeMint kairotic event receipts.finalKnowledge
    receipts.finalPosition returned
    (laws atomicBeforeMint receipts.finalPosition))
  exact ⟨atomicBeforeMint, minted.choose, {
    receipts
    event
    mint := minted.choose_spec
  }⟩

end Producer.Frontier

namespace Producer

/-! The windowed layer stays axiom-free; the exclusive constructions keep
the disjoint receipt and mint capability footprints; only the complete
execution takes their union. -/

/-- info: 'Producer.Atomic.RankIncreasingWindow.rank_le_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.RankIncreasingWindow.rank_le_observed

/-- info: 'Producer.Atomic.RankIncreasingWindow.rank_lt_observed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.RankIncreasingWindow.rank_lt_observed

/-- info: 'Producer.Atomic.RankIncreasingWindow.observed_eq_iff_stable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.RankIncreasingWindow.observed_eq_iff_stable

/-- info: 'Producer.Atomic.observedUnder_belowReading' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Atomic.observedUnder_belowReading

/-- info: 'Producer.Atomic.StrongCas.won_of_expected' does not depend on any axioms -/
#guard_msgs in
#print axioms Atomic.StrongCas.won_of_expected

/-- info: 'Producer.Atomic.StrongCas.unchanged_of_failure' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Atomic.StrongCas.unchanged_of_failure

/-- info: 'Producer.Atomic.StrongCas.stable_of_rankIncreasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.StrongCas.stable_of_rankIncreasing

/-- info: 'Producer.Atomic.Attempt.committed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.Attempt.committed_eq

/-- info: 'Producer.Atomic.commitTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.commitTrace

/-- info: 'Producer.Atomic.WindowedTrace.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.WindowedTrace.trace

/-- info: 'Producer.Atomic.WindowedTrace.absorbsBelowReading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.WindowedTrace.absorbsBelowReading

/-- info: 'Producer.Atomic.bounded_retry_reachable_and_absorbed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.bounded_retry_reachable_and_absorbed

/-- info: 'Producer.Atomic.WindowedTrace.spec_of_stablePrimary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.WindowedTrace.spec_of_stablePrimary

/-- info: 'Producer.Atomic.WindowedTrace.spec_of_exclusive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.WindowedTrace.spec_of_exclusive

/-- info: 'Producer.Atomic.WindowedTrace.output_agrees_of_stablePrimary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Atomic.WindowedTrace.output_agrees_of_stablePrimary

/-- info: 'Producer.Atomic.commitWindowedTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.commitWindowedTrace

/-- info: 'Producer.Frontier.ExclusiveObservationConformance.conformance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.ExclusiveObservationConformance.conformance

/-- info: 'Producer.Frontier.ExclusiveClockConformance.conformance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now] -/
#guard_msgs in
#print axioms Frontier.ExclusiveClockConformance.conformance

/-- info: 'Producer.Atomic.observed_restored_without_stablePrimary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.observed_restored_without_stablePrimary

/-- info: 'Producer.Atomic.retry_reachable_without_stablePrimary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Atomic.retry_reachable_without_stablePrimary

/-- info: 'Producer.Frontier.Observation.ofExclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.Observation.ofExclusive

/-- info: 'Producer.Frontier.Mint.ofExclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Frontier.Mint.ofExclusive

/-- info: 'Producer.Frontier.Deliveries.toRun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.observe] -/
#guard_msgs in
#print axioms Frontier.Deliveries.toRun

/-- info: 'Producer.Frontier.BranchExecution.ofExclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 kairos.clock.Clock,
 kairos.clock.Clock.now,
 kairos.clock.Clock.observe,
 kairos.clock.Clock.station_id] -/
#guard_msgs in
#print axioms Frontier.BranchExecution.ofExclusive

end Producer
