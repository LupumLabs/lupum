/- Normal-return semantics for the checked production atomic boundary.

   The relation is kernel-owned. Horatio establishes that the full source body
   has the load, fold, metric, strong-CAS, retry, and backoff shape represented
   here. No theorem identifies by-value ownership with uncontended execution;
   first-attempt success is an explicit premise or constructor hypothesis. -/
import Hlc.Funs

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Producer.Atomic

/-- Abstract observation of the packed `ClockState` word. -/
abbrev Position := Option (Std.U64 × Std.U16)

/-- Monotone diagnostics updated around the CAS loop. -/
structure Metrics where
  maxForwardSkew : Std.U64
  maxBackwardSkew : Std.U64
  peakAttempts : Std.U32
deriving DecidableEq

/-- Atomic state observed at one method boundary. -/
structure Snapshot where
  position : Position
  metrics : Metrics
deriving DecidableEq

def recordU64 (held observed : Std.U64) : Std.U64 :=
  if observed.val = 0 then held
  else if held.val < observed.val then observed else held

def recordU32 (held observed : Std.U32) : Std.U32 :=
  if held.val < observed.val then observed else held

def nextAttempt (attempt : Std.U32) : Std.U32 :=
  core.num.U32.saturating_add attempt 1#u32

def desired (advance : minerva.kairos.clock.fold.Advance) : Position :=
  some (advance.physical, advance.logical)

/-- Strong compare-exchange at its linearization point. -/
inductive StrongCas (expected desired observed : Position) : Bool → Position → Prop
  | success (same : observed = expected) :
      StrongCas expected desired observed true desired
  | failure (different : observed ≠ expected) :
      StrongCas expected desired observed false observed

theorem StrongCas.committed {expected desired observed won after}
    (cas : StrongCas expected desired observed won after)
    (success : won = true) : after = desired := by
  cases cas <;> simp_all

/-- One loop attempt from `before` to `after`, including diagnostic writes. -/
structure Attempt (before after : Snapshot) (reading : Std.U64)
    (remote : Position) (number : Std.U32) where
  advance : minerva.kairos.clock.fold.Advance
  folded : minerva.kairos.clock.fold.advance before.position reading remote =
    ok advance
  observed : Position
  won : Bool
  cas : StrongCas before.position (desired advance) observed won after.position
  metricsRecorded : after.metrics = {
    maxForwardSkew := recordU64 before.metrics.maxForwardSkew advance.forward_skew
    maxBackwardSkew := recordU64 before.metrics.maxBackwardSkew advance.backward_skew
    peakAttempts := if won then recordU32 before.metrics.peakAttempts number
      else before.metrics.peakAttempts
  }

/-- Finite retry trace for one normal return. Failure records one backoff step. -/
inductive Trace (reading : Std.U64) (remote : Position) :
    Snapshot → Std.U32 → Snapshot → (Std.U64 × Std.U16) → Prop
  | commit {before after number} (attempt : Attempt before after reading remote number)
      (won : attempt.won = true) :
      Trace reading remote before number after
        (attempt.advance.physical, attempt.advance.logical)
  | retry {before number middle final output}
      (attempt : Attempt before middle reading remote number)
      (lost : attempt.won = false)
      (rest : Trace reading remote middle (nextAttempt number) final output) :
      Trace reading remote before number final output

/-- A normal return exposes the position committed by its winning attempt. -/
theorem Trace.finalPosition {reading remote before number after output}
    (trace : Trace reading remote before number after output) :
    after.position = some output := by
  induction trace with
  | commit attempt won =>
      simpa [desired] using attempt.cas.committed won
  | retry _ _ rest ih => exact ih

/-- One uncontended attempt commits the exact source-derived fold result. -/
theorem firstAttemptSuccess (before : Snapshot) (reading : Std.U64)
    (remote : Position) (advance : minerva.kairos.clock.fold.Advance)
    (folded : minerva.kairos.clock.fold.advance before.position reading remote =
      ok advance) :
    ∃ after, Trace reading remote before 1#u32 after
      (advance.physical, advance.logical) := by
  let metrics : Metrics := {
    maxForwardSkew := recordU64 before.metrics.maxForwardSkew advance.forward_skew
    maxBackwardSkew := recordU64 before.metrics.maxBackwardSkew advance.backward_skew
    peakAttempts := recordU32 before.metrics.peakAttempts 1#u32
  }
  let after : Snapshot := {
    position := desired advance
    metrics
  }
  let attempt : Attempt before after reading remote 1#u32 := {
    advance
    folded
    observed := before.position
    won := true
    cas := StrongCas.success rfl
    metricsRecorded := rfl
  }
  exact ⟨after, Trace.commit attempt rfl⟩

/-- The packed stamp's clock coordinates, excluding identity and kairotic tag. -/
def StampPosition (stamp : Std.U128) (position : Std.U64 × Std.U16) : Prop :=
  ∃ (station : Std.U32) (kairotic : Std.U16),
    minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16
      position.1 position.2 station kairotic = ok stamp

/-- Atomic mint plus the source packer for station and kairotic identity. -/
def MintRel (before after : Snapshot) (reading : Std.U64)
    (station : Std.U32) (kairotic : Std.U16) (stamp : Std.U128) : Prop :=
  ∃ (advance : minerva.kairos.clock.fold.Advance),
    Trace reading none before 1#u32 after (advance.physical, advance.logical) ∧
    minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16
      advance.physical advance.logical station kairotic = ok stamp

/-- Atomic receipt advancement for one decoded remote clock position. -/
def ObserveRel (before after : Snapshot) (reading : Std.U64)
    (remote : Std.U64 × Std.U16) : Prop :=
  ∃ (advance : minerva.kairos.clock.fold.Advance),
    Trace reading (some remote) before 1#u32 after
      (advance.physical, advance.logical)

/-- First-attempt success lifts one exact fold and pack result to `MintRel`. -/
theorem mintRelOfFirstAttempt (before : Snapshot) (reading : Std.U64)
    (station : Std.U32) (kairotic : Std.U16)
    (advance : minerva.kairos.clock.fold.Advance) (stamp : Std.U128)
    (folded : minerva.kairos.clock.fold.advance before.position reading none =
      ok advance)
    (packed : minerva.kairos.stamp.Kairos.new
      minerva.U16.Insts.MinervaKairosStampToU16
      advance.physical advance.logical station kairotic = ok stamp) :
    ∃ after, MintRel before after reading station kairotic stamp := by
  rcases firstAttemptSuccess before reading none advance folded with ⟨after, trace⟩
  exact ⟨after, advance, trace, packed⟩

/-- First-attempt success lifts one exact receive fold to `ObserveRel`. -/
theorem observeRelOfFirstAttempt (before : Snapshot) (reading : Std.U64)
    (remote : Std.U64 × Std.U16)
    (advance : minerva.kairos.clock.fold.Advance)
    (folded : minerva.kairos.clock.fold.advance before.position reading
      (some remote) = ok advance) :
    ∃ after, ObserveRel before after reading remote := by
  rcases firstAttemptSuccess before reading (some remote) advance folded with
    ⟨after, trace⟩
  exact ⟨after, advance, trace⟩

/-! The atomic relation reaches no opaque Clock axiom. -/

/-- info: 'Producer.Atomic.StrongCas.committed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms StrongCas.committed

/-- info: 'Producer.Atomic.firstAttemptSuccess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstAttemptSuccess

/-- info: 'Producer.Atomic.Trace.finalPosition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.finalPosition

/-- info: 'Producer.Atomic.mintRelOfFirstAttempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mintRelOfFirstAttempt

/-- info: 'Producer.Atomic.observeRelOfFirstAttempt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observeRelOfFirstAttempt

end Producer.Atomic
