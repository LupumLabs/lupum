/-
Source-derived sequential HLC traces.

Every step owns its exact generated fold result. Fresh readings are a
specialized constructor whose result is the normalized pair `(reading, 0)`.
-/
import Hlc.Normalization

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Hlc.SequentialTrace

/-- One successful generated fold call and its exact result. -/
structure ExactStep (prior : Option (Std.U64 × Std.U16)) where
  reading : Std.U64
  remote : Option (Std.U64 × Std.U16)
  advance : minerva.kairos.clock.fold.Advance
  folded : minerva.kairos.clock.fold.advance prior reading remote = ok advance

/-- The committed endpoint of an exact fold step. -/
def ExactStep.after {prior : Option (Std.U64 × Std.U16)}
    (step : ExactStep prior) :
    Option (Std.U64 × Std.U16) :=
  some (step.advance.physical, step.advance.logical)

/-- A send or receive input whose physical components precede its reading. -/
structure FreshStep (prior : Option (Std.U64 × Std.U16)) where
  reading : Std.U64
  remote : Option (Std.U64 × Std.U16)
  priorBefore : Hlc.BelowReading prior reading
  remoteBefore : Hlc.BelowReading remote reading

/-- The generated fold result for a fresh step. -/
def normalizedAdvance (reading : Std.U64) :
    minerva.kairos.clock.fold.Advance where
  physical := reading
  logical := 0#u16
  forward_skew := 0#u64
  backward_skew := 0#u64

/-- A fresh scheduled step executes as `(reading, 0)` in the shipped fold. -/
theorem FreshStep.fold_eq_normalized
    {prior : Option (Std.U64 × Std.U16)} (step : FreshStep prior) :
    minerva.kairos.clock.fold.advance prior step.reading step.remote =
      ok (normalizedAdvance step.reading) := by
  cases prior with
  | none =>
      cases remoteCase : step.remote with
      | none =>
          simp [minerva.kairos.clock.fold.advance, normalizedAdvance,
            Hlc.u64_sub_self, Hlc.u16_zero_ne_max]
      | some remote =>
          rcases remote with ⟨physical, logical⟩
          have remoteBefore := step.remoteBefore
          simp only [remoteCase, Hlc.BelowReading] at remoteBefore
          have notAfter : ¬step.reading.val < physical.val := by omega
          have distinct : physical ≠ step.reading := by
            intro equal
            have equalValues := congrArg UScalar.val equal
            omega
          simp [minerva.kairos.clock.fold.advance, normalizedAdvance,
            notAfter, distinct, Hlc.u64_sub_self, Hlc.u16_zero_ne_max]
  | some prior =>
      rcases prior with ⟨physical, logical⟩
      cases remoteCase : step.remote with
      | none =>
          have priorBefore := step.priorBefore
          simp only [Hlc.BelowReading] at priorBefore
          have notBehind : ¬step.reading.val < physical.val := by omega
          have distinct : step.reading ≠ physical := by
            intro equal
            have equalValues := congrArg UScalar.val equal
            omega
          have backward := Hlc.saturating_sub_eq_zero_of_le
            physical step.reading (by omega)
          have forward := Hlc.saturating_sub_eq_zero_of_le
            step.reading step.reading (by omega)
          simp [minerva.kairos.clock.fold.advance, normalizedAdvance,
            notBehind, distinct, backward, forward, Hlc.u16_zero_ne_max, lift]
      | some remote =>
          rcases remote with ⟨remotePhysical, remoteLogical⟩
          have priorBefore := step.priorBefore
          have remoteBefore := step.remoteBefore
          simp only [Hlc.BelowReading] at priorBefore
          simp only [remoteCase, Hlc.BelowReading] at remoteBefore
          have notBehind : ¬step.reading.val < physical.val := by omega
          have localDistinct : step.reading ≠ physical := by
            intro equal
            have equalValues := congrArg UScalar.val equal
            omega
          have remoteNotAfter : ¬step.reading.val < remotePhysical.val := by omega
          have remoteDistinct : remotePhysical ≠ step.reading := by
            intro equal
            have equalValues := congrArg UScalar.val equal
            omega
          have backward := Hlc.saturating_sub_eq_zero_of_le
            physical step.reading (by omega)
          have forward := Hlc.saturating_sub_eq_zero_of_le
            step.reading step.reading (by omega)
          simp [minerva.kairos.clock.fold.advance, normalizedAdvance,
            notBehind, localDistinct, remoteNotAfter, remoteDistinct,
            backward, forward, Hlc.u16_zero_ne_max, lift]

/-- Regard a fresh scheduled step as an exact generated fold step. -/
def FreshStep.toExactStep {prior : Option (Std.U64 × Std.U16)}
    (step : FreshStep prior) : ExactStep prior where
  reading := step.reading
  remote := step.remote
  advance := normalizedAdvance step.reading
  folded := step.fold_eq_normalized

/-- A contention-free sequence of exact generated fold steps from a fresh clock. -/
inductive Trace : Option (Std.U64 × Std.U16) → Type
  | empty : Trace none
  | next {prior : Option (Std.U64 × Std.U16)}
      (previous : Trace prior) (step : ExactStep prior) : Trace step.after

/-- Positions reachable by a finite sequence of exact generated fold calls. -/
inductive Reachable : Option (Std.U64 × Std.U16) → Prop
  | empty : Reachable none
  | next {prior : Option (Std.U64 × Std.U16)}
      (previous : Reachable prior) (reading : Std.U64)
      (remote : Option (Std.U64 × Std.U16))
      (advance : minerva.kairos.clock.fold.Advance)
      (folded : minerva.kairos.clock.fold.advance prior reading remote =
        ok advance) :
      Reachable (some (advance.physical, advance.logical))

/-- Every exact trace endpoint is reachable through the shipped fold. -/
theorem Trace.reachable {prior : Option (Std.U64 × Std.U16)}
    (trace : Trace prior) : Reachable prior := by
  induction trace with
  | empty => exact .empty
  | next previous step reachable =>
      exact Reachable.next reachable step.reading step.remote
        step.advance step.folded

/-- A source-derived sequential trace positioned before its final mint reading. -/
structure Before (reading : Std.U64) where
  prior : Option (Std.U64 × Std.U16)
  trace : Trace prior
  priorBefore : Hlc.BelowReading prior reading

/-- The fresh clock is before every final reading. -/
def Before.empty (reading : Std.U64) : Before reading where
  prior := none
  trace := .empty
  priorBefore := by simp [Hlc.BelowReading]

/-- Finalize a trace whose last committed position precedes the mint reading. -/
def Trace.before {prior : Option (Std.U64 × Std.U16)}
    (trace : Trace prior) (reading : Std.U64)
    (priorBefore : Hlc.BelowReading prior reading) : Before reading where
  prior := prior
  trace := trace
  priorBefore := priorBefore

/-! The trace adds no assumptions beyond the generated HLC fold. -/

/-- info: 'Hlc.SequentialTrace.FreshStep.fold_eq_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FreshStep.fold_eq_normalized

/-- info: 'Hlc.SequentialTrace.Trace.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Trace.reachable

end Hlc.SequentialTrace
