/-
Safe-prefix refinements of exact generated HLC steps.

Execution evidence remains source-derived. Admission additionally excludes
the logical carry sentinel and the reserved final physical level.
-/
import ScalarSaturation
import Hlc.MachineCapacity
import Hlc.SequentialTrace

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Hlc.PackedTrace

private theorem u16_saturating_add_one_val (logical : Std.U16) :
    (core.num.U16.saturating_add logical 1#u16).val =
      min 65535 (logical.val + 1) := by
  have bounded := logical.hBounds
  change (UScalar.saturating_add logical 1#u16).val = _
  simp only [UScalar.saturating_add, UScalar.max_def, UScalar.val] at *
  rw [BitVec.toNat_ofNat]
  simp only [UScalarTy.numBits] at bounded
  norm_num at *

@[simp] private theorem if_positive_else_zero (logical : Std.U16) :
    (if 0 < logical.val then logical else 0#u16) = logical := by
  by_cases positive : 0 < logical.val
  · simp [positive]
  · rw [if_neg positive]
    apply UScalar.eq_imp
    simp
    omega

@[simp] private theorem if_positive_else_ok_zero (logical : Std.U16) :
    (if 0 < logical.val then ok logical else ok 0#u16) = ok logical := by
  rw [← if_positive_else_zero logical]
  split <;> rfl

/-- The machine pair produced by one logical successor, including carry. -/
def incrementPair (physical : Std.U64) (logical : Std.U16) :
    Std.U64 × Std.U16 :=
  let next := core.num.U16.saturating_add logical 1#u16
  if next = core.num.U16.MAX then
    (core.num.U64.saturating_add physical 1#u64, 0#u16)
  else
    (physical, next)

private theorem pair_eq_incrementPair_of_result
    (physical : Std.U64) (logical : Std.U16)
    (forwardSkew backwardSkew : Std.U64)
    (advance : minerva.kairos.clock.fold.Advance)
    (folded :
      (if core.num.U16.saturating_add logical 1#u16 = core.num.U16.MAX then
        ok ({
          physical := core.num.U64.saturating_add physical 1#u64
          logical := 0#u16
          forward_skew := forwardSkew
          backward_skew := backwardSkew
        } : minerva.kairos.clock.fold.Advance)
      else
        ok ({
          physical := physical
          logical := core.num.U16.saturating_add logical 1#u16
          forward_skew := forwardSkew
          backward_skew := backwardSkew
        } : minerva.kairos.clock.fold.Advance)) = ok advance) :
    (advance.physical, advance.logical) = incrementPair physical logical := by
  by_cases carry : core.num.U16.saturating_add logical 1#u16 =
      core.num.U16.MAX
  · simp [carry, incrementPair] at folded ⊢
    cases folded
    exact ⟨rfl, rfl⟩
  · simp [carry, incrementPair] at folded ⊢
    cases folded
    exact ⟨rfl, rfl⟩

/-- A nonterminal machine successor advances by one committed rank. -/
theorem rank_incrementPair {target : Std.U64}
    (physical : Std.U64) (logical : Std.U16)
    (logical_lt : logical.val < Hlc.MachineCapacity.logicalSlots)
    (below : Hlc.MachineCapacity.rank (incrementPair physical logical) <
      target.val * Hlc.MachineCapacity.logicalSlots) :
    Hlc.MachineCapacity.rank (incrementPair physical logical) =
      Hlc.MachineCapacity.rank (physical, logical) + 1 := by
  have logicalBound := logical.hBounds
  have targetBound := target.hBounds
  simp only [UScalarTy.numBits] at logicalBound targetBound
  norm_num at logicalBound targetBound
  rw [Hlc.MachineCapacity.logicalSlots_eq] at logical_lt below
  rw [incrementPair] at below ⊢
  by_cases carry : logical.val + 1 = 65535
  · have nextEq : core.num.U16.saturating_add logical 1#u16 =
        core.num.U16.MAX := by
      apply UScalar.eq_imp
      rw [u16_saturating_add_one_val]
      simp [carry, core.num.U16.MAX, Std.U16.rMax]
    rw [if_pos nextEq] at below ⊢
    simp only [Hlc.MachineCapacity.rank] at below ⊢
    rw [Hlc.MachineCapacity.logicalSlots_eq,
      MinervaExtract.ScalarSaturation.u64_saturating_add_one_val] at below ⊢
    norm_num at below ⊢
    omega
  · have nextNe : core.num.U16.saturating_add logical 1#u16 ≠
        core.num.U16.MAX := by
      intro equal
      have equalValues := congrArg UScalar.val equal
      rw [u16_saturating_add_one_val] at equalValues
      simp [core.num.U16.MAX, Std.U16.rMax] at equalValues
      omega
    rw [if_neg nextNe] at below ⊢
    simp only [Hlc.MachineCapacity.rank] at below ⊢
    rw [Hlc.MachineCapacity.logicalSlots_eq,
      u16_saturating_add_one_val] at below ⊢
    omega

/-- Lexicographically later committed machine position. -/
def maxPair (left right : Std.U64 × Std.U16) : Std.U64 × Std.U16 :=
  if left.1.val < right.1.val then right
  else if right.1.val < left.1.val then left
  else if left.2.val < right.2.val then right
  else left

/-- The later of two committed pairs remains committed. -/
def maxCommitted (left right : Hlc.MachineCapacity.Committed) :
    Hlc.MachineCapacity.Committed where
  pair := maxPair left.pair right.pair
  logical_lt := by
    unfold maxPair
    split
    · exact right.logical_lt
    · split
      · exact left.logical_lt
      · split
        · exact right.logical_lt
        · exact left.logical_lt

/-- Lexicographic maximum agrees with maximum packed rank. -/
theorem rank_maxPair (left right : Std.U64 × Std.U16) :
    Hlc.MachineCapacity.rank (maxPair left right) =
      max (Hlc.MachineCapacity.rank left) (Hlc.MachineCapacity.rank right) := by
  rcases left with ⟨leftPhysical, leftLogical⟩
  rcases right with ⟨rightPhysical, rightLogical⟩
  have leftLogicalBound := leftLogical.hBounds
  have rightLogicalBound := rightLogical.hBounds
  simp only [UScalarTy.numBits] at leftLogicalBound rightLogicalBound
  norm_num at leftLogicalBound rightLogicalBound
  simp only [maxPair, Hlc.MachineCapacity.rank]
  rw [Hlc.MachineCapacity.logicalSlots_eq]
  split <;> rename_i first
  · rw [max_eq_right (by omega)]
  · split <;> rename_i second
    · rw [max_eq_left (by omega)]
    · split <;> rename_i third
      · rw [max_eq_right (by omega)]
      · rw [max_eq_left (by omega)]

/-- An exact fold step whose result remains in the nonterminal safe prefix. -/
structure AdmittedStep (target : Std.U64)
    (prior : Option (Std.U64 × Std.U16))
    extends Hlc.SequentialTrace.ExactStep prior where
  logical_lt : advance.logical.val < Hlc.MachineCapacity.logicalSlots
  below : Hlc.MachineCapacity.rank (advance.physical, advance.logical) <
    target.val * Hlc.MachineCapacity.logicalSlots

/-- A low-reading receive commits the successor of the later input pair. -/
theorem AdmittedStep.position_eq_incrementPair_of_low
    {target : Std.U64}
    (current remote : Hlc.MachineCapacity.Committed)
    (step : AdmittedStep target (some current.pair))
    (remote_eq : step.remote = some remote.pair)
    (reading_low : step.reading.val ≤
      max current.pair.1.val remote.pair.1.val) :
    (step.advance.physical, step.advance.logical) =
      incrementPair (maxPair current.pair remote.pair).1
        (maxPair current.pair remote.pair).2 := by
  rcases current with ⟨⟨currentPhysical, currentLogical⟩, _⟩
  rcases remote with ⟨⟨remotePhysical, remoteLogical⟩, _⟩
  simp only at remote_eq reading_low ⊢
  have folded := step.folded
  rw [remote_eq] at folded
  by_cases currentBefore : currentPhysical.val < remotePhysical.val
  · by_cases readingEq : step.reading.val = remotePhysical.val
    · have reading_eq : step.reading = remotePhysical :=
        UScalar.eq_of_val_eq readingEq
      rw [reading_eq] at folded
      have remoteNotBefore : ¬remotePhysical.val < currentPhysical.val := by
        omega
      have physicalNe : remotePhysical ≠ currentPhysical := by
        exact UScalar.ne_of_val_ne (by omega)
      simp [minerva.kairos.clock.fold.advance, remoteNotBefore,
        physicalNe, lift] at folded
      simpa [maxPair, currentBefore] using
        pair_eq_incrementPair_of_result remotePhysical remoteLogical
          _ _ step.advance folded
    · have readingBefore : step.reading.val < remotePhysical.val := by omega
      by_cases readingBeforeCurrent :
          step.reading.val < currentPhysical.val
      · simp_all [minerva.kairos.clock.fold.advance, maxPair,
          lift]
        exact pair_eq_incrementPair_of_result remotePhysical remoteLogical
          _ _ step.advance folded
      · simp_all [minerva.kairos.clock.fold.advance, maxPair,
          lift]
        exact pair_eq_incrementPair_of_result remotePhysical remoteLogical
          _ _ step.advance folded
  · by_cases remoteBefore : remotePhysical.val < currentPhysical.val
    · by_cases readingEq : step.reading.val = currentPhysical.val
      · have reading_eq : step.reading = currentPhysical :=
          UScalar.eq_of_val_eq readingEq
        rw [reading_eq] at folded
        simp [minerva.kairos.clock.fold.advance, currentBefore,
          remoteBefore, lift] at folded
        simpa [maxPair, currentBefore, remoteBefore] using
          pair_eq_incrementPair_of_result currentPhysical currentLogical
            _ _ step.advance folded
      · have readingBefore : step.reading.val < currentPhysical.val := by omega
        simp [minerva.kairos.clock.fold.advance, currentBefore,
          remoteBefore, readingBefore, lift] at folded
        simpa [maxPair, currentBefore, remoteBefore] using
          pair_eq_incrementPair_of_result currentPhysical currentLogical
            _ _ step.advance folded
    · have physical_eq : currentPhysical = remotePhysical :=
        UScalar.eq_of_val_eq (by omega)
      subst remotePhysical
      by_cases readingEq : step.reading.val = currentPhysical.val
      · have reading_eq : step.reading = currentPhysical :=
          UScalar.eq_of_val_eq readingEq
        rw [reading_eq] at folded
        by_cases logicalBefore : currentLogical.val < remoteLogical.val
        · have remoteNotBefore : ¬remoteLogical.val < currentLogical.val := by
            omega
          simp [minerva.kairos.clock.fold.advance, remoteNotBefore,
            lift] at folded
          simpa [maxPair, logicalBefore] using
            pair_eq_incrementPair_of_result currentPhysical remoteLogical
              _ _ step.advance folded
        · by_cases remoteBeforeLogical :
              remoteLogical.val < currentLogical.val
          · simp [minerva.kairos.clock.fold.advance, remoteBeforeLogical,
              lift] at folded
            simpa [maxPair, logicalBefore] using
              pair_eq_incrementPair_of_result currentPhysical currentLogical
                _ _ step.advance folded
          · have logical_eq : currentLogical = remoteLogical :=
              UScalar.eq_of_val_eq (by omega)
            rw [← logical_eq] at folded
            simp [minerva.kairos.clock.fold.advance, lift] at folded
            simpa [maxPair, logicalBefore] using
              pair_eq_incrementPair_of_result currentPhysical currentLogical
                _ _ step.advance folded
      · have readingBefore : step.reading.val < currentPhysical.val := by omega
        by_cases logicalBefore : currentLogical.val < remoteLogical.val
        · have remoteNotBefore : ¬remoteLogical.val < currentLogical.val := by
            omega
          simp [minerva.kairos.clock.fold.advance, remoteNotBefore,
            readingBefore, lift] at folded
          simpa [maxPair, logicalBefore] using
            pair_eq_incrementPair_of_result currentPhysical remoteLogical
              _ _ step.advance folded
        · by_cases remoteBeforeLogical :
              remoteLogical.val < currentLogical.val
          · simp [minerva.kairos.clock.fold.advance, remoteBeforeLogical,
              readingBefore, lift] at folded
            simpa [maxPair, logicalBefore] using
              pair_eq_incrementPair_of_result currentPhysical currentLogical
                _ _ step.advance folded
          · have logical_eq : currentLogical = remoteLogical :=
              UScalar.eq_of_val_eq (by omega)
            rw [← logical_eq] at folded
            simp [minerva.kairos.clock.fold.advance, readingBefore, lift]
              at folded
            simpa [maxPair, logicalBefore] using
              pair_eq_incrementPair_of_result currentPhysical currentLogical
                _ _ step.advance folded

/-- A low-reading admitted receive obeys the packed rank recurrence. -/
theorem AdmittedStep.rank_eq_receiveStep_of_low
    {target : Std.U64}
    (current remote : Hlc.MachineCapacity.Committed)
    (step : AdmittedStep target (some current.pair))
    (remote_eq : step.remote = some remote.pair)
    (reading_low : step.reading.val ≤
      max current.pair.1.val remote.pair.1.val) :
    Hlc.MachineCapacity.rank
        (step.advance.physical, step.advance.logical) =
      Hlc.RankCapacity.receiveStep
        (Hlc.MachineCapacity.rank current.pair)
        (Hlc.MachineCapacity.rank remote.pair) := by
  have pairEq := step.position_eq_incrementPair_of_low
    current remote remote_eq reading_low
  have below : Hlc.MachineCapacity.rank
        (incrementPair (maxPair current.pair remote.pair).1
          (maxPair current.pair remote.pair).2) <
      target.val * Hlc.MachineCapacity.logicalSlots := by
    rw [← pairEq]
    exact step.below
  calc
    Hlc.MachineCapacity.rank
        (step.advance.physical, step.advance.logical) =
        Hlc.MachineCapacity.rank
          (incrementPair (maxPair current.pair remote.pair).1
            (maxPair current.pair remote.pair).2) :=
      congrArg Hlc.MachineCapacity.rank pairEq
    _ = Hlc.MachineCapacity.rank (maxPair current.pair remote.pair) + 1 :=
      rank_incrementPair _ _ (maxCommitted current remote).logical_lt below
    _ = max (Hlc.MachineCapacity.rank current.pair)
        (Hlc.MachineCapacity.rank remote.pair) + 1 := by
      rw [rank_maxPair]
    _ = Hlc.RankCapacity.receiveStep
        (Hlc.MachineCapacity.rank current.pair)
        (Hlc.MachineCapacity.rank remote.pair) := by
      rfl

/-- A low-reading local send commits the machine successor. -/
theorem AdmittedStep.position_eq_incrementPair_of_send_low
    {target : Std.U64}
    (current : Hlc.MachineCapacity.Committed)
    (step : AdmittedStep target (some current.pair))
    (remote_eq : step.remote = none)
    (reading_low : step.reading.val ≤ current.pair.1.val) :
    (step.advance.physical, step.advance.logical) =
      incrementPair current.pair.1 current.pair.2 := by
  rcases current with ⟨⟨physical, logical⟩, _⟩
  simp only at remote_eq reading_low ⊢
  have folded := step.folded
  rw [remote_eq] at folded
  by_cases reading_eq : step.reading = physical
  · rw [reading_eq] at folded
    simp [minerva.kairos.clock.fold.advance, lift] at folded
    exact pair_eq_incrementPair_of_result physical logical
      _ _ step.advance folded
  · have reading_before : step.reading.val < physical.val := by
      have values_ne : step.reading.val ≠ physical.val := by
        intro equal
        exact reading_eq (UScalar.eq_of_val_eq equal)
      omega
    simp [minerva.kairos.clock.fold.advance, reading_before, lift] at folded
    exact pair_eq_incrementPair_of_result physical logical
      _ _ step.advance folded

/-- A low-reading admitted local send advances by one packed rank. -/
theorem AdmittedStep.rank_eq_successor_of_send_low
    {target : Std.U64}
    (current : Hlc.MachineCapacity.Committed)
    (step : AdmittedStep target (some current.pair))
    (remote_eq : step.remote = none)
    (reading_low : step.reading.val ≤ current.pair.1.val) :
    Hlc.MachineCapacity.rank
        (step.advance.physical, step.advance.logical) =
      Hlc.MachineCapacity.rank current.pair + 1 := by
  have pair_eq := step.position_eq_incrementPair_of_send_low
    current remote_eq reading_low
  have below : Hlc.MachineCapacity.rank
        (incrementPair current.pair.1 current.pair.2) <
      target.val * Hlc.MachineCapacity.logicalSlots := by
    rw [← pair_eq]
    exact step.below
  calc
    Hlc.MachineCapacity.rank
        (step.advance.physical, step.advance.logical) =
        Hlc.MachineCapacity.rank
          (incrementPair current.pair.1 current.pair.2) :=
      congrArg Hlc.MachineCapacity.rank pair_eq
    _ = Hlc.MachineCapacity.rank current.pair + 1 :=
      rank_incrementPair _ _ current.logical_lt below

/-- The committed safe-prefix endpoint of an admitted step. -/
def AdmittedStep.position {target : Std.U64}
    {prior : Option (Std.U64 × Std.U16)}
    (step : AdmittedStep target prior) : Hlc.MachineCapacity.BelowReset target where
  pair := (step.advance.physical, step.advance.logical)
  logical_lt := step.logical_lt
  below := step.below

/-- A fresh step below the target is admitted without logical headroom use. -/
def AdmittedStep.ofFresh {target : Std.U64}
    {prior : Option (Std.U64 × Std.U16)}
    (step : Hlc.SequentialTrace.FreshStep prior)
    (reading_lt : step.reading.val < target.val) :
    AdmittedStep target prior where
  toExactStep := step.toExactStep
  logical_lt := by
    change (0#u16).val < Hlc.MachineCapacity.logicalSlots
    simp [Hlc.MachineCapacity.logicalSlots_eq]
  below := by
    change Hlc.MachineCapacity.rank (step.reading, 0#u16) <
      target.val * Hlc.MachineCapacity.logicalSlots
    simp [Hlc.MachineCapacity.rank, Hlc.MachineCapacity.logicalSlots_eq]
    omega

/-- Admission fixes the exact trace endpoint to the typed safe position. -/
theorem AdmittedStep.after_eq_position {target : Std.U64}
    {prior : Option (Std.U64 × Std.U16)}
    (step : AdmittedStep target prior) :
    step.toExactStep.after = some step.position.pair := by
  rfl

/-- An explicit normalization call that initializes a packed trace. -/
structure Seed (target : Std.U64) where
  reading : Std.U64
  reading_lt : reading.val < target.val

/-- The fresh generated input selected by a packed seed. -/
def Seed.freshStep {target : Std.U64} (seed : Seed target) :
    Hlc.SequentialTrace.FreshStep none where
  reading := seed.reading
  remote := none
  priorBefore := by simp [Hlc.BelowReading]
  remoteBefore := by simp [Hlc.BelowReading]

/-- A packed seed is an admitted exact fold step from an uninitialized clock. -/
def Seed.admittedStep {target : Std.U64} (seed : Seed target) :
    AdmittedStep target none :=
  AdmittedStep.ofFresh seed.freshStep seed.reading_lt

/-- A packed seed commits the normalized logical-zero position. -/
theorem Seed.position_eq {target : Std.U64} (seed : Seed target) :
    seed.admittedStep.position.pair = (seed.reading, 0#u16) := by
  rfl

/-- One exact generated local send in the admitted low-reading prefix. -/
structure SendStep {target : Std.U64}
    (current : Hlc.MachineCapacity.BelowReset target) where
  admittedStep : AdmittedStep target (some current.pair)
  remoteEq : admittedStep.remote = none
  readingLow : admittedStep.reading.val ≤ current.pair.1.val

/-- The admitted endpoint of a generated local send. -/
def SendStep.position {target : Std.U64}
    {current : Hlc.MachineCapacity.BelowReset target}
    (step : SendStep current) : Hlc.MachineCapacity.BelowReset target :=
  step.admittedStep.position

/-- A generated local send advances by one packed rank. -/
theorem SendStep.rank_position {target : Std.U64}
    {current : Hlc.MachineCapacity.BelowReset target}
    (step : SendStep current) :
    Hlc.MachineCapacity.rank step.position.pair =
      Hlc.MachineCapacity.rank current.pair + 1 := by
  exact step.admittedStep.rank_eq_successor_of_send_low
    current.toCommitted step.remoteEq step.readingLow

/-- An exact finite prefix of generated low-reading local sends. -/
inductive SendTrace {target : Std.U64} :
    Hlc.MachineCapacity.BelowReset target → Nat →
      Hlc.MachineCapacity.BelowReset target → Type
  | nil (state : Hlc.MachineCapacity.BelowReset target) :
      SendTrace state 0 state
  | cons {current final : Hlc.MachineCapacity.BelowReset target} {count : Nat}
      (step : SendStep current)
      (rest : SendTrace step.position count final) :
      SendTrace current count.succ final

/-- The committed position of the indexed send in a nonempty trace. -/
def SendTrace.positionAt {target : Std.U64}
    {initial final : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (trace : SendTrace initial count final) (index : Fin count) :
    Hlc.MachineCapacity.BelowReset target :=
  match trace, index with
  | .cons step _, ⟨0, _⟩ => step.position
  | .cons _ rest, ⟨index + 1, bound⟩ =>
      rest.positionAt ⟨index, by omega⟩

/-- The endpoint rank records the exact number of generated sends. -/
theorem SendTrace.rank_final {target : Std.U64}
    {initial final : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (trace : SendTrace initial count final) :
    Hlc.MachineCapacity.rank final.pair =
      Hlc.MachineCapacity.rank initial.pair + count := by
  induction trace with
  | nil => simp
  | cons step rest ih =>
      rw [ih, step.rank_position]
      omega

/-- Trace indices carry the corresponding one-based packed ranks. -/
theorem SendTrace.rank_positionAt {target : Std.U64}
    {initial final : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (trace : SendTrace initial count final) (index : Fin count) :
    Hlc.MachineCapacity.rank (trace.positionAt index).pair =
      Hlc.MachineCapacity.rank initial.pair + index.val + 1 := by
  induction trace with
  | nil => exact Fin.elim0 index
  | @cons current final priorCount step rest ih =>
      rcases index with ⟨_index | index, bound⟩
      · simp [positionAt, step.rank_position]
      · rw [positionAt, ih]
        rw [step.rank_position]
        change Hlc.MachineCapacity.rank current.pair + 1 + index + 1 =
          Hlc.MachineCapacity.rank current.pair + (index + 1) + 1
        omega

/-- Exact reachability composes through a local-send trace. -/
theorem SendTrace.reachable {target : Std.U64}
    {initial final : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (trace : SendTrace initial count final)
    (reachable : Hlc.SequentialTrace.Reachable (some initial.pair)) :
    Hlc.SequentialTrace.Reachable (some final.pair) := by
  induction trace with
  | nil => exact reachable
  | cons step rest ih =>
      apply ih
      change Hlc.SequentialTrace.Reachable
        (some step.admittedStep.position.pair)
      rw [← step.admittedStep.after_eq_position]
      exact Hlc.SequentialTrace.Reachable.next reachable
        step.admittedStep.reading step.admittedStep.remote
        step.admittedStep.advance step.admittedStep.folded

/-- A generated local-send prefix with its endpoint existentially packaged. -/
structure SendPrefix {target : Std.U64}
    (initial : Hlc.MachineCapacity.BelowReset target) (count : Nat) where
  final : Hlc.MachineCapacity.BelowReset target
  trace : SendTrace initial count final

/-- The indexed position in a packaged send prefix. -/
def SendPrefix.positionAt {target : Std.U64}
    {initial : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (sends : SendPrefix initial count) (index : Fin count) :
    Hlc.MachineCapacity.BelowReset target :=
  sends.trace.positionAt index

/-- A packaged prefix endpoint advances by its exact length. -/
theorem SendPrefix.rank_final {target : Std.U64}
    {initial : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (sends : SendPrefix initial count) :
    Hlc.MachineCapacity.rank sends.final.pair =
      Hlc.MachineCapacity.rank initial.pair + count :=
  sends.trace.rank_final

/-- Packaged prefix indices expose their exact one-based rank. -/
theorem SendPrefix.rank_positionAt {target : Std.U64}
    {initial : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (sends : SendPrefix initial count) (index : Fin count) :
    Hlc.MachineCapacity.rank (sends.positionAt index).pair =
      Hlc.MachineCapacity.rank initial.pair + index.val + 1 :=
  sends.trace.rank_positionAt index

/-- Reachability composes through a packaged send prefix. -/
theorem SendPrefix.reachable {target : Std.U64}
    {initial : Hlc.MachineCapacity.BelowReset target} {count : Nat}
    (sends : SendPrefix initial count)
    (reachable : Hlc.SequentialTrace.Reachable (some initial.pair)) :
    Hlc.SequentialTrace.Reachable (some sends.final.pair) :=
  sends.trace.reachable reachable

/-! Admission adds no assumptions beyond the exact fold witness and bounds. -/

/-- info: 'Hlc.PackedTrace.rank_incrementPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_incrementPair

/-- info: 'Hlc.PackedTrace.rank_maxPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rank_maxPair

/-- info: 'Hlc.PackedTrace.AdmittedStep.position_eq_incrementPair_of_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmittedStep.position_eq_incrementPair_of_low

/-- info: 'Hlc.PackedTrace.AdmittedStep.rank_eq_receiveStep_of_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmittedStep.rank_eq_receiveStep_of_low

/-- info: 'Hlc.PackedTrace.AdmittedStep.position_eq_incrementPair_of_send_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AdmittedStep.position_eq_incrementPair_of_send_low

/-- info: 'Hlc.PackedTrace.AdmittedStep.rank_eq_successor_of_send_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmittedStep.rank_eq_successor_of_send_low

/-- info: 'Hlc.PackedTrace.AdmittedStep.after_eq_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AdmittedStep.after_eq_position

/-- info: 'Hlc.PackedTrace.Seed.position_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Seed.position_eq

/-- info: 'Hlc.PackedTrace.SendStep.rank_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendStep.rank_position

/-- info: 'Hlc.PackedTrace.SendTrace.rank_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendTrace.rank_final

/-- info: 'Hlc.PackedTrace.SendTrace.rank_positionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendTrace.rank_positionAt

/-- info: 'Hlc.PackedTrace.SendTrace.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendTrace.reachable

/-- info: 'Hlc.PackedTrace.SendPrefix.rank_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendPrefix.rank_final

/-- info: 'Hlc.PackedTrace.SendPrefix.rank_positionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendPrefix.rank_positionAt

/-- info: 'Hlc.PackedTrace.SendPrefix.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SendPrefix.reachable

end Hlc.PackedTrace
