/-
Machine representation for the finite packed-HLC rank domain.

The logical maximum is a carry sentinel, not a committed value. A reserved
physical target is likewise excluded from admitted pre-final positions.
-/
import Hlc.RankCapacity
import Hlc.Types

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace Hlc.MachineCapacity

/-- Number of committed logical values at each physical level. -/
def logicalSlots : Nat := core.num.U16.MAX.val

theorem logicalSlots_eq : logicalSlots = 65535 := by
  simp [logicalSlots, core.num.U16.MAX, Std.U16.rMax]

/-- The machine HLC's committed logical capacity. -/
def capacity : Hlc.RankCapacity.LogicalCapacity where
  slots := logicalSlots
  slots_pos := by rw [logicalSlots_eq]; omega

/-- The machine HLC's finite physical and committed-logical bounds. -/
def bounds : Hlc.RankCapacity.FiniteBounds where
  physicalMax := Std.U64.max
  capacity := capacity

/-- Rank of a raw machine pair, meaningful when its logical value is committed. -/
def rank (position : Std.U64 × Std.U16) : Nat :=
  position.1.val * logicalSlots + position.2.val

/-- A machine HLC pair whose logical value is not the carry sentinel. -/
structure Committed where
  pair : Std.U64 × Std.U16
  logical_lt : pair.2.val < logicalSlots

/-- Convert a committed machine pair to the total finite-rank model. -/
def Committed.toStamp (position : Committed) : Hlc.RankCapacity.Stamp bounds where
  physical := ⟨position.pair.1.val, by
    have bounded := UScalar.hBounds position.pair.1
    simp only [bounds, Std.U64.max, Std.U64.numBits,
      UScalarTy.U64_numBits_eq]
    omega⟩
  logical := ⟨position.pair.2.val, position.logical_lt⟩

/-- The abstract and machine rank functions agree on committed pairs. -/
theorem Committed.toStamp_rank (position : Committed) :
    position.toStamp.rank = rank position.pair := by
  rfl

/-- A committed pair strictly below a reserved logical-zero reset. -/
structure BelowReset (target : Std.U64) extends Committed where
  below : rank pair < target.val * logicalSlots

/-- The reserved target as a finite physical value. -/
def targetFin (target : Std.U64) : Fin (bounds.physicalMax + 1) :=
  ⟨target.val, by
    have bounded := UScalar.hBounds target
    simp only [bounds, Std.U64.max, Std.U64.numBits,
      UScalarTy.U64_numBits_eq]
    omega⟩

/-- A machine-safe position inhabits the abstract below-reset type. -/
def BelowReset.toAbstract {target : Std.U64} (position : BelowReset target) :
    Hlc.RankCapacity.BelowReset bounds (targetFin target) where
  stamp := position.toCommitted.toStamp
  below := position.below

/-- Remaining machine headroom is positive. -/
theorem BelowReset.budget_pos {target : Std.U64}
    (position : BelowReset target) :
    0 < target.val * logicalSlots - rank position.pair := by
  exact Nat.sub_pos_iff_lt.mpr position.below

/-- A below-reset rank has a physical component strictly before the target. -/
theorem BelowReset.physical_lt {target : Std.U64}
    (position : BelowReset target) : position.pair.1.val < target.val := by
  have logicalNonnegative : 0 ≤ position.pair.2.val := Nat.zero_le _
  have below := position.below
  rw [rank, logicalSlots_eq] at below
  omega

/-! The representation bridge adds no assumptions. -/

/-- info: 'Hlc.MachineCapacity.logicalSlots_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms logicalSlots_eq

/-- info: 'Hlc.MachineCapacity.Committed.toStamp_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Committed.toStamp_rank

/-- info: 'Hlc.MachineCapacity.BelowReset.budget_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BelowReset.budget_pos

/-- info: 'Hlc.MachineCapacity.BelowReset.physical_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BelowReset.physical_lt

end Hlc.MachineCapacity
