/- Exact rank and anchor construction for carried consignment slots. -/
import EpochBasis.Funs
import Hlc.StampWord

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva

namespace EpochBasis.Placement

abbrev Dot := metis.dot.Dot
abbrev Locus := metis.rhapsody.placement.Locus

def physical (rank : Std.U128) : Std.U64 :=
  UScalar.cast .U64 (⟨rank.bv >>> 64⟩ : Std.U128)

def logical (rank : Std.U128) : Std.U16 :=
  UScalar.cast .U16 ((⟨rank.bv >>> 48⟩ : Std.U128) &&& 65535#u128)

def kairotic (rank : Std.U128) : Std.U16 :=
  UScalar.cast .U16 ((⟨rank.bv >>> 32⟩ : Std.U128) &&& 65535#u128)

def station (rank : Std.U128) : Std.U32 :=
  UScalar.cast .U32 (rank &&& 4294967295#u128)

private theorem shr_i32 (rank : Std.U128) (shift : Std.I32)
    (nonnegative : 0 ≤ shift.val) (bounded : shift.toNat < 128) :
    rank >>> shift = ok ⟨rank.bv >>> shift.toNat⟩ := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, nonnegative,
    ↓reduceIte, UScalar.shiftRight,
    show UScalarTy.U128.numBits = 128 from rfl, bounded]

private theorem physical_exact (rank : Std.U128) :
    kairos.stamp.Kairos.physical rank = ok (physical rank) := by
  simp [kairos.stamp.Kairos.physical, physical,
    shr_i32 rank 64#i32 (by decide) (by decide)]

private theorem logical_exact (rank : Std.U128) :
    kairos.stamp.Kairos.logical rank = ok (logical rank) := by
  simp [kairos.stamp.Kairos.logical, logical,
    shr_i32 rank 48#i32 (by decide) (by decide), lift]

private theorem kairotic_exact (rank : Std.U128) :
    kairos.stamp.Kairos.kairotic rank = ok (kairotic rank) := by
  simp [kairos.stamp.Kairos.kairotic, kairotic,
    shr_i32 rank 32#i32 (by decide) (by decide), lift]

private theorem station_exact (rank : Std.U128) :
    kairos.stamp.Kairos.station_id rank = ok (station rank) := by
  have shifted : (1#u128 <<< 32#i32) = ok 4294967296#u128 := by rfl
  have subtracted : (4294967296#u128 - 1#u128) = ok 4294967295#u128 := by rfl
  simp [kairos.stamp.Kairos.station_id, shifted, subtracted, station, lift]

def baseRank (station : Std.U32) : Std.U128 :=
  Hlc.StampWord.packWord 0#u64 0#u16 0#u16 station

def successor (rank : Std.U128) : Std.U128 :=
  let bumped := core.num.U16.saturating_add (logical rank) 1#u16
  let (nextPhysical, nextLogical) :=
    if bumped = core.num.U16.MAX then
      (core.num.U64.saturating_add (physical rank) 1#u64, 0#u16)
    else (physical rank, bumped)
  Hlc.StampWord.packWord nextPhysical nextLogical (kairotic rank) (station rank)

/-- Every head uses the actual deterministic zero-clock station rank. -/
theorem base_rank_exact (station : Std.U32) :
    metis.rhapsody.refound.base_rank station = ok (baseRank station) := by
  simp [metis.rhapsody.refound.base_rank, Hlc.StampWord.new_eq_packWord, baseRank]

/-- A zero chain step is total even at logical rollover and the physical ceiling. -/
theorem chain_step_exact (dot : Dot) (locus : Locus) :
    metis.rhapsody.wire.snapshot.apply_chain_step
        (dot.station, dot.counter.val) locus 0#u64 =
      ok ({ anchor := .After ⟨dot.station, dot.counter.val⟩,
            rank := successor locus.rank } : Locus) := by
  simp only [metis.rhapsody.wire.snapshot.apply_chain_step, ↓reduceIte,
    physical_exact, logical_exact, station_exact, kairotic_exact,
    metis.rhapsody.wire.snapshot.pure.rank_successor, bind_tc_ok, lift,
    core.convert.IntoFrom.into,
    metis.dot.RawDot.Insts.CoreConvertFromPairU32U64.from,
    Hlc.StampWord.new_eq_packWord]
  split <;> simp_all [successor]

end EpochBasis.Placement

/-- info: 'EpochBasis.Placement.base_rank_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Placement.base_rank_exact

/-- info: 'EpochBasis.Placement.chain_step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.Placement.chain_step_exact
