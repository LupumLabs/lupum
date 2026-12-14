/- Executable slot, construction, and shared nonzero operations. -/
import EpochBasis.Types
import Station.FunsExternal
import OptionModel
import ResultModel
import ScalarSaturation
import EpochBasis.SliceSortModel
import EpochBasis.PairModel

open Aeneas Aeneas.Std Result
open minerva
open MinervaExtract (NonZeroModel)

@[rust_const
  "core::num::nonzero::{core::num::nonzero::NonZero<u64, core::num::niche_types::NonZeroU64Inner>}::MAX"]
def core.num.nonzero.NonZeroU64NonZeroU64Inner.MAX :
    Result core.num.niche_types.NonZeroU64Inner := ok ⟨18446744073709551615#u64, by decide⟩

private theorem bit_count_bound (value : BitVec 64) (count accumulator : Nat) :
    value.cpopNatRec count accumulator ≤ count + accumulator := by
  induction count generalizing accumulator with
  | zero => simp [BitVec.cpopNatRec]
  | succ count ih =>
      simp only [BitVec.cpopNatRec]
      exact le_trans (ih _) (by
        cases value.getLsbD count <;> simp
        omega)

@[rust_fun "core::num::{u64}::count_ones"]
def core.num.U64.count_ones (value : Std.U64) : Result Std.U32 :=
  ok (Std.U32.ofNatCore (value.bv.cpopNatRec 64 0) (by
    have bound := bit_count_bound value.bv 64 0
    scalar_tac))

theorem EpochBasis.count_ones_spec (value : Std.U64) :
    core.num.U64.count_ones value
      ⦃ count => count.val = value.bv.cpop.toNat ∧ count.val ≤ 64 ⦄ := by
  have bound := bit_count_bound value.bv 64 0
  simp only [core.num.U64.count_ones, WP.spec_ok, U32.ofNatCore_val_eq]
  constructor
  · rw [BitVec.cpop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · omega

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop {T : Type} (_A : Type) (values : alloc.vec.Vec T) :
    Result (Option T × alloc.vec.Vec T) :=
  ok (values.val.getLast?, ⟨values.val.dropLast, by
    have bound := values.property
    simp only [List.length_dropLast]
    omega⟩)

@[rust_fun
  "core::num::nonzero::{core::cmp::PartialEq<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>, core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::eq"]
def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
    {T Inner : Type} (_zeroable : core.num.nonzero.ZeroablePrimitive T Inner)
    [model : NonZeroModel T Inner] (_partialEq : core.cmp.PartialEq T T)
    (left right : core.num.nonzero.NonZero T Inner) : Result Bool :=
  ok (model.beq left right)

@[rust_fun
  "core::num::nonzero::{core::cmp::PartialEq<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>, core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::ne"]
def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.ne
    {T Inner : Type} (zeroable : core.num.nonzero.ZeroablePrimitive T Inner)
    [NonZeroModel T Inner] (partialEq : core.cmp.PartialEq T T)
    (left right : core.num.nonzero.NonZero T Inner) : Result Bool := do
  let equal ← core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
    zeroable partialEq left right
  ok (!equal)

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<u64, core::num::niche_types::NonZeroU64Inner>}::checked_add"]
def core.num.nonzero.NonZeroU64NonZeroU64Inner.checked_add
    (value : core.num.niche_types.NonZeroU64Inner) (offset : Std.U64) :
    Result (Option core.num.niche_types.NonZeroU64Inner) :=
  ok (if fits : value.val.val + offset.val ≤ Std.U64.max then
    some ⟨Std.U64.ofNatCore (value.val.val + offset.val) (by scalar_tac), by
      have positive := value.property
      simp only [Std.U64.ofNatCore_val_eq]
      omega⟩
    else none)

@[rust_fun "core::slice::{[@T]}::last_mut"]
def core.slice.Slice.last_mut {T : Type} (values : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  ok (values.val.getLast?, fun replacement =>
    match replacement with
    | none => values
    | some value => values.setAtNat (values.val.length - 1) value)

@[rust_fun
  "core::num::nonzero::{core::cmp::Ord<core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>>}::cmp"]
def core.num.nonzero.NonZero.Insts.CoreCmpOrd.cmp
    {T Inner : Type} (_zeroable : core.num.nonzero.ZeroablePrimitive T Inner)
    [model : NonZeroModel T Inner] (_ord : core.cmp.Ord T)
    (left right : core.num.nonzero.NonZero T Inner) : Result Ordering :=
  ok (model.cmp left right)

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new
    {T Inner : Type} (_zeroable : core.num.nonzero.ZeroablePrimitive T Inner)
    [model : NonZeroModel T Inner] (value : T) :
    Result (Option (core.num.nonzero.NonZero T Inner)) :=
  ok (model.mk? value)

/-- info: 'EpochBasis.count_ones_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EpochBasis.count_ones_spec

@[rust_fun
  "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    (value : Std.U64) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize value
