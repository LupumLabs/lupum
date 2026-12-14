/- Executable intrinsic models and explicit hash boundaries for Titania. -/
import Aeneas
import Span.Model
import Titania.Types
import MinervaOrder.HistoryTreeWidth

open Aeneas Aeneas.Std Result ControlFlow Error
open MinervaExtract (NonZeroModel)
open MinervaOrder.HistoryTree
open titania

set_option linter.dupNamespace false

private theorem trailingZeros_u64_u32 (value : Std.U64) :
    (if value.val = 0 then 64 else trailingZeros value.val) < 2 ^ 32 := by
  split
  · norm_num
  · rename_i nonzero
    have width := trailingZeros_lt_width nonzero value.hBounds
    norm_num at width ⊢
    omega

private theorem trailingOnes_u64_u32 (value : Std.U64) :
    trailingOnes value.val < 2 ^ 32 := by
  have bound : value.val + 1 < 2 ^ 65 := by
    have := value.hBounds
    norm_num at this ⊢
    omega
  have width := trailingOnes_lt_width bound
  omega

private theorem ilog2_u32 (value : Std.Usize) (nonzero : value.val ≠ 0) :
    Nat.log 2 value.val < 2 ^ 32 := by
  have width := Nat.log_lt_of_lt_pow nonzero value.hBounds
  cases System.Platform.numBits_eq <;> norm_num at width ⊢ <;> omega

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (value : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner :=
  ok value

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner]
    (value : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T :=
  ok (model.denote value)

@[rust_fun "core::num::{u64}::trailing_zeros"]
def core.num.U64.trailing_zeros (value : Std.U64) : Result Std.U32 :=
  ok (Std.U32.ofNatCore
    (if value.val = 0 then 64 else trailingZeros value.val)
    (trailingZeros_u64_u32 value))

@[rust_fun "core::num::{u64}::trailing_ones"]
def core.num.U64.trailing_ones (value : Std.U64) : Result Std.U32 :=
  ok (Std.U32.ofNatCore (trailingOnes value.val) (trailingOnes_u64_u32 value))

@[rust_fun "core::num::{usize}::ilog2"]
def core.num.Usize.ilog2 (value : Std.Usize) : Result Std.U32 :=
  if nonzero : value.val ≠ 0 then
    ok (Std.U32.ofNatCore (Nat.log 2 value.val) (ilog2_u32 value nonzero))
  else
    fail panic

@[rust_fun "core::num::{u64}::is_power_of_two"]
def core.num.U64.is_power_of_two (value : Std.U64) : Result Bool :=
  ok (decide value.val.isPowerOfTwo)

@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::into_boxed_slice"]
def alloc.vec.Vec.into_boxed_slice
    {T : Type} (_A : Type) (values : alloc.vec.Vec T) : Result (Slice T) :=
  ok ⟨values.val, values.property⟩

/-- SHA-256 of the empty byte string. -/
axiom tree.empty_digest : Result tree.Sha256Digest

/-- SHA-256 of `0x00 || entry`. -/
axiom tree.leaf_hash : Slice Std.U8 → Result tree.LeafHash

/-- SHA-256 of `0x01 || left || right`. -/
axiom tree.node_hash :
  tree.Sha256Digest → tree.Sha256Digest → Result tree.Sha256Digest
