/- The NonZeroU64 operations for the extracted Dot identity crossing.

   The carrier and model are shared with Span, but Cargo-selected declarations
   live under `minerva`, so these three reached signatures dispatch through the
   same model in that namespace. Correspondence with Rust core remains an
   explicit external-model assumption. -/
import Aeneas
import Dot.Types
import Span.Model

open Aeneas Aeneas.Std Result
open MinervaExtract (NonZeroModel)
open minerva

set_option linter.dupNamespace false

@[rust_fun
  "core::num::niche_types::{core::clone::Clone<core::num::niche_types::NonZeroU64Inner>}::clone"]
def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (value : core.num.niche_types.NonZeroU64Inner) :
    Result core.num.niche_types.NonZeroU64Inner :=
  ok value

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::new"]
def core.num.nonzero.NonZero.new
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner] (value : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) :=
  ok (model.mk? value)

@[rust_fun
  "core::num::nonzero::{core::num::nonzero::NonZero<@T, @Clause0_NonZeroInner>}::get"]
def core.num.nonzero.NonZero.get
    {T : Type} {Clause0_NonZeroInner : Type} (_zeroable :
    core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    [model : NonZeroModel T Clause0_NonZeroInner]
    (value : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T :=
  ok (model.denote value)
