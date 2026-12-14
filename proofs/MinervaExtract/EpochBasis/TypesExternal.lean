/- Concrete nonzero and borrowed-chunk carriers; collections reuse Station's model. -/
import Station.TypesExternal
import EpochBasis.MapRangeModel
import EpochBasis.ChunksModel

open Aeneas Aeneas.Std

@[rust_type "core::num::niche_types::NonZeroU32Inner"]
def core.num.niche_types.NonZeroU32Inner : Type :=
  { value : Std.U32 // value.val ≠ 0 }
