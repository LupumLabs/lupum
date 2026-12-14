/- The external types for the span extraction, defined by hand.

   The template (generated/TypesExternal_Template.lean) declares these as
   axioms. This file replaces both axioms with definitions, so no theorem
   in Span/Proofs.lean rests on an unspecified type.

   `NonZeroU64Inner` is the subtype of `U64` values with nonzero natural
   view: the exact niche `core` carves. `NonZero T Inner` is `Inner`
   itself; the generic parameters survive only to match the generated
   signatures. The instance at the foot of the file is the one model the
   extracted code uses. -/
import Aeneas
import Span.Model
open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

/-- [core::num::niche_types::NonZeroU64Inner]: a machine word with a proof
    that its value is not zero. -/
@[rust_type "core::num::niche_types::NonZeroU64Inner"]
def core.num.niche_types.NonZeroU64Inner : Type := { x : Std.U64 // x.val ≠ 0 }

/-- [core::num::nonzero::NonZero]: the niche carries the whole content. -/
@[reducible, rust_type "core::num::nonzero::NonZero"]
def core.num.nonzero.NonZero (T : Type) (Clause0_NonZeroInner : Type) : Type :=
  Clause0_NonZeroInner

/-- The one model the extracted code needs: `NonZero<u64>`. Comparisons run
    on the natural view; `min`/`max` keep `core`'s tie sides. -/
instance nonZeroModelU64 : MinervaExtract.NonZeroModel Std.U64
    core.num.niche_types.NonZeroU64Inner where
  denote x := x.val
  mk? t := if h : t.val = 0 then none else some ⟨t, h⟩
  ble a b := decide (a.val.val ≤ b.val.val)
  bgt a b := decide (b.val.val < a.val.val)
  beq a b := decide (a.val.val = b.val.val)
  cmp a b :=
    if a.val.val < b.val.val then .lt
    else if a.val.val = b.val.val then .eq
    else .gt
  min a b := if a.val.val ≤ b.val.val then a else b
  max a b := if b.val.val < a.val.val then a else b
