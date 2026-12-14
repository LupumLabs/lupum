/- The trusted interface to the `core::num::NonZero` external family.

   Aeneas leaves the NonZero operations external: charon does not
   translate their `core` bodies, so this layer must define them. The
   definitions below therefore sit on the trusted boundary of the
   extraction: theorems about the extracted span code hold relative to
   this model of `NonZero`, not to a mechanized translation of core's
   own implementations. Three disciplines keep that boundary narrow.

   1. Every operation is a definition, never a logical axiom. Its
      correspondence with Rust remains an external assumption.
   2. The model is the smallest intended one: the subtype of nonzero
      words, operations total on it. The mapping from each definition
      to its Rust name is recorded beside it in Span/FunsExternal.lean.
   3. Span/Proofs.lean pins the model's algebra: the mk?/denote round
      trips, and the agreement of every
      comparison operation (ble, bgt, beq, cmp, min, max) with the
      natural-number order through denote. The lemmas validate the
      model against its stated intent; correspondence with core's
      unextracted Rust bodies is by inspection, not mechanization.

   The generic signatures quantify over the primitive type `T` and the
   niche type `Inner`, so a direct definition cannot name the zero of
   `T`. This class carries the operations for one `(T, Inner)` pair;
   the external definitions dispatch through it with an
   instance-implicit argument, so the generated call sites elaborate
   unchanged. The only instance is `(U64, NonZeroU64Inner)`, in
   Span/TypesExternal.lean. -/
import Aeneas

namespace MinervaExtract

/-- The operations the extracted span code needs from `NonZero<T>`. -/
class NonZeroModel (T : Type) (Inner : Type) where
  /-- The carried primitive value (`NonZero::get`). -/
  denote : Inner → T
  /-- The checked constructor (`NonZero::new`): `some` exactly on nonzero input. -/
  mk? : T → Option Inner
  /-- `PartialOrd::le` on the carried values. -/
  ble : Inner → Inner → Bool
  /-- `PartialOrd::gt` on the carried values. -/
  bgt : Inner → Inner → Bool
  /-- `PartialEq::eq` on the carried values. -/
  beq : Inner → Inner → Bool
  /-- `Ord::cmp` on the carried values. -/
  cmp : Inner → Inner → Ordering
  /-- `Ord::min`: the first argument on ties, as in `core`. -/
  min : Inner → Inner → Inner
  /-- `Ord::max`: the second argument on ties, as in `core`. -/
  max : Inner → Inner → Inner

end MinervaExtract
