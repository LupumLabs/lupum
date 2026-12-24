# Generated DotSet next-dot read

This models the source as of `ce8cfe73e`, with a `BTreeSet` of exceptions, as in
minerva 0.3.14. The shipped `DotSet` holds runs, which nothing here covers yet.

`Minerva.Verification.DotSetNextDot` proves correspondence for the actual
`DotSet::next_dot` body and the private consuming
`reads::dot_set_next_dot_extraction_root`. The selector returns the unchanged
context and actual dot. The enrolled `high_water_of` spells its existing lookup
as an explicit match, following the modeled Option path in the pinned translator.
`next_dot` and its rustdoc are unchanged. The original function-item `map_or`
spelling refused the pinned region-hierarchy check; no compiler or LLBC repair
was used to enroll this equivalent source spelling.

`next_dot_normal` constructs the actual generated method's normal return for
every executable context and station. Its station is the requested station and
its positive counter is `min(MAX, 1 + H)`, where `H` is that station's high water.
`next_dot_complete` retains the identical context owner beside that actual return.
Canonical input and `H < MAX` give `H + 1` and absence from represented support
in `next_dot_fresh`. `next_dot_saturated` instead constructs a normal MAX return
already represented in the context when `H = MAX`; no canonical premise is
needed for that supported reissuance. The operation does not reject saturation.

The proof reuses Station's executable carriers, ordered lookup, `highWaterWord`,
checked row observation and high-water bound. The reached MIN/saturating_add
models live in the existing common `Station.FunsExternal` owner. MIN now uses
the explicit positive word from `ScalarLiterals`; its numeric value and the
saturating-add body are unchanged. Both consumers already import that owner. The
captured `Dot.new` is byte-identical to the old EpochBasis declaration and is
shared through `Station.Funs` and the existing EpochBasis sharing manifest.
There is no new carrier, replacement allocator or Station-to-EpochBasis import.

The core imports exactly `Station.Observations`, `ScalarLiterals` and
`Minerva.Order.FiniteSupportMembership`; its examples import only the core.
`verify-lean.sh` checks those exact leaves and every local import edge in the
Station observation closure. The existing `Minerva.Verification.*` Lake glob
builds them without public umbrella imports. The owning guard table and hygiene
tests pin 11 core and nine example guards. The example controls cover empty and
missing stations, dense prefix, sparse high exception, irrelevant other stations,
MAX-1 freshness, supported MAX reissuance, rejection of unconditional freshness
at MAX, and repeated reads of the retained context. The private selector is
classified as a transport in `dot-set-producers.tsv` from enrollment onward.

`dot-set-next-dot-strict-roots.tsv` pins ten original correspondence roots to
exactly `propext` and `Quot.sound`, including the normal return, exact capped
increment, represented-support bound, nonsaturated freshness and supported MAX
reissuance. The original statements and premises remain intact. The legacy
`NonzeroModel.minimum_exact` numeral statement retains its separate exact guard
with `Classical.choice`; it is not a designated strict root.

The support constructors use the existing Finset carrier with explicit finite
proofs. `Minerva.Order.FiniteSupportCompatibility` proves equality with the old
library operations, while `StationSupportCompatibility` proves complete
function equality for `exceptionDots`, `denote`, `taggedRow`, `denoteRows`,
`denoteWhole` and `WholeCanonical`. These controls retain the original
choice-bearing definitions and stay outside the core's imports. Their exact
guards and the scalar/support guards are recorded in
`constructive-next-dot-support-guard-counts.tsv`. No source-acquisition or
callback-certificate hierarchy is imported.

The existing in-place, observed-support and Rhapsody example leaves use the
separate exact compatibility equalities as local simplification rules. This
keeps their original examples and theorem statements while adapting proofs that
rewrote the old constructors. Station extensionality and the Rhapsody core
count/cardinality proofs instead use constructive membership and finite-map
cardinality directly; they do not import the compatibility leaf. The strict
root check walks transitive local imports as well as the core's direct imports.

`NativeCollectionModelAdequacy`, `NativeNonzeroPrimitiveAdequacy`,
`TranslationAdequacy` and `SourceToBinaryPreservation` remain independent premises.
Model laws and standard Lean axiom footprints do not verify native `core`/`alloc`,
NonZero representation, borrow/resource effects or frontend execution. Freshness
is relative to canonical represented support. `HistoricalIssuedSupportDiscipline`,
`CallerContextStability` and `FrontendExhaustionGuard` remain separate: this slice
does not prove historical issuance uniqueness, reservation, Owner's exhaustion
refusal, Composer's stable re-read or either full caller transition. No governed
ledger claim is created or broadened by this correspondence enrollment.

From `proofs/`, run the focused targets:

```sh
lake build Minerva.Verification.DotSetNextDot Minerva.Verification.DotSetNextDotExamples Minerva.Verification.StationSupportCompatibility
./verify-lean.sh --check-imports-only
```

From the repository root, run the focused guards and census:

```sh
cargo test --test proof_hygiene dot_set_next_dot -- --skip intuitif_operational_producer_fast_controls
cargo test --test proof_hygiene constructive_next_dot -- --skip intuitif_operational_producer_fast_controls
cargo test --test marcellus dot_set_producer_surface_is_classified -- --skip intuitif_operational_producer_fast_controls
cargo test --lib next_dot --no-default-features -- --skip intuitif_operational_producer_fast_controls
```

The shared scalar/support boundary also requires the complete Station target,
the `Rhapsody.Context`, `Rhapsody.FreshCounts` and `Rhapsody.LocalPreflight`
verification leaves and their examples, plus affected EpochBasis consumer checks:
`SlotBuffers`, `RefoundImages`, `RefoundDecode`, `RefoundMap` and
`ArenaConstruction`, alongside their generated/external dependencies. Full
Station selected regeneration must compare complete declaration blocks against
the current baseline before adoption. The maintained `extract.sh` normalization pins
the complete generated `high_water_of` body and changes only its missing-row zero
to `ScalarLiterals.zeroU64`; changed bodies, duplicate declarations and branches
from another declaration refuse. `test-normalize-station-zero.sh` checks those
boundaries. Regeneration uses the existing translator and dependency pins.
