# Actual structural admission

`StructuralReaders` proves the captured `DotSet::station_count` and
`DotSet::exceptions_len` results over the existing executable collection models.
The consuming contacts retain the literal input context. `station_count` equals
`Context.storedStations` when the map length fits `usize`. `exceptions_len` equals
`min(Context.storedExceptions, usize::MAX)` when each individual exception-set
length fits. Its total need not fit. The proof follows the actual generated loop
and saturating additions and never enumerates compact prefixes.

`RowsWithin` records the individual set-length premises; `Within` adds the map
length premise. These properties do not require canonicality. Native collection
realization remains separate. An unrepresentable model collection length yields
outer Aeneas `fail maximumSizeExceeded`; it is distinct from ordinary Rust
`Error::LimitExceeded`, which is inside an outer `ok` and retains the input packet.
The proof does not assert that oversized model containers can exist natively.

`Admission` proves the actual `ensure_count`, `check_context`, `check_state` and
private `preflight_context` returns. `LimitExceeded` retains the exact generated
`Resource`, `usize` limit and `u128` required fields. Station refusal short-circuits
before reading exceptions, and exceptions precede live bindings. The preflight
contact clones the original context, inserts the supplied event, checks that
projection, then checks live bindings. Every ordinary result returns the original
context. The production `Owner::preflight_local_event` delegates to the private
freshness-checked `preflight_local_context`; its nonfresh branch calls this exact
clone/insert body. [LocalPreflight](local-preflight-README.md) proves the fresh
branch's actual-result correspondence. Counter exhaustion remains in its separate
earlier caller.

`check_context_ok_iff_nonmax` gives exact Nat acceptance for both structural
ceilings when the exception ceiling is below MAX. At MAX the saturated exception
observation always fits; no unsaturated total bound follows. Widening `usize` to
`u128` preserves the observed value and cannot recover saturation loss.

`Admission.context_complete` composes the actual observer/insertion/in-place
returns from `EditEnvelope` with actual preflight admission. It retains the literal
payload input and `merged = projected`, then uses `Context.read_eq` to transport the
complete actual context-check outcome. Post-insertion collection representability
is an explicit premise. No preflight return is assumed. Full Owner/assign/Composer
execution, native collection/loan behavior, allocation, unwind, compiler and
source-to-binary adequacy remain outside this value-model correspondence.

The original `values().fold` reader cannot pass the pinned iterator builtin,
which lacks `fold`; the real runtime reader now uses an equivalent saturating
accumulator over the existing borrowed entry iterator. The read remains allocation
free, ordered and independent of prefix depth. No opaque primitive model or new
axiom was introduced. Initial strict failure and successful capture evidence are
kept in the isolated candidate's investigation directory.

The generated `CausalStore.Types/Funs` owns the shared actual Dotted carrier and
context accessor. EpochBasis imports that owner and `DotFun.Types` instead of
retaining duplicate carriers. Declaration bodies are compared before sharing;
other EpochBasis declarations stay unchanged. `StructuralAdmission.Types` keeps
the actual complete Rust Limits/Resource/Error types, including their payloads.

The structural sharing gate accounts for all sixteen admission type declarations
and all five reader type declarations before writing output. It compares each reused
carrier's complete declaration body against its canonical owner and checks reader
types across captures. Missing, duplicate, changed or unknown carriers are refused.
The only extra comparison normalization recognizes the exact pinned backend's
duplicate final `ZeroablePrimitive` Copy field identifier and Station's existing
primed identifier; field types, order and count must match the exact recorded pair.
Selected declarations and their uses are never rewritten by that comparison.
Station function comparisons also recognize only the complete pinned pre/post
bodies of the existing `normalize-station-zero.awk` and
`normalize-station-absorption.awk` owner normalizers. The capture retains the
original zero, one and maximum expressions; the canonical owner already uses
their definitionally equal `ScalarLiterals` forms. Rust checks this reuse at the
sharing boundary without applying a general scalar rewrite or changing retained
output. Absorption's existing `Compatibility.body_function_exact` proves the
complete original/normalized body equality by `rfl`.
`StationSummary.Types/Funs` owns the actual station summary carrier, captured
closure type/dictionary, getters and shared station read. The high-water reader
is compared against its existing Station owner in both captures. The generated
admission owner retains nine actual functions, including both preflight bodies
and both consuming preflight contacts.
The maintained generator first runs 32 native Rust controls, including
an added Dot field, changed row/context carriers, reader mismatches, uncovered
declarations and a non-name change to the pinned backend repair.
The changed high-water control targets the actual zero alias and checks that
its mutation changes the input before requiring refusal without output.
An additional regression uses four unmodified fresh capture files, checks all
seven exact outputs and refuses ten full-body mutations and a changed canonical
owner. The legacy comparison also refused these fresh scalar forms; this closes
an existing recipe omission while preserving the 32 prior controls.

There are eight reader, fifteen admission and nine example theorem guards. They
allow only the exact recorded subsets of standard Lean axioms. Examples cover zero
and exact ceilings, all three refusal positions, literal context retention, compact
MAX prefixes, symbolic saturation/MAX distinction, and model-failure separation.
Focused native controls compare the reader to the old fold through gap closure and
check exact refusal fields/order and original-context preservation.

From `proofs/`, the focused proof workflow is:

```sh
./verify-lean.sh Minerva.Verification.Rhapsody.StructuralReaders Minerva.Verification.Rhapsody.Admission Minerva.Verification.Rhapsody.AdmissionExamples EpochBasis.Types EpochBasis.Funs
```

The independent strict no-Python generation workflow is:

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ./MinervaExtract/extract-structural-admission.sh
```

The existing EpochBasis extraction wrapper and sharing precheck use Python. Their
narrow sharing manifest/import update is maintained, but that wrapper and its
Python tests are excluded from this candidate's verification under the temporary
review policy. Exact body checks and focused EpochBasis builds do not substitute
for those unrun checks.
