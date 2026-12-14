# Actual local-event preflight

The private production `preflight_local_context` reads the requested writer's
high water and checks that the event is exactly its next counter below U64 MAX.
That fresh branch reads the existing summary and structural counts, checks
stations, then exceptions, then live bindings. It performs no clone, insertion or
collection construction. Every other dot executes the retained actual
`preflight_context` clone/insert body. Owner delegates to the wrapper; public
signatures and arbitrary-dot behavior are preserved under the stated invariants.

`FreshCounts.insert_fresh_counts` constructs the actual insertion return from
whole canonicality and `counter = high_water + 1`. Stored stations increase by
one exactly when the writer is absent. Stored exceptions increase by one exactly
when the writer row has exceptions. The proof uses the actual stored row,
canonical extensionality and the owning `Station.Proofs.dot_set_insert_decompose`
Entry seam. It does not enumerate a compact prefix or duplicate the insertion
protocol. Stored empty rows are excluded explicitly; sparse zero-floor rows are
supported. A fresh counter cannot extend U64 MAX.

`LocalPreflight` proves the actual captured summary closure/dictionary/getters,
the exact freshness guard, and both actual preflight results. `fresh_complete`
constructs the insertion and both equal ordinary outcomes, retaining the original
context. `equivalent` handles arbitrary supplied dots by either this proof or
literal fallback equality. `next_dot_complete` composes the actual next-dot
return below MAX with both preflight contacts. No complete Owner, assignment,
set-edit or Composer execution is asserted.

The ordinary `LimitExceeded` resource, limit and required fields are unchanged,
including station-before-exception-before-live precedence. Native exception
counts retain `min(storedExceptions, usize::MAX)` and the actual saturating sparse
increment. Station counts widen to u128 before adding the missing-writer bit.
`station_increment_complete` proves this arithmetic remains normal at usize MAX;
`fresh_station_refusal` proves an early station refusal without any exception
length premise.

Whole canonicality includes unique ordered keys and nonempty canonical rows.
Input `Within` and fresh projected `Within` are explicit equivalence premises,
covering each individual native collection length. Total exception count may
exceed usize MAX. An oversized model length remains an outer Aeneas failure;
widened ordinary refusal does not make such a container realizable. At a maximal
exception ceiling, saturation remains observable and no unsaturated total bound
is inferred. Counter exhaustion occurs separately in the earlier Owner caller.

Generated `StationSummary.Types/Funs` owns the actual two type declarations and
six function/dictionary declarations. The maintained structural generator checks
the entire sixteen-type admission and five-type reader inventories against their
canonical owners, checks reused functions and cross-capture bodies, and retains
selected declaration bodies unchanged. Its 32 no-Python mutation controls include
summary carrier, closure alias, getter and reused high-water changes.

Six FreshCounts guards and ten LocalPreflight guards allow only their exact
recorded standard Lean axioms. The example controls cover sparse zero floors,
empty/zero limits, exact boundaries, refusal precedence and retained state,
dense near-MAX, dense/sparse MAX fallback, stored-empty-row rejection, symbolic
saturation, widened MAX station arithmetic, model failure and nonfresh gap closure.
Native boundary/property controls compare exact old/new Results, actual projected
counts and unchanged input. Source inspection establishes fresh-path allocation
removal; native allocation measurement, native collection realization, shared
loans, translation and source-to-binary adequacy remain separate.

From `proofs/`:

```sh
./verify-lean.sh Minerva.Verification.Rhapsody.FreshCounts Minerva.Verification.Rhapsody.LocalPreflight Minerva.Verification.Rhapsody.LocalPreflightExamples
AENEAS_ROOT=/path/to/pinned/aeneas ./MinervaExtract/extract-structural-admission.sh
```

From the repository root:

```sh
cargo +1.98.0 test --locked --offline -p rhapsody --lib allocation_free_preflight_ -- --skip intuitif_operational_producer_fast_controls
```

The existing EpochBasis Python wrapper remains excluded by review policy.
These proofs stay outside the public umbrella and introduce no new axioms or pins.
