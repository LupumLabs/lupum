# Actual observed payload support

`DotFunObserved.complete` constructs an actual normal generated return
`ok (inputStore, observed)`. The returned store is literally the complete input
payload store. The observed context is canonical and denotes exactly its tagged
keys; this is normal-return existence, not a description conditional on success.

The captured public method uses `for &dot in self.entries.keys()` under its
unchanged Clone bound. This enumerates the same keys as the former DotStore
dots forwarding call, with no payload clone. The cfg(doc) import preserves all
rustdoc links. A private consuming u8 selector calls that actual method.

Six core and nine example guards allow only standard Lean axioms. Controls cover
empty/concurrent support, sparse MAX, a dense prefix, selected-loop gap closure,
payload independence, tombstones, omitted keys and whole-held-context faults.
The context bridge retains the actual observed, insertion and in-place returns.

Keys and its two operations move unchanged from Epoch to the shared VersionVector
type and CollectionModel owners. DotFun reuses Station's identical Dot/nonzero
declarations and functions rather than introducing duplicate carriers.

NativeCollectionModelAdequacy, NativeLoanModelAdequacy, TranslationAdequacy and
SourceToBinaryPreservation remain independent. No complete Composer callback,
payload survivor merge, native reader/refusal, allocator-to-receipt, historical
issuance, frontend exhaustion or full assignment theorem is asserted. The
separate scalar caller capture remains refused by pinned Aeneas.

Build `Minerva.Verification.DotFunObserved` and
`Minerva.Verification.DotFunObservedExamples`; run the focused Rust
`dot_fun_observed` target and the two `dot_fun_observed_` hygiene checks.
Keep `intuitif_operational_producer_fast_controls` explicitly skipped.
