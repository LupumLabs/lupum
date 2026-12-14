# Canonical assignment-context composition

`Context.context_eq_inplace` proves equality of complete returned canonical
contexts from the existing generated point-insertion and actual **in-place**
merge contacts. `Context.context_eq` retains the pure-merge theorem surface.
For canonical held context `C` and observed context `O` whose support is covered
by `C`, it retains the actual three return equations and proves:

```text
insert(C, d) = projected
insert(O, d) = delta
merge_from(C, delta) = merged
merged = projected
```

No freshness assumption is needed for this absorption law. `Context.complete_inplace`
constructs all three normal generated returns and their canonical/support facts
from the input premises. No return equation or merge law is assumed by that
existence theorem. Canonical extensionality upgrades support agreement to
equality of the entire stored representation. `Context.complete` continues to
construct the corresponding pure-merge returns. Both in-place variants use
`DotSetInplace.merge_from_eq_pure`, proved from the complete generated loop and
its consumed Entry protocol; see [the owning correspondence](../dot-set-inplace-README.md).

This is necessary for Rhapsody's actual assignment: its preflight projects
inserting the proposed event, while composition adds the event to the observed
support and merges that delta into the held context. Once the remaining
caller contacts identify these values, exact equality connects the preflight
input to the returned state without relying on logical history cardinality.

`storedStations` reads the executable map's entry length; `storedExceptions`
sums the executable sets' stored exception lengths and excludes compact
prefixes. The count and ceiling corollaries concern these Nat model observations.
Rust's `exceptions_len` uses a `usize` saturating fold, so those corollaries do
not establish native reader or preflight correspondence. `Context.read_eq`
transports any supplied reader's complete outcome through representation
equality, including saturation, failure and divergence.

`EditEnvelope` adds final emitted-context bounds for a pre-store with finite
observed support `V` and event `d`. It constructs the captured observer and
insertion returns, preserving the literal payload input, and proves the emitted
context denotes exactly `V ∪ {d}`. Both stored station rows and sparse exceptions
are at most `|V| + 1`, hence at most pre-store entry length plus one. The cardinality
is exactly `|V| + 1` when `d ∉ V`; the storage bounds also hold without freshness.
No equality between payload entry length and support cardinality is assumed.
Duplicate payload keys reduce support cardinality in the executable carrier.

The general `stored_counts_le_card` theorem requires `WholeCanonical`: station
tags and exception entries are strictly ordered, each row is canonical and
nonempty. Its proof charges rows and exceptions to distinct denoted dots using
finite-set cardinality; it never runs a loop through a compact prefix. Empty,
duplicate and zero-containing malformed context rows do not meet these premises.
`stored_stations_eq_station_card` also identifies stored rows with the distinct
station tags of denotation. Thus observed-support coverage by canonical held
context `C` gives the sharper emitted station bound `storedStations C + 1`.
`input_ceilings` combines this with pre-store live-entry ceilings: supplied Nat
ceilings `S` and `L` give emitted stations at most `S + 1` and exceptions at most
`L + 1`. These are consequences of input bounds, not outgoing-cap enforcement
or a change to the meaning of Rust `Limits`.

`EditEnvelope.context_complete` retains the four actual subroutine return
equations, the emitted bounds and `merged = projected`. This is a compositional
proof slice while full actual-caller lowering continues. It does not prove
`MultiValueRegister::assign`, Composer callback execution, singleton construction,
payload survivor merge or a scoped receipt. Native `usize` representability,
saturating readers, frontend refusal order, peak allocation and native lifecycle
remain separate obligations. Its thirteen example guards cover empty, concurrent
and sparse support, a dense prefix, sparse MAX, symbolic compact-MAX cardinality,
duplicate payload keys, empty/duplicate context rows, duplicate/zero exceptions,
gap closure, nonfresh events and covered in-place composition.

`ContextExamples` checks actual generated returns for empty inputs, sparse
support, overlapping support that closes a gap, and an already-held point.
Two equal-cardinality histories have different stored exception counts.
An uncovered observed context gives an actual pure-merge result unequal to the
projected context, showing why the coverage premise is necessary. Five additional
in-place controls establish the same actual returned shapes and uncovered-support
counterexample through the generated in-place contact.

The core imports `Station.Extensionality` and the owning `DotSetInplace` leaf.
The verifier checks both leaves, the in-place leaves and every direct edge in
their existing Station closure. The `Minerva.Verification.*` build glob includes
the Rhapsody modules. Ten envelope core and thirteen envelope example guards
join the existing seven context core and eleven context example guards; all allow
only standard Lean axioms. These modules stay outside the public umbrella.
Translator pins are unchanged.

The actual structural readers, ordered admission functions and shared preflight
body now have a captured source correspondence, with saturated machine-width
observations and explicit collection-length premises. See
[actual structural admission](structural-admission-README.md) for its exact
contracts, shared-carrier ownership and focused workflows.

`FreshCounts` and `LocalPreflight` prove the actual freshness-checked local
preflight equals the retained clone/insert oracle under explicit canonicality
and input/projected collection-length premises. The fresh branch reads stored
summaries and counts without cloning. See
[local preflight](local-preflight-README.md) for the exact return equations,
MAX/model boundary, fallback and allocation scope.

The generated **in-place** `DotSet::merge_from` now has exact pure-result
correspondence and canonical normal returns. The family does not prove
payload survivor merge, next-dot allocation, the full frontend refusal chain,
the single scoped receipt, or the complete
assignment caller. Native collections, ownership and translation adequacy
remain independent `NativeCollectionModelAdequacy`, `TranslationAdequacy`, and
`SourceToBinaryPreservation` premises. Native collection internals, mutable/shared
loans, allocation and drop/unwind/resource lifecycle stay outside the value-model
proof. The earlier failed frontend capture is
not promoted to successful extraction by this proof.

From `proofs/`, run:

```sh
lake build Minerva.Verification.Rhapsody.Context Minerva.Verification.Rhapsody.ContextExamples Minerva.Verification.Rhapsody.EditEnvelope Minerva.Verification.Rhapsody.EditEnvelopeExamples
./verify-lean.sh Minerva.Verification.Rhapsody.Context Minerva.Verification.Rhapsody.ContextExamples Minerva.Verification.Rhapsody.EditEnvelope Minerva.Verification.Rhapsody.EditEnvelopeExamples
```

From the repository root, run:

```sh
cargo test --test proof_hygiene rhapsody_context_guard_inventory_and_theorems_match_sources -- --skip intuitif_operational_producer_fast_controls
```
