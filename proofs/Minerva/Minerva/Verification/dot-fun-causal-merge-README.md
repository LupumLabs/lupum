# Actual DotFun causal merge

This models the source as of `ce8cfe73e`, with a `BTreeSet` of exceptions, as in
minerva 0.3.14. The shipped `DotSet` holds runs, which nothing here covers yet.

`DotFunCausalMerge` proves literal equality of the two generated production
`DotFun` merge Results, their normal canonical output, and its payload at every
dot. A common dot keeps the left payload even when the inputs disagree. An
absent right dot is removed when the original right context covers it; incoming
dots already covered by the original left context do not reappear.

The generic theorem assumes canonical ordered input maps and a Clone dictionary
that returns each value unchanged and normally. The consuming u8 roots discharge
that Clone premise. No covered-support or equal-common-payload premise is needed.
The result is equality of the whole payload store, beyond support equality.

The four proof leaves have distinct responsibilities:

| Module | Responsibility | Exact axiom guards |
| --- | --- | ---: |
| `DotFunCausalMergeEntries` | Ordered entries, point lookup, insertion, filtering and extensionality | 11 |
| `DotFunCausalMergePrimitives` | Lazy occupied/vacant Entry reconstruction; retain callback state, mutable-value writeback, failure and divergence | 12 |
| `DotFunCausalMerge` | Actual generated loop equations, generic/u8 Result equality, canonical normal returns and every-dot payload law | 37 |
| `DotFunCausalMergeExamples` | Conflicting payloads, context-only deletion, stale replay, fresh incoming values, lazy failing thunks and faulty backward replacement | 15 |

`dot-fun-causal-merge-guard-counts.tsv` inventories all four leaves and
`dot-fun-causal-merge-axioms.tsv` records every theorem's measured message. All
75 guards are checked by Lean; their union is `propext`, `Classical.choice`, and
`Quot.sound`. Primitive laws have smaller, often empty, footprints.

Generated declarations and executable foreign models belong to
`proofs/MinervaExtract/DotFun/CausalMerge/`. Existing DotFun, DotSet, Station,
Entry, Borrow and scalar carriers retain their original owners. The proof
imports the generated functions directly, ordered-list mathematics, and the
primitive-law leaf. The exact eight-module import inventory is enforced in
`proofs/verify-lean.sh` and `minerva/tests/proof_hygiene.rs`. The existing
`Minerva.Verification.*` Lake glob builds all four proof leaves and their four
model dependencies; the focused leaves remain outside the public umbrella.

The source recipe is
`extract-causal-merge.sh` (retired),
separate from the broad extraction lane. It snapshots the admitted actual Rust
and workspace bytes, appends the pinned proof-local two-root u8 harness only to
a readonly copy of `src/lib.rs`, and runs the exact pinned translator sources.
It checks the original lib prefix, harness, source copy and live pre/post bytes,
all embedded local LLBC source contents, every generated interface/body, and
canonical carrier sharing. The measured emission is 12 type and 34 function
declarations; sharing eight types and 17 functions leaves four types and 17
functions. Human external models remain separate, hash-bound dependencies.

The adapter admits the complete parsed LLBC artifact. Only the output path and
the entry order of `translated.short_names` are canonicalized for identity:
pinned Charon fills that metadata map through Rust HashMap iteration. Complete
typed keys, values, rows and fields remain; duplicate typed IDs and duplicate
decoded JSON object keys are refused. Numeric tokens must match `0` or
`-?[1-9][0-9]*` between -9007199254740991 and 9007199254740991; negative zero,
fractions and exponents are refused before conversion. Exactly 88 metadata
rewrites are recorded, including five explicit `TraitImpl` to `TopLevel`
source-classification erasures.
These five linkage erasures and the narrow Copy-field sharing repair are trusted
translation repairs. They do not establish native semantic adequacy. The adapter
preserves every function body, signature and generic parameter tree and refuses
unadmitted source, declaration, metadata, interface or body changes. Its 33
controls cover those refusals and arbitrary metadata-map permutations.
The native Horatio proof-tooling command performs capture, normalization and
sharing. Its causal-merge JSON profile preserves the recorded insertion-order
digest domain separately from Intuitif canonical serialization. The extraction
script runs all 33 Rust controls against its fresh capture and generated files;
ordinary Cargo tests also run the independent encoding controls.
Production calls check the compiled implementation, compiler and binary contact.
A lease retains the immutable helper generation through capture and comparison;
cleanup releases it before removing private scratch.

Native collection behavior, iterator/loan realization, allocation, arbitrary
Clone effects, destructors, panic rollback, compiler translation and binary
preservation remain independent obligations. Generic DotMap merge correspondence
is excluded; its DotStore/GAT contact needs a separate source-derived interface.
No runtime complexity or timing claim follows from these proofs.

Build and regeneration commands from the repository root:

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/MinervaExtract/extract-causal-merge.sh
(cd proofs && ./verify-lean.sh Minerva.Verification.DotFunCausalMergeEntries Minerva.Verification.DotFunCausalMergePrimitives Minerva.Verification.DotFunCausalMerge Minerva.Verification.DotFunCausalMergeExamples)
cargo test --locked --test proof_hygiene dot_fun_causal_merge
```

`--source-built` explicitly checks independently built binaries from the same
clean pinned sources against the same admitted artifacts. Default mode keeps the
recorded executable hashes. `--write` admits all generated files and models
before installing `DotFun/CausalMerge/{Types,Funs}.lean`,
`DotFun/DeliveryU8/Funs.lean`, `DotFun/DeliveryBool/Funs.lean` and
`DotFun/Agreement/{Types,Funs}.lean`.
Replacement is atomic per file. Rerun after interrupted I/O to finish the set.
Source or adapter inventory changes require explicit reviewed renewal.
The launcher is resolved before execution and default mode pins its actual
adjacent Charon driver. Refusal controls cover direct and symlink overrides.
Set `MINERVA_CAUSAL_MERGE_CAPTURE_OUT` to a new absolute directory to retain full
source, tool, LLBC, generation and refusal-test evidence. The source admission
binds bytes and paths; recorded Git commits are provenance observations, so
proof-only commits do not invalidate an unchanged Rust capture.

## Direct agreement capture

Charon starts at the four inherent methods in `metis/agreement.rs`.
The private prefix holds references as its value type. This lets Aeneas
translate the generic scan without nested loans in the loop state.
The Agreement translation consumes the selected LLBC directly. It needs
neither a harness entry point nor the merge and delivery metadata repairs.
Horatio checks the whole input identity and embedded sources, both output
modules, both external templates and both executable model files.

The [correspondence](DotAgreementExtract.lean) uses the existing Dot
order and map entry model, including the vacant cursor's backward
function. The external definitions model borrowed iteration as ordered
enumeration, split at the first key at least as large as the bound, and
ignore destruction. They adapt the generator's full dictionaries to
the comparison defaults. The equality field check is a no-op.
The [permission results](DotAgreementPermissions.lean) apply to the
byte audit assembled from these generated methods.
