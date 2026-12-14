# Cartesian reindex evidence across Cargo

This lane extends the [owned admission boundary](../AdmissionClient/README.md)
for the fragment already present at Minerva
`3743efde5e2925946ace5b8cf372259d19d3b426`. It uses the existing
`vav/src/owned.rs::Program::reindex` policy and `Vav.OwnedSubstitution` meaning.
The input is an admitted Boolean Cartesian program, with at most eight
coordinates, one producer and one continuation. The general dCBPV elaborator
and dependent effectful substitution remain separate ongoing work.

The real Cargo probe `reindex_owned` calls `Program::reindex`. The extractor
includes the production `vav::owned` namespace, making that method, its pure
replacement helper, the complete substitution checker and its loop transparent.
Unexpected modules or external models are refused. Source comments and final
newlines are normalized; executable Lean definitions are not patched.
`TypesShared.txt` retains the exact generated type declarations for replay.

Before canonical reuse, `share-client-types.py --reindex` compares exactly five
complete declarations: `Operation`, `Pure`, `Body`, `Program`, and
`ReindexError`. Private fields, constructor orders and payloads, qualifications,
attributes and source metadata are checked. `Vav.Cargo.ReindexTypes` supplies
reducible aliases for the three error constructors. The older three-enum
accessor lane and ten-declaration admission lane retain their own profiles.
`Vav.ReindexClient.Proofs` establishes direct definitional identities for all
six bodies: the pure helper, checker loop body, checker loop, checker, method
and actual Cargo caller.

`Minerva.Verification.VavOwnedReindex` consumes an `Accepted source`.
A `Reindexed original arity sigma` retains the actual returned program and
Cargo result equation, the complete scoped Cartesian substitution, the exact
canonical mapped program, and its actual Cargo admission equation. The old
and new arities and all replacements are retained, including replacements for
inputs unused by the program. Operations, producer and continuation binders,
final owner/support alignment and cursor parity are preserved. The result's
full quoted source is retained. A `Refused` artifact keeps the actual error
and return equation; it excludes a valid substitution for this admitted input.
Checking is total in the generated value model, and the artifacts are disjoint.

`TwoStep` retains both actual return equations and the intermediate admission.
Its result theorem proves the nested canonical map, with the intermediate
context preserved. It makes no claim about the number of native runtime calls,
a single composed substitution, or categorical composition laws. These are
Lean evidence types; they introduce no Rust capability or executable owner.

The Lean examples cover an actual constant replacement, re-admission of the
result, two successive returned maps, explicit source/target arity errors and
an invalid unused replacement. Native tests exercise the same Cargo dependency,
including fault/refusal operation syntax, both unused-coordinate error positions,
empty contexts and duplicated Cartesian coordinates. Kernel mutation controls
accept the actual body and reject a relaxed context bound, skipped replacement
validation, a changed successful program payload and a same-typed refusal alias
at the implementation identity proof. Type controls cover every declaration,
missing/duplicate/added fields or constructors, external models and failed writes.
Every new handwritten exported declaration has an exact axiom guard. The aliases
are axiom-free; other declarations use only the three standard logical axioms
present in the canonical generated model.

Run with private build, cache and temporary directories:

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Vav/verify.sh
```

`extract-owned-reindex.sh` first verifies canonical replay, clean pinned tool
sources and exact binaries. It requires Aeneas
`daa85d7e89400fa978be83fedbc7e475a83f0889`, Charon
`340b1af4df92608d0911fc2ba26eef3fd3a30ab4` and Charon's
`nightly-2026-06-01`; Lean is `v4.31.0` in `proofs/lean-toolchain`.
`--write` adopts intentional new generated output; `--source-built` checks
alternative binaries against clean pinned sources, retaining exact replay.

The checked claim is formation and correspondence of generated bodies.
Extraction success, Lean model proof, lowering identity and binary execution
correctness remain distinct. The translator and existing scalar/result models
are trusted; allocation, reference identity, primitive execution, runtime
retention and scheduler behavior require their separate contracts. Extending
this lane to the developing prototype requires its admitted source fragment,
provenance and a checked elaboration boundary. Effectful replacements additionally
need a resource and retention contract before they can supply a continuation.
