# Minerva: notes and evidence

This is repository documentation for the `minerva` crate. It holds the
material that the crate README and changelog carried before the 0.3.14
release: the repository and package checks, the opt-in verifier fixture
matrices, status notes on membership profiles, the proof-lane changes made
since 0.3.1, and pointers to the workspace documents.

## Evidence and documents

The crate uses only safe Rust and has `#![forbid(unsafe_code)]`. Property tests,
fuzz targets, Kani models, Creusot proofs, Miri runs, and mutation tests cover
the applicable invariants. See [Kinds of evidence](../docs/assurance/evidence.typ)
for what each kind quantifies over, and its limits.

Since 0.3.141 a `DotSet` holds its out-of-order dots as runs. No Lean theorem
covers that yet. Those about its stations, and about what rests on them, such as
the causal merge of `DotFun`, are of the storage before, which held every such
dot by itself. The runs are only tested, against sets of counters. The
[notes on the extracted models](../proofs/MinervaExtract/README.md) name the
lanes that have yet to be extracted and proved again.

Technical documents use Typst. See [Writing these documents](../docs/authoring.typ)
for the pinned compiler, local previews, and verification commands. Start with
[the reader's guide](../docs/index.typ) and
[a first replicated document](docs/journey/first-document.typ). The
[documentation guide](../DOCS.adoc) states the rules for the architecture notes,
PRDs and module notes.

## Repository and package checks

Repository verification includes companion crates, fixture provenance, and
declarative verification suites in [`proofs/verify.toml`](../proofs/verify.toml)
run via [MerCI](https://github.com/LupumLabs/merci), with the repository ledger
gate in `proofs/native/`.
These repository gates are excluded from the published Minerva archive.
The archive retains the runtime tests and their fixtures, including Day one.

Minerva depends on Issy 0.2.0. Until Issy and its dependencies are on the
registry, check the archive with the joint package command in the repository's
`README.md`, which verifies Minerva against those candidates. The standalone
check below needs the dependency releases to be available.

Validate the archive independently on the minimum supported Rust toolchain:

```sh
cargo +1.98.0 package --locked --target-dir target/release-package
cd target/release-package/package/minerva-0.3.141
cargo +1.98.0 test --locked --all-features
cargo +1.98.0 test --locked --no-default-features
```

`cargo package` verifies the library build; the two test commands also check
that the archive contains every runtime test input. Neither step publishes it.
Companion crates have separate manifests and publication decisions.

### Opt-in production-verifier fixture matrices

The fourteen production-verifier fixture matrices are temporarily ignored in
ordinary Cargo tests, including `cargo test --workspace --all-features`, while
their execution cost is addressed. This reduces default coverage: those 570
fixture cases are not validated by an ordinary test run. All matrix cases and
assertions remain available, and the fast concurrency, cleanup, phase framing,
and replay enrollment checks still run by default.

Run the complete fixture matrices explicitly with the exact test selectors
below. This selection excludes the separate ignored profiling experiment:

```sh
cargo +1.98.0 test --locked -p horatio --all-features --test verifier_streams -- \
  --ignored --exact \
  verifier_gate_rejects_partial_producers_and_unowned_imports \
  vav_native_contact_verifier_rejects_unowned_imports_and_missing_coverage \
  bounds_scope_admission_verifier_rejects_missing_leaves_and_unowned_imports \
  shared_bounds_verifier_rejects_missing_leaves_guard_counts_and_unowned_imports \
  belle_named_formula_verifier_rejects_missing_leaves_and_unowned_imports \
  belle_theorem_verifier_rejects_missing_leaves_and_dependency_drift \
  belle_term_erasure_verifier_rejects_missing_leaves_dependency_drift_and_exports \
  belle_term_construction_verifier_rejects_missing_leaves_and_dependency_drift \
  dense_production_verifier_rejects_missing_leaves_unowned_imports_and_exports \
  symbolic_forcing_verifier_rejects_missing_leaves_unowned_imports_and_exports \
  boundary_formula_verifier_rejects_missing_leaves_unowned_imports_and_exports \
  intuitif_verifier_rejects_inventory_import_and_export_drift \
  intuitif_verifier_preserves_qualified_discriminant_boundary \
  intuitif_verifier_rejects_recorded_rows_inventory_import_and_export_drift
```

### Experimental native fixture producers

Fixture matrices use Shell producers by default. Native path and sort producers
are an explicit experiment selected through ignored profiling and comparison
tests; they do not replace ordinary fixture producers or change which matrices
are ignored.

The Python driver records scheduling observations and compares ordered
Shell/Native receipts, including output, exit status, logical counters and
cleanup. It records substitutions of owned scratch paths and diff-header
timestamps. Its fixed pilot has 51 cases from the original thirteen matrices;
the complete comparison enrolls the current fourteen matrices and 570 cases,
including the three-case discriminant smoke.

Run a complete producer comparison explicitly:

```sh
RUSTUP_TOOLCHAIN=1.98.0 python3 -I horatio/tests/profile-verifier-fixtures.py \
  --tools shell native --modes legacy --complete-comparison
```

Each invocation creates a fresh receipt directory under
`.helen/fixture-native-tools-20261012`; `--receipts` can select another new
directory. The comparator's eighteen regression checks run independently of
Cargo, producers and fixture matrices:

```sh
python3 -I horatio/tests/profile-verifier-fixtures.py --check-comparator
```

The historical 470-case Shell/Native pair passed before the current matrix and
proof-input changes. Its receipts were not kept in the repository. Those
receipts establish parity only for that earlier
experiment, not the current 570-case inputs or a canonical workspace-test pass.
Current complete producer parity has not been established. Full fixture
validation remains a separate, explicit opt-in run as described above.

## Membership profile notes

Consumers select the version 2 membership family only through a complete
registry profile; Minerva does not activate it by convention. Alma's Hello v6
is the first compatible profile. Alma's crash-only Hello v3 and fixed-roster
Byzantine Hello v4 keep the version 1 wire bytes unchanged.

## Proof-lane changes since 0.3.1

These changes are in the repository's proof lanes and assurance tooling. They
add nothing to the published library; the changelog lists what a registry user
can observe.

- Returning prepared denials now have pinned source-cut capture and conditional
  custody proofs for partial construction, ordered cleanup and the protected
  caller's retained first receipt. Actual cleanup prefixes preserve residual
  owners and count reservation attempts plus supplied-field backing retirements,
  bounded by 11. Native cut attachment, primitive effects and caller correspondence
  remain explicit; the metric does not measure total destructor or allocator work.

- Proof capture and preparation now use Horatio's pure Rust modules and native
  `proof-tooling` CLI, an isolated build wrapper and a relocated Rust policy helper.
  The Node entrypoints are retired. Lean computations and translator/toolchain
  pins are preserved; regenerated provenance identifies the native producer and
  its compiled source closure.
