# Version-vector checkpoint probe

Run from the repository root.

```sh
cargo test --locked --manifest-path proofs/MinervaExtract/probes/version-vector/Cargo.toml
(cd proofs && lake build Minerva.Verification.VersionVectorCheckpointExamples)
```

The probe uses the public Minerva client without default features. Each
candidate block is tested against one veto root at a time. Its two markers
match the two endpoint conditions in `VersionVectorCheckpoint.markers`.
A plan's clause lists the roots it violates. With one owner per root, a
singleton clause witnesses indispensability in a refusing family. The
price controls instead project whole owners and pay each once.

The probe checks every cut and exception set through six steps. It also
tests a critical root lost by sorting raw distances, two histories whose
last cuts differ, and a private pair costing 200 against a shared veto
costing 101. The Lean example generalizes the prices to `2k` and `k+1`
for `k ≥ 2` and checks an explicit lower proof.

The Lean proof uses the generated constructor, merge and read operations
under the existing Aeneas collection model. The native checks independently
enumerate cuts and use synthetic counters. No checkpoint planner is extracted.
