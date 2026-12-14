# Native Vav iteration contact profile

This no-I/O Horatio profile admits one complete retained native LLBC family and
projects actual instructions for `Vav.NativeContact.Core`. Version
`vav-native-contact-structural/v2` replaces two old error closures with the actual
advance and separate owned-composition bodies, and binds eight SOURCE_PATHS.
The kernel checks source origins and normal control paths, not native execution,
callee/adapter adequacy, reference authority, Drop/unwind or the whole fold.

`inspect` requires a size-validated document, all eight exact source bindings
and its explicitly declared destination. A private context holds admitted
complete declarations and projected instructions. The report schema is 2 and
includes the format identifier. The input is a native Cargo Charon capture
rooted at interpret, SHA256
`0fd5a217a489a872258b1962d915af1ae1638423390fd7fdcc85e45375c63a2c`.

Admission pins complete normalized content, twelve complete selected function
declarations and all 51 non-null complete type declarations. Only the checked
destination and duplicate-free typed short_names ordering are normalized.
Every other ordered array, source, signature, metadata and extraction option
remains bound. Caller-supplied pins are never accepted. Interner collection
borrows raw payloads and visits each node once; owned resolution occurs after
complete provenance admission. Compact JSON sorts keys, keeps array order and
admits only canonical decimal i64/u64. Duplicate keys, floats/exponents,
negative zero and reserved numeric markers are refused before projection.

Copy/Move and complete typed projections, callee roles, Drop function pointers
and unwind bodies are retained. Only exact Usize Sub/Panic is added as an
uninterpreted source/origin constructor. All other binary operators fail closed.
The IR does not prove operation typing or definite initialization.

Production prepares Artifact.lean, production-source.json and
projection-record.json. Controls adds 50 independently redecoded structural
source mutants and complete evidence: 53 files, 51 Slice definitions. Each mutant
is decoded in full before every decoded Slice field is compared against
production for compact record-update emission. Headers, source keys and suffix
use the same comparison as bodies. The complete and emitted Slice render hashes
are separately named. Artifact owns every data axiom guard.

Prepared collections are complete before caller-owned publication. Existing
bounds stay unchanged: 16 MiB input and total supplied sources, 24 MiB per file,
64 MiB total output, one million nodes/depth 128, blocks depth 32, 20,000 statements
and at most 64 normal branch products. Diagnostics remain bounded descriptions.
Fixtures are data only. frozen.llbc is the actual capture above; replay.llbc
is explicitly a synthetic destination/short_names-ordering variation, not an
independent native replay. Golden hashes bind emitted artifacts and full source
evidence. Fresh admission/CLI tests use supplied actual LLBC and source roots.
All controls preserve the distinction between baseline provenance admission,
supported structural mutation and kernel predicate rejection. No native
execution or compiler/decoder correctness follows from these checks.

Renewal after a source change, in order:

1. Capture with the Charon command of `proofs/Vav/extract-native-contact.sh` at a
   fixed `--dest-file`, copy it to frozen.llbc and make that path
   `BASELINE_DESTINATION`.
2. Copy the eight sources to `horatio/tests/fixtures/vav-native-contact/sources`. In bindings.json set `sources` to
   their SHA-256 and `llbc_sha256` to the capture's. Recompute every `functions`
   and `types` entry the way `admission::check` does, `fingerprint` of the selected
   function or of the resolved type declaration, and review any that changed: a
   moved span changes a declaration's fingerprint. If a selected function or type
   changes its id, `FUNCTIONS` or `TYPES` in vav_native_contact.rs must change,
   which is a code change, not a renewal. Then set `PINS_SHA256` in
   bindings.rs to the SHA-256 of the final bindings.json and `NORMALIZED_SHA256`
   to the fingerprint `admission::check` computes from `normalize`. Put the
   capture's SHA-256 in `frozen_input_sha256`, the `input_sha256` placeholder in
   tests.rs and this README.
3. replay.llbc is frozen.llbc with `options.dest_file` set to
   `vav-native-contact-encoding-noise.llbc` and `short_names` reversed, written
   compactly in key order. The ignored test `write_replay_for_review` writes it to
   the new file named by `HORATIO_VAV_NATIVE_CONTACT_REPLAY_OUT`; review it, then
   copy it over replay.llbc.
4. Run `horatio emit-vav-native-contact <capture> <root> <dir> --controls`, record
   the SHA-256 of each emitted file in expected-output-sha256.json, then run
   `extract-native-contact.sh --write` for Artifact.lean and the fresh-capture tests.
5. Last, renew what pins these files: `proofs/MinervaExtract/extract-intuitif.sh
   --write`, whose inventory and OperationalCapture.lean pin every horatio source,
   frozen.llbc and bindings.json, and the horatio rows of
   `proofs/MinervaExtract/causal-merge-source-inventory.json`.
