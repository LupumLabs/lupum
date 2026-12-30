# Horatio

Horatio interprets selected Charon LLBC structures for Issy's verification
tools. It currently derives contract contexts, checks recorded proof contacts,
and applies reviewed repairs. Recognition refuses unsupported input before
returning an interpretation or publishing an artifact.

Its compiler-facing role can support Vav and prover backends without replacing
Aeneas's existing borrowing translation. Each interpretation states its scope;
recognition alone does not establish a semantic theorem.

The [runtime-region repair custody record](https://github.com/LupumLabs/lupum/blob/main/horatio/verification/aeneas-runtime-regions.adoc)
and [reproduction recipe](https://github.com/LupumLabs/lupum/blob/main/horatio/verification/runtime-regions-reproduction.adoc) retain
one earlier compiler repair and its checked replay. The
[recorded evidence](https://github.com/LupumLabs/lupum/blob/main/horatio/verification/runtime-regions-reproduction.json) describes that
patch-specific run; it does not select the current consumer compiler pin.

## Invariants

- Every input artifact is bounded to 64 MiB before parsing or comparison.
- LLBC must survive a byte-exact identity round trip before mutation.
- Recognition fixes the declaration, source, option, graph, and call shapes
  admitted by each repair.
- Rewrites check their graph postconditions after serialization.
- Differential validation accepts only the reviewed nested marker sentinel.
- Outputs are staged privately and become visible atomically. Existing
  destinations are never replaced.
- Producer snapshots admit exactly `Types.lean`, `Funs.lean`,
  `TypesExternal_Template.lean`, and `FunsExternal_Template.lean`; symlinks,
  special files, additions, and path replacement are refused.

These checks establish source and artifact correspondence. They do not prove
the generated Lean semantics or authorize construction of proof witnesses.
Those obligations remain in Issy's governed proof lane.

The translation-repair assurance policy (`docs/translation-repair-assurance.adoc`, archived)
keeps recognition, differential validation, and kernel-checked target relations
distinct. The Reader composition application lives in that proof lane; it adds
no semantic authority to Horatio's output capabilities.

## Shared owner flow

`shared_bounds_owner_flow::inspect` checks the finite shared Bounds normal-return
fragment in actual structured LLBC. Its private context retains the exact input
and a report tied to two supplied policy source buffers. It follows the receiver
through returned-owner fields and dependent calls, checks reached mutable scalar
footprints, and refuses unsupported control, operations and aliases with typed
locations. Parsing, instruction/path limits and branch expansion are bounded.
Type decoding, substitution, copying and comparison share a document allowance
of 200,000 node visits; each resulting type is limited to 1,024 nodes and depth
64. Shared type references do not bypass these limits.
There is no filesystem I/O or runtime identity API.

The maintained shared-policy capture runs this check before Aeneas and separately
tests an actual equal-valued, newly issued owner replacement. Scalar policy
correctness remains in the existing generated contracts. Compiler and artifact
fidelity, native loan semantics, external authority uniqueness, progress and
unwind custody remain explicit assumptions or separate obligations. This
inspector adds structural evidence to the existing lowering path; it does not
establish an adequacy theorem for that path.

## Petri call frames

`petri_call_frame::inspect` admits the pinned finite Petri caller against exact
LLBC and production-source bytes. Its privately constructed `Context` borrows
both inputs and owns the schema-1 report and actual instruction projection.
The library performs no I/O. Typed refusals retain a reason and, when available,
the function and statement that failed. Duplicate keys and unknown operation
tags are refused without including their contents in diagnostics.

This boundary separates bounded decoding, declaration and source validation,
normal-return ownership flow, and instruction projection. The projector reads
actual instructions independently of the normalizer's expected paths.
Every admitted call must retain a safe Rust, nonvariadic signature and match
its instantiated argument and result types before projection erases types.
Supported helper assignments also validate constructor fields, scalar equality,
boolean conditions and unit pointer metadata.
Consumed LLBC enum encodings must carry exactly one supported variant tag.
Interpreted constructors bind ordered field names and types and exact variant
identities. Consumed struct projections require unique field names before
producing labels.
Selected declarations bind their original path components and nominal impl
types before lookup. Identifier components cannot contain path separators, and
inherent impls retain the supported type arguments. Lifetime metadata stays erased.
Allowed synthetic cleanup targets also bind their trait implementation, method
reference and instantiated dropped type.
Both consumers bind Option's exact None/Some variants and generic payload before
mapping Match tags. The tags are variant IDs, independent of representation
discriminants.
`Context::lean_profile` emits the closed profile for Lean kernel normalization.
Inputs and outputs have a 16-MiB ceiling; shared-node expansion and retained
metadata also have cumulative bounds.

Admission and kernel normalization preserve the existing finite claim scope.
They do not establish decoder or compiler adequacy, native capability identity,
opaque-callee effects, drop glue, or unwind completion.

Artifact controls use fresh production inputs rather than a copied LLBC fixture:

```sh
PETRI_FRAME_LLBC=/path/to/vave.llbc PETRI_FRAME_SOURCE=/path/to/vave/src/petri.rs \
  cargo test -p horatio --lib petri_call_frame::tests -- --ignored --test-threads=1
```

The ten kernel controls also require the pinned Lean executable, its search
path, the proofs root, and a private temporary directory:

```sh
PETRI_FRAME_LLBC=/path/to/vave.llbc PETRI_FRAME_SOURCE=/path/to/vave/src/petri.rs \
PETRI_FRAME_LEAN=/path/to/pinned/lean PETRI_FRAME_LEAN_PATH=/path/to/lean-search-path \
PETRI_FRAME_PROOFS=/path/to/proofs TMPDIR=/path/to/private-temporary-directory \
  cargo test -p horatio --lib petri_call_frame::kernel_controls:: -- --ignored --test-threads=1
```

## Native interpretation contacts

`vav_native_contact::inspect` admits one pinned native interpretation cut from
structured LLBC and seven explicitly supplied source bindings. Its private
context retains the exact bounded document and derives source-expression
origins, selected calls, result arms, terminal bindings, and scoped cleanup
contacts. It performs no filesystem I/O and accepts no caller-supplied pins or
expected handoff receipts.

Admission compares the complete document through an explicit canonical
representation. Only the checked extraction destination and serialization order
of the complete, duplicate-free typed `short_names` map may vary. Object keys
are serialized lexicographically; arrays, source bytes, declarations, operation
metadata and all other options remain exact. Duplicate JSON keys, reserved
number markers, noncanonical or oversized numbers, unsupported instructions,
provenance drift and exhausted bounds are distinct refusals.

`Context::prepare` creates a complete bounded bundle before publication.
Production contains the Lean projection and source/projection records. Controls
adds 34 independently redecoded structural mutants, including late terminal
overwrites and cleanup changes. Each output is bounded to 24 MiB and the complete
bundle to 64 MiB. LLBC and the combined separately supplied sources are bounded
to 16 MiB. The CLI reads only the seven code-owned paths under a real source
directory, refuses nonregular leaf files, and publishes a private flat bundle
atomically without replacing an existing destination.

The optional `Minerva.Verification.VavNativeContact` proof checks the generated
source contact; its examples check the named mutants. These are syntactic origin
and normal-edge control facts. Opaque callees, adapters, native values, owner and
frame identity, destructor effects, unwind completion and the whole fold require
separate contracts. Retaining complete Drop/unwind syntax does not prove its
execution. The source-admission/projector and Charon lowering remain trusted
boundaries.

## Native proof tooling

`proof_tooling`, `intuitif`, `causal_merge` and `structural_admission` provide the
pure decoding, preparation, projection and sharing operations for the maintained
extraction lanes. These library modules perform no filesystem or process I/O.
Intuitif's sorted-key identity and causal merge's insertion-order identity have
separate bounded JSON profiles. Their existing Lean computations and refusal
controls are retained.

Intuitif projection separately limits cumulative owned JSON construction to
256 MiB of compact encoded bytes and 32 million tokens, counting object keys as
well as values and containers. Both allowances include intermediate copies and
are checked before payload materialization; exhaustion returns `ResourceLimit`.
Repeated callable identities, substitutions and retained source payloads share
the allowances. Full source text and attributes remain in accepted provenance.
These are logical construction limits, not estimates of allocator overhead or
peak process memory; input and emitted-output limits still apply independently.

The separate `proof-tooling` binary owns file snapshots, compiler/helper
invocations, source admission, receipts and publication. Maintained scripts use
`proofs/MinervaExtract/native-proof-tooling.sh`; it builds from a private source
snapshot without executing the Cargo configuration being inspected. Admitted
immutable binaries bind their compiled source closure and own leases throughout
execution. The Rust Cargo-policy helper now lives in
`proofs/MinervaExtract/intuitif-policy-helper/`.

The old Node entrypoints are retired. Fresh artifacts and receipts identify the
native producer and its measured source/build contacts. Translator and toolchain
pins, kernel checks and explicit semantic adequacy assumptions are unchanged.
The required control lane and operational CLI are available through the wrapper:

```sh
proofs/MinervaExtract/native-proof-tooling.sh --test-controls
proofs/MinervaExtract/native-proof-tooling.sh intuitif operational --help
```

Detailed replay commands and the explicit fresh-capture/portability controls are
documented in [the extraction README](https://github.com/LupumLabs/lupum/blob/main/proofs/MinervaExtract/README.md).

## Command line

```text
horatio rewrite <input.llbc> <bundle-dir>
horatio validate <production-dir> <probe-dir>
horatio bridge-producer <source.llbc> <opaque.llbc> <output.llbc>
horatio bridge-have-set-adapter <input.llbc> <output.llbc>
horatio audit-prepared-native <input.llbc>
horatio inspect-prepared-control <input.llbc>
horatio inspect-scalar-contract <input.llbc> <crate::function>
horatio inspect-lifecycle-outcome <input.llbc> <crate::function>
horatio inspect-petri-call-frame <vave.llbc> <vave-petri.rs>
horatio emit-petri-call-profile <vave.llbc> <vave-petri.rs>
horatio inspect-vav-native-contact <vav.llbc> <source-root>
horatio emit-vav-native-contact <vav.llbc> <source-root> <output-dir> [--controls]
horatio compare-scalar-contract <native.llbc> <input.llbc> <crate::function>
horatio inspect-ullbc-control <input.ullbc> <crate::function>
horatio snapshot-producer-output <generated-dir> <snapshot-dir>
```

`rewrite` publishes `production/ideal.llbc` and `probe/ideal.llbc` together.
`validate` compares the four generated Aeneas files in the two directories.
The bridge commands publish one validated LLBC file. Snapshot publication is
supported on Apple, Android, and Linux targets where the implementation can
hold admitted directory entries open without following symlinks.

All commands return a nonzero status on refusal or I/O failure. Diagnostics
name the failed boundary and avoid printing artifact contents. Input files must be
regular files; leaf symlinks and special files are refused without waiting for a
writer. The input boundary uses nonblocking no-follow opens on Apple, Android,
and Linux and refuses other platforms. Parent directory symlinks may resolve.

Both Petri commands require the production source as a separate input and bound
each file to 16 MiB. `inspect-petri-call-frame` prints the schema-1 JSON report;
`emit-petri-call-profile` prints the actual instruction projection as Lean.
Output is rendered after admission succeeds, as evidence for the governed
proof lane.

## Compiler-linked postconditions

`contracts::scalar_contract` interprets entry/return observations with optional
final cell state. Pure profiles are `boolean-pure-v1` and `boolean-result-pure-v1`;
Boolean cell profiles are `boolean-cell-v1` and `boolean-result-cell-v1`.
`u32-result-cell-v1` admits an inline Isar contract with Bool/U32 inputs, one
`&mut u32`, and `Result<u32, u32>`. Guards remain Boolean; arithmetic and general
reference aliasing are outside the symbolic execution profile.
`u32-result-two-cell-v1` admits the same contract with a second `&mut u32`. The
predicate then receives both finals in parameter order. Each reference has its own
signature region, numbered in parameter order (`Free 0`, then `Free 1`). A second
cell refuses the Boolean profiles, and a two-cell root admits no cell helper.
The selected local function has one to eight parameters. Boolean profiles admit
at most one `&mut bool`, otherwise Boolean arguments, and a Boolean or standard
`Result<bool, bool>` return. Result returns are checked by declaration identity,
payloads and discriminants. Charon's `HasPostcondition`, `IsPostcondition`, and
specification-source IDs must agree on the predicate.
The predicate receives entry values in source parameter order, then the returned
value, including either Result branch and payload, then the final cell value if
a mutable input exists. This argument order is a profile convention, not something
inferred from scalar types or local names.

The resulting borrowed context retains the exact input document, source and
predicate IDs, and typed entry/returned/final observation roles. Signature and
body parameter locals must agree. There is no LLBC rewrite, runtime proof object,
proof-status flag, or claim that the predicate is true. Bodies, primitive effects,
termination, native ownership, and translation adequacy require their own checks.
The CLI prints the same mapping as JSON, including an ordered `entry_types`
array with `"bool"` or `"u32"` for every entry. The returned carrier and final cell
are determined by the admitted profile. `ScalarContract`, `scalar_contract`,
`inspect-scalar-contract`, and `compare-scalar-contract` replace their former
Boolean-only names. This is an intentional API/CLI change; context consumers
must retain and validate the scalar types. Declaration IDs are meaningful only
within the inspected input; they are not persistent cross-build identities.

Inline Isar uses the private `charon::issy::isar_v2` attribute on that linked
predicate. Its bounded payload retains the decoded statement and optional literal
byte range in compiler-normalized source. The CLI exposes `isar_source_range` only
when available. This range is diagnostic provenance, not a validated source map;
the consumer must bind it to the compiler file and exact literal spelling before
mapping errors. v1 inputs require regeneration. The range supplies no proof
evidence and does not relax native comparison.

The pinned integration control (`../proofs/Issy/test-contract-context.py`, retired) uses
this report to generate Lean obligations about the actual Aeneas functions.
It checks the mutable input in both first and last positions, and rejects a false
postcondition and a changed write at the intended proof. Issy's public source
annotation constructs the linked predicate from named Rust observations.

`ScalarContract::compare_native` additionally compares the subject against its
annotation-disabled extraction. The `compare-scalar-contract` command accepts
native LLBC, annotated LLBC, and the resolved subject path, and prints the mapping
only after comparison succeeds. This narrower operation admits one nonrecursive
subject plus its linked predicate and the admitted helpers, records and closure declarations
described below. It
compares full executable structure, types, source text, declaration identities,
target information, and non-destination extraction options. The expected
postcondition link and declaration grouping are checked explicitly. Source
locations, comments, control-node IDs, and hash-cons numbering are administrative;
all other fields remain compared, including non-specification attributes.
Shared-node traversal is bounded and rejects ambiguous, cyclic, or dangling nodes.

This is a conservative structural comparison of two pinned Charon extractions.
It neither proves compiler adequacy nor erases differences between native Rust
and its functional model. The per-source runner (`../proofs/Issy/check-postcondition.py`, retired)
uses this check before proving the actual postcondition; context inspection alone
continues to make no truth or execution claim.

### Inert helper postconditions

A helper in the selected extraction can carry its own linked postcondition.
`ScalarContract::helper_postconditions` lists each `(helper, predicate)` pair.
Admission requires a top-level helper with one `HasPostcondition` link, and a
predicate whose `IsPostcondition` link and specification source name that helper
and no other declaration. Neither side has a precondition role, and no other
declaration names either side in one. No retained
function, trait method or shared node refers to the predicate. Native comparison
then drops the predicate slot and the helper's link from the annotated projection
and renumbers the remaining slots; the pair must form one two-member declaration
group. Isar metadata on the predicate is not decoded. The CLI adds
`"helper_postconditions": [[helper, predicate], ...]` only when a pair exists.
Admission indexes every specification link once and admits at most 32 helper
postconditions. Inert predicates still occupy annotated slots: the annotated
document has at most 65 function slots, and at most 64 remain after the drop. The context does not check
a helper annotation: a caller run checks its own claim, and each helper annotation
needs a run with that helper as root.

### Admitted declarations

Contract inspection can select declarations from a larger LLBC document. The
standalone native comparison is narrower: it requires subject/predicate slots
0/1 and, for a Result return, the standard return declaration at slot 0. It admits
at most 64 retained function slots excluding the predicate, including local
pure Boolean helpers and `Fn` closures with shared Boolean captures. U32 Result/cell
subjects additionally admit pure Bool/U32 helpers returning Bool or U32 and shared
captures of those scalar types. Closure captures and explicit arguments together
have at most eight scalar slots. Native comparison preserves their complete typed
signatures and bodies. A subject with one scalar cell and a Result return also
admits cell helpers with the same Boolean or U32 payload type. These helpers use
the same checked lifetime binder and carrier identity as the subject. Signature
admission does not establish their execution equations or admit general aliases.
Direct references account for the annotation-only predicate insertion. All retained
bodies, signatures, names, sparse slots, and closure/trait links remain compared.
Only ordered declarations may execute; dependencies must precede their callers.
The closure profile validates builtin function-trait identities and signatures,
generated implementations, shared scalar fields and their capture-region/outlives
relations. Shared compiler nodes reuse structural metadata. Call regions are
checked in every caller's scope, including each caller's uses of shared nodes.
A successful check under one function's binders cannot authorize use under
another's. Retained `FnMut`, `FnOnce`, and drop-glue methods cannot become live
dependencies. Mutable, consuming and composite captures, indirect or
unresolved trait calls, and recursive groups remain unsupported. A context from a
larger document does not establish execution admission.

Local record declarations are classified separately from closure environments.
They must be transparent structs containing one through eight owned fields:
scalars or other admitted local records. Scalar leaves are Bool under Boolean
profiles, or Bool/U32 under the U32 Result/cell profile. Fields may use
declaration-scoped scalar type parameters directly or as nested record arguments;
each parameter must occur. Parameters are covariant and numbered in declaration
order; their concrete scalar arguments determine field types. The declaration
graph is checked for cycles, at most eight record levels and eight expanded scalar
leaves before instantiation. Shared branches count separately toward the leaf bound.
Field types and arguments resolve through the same compiler node inventory.
Native comparison retains record type identities, ordered fields and layout.
Every application must supply exactly the declared type arguments and empty
region, constant and trait arguments. Lifetimes, const parameters, trait clauses
and other generic constraints are refused. Identically invalid metadata in both
extraction documents still fails admission. Shared applications are revalidated
under each enclosing binder arity; executable applications must be closed. This
cache concerns scalar argument scope, not arbitrary trait or lifetime evidence.
Recursive, external and opaque records are refused. Records stay
out of root/helper signatures and aggregate captures; additional trait or Drop
implementations are outside the admitted declaration inventory. This type
admission supplies context for the generated-execution proof, not an execution
or ownership theorem.

### Lifecycle outcome contracts

`contracts::lifecycle::outcome_contract` admits profile `lifecycle-outcome-v1`: one
Isar statement about the returned `Decision` of one lifecycle function. The
document is one Charon capture of crate `issy_lifecycle` from that function. It
holds exactly two function slots, the subject and its linked predicate, with
`def_id` equal to the slot. It holds no global, trait or implementation. The link
checks are the scalar profile's, factored as `linked_predicate`; the function-kind
checks are shared as `function_kind`.

The type inventory has exactly three declarations, resolved by exact name:

| Declaration | Required shape |
| --- | --- |
| `issy_lifecycle::protocol::Slot` | local, transparent, monomorphic; `Free(u32)`, `Active(u32)`, `Retiring(u32)`, `Exhausted` with ids and `Isize` discriminants 0 to 3 |
| `issy_lifecycle::protocol::Decision` | local, transparent, monomorphic; `Stale`, `NeedsOwner`, `Ready` without payloads, ids and discriminants 0 to 2 |
| `core::option::Option` | foreign; diagnostic and lang item `Option`; one covariant parameter; `None`, then `Some` with the parameter as payload |

Entries are `bool`, `u32`, `Slot` or `Option<u32>`; there are one to eight, and no
reference or lifetime. The subject returns `Decision`. The predicate takes the
entries and the returned value in order, returns Bool and carries exactly one
Isar statement. Body argument locals repeat the signature. Any other declaration,
variant order, payload, discriminant, type application, inventory, link or
metadata is refused.

`inspect-lifecycle-outcome` prints the profile, both IDs, the observations
(`{"entry": i}` in order, then `"returned"`), `entry_types` (`bool`, `u32`, `slot`,
`option`), `returned_type` (`decision`), the statement and its source range when
present. `proofs/Issy/lifecycle-property.py` consumes it for the lifecycle
`protocol::dispatch`; `check-postcondition.py` still uses the scalar reader. Admission is not native comparison, and it establishes no
execution, refinement or ownership fact. `tests/lifecycle_outcome.rs` pins the admitted
capture of the annotated `protocol::dispatch` and refuses mutations of it.

## Precise-drop control observations

`control::inspect` and `inspect-ullbc-control` retain the exact source blocks of
one local function in Charon 0.1.232 ULLBC extracted with `--precise-drops`.
The report adds typed terminator edges: branch cases, normal returns, and unwind
successors. Calls and destructor calls retain their direct declaration IDs.
All source statements, places, operands, generic arguments, type references,
exit kinds, and cleanup blocks remain in the source block payloads. Block zero
is entry; cycles remain cycles and are not expanded into paths.

Input is bounded to 64 MiB, 4,096 blocks, 65,536 statements, and 65,536 edges.
The command emits compact JSON and refuses reports exceeding 64 MiB.
Malformed or absent successors, indirect calls, inline assembly, conditional
drops, and unsupported terminators are refused. Direct opaque calls are retained
without any assumption of purity, termination, or nonblocking behavior.

This is a syntactic terminator graph, not a general ULLBC validator, an abstract
interpreter, or a deadlock checker. It does not interpret statement effects,
resolve shared types, validate Rust ownership, or identify synchronization
primitives. The borrowed control view retains the original input; serialized
reports also require that document to interpret IDs and shared nodes.
`StorageDead` and last use are never reported as destructor calls.

The compile-only guard-order probe (`tests/probe-control.py`, retired) exercises actual
Mutex/Receiver code, including an incoming guard and an indirect callback:

```sh
AENEAS_ROOT=/path/to/pinned/aeneas \
  python3 horatio/tests/probe-control.py /existing/build/directory/new-probe
```

It checks the pinned Charon source, binary, and compiler, retains the exact
extraction with source/report hashes, and checks both release orderings plus
missing-unwind and indirect-call refusals. Guard drops are tied to the fixture's
named `MutexGuard<bool>` local, and receive arguments to its notice parameter;
a same-named destructor on another place is a negative control. The fixture selectors recognize
specific captured declaration names for regression purposes; they are not
semantic primitive admission rules. Neither the fixtures nor their reports
establish lock-release semantics, path feasibility, or deadlock freedom.

## Local field shapes

`control::storage::inspect` derives a finite field graph from an admitted control
view. `inspect-ullbc-storage <input.ullbc> <crate::function>` exposes the same
operation. It substitutes actual generic arguments into transparent structs and
enum alternatives, keeps reference targets separate from fields, and marks the
result, argument, and temporary slots. All local slots are described, including
those which may never be initialized.

Opaque declarations remain explicit unknowns. Their type arguments do not imply
stored fields: `Wrapper<Guard>` alone does not establish that a value owns a
guard. In the pinned extraction, adding
`--include std::sync::poison::PoisonError` exposes its actual private `data: T`
field. The existing probe checks opaque and transparent captures and both binder
conventions, including an incoming `LockResult` and a returned poison carrier.
The two `Result` alternatives remain distinct; neither is silently discarded.

The view erases regions and trait evidence without checking their payloads for
well-formedness. It is not Rust type identity, memory layout, or a borrow checker.
The original document remains attached. Finite
shapes are shared rather than expanded into trees; duplicate/missing shared
definitions, binder crossings, argument-count mismatches, recursive field
shapes, unions, const generics, and unsupported type constructors are refused.
Bounds are 4,096 locals/shapes, 65,536 graph links/alternatives and substitution-cache units,
64 traversal levels, and one million traversal visits. One cache unit accounts
for a source-node key or one argument in its substitution environment.

This supplies the structural input to the guard-flow profile below. It establishes
neither initialization or move validity nor destructor effects, held locks,
blocking behavior, or deadlock freedom. Such analyses must interpret opaque
primitives explicitly rather than treating them as empty storage.

## Conditional guard flow

`inspect-ullbc-guards <input.ullbc> <crate::function>` interprets owned guard
carriers over the existing control and storage views. The profile admits
`MutexGuard<bool>`, tuples, transparent `PoisonError`, `Result`, Boolean mutation
through borrowed references, and the modeled standard Mutex/Receiver operations.
It binds method owners through compiler nominal declarations and trait impls.
It is conditional on well-typed pinned compiler input and the library contracts;
it does not revalidate Rust typing, generic instantiation, or primitive bodies.

The contracts assume `lock` may block and normally returns one owned guard in
either Result alternative; `recv` may block and returns no guard; dereference
preserves ownership; supported carrier destruction releases its owned guards on
normal return. On unwind, pre-call holds remain possible and no new returned
guard is assumed. These are modeling assumptions, not native library theorems.

A finite worklist reports possible held places at each reachable blocking site
and terminal block. Field moves preserve ownership, Result discriminants narrow
variants, and joins take unions. A moved or overwritten carrier invalidates
saved discriminant origins. Storage death never counts as release; unwinding
drops conservatively retain resources. Unknown operations or owned types refuse.
The report remains coupled to the input document. A held place identifies local
storage, not a global lock identity, and a nonempty set is not a concrete
counterexample. Empty local sets still require accounting for caller-held guards,
including guards reachable only through borrowed arguments.

Bounds: 128 blocks, 128 locals, 256 owned leaves across locals, field paths of
length at most 16, and 65,536 statement/edge visits. Exhaustion refuses instead
of truncating results. The existing storage/parser limits also apply.
The pinned compile-only probe checks actual early/late release, incoming result
carriers, value transfers, opacity, storage-death and unwind mutations, and wrong
drop owners. `cargo test -p horatio --test guards` checks the transfer cases and
move-chain properties. Neither checks nor reports establish native lock safety,
deadlock freedom, or the still-required soundness theorem for this analysis.

### Production state extraction

The state probe (`tests/probe-guard-state.py`, retired) extracts the actual private join
and removal operations from the Horatio Cargo package through pinned
Charon/Aeneas. Explicit free-function roots avoid incomplete inherent-method
selection. Indexed discriminant traversal and direct set insertion avoid the
pinned translators' mutable-iterator and `Cloned` trait failures. The analysis
retains its ordered sets, report format, bounds, and transfer behavior.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas TMPDIR=/existing/build/directory \
  python3 horatio/tests/probe-guard-state.py /existing/build/directory/state-probe
python3 horatio/tests/test-guard-state.py /existing/build/directory/state-probe
```

The probe checks both LLBC root bodies and generated declarations, retaining
unchanged output outside the checkout. A successful tool exit with no selected
functions is rejected. Its external templates are an inventory of unresolved
library interpretations, not installed Lean axioms or a proof. The current
capture requires two collection types and thirteen external functions.
Property tests check equal-domain join laws, exact removal and discriminant
invalidation, plus the existing unequal-length behavior. Completing the Lean
state-transfer proof still requires reusable collection models and a connection
to the control-flow worklist and primitive assumptions.

## Static mutex skeletons

`control::locks::skeleton` reads the acquisition skeleton of a set of entry
functions under profile `static-mutex-straight-line-v1`. Each entry is one
thread. The reader walks the normal path from block 0 and reports each
`Mutex::lock` call and each guard release, in order, with its source site. The
output has format `minerva-lock-skeleton`, version 1. Locks are numbered in
first-acquire order across the threads. There is no command; the library entry
point is the interface.

- An entry is a local, non-generic function without parameters.
- The normal path has no branch, no revisited block, and no abort. Unwind
  successors must exist, and the reader does not follow them. An assertion
  continues on its success edge: a failed assertion panics, and the premises
  exclude panics.
- The admitted calls are `Mutex::lock`, `Result::unwrap`, `Result::expect`,
  `mem::drop`, and `mem::forget`. Any other call is refused, local or foreign,
  including a guard `deref`. No call is inlined.
- A `lock` receiver has a lock identity only as a shared borrow of a local
  `static` of type `std::sync::Mutex<T>`, passed on by reborrow or move.
  Otherwise the whole read is refused with the origin: a borrowed temporary, a
  projection, a load through a reference, a global that is not a `static`, or a
  static of another crate. An unidentified lock never becomes another lock.
- A release is a precise `MutexGuard` drop or a `mem::drop` of a guard.
  `StorageDead` never releases, and the storage death of a held guard is
  refused. `mem::forget` consumes a guard without a release. A guard that moves
  into the return place, an aggregate, or a copy is refused, and so is a guard
  still held at `Return`.
- Bounds: 64 threads, 4096 locks, and 4096 operations per thread.

Only synthetic tests cover some of this profile. No real capture has a borrowed
global that is not a `static` or a static of another crate: stable
`thread_local!` reaches the lock through `LocalKey::with`, which is refused as a
call. The lock bound needs thousands of statics across many entries, and a
synthetic test covers it. The operation bound cannot trigger, because the
control view admits 4096 blocks per entry and each operation needs its own
terminator.

The pinned capture `tests/fixtures/static_locks.ullbc` (833 KB, one line) holds
the Charon ULLBC of `tests/fixtures/static_locks.rs`. `tests/static_locks.rs`
reads it: the eight admitted entries give `tests/fixtures/static_locks.skeleton.json`
byte for byte, and each of the ten refused entries refuses with its reason.
Regenerate the capture from the workspace root:

```sh
AENEAS_ROOT=/path/to/pinned/aeneas \
  cargo test -p horatio --test static_locks -- --ignored
```

The command fails when `AENEAS_ROOT` is unset and refuses a Charon checkout
other than commit `340b1af4`. The capture records its host target,
`aarch64-apple-darwin`, and the command refuses any other host before it runs
Charon. It runs Charon with relative paths, so the recorded
spans and file names are stable. Charon writes `short_names` in hash order. The
comparison ignores that order and nothing else: it keeps the committed bytes
when the captures agree, and otherwise fails and leaves the new capture for
review.

The reader reads and does not model. A re-acquire by the holder is a second
acquire in the skeleton. Blocking, poisoning, and panics are outside the
reading. The minerva test adapter `minerva/src/kripke_fixtures/locks.rs` reads the same
golden skeleton and does the modeling: it ends a thread at a re-acquire,
lowers the skeleton to lock programs, and maps each verdict back to these
sites. `minerva/src/deadlock/mod.adoc` states the premises of such a verdict. The skeleton names its premises under `assumptions`, and no proof
supports the reading. The library identities repeat the guard lane's table; a
unit test keeps the shared entries equal. `cargo test -p horatio --test locks`
checks synthetic programs, every refusal reason, and two properties: a random
program reads back as itself, and a corrupted program is refused or reads the
same.

## Prepared native operation contact

`audit-prepared-native` reads the LLBC produced by pinned Desc extraction before
Aeneas erases native operation details. It compares four complete bodies:
`Reservations::events`, `reservation_result`, `fill_cumulative`, and `append_copy`.
The [reviewed snapshot](https://github.com/LupumLabs/lupum/blob/main/horatio/source-snapshots/desc-native.json) also fixes the full
declaration roster, signatures, type representations, and trait method bindings.
This binds call numbers and field indices to their declaration context. Changes
to that roster require review even if they occur outside the four bodies.

The comparison retains source operands, places and projections, move/copy modes,
types and regions, branch order, arithmetic modes, storage operations, conditional
drops, and complete unwind subtrees. Source locations, block/statement numbers,
comment metadata, and output paths are omitted. The four selected source-text
strings remain exact, including their formatting and embedded comments.
Shared type nodes receive canonical
numbers after unique-definition checks; their sharing is preserved. Traversal is
bounded to one million visits and 128 normalization levels. Duplicate definitions,
reachable dangling references, cycles, and exhausted bounds refuse the input.
The initial definition scan and visit budget cover the entire input, including
material outside the semantic comparison. Duplicate definitions anywhere refuse.

The snapshot contains one declaration or shared node per line. It is a reviewed
structural baseline, not an automatically updated expectation. There is no adopt
command. Synthetic mutation tests exercise the checker; `extract-desc.sh` checks
the actual compiler output and then byte-compares the generated Lean definitions.

`PreparedNativeAudit` retains a borrow of exactly the admitted input bytes. The
CLI performs no rewrite or publication. Other function bodies, source-file tables,
target metadata, and compiler indexing caches remain outside this contact.
Native owner realization, library primitive semantics, unreachable drop/unwind
paths, progress, and compiled costs still require separate evidence. In particular,
an accepted snapshot supplies no native heap or termination witness.

### Scalar source control

`inspect-prepared-control` performs the same full audit and prints a versioned
JSON inspection report. The library exposes it through
`PreparedNativeAudit::scalar_control()`. Its constructor remains private and
the report has no deserialization interface. The original audit command's
output is unchanged.

The control report covers all 78 scalar statements, including every retained
unwind subtree. Sites are structural block paths within the checked function,
independent of Charon's administrative statement IDs. Graph targets index the
report's own node array. The six cuts match the observation adapter, with a
separate entry region for cursor initialization. Each region counts source
statements along a path from its cut up to, but excluding, the next cut. A terminal
statement is included; calls and drops count once regardless of their internal
work. Borrow-checking markers count as source statements too.

| Cut | Normal endpoint and statement count | Additional endpoints and counts |
| --- | --- | --- |
| Entry | Guard: 6 | |
| Guard | Read: 10; Returning: 11 | UnwindResume: 12; UnwindTerminate: 14 |
| Read | Push: 13 | UndefinedBehavior: 13 |
| Push | Increment: 1 | UnwindResume: 6; UnwindTerminate: 8 |
| Increment | Guard: 8 | CheckedArithmeticFailure: 5 |
| Returning | Return: 12 | UnwindResume: 10 |

Conditional drops retain skipped, returned, and unwind edges separately.
Checked `Add: Panic` retains an arithmetic-failure endpoint without inventing
an unwinding cleanup path. Unsupported control forms, unterminated unwind
paths, escaped loop targets, unreachable statements, and cycles between cuts
are refusals. Construction is bounded to 256 statements and 32 nested blocks.
Reachability starts at the actual function entry; cuts cannot create additional
entry points. The report is derived from the admitted document, and pinned Desc
replay exercises this construction before Aeneas erasure.

These are syntactic paths, including infeasible branches. Operand validity,
call/destructor completion, implicit failures of memory accesses, and native
control correspondence require separate semantics. The counts bound neither
machine instructions nor primitive or cleanup costs. In particular, this report
does not turn the conditional Lean completion theorem into native adequacy.

## Library boundary

The library API uses validated input and output wrappers so unbounded text
cannot enter a repair function by convention. Charon type-node, function, and
statement identifiers are distinct types; they can be observed in reports but
constructed only by successful recognition. Each bridge owns a role-specific
LLBC type and its report. Borrow through `llbc()` while they remain coupled, or
use `into_parts()` to retain the validated LLBC role while separating the
census. Differential validation accepts one `DifferentialInputs` capability,
so the generated roles cannot be reversed at the comparison call.

`LlbcDocument` establishes the 64 MiB resource bound, not graph validity.
Repair functions parse and recognize that bounded input before constructing an
output. Likewise, converting `UncheckedDifferentialFiles` into
`DifferentialInputs` establishes size and fixes the roles asserted by the
caller; `validate_differential` establishes correspondence.
The library is in-memory and performs no filesystem access. The binary owns
bounded reads and atomic, no-replace publication.

```rust,no_run
use horatio::{LlbcDocument, rewrite};

fn prepare(input: &str) -> Result<(), horatio::Refusal> {
    let input = LlbcDocument::try_from(input)?;
    let rewrites = rewrite(input)?;

    publish(rewrites.production().as_str());
    audit(rewrites.report());
    Ok(())
}

fn publish(_: &str) {}
fn audit(_: &horatio::Report) {}
```

## Verification

The experimental lifecycle contact uses `prepare-lifecycle-marker <input.llbc>
<output.llbc>`. Its separate profile requires the resolved core `PhantomData`,
the two native wrappers' private fields and invariant lifetime region, and the
partial mutable-borrow specialization profile. It replaces only shared-unit
function types used as phantom arguments. Graph closure, unique definitions,
bounded traversal and rejection of escaped references guard the transformation.
Source text and region metadata remain untouched. Publication is atomic and
does not replace an existing output.

This prepares a value model; it is not the Released type-brand repair. Lifetime
erasure leaves no nominal brand index in Lean and grants no native construction
authority. The transformation remains trusted pending an appropriate pre-image
semantics. The lifecycle checker retains both LLBC artifacts and proves the
adapter's generated equations separately.

`prepare-dependent-writer-marker <input.llbc> <output.llbc>` selects a separate,
sealed profile for the `dependent_writer` crate's canonical `runtime::Retiring`.
It requires exactly the native private fields, the `u32` incarnation and `S`/`X`
field parameters, and the invariant lifetime marker; other runtime wrappers are
refused. It reuses the same graph, phantom-arrow and escape checks and the same
transformation. Raw source, regions and non-marker operations remain unchanged.
The original lifecycle command keeps its existing admission boundary. Preserve
the raw and prepared captures separately: this prepares generated values and
does not certify native ownership or source-to-LLBC correspondence.

`issy-bounds --root CHECKOUT qualify-toolchain --output FRESH_HELIO_DIRECTORY`
qualifies the reviewed lifecycle compiler selected by `AENEAS_ROOT`, using the
same source, build-receipt, binary and adjacent-driver validator as capture.
It checks the full selection twice, records bounded command evidence, and refuses
drift. It performs no extraction. The dependent writer selects only its Aeneas
translator through `WRITER_AENEAS_ROOT`. Its actual Charon frontend and adjacent
driver retain the provider-selected pinned `340b1af4` build under `AENEAS_ROOT`;
existing provider validation also applies to `CHARON` overrides. The qualified
reviewed bundle's distinct same-revision Charon build is unused by this capture.
The governed replay records the actual frontend, driver and translator paths and
byte bindings separately. Writer scratch storage must be on the external disk,
selected through `TMPDIR`, and native Cargo work remains subject to the caller's
execution limits. When `MINERVA_REPLAY_EVIDENCE_DIRECTORY` is set, both qualification
directories, including reports, selections and bounded command logs, remain in
that fresh evidence directory. Qualification records source-built provenance and
does not certify compiler correctness.

`emit-dependent-writer-route <input.llbc> <source-root> <output-dir>` checks the
original unprepared caller against the four code-owned current source buffers.
It publishes `context.json` (at most 8 MiB) and `WriterCallRouteRetained.lean`
(at most 64 KiB) together in a fresh directory. The latter contains only checked
numeric coordinates and the sealed profile digest. Source files are read through
the bounded no-follow boundary and rechecked before publication. The writer
wrapper retains these artifacts beside raw and prepared LLBC when evidence
capture is configured, and checks the actual emitted Lean certificate before
adopting generated definitions. By default it builds the named route module in
the canonical Lake project. A governed replay may instead supply a separately
qualified object closure through `MINERVA_WRITER_QUALIFIED_LEAN_PATH`; the wrapper
overrides the search path after `lake env` has run and checks the same emitted
certificate with the pinned Lean executable, without writing canonical project
objects. The qualified closure's exact source and object bindings are part of
that replay's evidence. The retained opaque accessor summary and source-to-LLBC
adequacy remain explicit assumptions.

`inspect-lifecycle-borrows <input.llbc>` imports the two native `resource_mut`
bodies into a typed reference context. Nominal impl identities select the methods;
declaration numbers are local to the input. The import checks generic signature,
field and call shapes and retains inference regions, two-phase borrowing, every
storage event, reborrow, direct call and unwind continuation. Source files, target
metadata, declaration context and instantiated call arguments accompany the result.
Unsupported instructions and malformed or excessively expanded shared graphs are
refused with a category and available function/statement location.

This context supplies source evidence for a later borrowing interpretation. It
does not solve region constraints, check initialization or loan liveness, interpret
storage death as borrow termination, or prove native/model correspondence. The
input remains compiler-produced, well-typed LLBC under the pipeline's frontend
assumptions. The lifecycle checker compares the imported method bodies before and
after marker preparation; the original type declarations retain the native brand.
The test fixture is the accessor declaration closure with shared nodes expanded;
the maintained extraction check also imports the complete fresh compiler artifact.

`emit-lifecycle-origins <input.llbc>` renders the same admitted reference operations
as a Lean body, preserving local and statement IDs, nominal field selectors,
resolved calls, borrow kinds and unwind blocks. Only validated numeric identifiers
enter generated terms; source text remains in the companion context. The origin
interpretation checks normal reference flow, including moved call operands and
local initialization. It uses a proved helper summary at calls. It does not
interpret loan permissions, two-phase activation, inference regions or exceptional
cleanup. The projection adapter and its connection to native execution are trusted.

From this directory:

```sh
cargo test --all-targets
cargo clippy --all-targets --all-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --document-private-items
```

## Process supervision tests

Tests whose verdict depends on a real child process starting, exiting or being
reaped within a few seconds are ignored by default, so `cargo test` does not
depend on host load. They cover the launcher supervisor, the prepared denial
lifecycle, `io::run` supervision, cancellation and fixture compiler reaping.

Of these 57 tests, the required control lane, `native-proof-tooling.sh
--test-controls`, still runs the 45 in its test binaries: 23 in
`proof_tooling_bootstrap`, 15 in `proof_tooling_script_leases` and 7 in
`proof-tooling`. The other 12, 10 in `issy-bounds` and 2 in `verifier_streams`, run
only with this command, which runs all 57 without the lane, on a quiet host, from
the workspace root:

```sh
cargo +1.98.0 test --locked -p horatio --all-features -- --ignored \
  actual_ prepared_denial_lifecycle:: tooling::tests::supervised_ \
  tooling::tests::signals_cancel_ tools::io::tests::cancellation_ \
  tools::io::tests::cooperative_sig tools::io::tests::timeout_ends_ \
  tools::io::tests::fast_oversized_write native_fixture_compiler_bounds_ \
  fixture_compiler_refuses_retained_writer \
  --skip actual_input_passes --skip actual_native_policy --skip configured_cache_bootstrap \
  --skip normal_capture_refuses_swapped --skip refuses_replaced_pinned_driver
```

The filters select exactly these tests; the skips leave out the other ignored
tests, which need pinned tools or fresh captures. Run it before a release, and
whenever one of these changes: in `proofs/MinervaExtract/`,
`native-proof-tooling.sh`, `extract-prepared-denial.sh`, `extract-causal-merge.sh`,
`extract-structural-admission.sh` or `extract-intuit.sh`; in
`horatio/src/bin/proof_tooling/`, `io.rs`, `bootstrap.rs` or `provenance.rs`; in
`horatio/src/bin/issy_bounds/`, `io.rs` or `capture.rs`; or a test file that holds
one of these tests.

A bootstrap test that panics or is killed can leave its launcher,
`<dir>/supervisor.sh`, and its coordinators running under the retained fixture
directory it prints. The coordinators lead their own process groups and ignore INT
and TERM. Traced fixtures record coordinator pids under `<dir>/trace/`; untraced
ones record none. Nothing retires them automatically until the fixture owns its
process groups, which is follow-up work.

## License

Horatio is available under the Apache License 2.0 or the MIT License.

## Reader binding proposals

`reader_binding::ReaderBindingProposal` decodes bounded exports from the pinned
Lean declaration environment and proposes the fixed Reader baseline name map.
It carries no semantic or correspondence acceptance. Issy's repository gate
submits its records to Marcellus's independent auditor through the existing
digest-pinned development dependency.
