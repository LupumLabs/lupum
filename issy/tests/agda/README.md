# Agda contract corpus

These notes cover the Agda and Rzk corpus under `issy/tests` and the `issy`
command line, built with the `cli` feature, that checks
`#[issy::settle(...)]`, the attribute that [Issy](../../README.md) publishes
over [Belle](../../../belle/README.md)'s `frontend::contract` module.
Compiling an annotated function settles admission only; the command line and
an explicit Agda run settle the named proof. The corpus also keeps the Boolean
Agda and Rzk pilot below.

`issy settle emit` writes the Agda obligation for one annotated source file,
`issy settle check-encoding` checks a saved obligation against the exact source
bytes, and `issy settle bundle` freezes the inputs of an explicit Agda run.
`issy agda prepare-builtins` prepares Agda's builtin interfaces; `issy rzk emit`
and `issy rzk check-encoding` serve the Rzk lane. Belle owns contract
arguments, admission through Vav, and obligation assembly; the command line
owns files, source digests, and checker inputs. In source files it accepts
exactly one attribute path, `issy::settle`.

The attribute attaches a Cubical Agda contract to a Rust function, and the
tool emits an obligation over its translated body. This first experiment
admits a closed, total Boolean fragment.

The intended language consumer is [Vav](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/VAV_DESIGN.md), whose semantic
core is the dCBPV+ development in the Issy workspace. Vav's Rust language implementation
will depend on Cubical for Cartesian cube geometry and on Affectus for
simplicial geometry. Cubical also writes
the relevant Rust contract declarations for Vav to interpret. Today Belle
assembles the Boolean Agda obligation through Vav's lowerer, and the command line
binds it to source files. Separating declaration production from language
interpretation requires a deliberate dependency migration; the behavior below
describes the current implementation.

The existing Cartesian `CubeMap` implementation currently lives in
[Affectus](../../../affectus/README.md). Its intended home is Cubical's geometry
library. Moving it requires the facade/macro split and consistent migration
of Affectio's substitution and the cube/simplex comparison.

The companion [Affectio crate](../../../affectio/README.md) introduces an affine
execution boundary that re-exports Issy, and with it this attribute, for pure
functions inside a resource action. It reindexes computations only along the cube maps of
[Affectus](../../../affectus/README.md); [Affect](../../../affect/README.md) is the façade
over both. Their runtime callbacks remain outside this frontend's admitted
fragment and proof claims.

The [Rzk Boolean/tope contact](../rzk/README.md) now includes a source-bound
backend through Vav. `issy rzk emit` accepts an unannotated admitted Boolean function
with up to eight declared inputs, four referenced inputs, and four lowered
conditionals; `issy rzk check-encoding` checks the
complete saved module against the exact source bytes. An Agda contract annotation
is refused by this lane rather than silently discarded. Existing Agda commands
and macro behavior remain unchanged.

Rzk checking is explicit and separate. The generated module carries value
agreement and its endpoint restriction. A concrete emitted conjunction also
checks exchange, diagonal, and both faces. The earlier handwritten pilots
retain their overlapping-axis extension and owned-effect observation tests;
neither the new emitter nor those pilots transfer proofs between checkers.

```rust
#[issy::settle(
    module = "VavBoolSpec",
    predicate = "Meet",
    proof = "meet-contract",
)]
pub const fn meet(
    x: ::core::primitive::bool,
    y: ::core::primitive::bool,
) -> ::core::primitive::bool {
    x && y
}
```

`#[issy::settle]` checks admission and structural encoding, preserves the original
function tokens apart from a constant, first in its body, that fails to compile
unless each spelled type is the primitive `bool`, and adds the generated
declaration to rustdoc. It performs no file access, process
execution, registration, or proof checking. An ordinary successful Rust build
does **not** mean that the Agda contract holds.

## Explicit proof contact

From the workspace root:

```sh
cargo +1.98.0 run --locked -p issy --features cli -- settle emit issy/tests/fixtures/meet.rs
python3 issy/verify.py
```

Use a private output directory for reproducible work. `python3 issy/verify.py`
does this automatically and pins Agda 2.8.0.2. It rechecks the source closure,
uses Agda's builtins and the repository's `Vav.Boolean` module, and requires no
external Cubical library or network access.

The emitter accepts exactly one complete function with one literal
`#[issy::settle(...)]` attribute. Imports, surrounding modules, extra items,
conditional compilation, and macro aliases are refused. It writes a
deterministic `VavGenerated` module to stdout, including the exact input's
SHA-256. Admission and encoding checks finish before writing; callers must check
the exit status before consuming output because an I/O failure can leave partial bytes.
The emitter currently requires Unix and opens regular files without following
the final symlink or blocking on a FIFO. Ancestor directories are caller-chosen;
this is not a filesystem sandbox. The macro has no platform-specific I/O.

A saved artifact can be checked against the exact Rust input without invoking
Agda:

```sh
cargo +1.98.0 run --locked -p issy --features cli -- settle check-encoding issy/tests/fixtures/meet.rs /path/to/VavGenerated.agda
```

This checks the source digest and independently matches the term against the
actual Vav lowering. It also checks the complete generated wrapper: options,
module/imports, arity, signature, declaration-ordered binders and inputs,
contract predicate/proof, and end of input. The wrapper must use the emitted
layout. The term admits the documented restricted whitespace grammar; this is
not an arbitrary Agda parser or an extensional equivalence checker.

Success prints `encoding matches admitted source; Agda proof unchecked`.
A missing or false named proof can still pass encoding checking. The source
is limited to 64 KiB and the whole artifact to 256 KiB. Both files use the same
nonblocking, final-symlink-refusing regular-file admission. Failure publishes no
success marker; callers must still check the exit status for partial I/O.
This command does not pin the imported modules or the compiler/prover closure.

Internally, both generation and validation return opaque checked values.
`CheckedModule` retains the exact admitted declaration. The CLI's `Source`
owns the original input bytes and that declaration together; `CheckedArtifact`
retains this source after checking the digest header and complete module.
Generated text is owned, while saved candidate text is borrowed immutably and
preserved verbatim. The constructors expose no replacement of either subject.
These are structural-checking results, with no authority to assert a named
Agda proof or its dependency closure.

Prepare frozen project inputs for an explicit checker run with:

```sh
cargo +1.98.0 run --locked -p issy --features cli -- settle bundle issy/tests/fixtures/meet.rs /path/to/VavGenerated.agda --module VavBoolSpec issy/tests/agda/VavBoolSpec.agda
```

Repeat `--module <Name> <file.agda>` for the contract's project dependencies.
The command first checks the exact Rust source and complete artifact, then
owns each selected module's UTF-8 bytes. It embeds the five Vav and two Cubical
support modules from this build. It emits one deterministic JSON object;
input file locations and argument order do not affect its identity. No output
is published on admission failure; stdout I/O can still fail partway through.

Module names use the annotation's ASCII dotted grammar. The bundle requires
the declared contract module and rejects duplicate names, case-colliding file
paths, and the reserved `Agda`, `Vav`, `Cubical`, and `VavGenerated` namespaces,
including case variants. Contract inputs are limited to 64 modules, 256 KiB
per module, and 4 MiB in total. They use the same regular-file, final-symlink
and FIFO policy as source admission. No directories are traversed.

The `cubical-proof-input-v1` object contains `source`, `files` (sorted `path` /
`source` records), `required_checker`, and `identity_sha256`. Its SHA-256 input
is the format name followed by a zero byte, then the framed source and required
checker version, the argument count and framed arguments, and the file count
and framed path/source pairs. Counts and frame lengths are unsigned 64-bit
big-endian integers; strings are framed by their UTF-8 byte length. The checker
policy requires Agda 2.8.0.2 with `--no-libraries --ignore-interfaces --safe
--cubical --warning=error -i . VavGenerated.agda`. Changing any selected module,
support definition, source byte, artifact byte, or checker policy changes the
identity. The identity covers unused selected modules too.

This is a frozen input set, not dependency discovery or a successful-checker
receipt. Missing transitive imports or mismatched module declarations are
left to Agda. Builtin sources, the actual executable, environment, and returned
checker result remain external. The digest is neither authentication nor proof
authority, and arbitrary imported JSON does not inherit the producer's Rust
admission checks. A future receipt must bind those remaining inputs and the
actual result before exposing stronger evidence.

## Local builtin preparation

On macOS or Linux, prepare Agda's builtin interfaces from a fresh source
snapshot with:

```sh
cargo +1.98.0 run --locked -p issy --features cli -- agda prepare-builtins /absolute/path/to/native/agda /absolute/path/to/agda/data
```

Select an operator-trusted native Agda 2.8.0.2 executable and builtin package.
Executable paths must be UTF-8 for the observation format. Launcher scripts,
final executable symlinks, and set-user-ID/set-group-ID executables are refused. Homebrew's `bin/agda` is a launcher; select its native
payload under `libexec` and the data root containing `lib/prim/Agda`.
The executable and its dynamic libraries must remain stable throughout the run.
This operation executes trusted local tools with the caller's privileges;
it is not an isolation boundary for hostile executables or builtin sources.

The fixed manifest in `issy/src/bin/issy/preparation/sources.txt` selects 36 Agda 2.8.0.2
sources. Each file is opened relative to a pinned root descriptor, refusing
symlinks at every selected component and refusing non-regular files. Ancestors
of the operator-selected root remain caller-chosen. Source bytes are owned
before execution, with limits of 256 KiB per file and 4 MiB in total.
Installed interfaces, package configuration, and unselected files are not
copied. A fresh private directory owns the data, project, home, and temporary
directories; no prepared cache is imported or reused.

Preparation checks the reported version and effective private data root, then
runs a fixed `--safe --cubical --two-level` bootstrap importing Bool, Nat,
Unit, Sigma, and Cubical.Path. The source-only snapshot is rechecked after
preflight, immediately before bootstrap. The bootstrap must succeed and produce exactly
seven nonempty builtin interfaces. Without installed `.agda-lib` metadata,
these interfaces are written beside their private sources. All selected sources,
the bootstrap, and the observed executable bytes are checked again afterward.
Only this complete transition constructs the internal `PreparedBuiltins` value.
Failed bootstraps cannot publish partially derived interfaces as prepared state.

Each process has a 60-second deadline, 64 KiB per diagnostic stream, null stdin,
and an explicit environment. GHC receives a 512 MiB heap limit and a 64 MiB
stack limit. Collected interfaces are limited to 8 MiB each and 16 MiB in total;
private-tree enumeration is bounded. These are not OS limits on total RSS or
temporary disk usage. SIGINT, SIGTERM, SIGHUP, and SIGQUIT cancel preparation.
The supervisor terminates the process group and reaps its leader on completion
or refusal. Trusted subprocesses must retain the caller's credentials and stay
in that group; deliberate process escape requires a separate sandbox boundary.

Success emits a `cubical-builtin-preparation-v1` JSON observation after removing
the private storage. A final cancellation check commits completed preparation;
subsequent interrupts use their default disposition during output publication
and error reporting. The record contains selected source hashes and their combined
identity, observed executable hash, version output, bootstrap source/options,
environment policy, and derived interface hashes. The source identity hashes
`cubical-builtin-sources-v1` followed by a zero byte, then sorted path/content
pairs, each framed by its unsigned 64-bit big-endian byte length. Interface
bytes may contain private absolute paths; their hashes need not repeat across
runs. The executable hash observes the selected file before and after execution,
and does not identify loaded dynamic libraries or prove which bytes were executed.
The JSON is not an importable prepared capability, complete toolchain identity,
project proof result, or native Rust correctness receipt. Callers must check
exit status because stdout I/O can leave partial output.

Run the real-checker preparation regressions after building the CLI:

```sh
python3 issy/verify-preparation.py /path/to/issy /path/to/native/agda /path/to/agda/data
```

They cover fresh preparation, exclusion of installed interfaces, changed and
invalid builtin sources, missing inputs, launchers, wrong executables, and
signal cancellation with cleanup, including interruption of publication blocked
on a full pipe. Ordinary Rust tests cover admission bounds,
owned snapshots, symlink/FIFO refusal, process outcomes, diagnostic floods,
deadlines, cancellation, and descendants holding output pipes.

## Generated contract

The generated contact is:

```agda
term : Term 2
term = branch (param fzero) (param (fsuc fzero)) (lit false)

implementation : Bool → Bool → Bool
implementation a0 a1 = eval term (a0 ∷ a1 ∷ [])

obligation : Spec.Meet implementation
obligation = Spec.meet-contract
```

`Vav.Target.Term n` admits only `Fin n` parameter slots. `eval` takes an
environment of exactly `n` Booleans, ordered by the Rust declaration. The
environment is a nested product ending in unit; `∷` and `[]` name those
constructors. This avoids unsupported indexed pattern matching in Cubical
Agda, including its loss of computation through transports.

The predicate receives the interpreted function, so an Agda record can package
preconditions, postconditions, and relational laws. The example requires both
pointwise agreement with conjunction and commutativity. `meet-contract` proves
that record for a model definitionally equal to the generated function.
Equivalent functions need not be definitionally equal in Agda; Cubical performs no
automatic extensional rewriting or proof search.

The repository's `issy/agda/Cubical/Contract.agda` provides explicit
contract transport. `along` moves a witness along a supplied function path;
`to-target` and `to-numbered` specialize it to Vav's encoding correspondence.
Contracts may be arbitrary universe-polymorphic families over the curried
function, including records with pointwise and relational fields. The path
and original witness are explicit; neither a Boolean success flag nor a source
digest supplies them. This does not assert that arbitrary contract witnesses
are equal or that transport is definitionally the identity.

`Cubical.Transport` proves the general dependent-family laws: identity,
composition, both inverse round trips, agreement along equal paths, and
compatibility with reindexing and fibre maps. `numbered-roundtrip` and
`target-roundtrip` recover the particular supplied contract witness. These
are paths between witnesses; no propositional-fibre assumption is required.

`Vav.Boolean.paths-equal` and `Vav.Function.paths-equal` prove that Boolean
values and their curried function spaces are sets. Consequently,
`Cubical.Contract.along-independent` identifies transport of the same witness
along any two paths between the same functions. `along-loop` proves that a
function loop acts trivially on every contract family, even one retaining
distinguishable data. This restriction comes from the Boolean function carrier;
the general transport module asserts no path independence for arbitrary carriers.
Forgetting witness data is still a directional operation: equality of function
observations does not supply an inverse for that operation.

`Vav.Scope` makes the valid numbered syntax explicit. Its canonical conversion
requires scope evidence and proves both erasure round trips; every `Encodes`
witness gives the same indexed target for the same numbered syntax. A contract
indexed by syntax can use these term paths through `Cubical.Transport`.
A contract that observes only the interpreted function can use
`Cubical.Contract`. Equal evaluation alone cannot transfer a syntax-sensitive
witness, such as evidence that the root constructor is a branch.

Vav owns the reusable `Function n`, currying/uncurrying round trips, and the
function-level encoding path. Cubical owns predicate application and transport.
Both support trees use only Agda builtins. The emitted module still applies
the named proof directly to its existing wrapper; authors can use these helpers
inside their named proof without changing the generated format.
Manual Agda runs importing these helpers need both `vav/agda` and
`issy/agda` on the include path; the replay copies both support trees.

The crate split replaced `#[vav::contract]` and `vav emit` with the Cubical
pilot's macro and emitter, including the diagnostic prefix. The macro now lives
in Issy as `#[issy::settle]`, the emitter is `issy settle emit` with the prefix
`issy: `, and the command line accepts only that path. The replay lives at
`issy/verify.py`. There are no forwarding aliases.
The generated module remains `VavGenerated`, and `-- vav boolean-v2` identifies
the unchanged Vav encoding. Contract fields, curried predicate signatures,
source digest coverage, and runtime function behavior are preserved.

## Admission invariants

- Safe synchronous monomorphic functions, optionally `const`, with zero to
  eight immutable by-value Boolean parameters and an explicit Boolean result.
- Binder identity removes `r#` and applies Unicode NFC, consistently for
  declarations, references, and duplicate detection. This aligns source-file
  parsing with the normalized tokens Rust gives procedural macros.
- Types must spell `::core::primitive::bool`; aliases and bare names are
  refused to avoid local type shadowing. The macro also requires each spelled
  type to resolve to the primitive `bool`; `issy settle emit` checks the spelling
  alone.
- Expressions contain only Boolean literals, resolved parameter names, `!`,
  `&&`, `||`, parentheses, expression blocks, and `if` with `else`.
- Calls, statements, mutation, references, destructuring, loops, macros,
  receivers, arithmetic, and unclassified attributes are refused.
- Contract arguments are `module`, `predicate`, and `proof`, each exactly once
  as a plain string literal. Unknown keys, duplicates, and other value kinds
  are refused at the offending token.
- Input files are bounded to 64 KiB; the complete annotated function to 1,024
  tokens and 32 group levels; expression depth to 32; literals to 1,024 bytes;
  Agda references to 128 ASCII bytes. Module references use dotted alphabetic
  segments with alphanumeric tails; definition references also allow hyphens.
  Agda owns name resolution and type checking.

The [Vav library](../../../vav/README.md) owns admission, binder normalization,
lowering, and term encoding. Its opaque `Program` and lowered `Term` each own
their arity and resolved syntax together. Belle's `frontend::contract` module
owns contract references, function interpretation, and obligation assembly;
Issy's macro and the `issy` binary share it. File access and source hashing stay
in the CLI.
The CLI's artifact module owns source admission and identity; its outer command
layer owns command-line input, files, and output. Source and artifact
errors remain distinct beneath that boundary. It reads the source first, checks
artifact size before parsing the source, then checks identity before layout.
The extracted proof consumes the exact Vav lowering core used by both frontends.
The printer now returns an immutable checked `Encoding` tied by a borrow to
that lowering. Belle validates the final module again before emission,
including every binder and environment position. This operational check is
shared by the macro, emitter, and saved-artifact command.

## Implementation proof

`Vav` is a sibling Lean library in Issy's existing `proofs/` Lake project,
sharing its toolchain, dependency pins, and reusable proof primitives. Its
combined contract uses `MinervaExtract.ResultModel.spec_and`.

Charon/Aeneas imports the runtime lowerer and byte checker through
`proofs/Vav/root.rs`, generating one shared term type. The tracked Lean proofs
show that the generated lowerer returns successfully, preserves parameter
scope and Boolean meaning, and produces at most three target nodes per source
node. Six checker entry/exit laws establish the byte cap, whitespace
classification, size/arity refusals, and acceptance/trailing-input conditions
on actual returned cursors. Ten further laws prove generated-model termination
and preservation of exact input bytes and bounded, monotone offsets through
scanners, index traversal, recursive terms, and accepted cursor paths.
Generated-model termination makes no native stack claim. Independent byte-list
relations now characterize maximal scanner runs. Token and literal checks are equivalent to
lexical and literal grammar judgments with exact returned offsets. Literal
validation is equivalent to the byte cap, matching arity, literal spelling, and
a maximal whitespace suffix consuming the original input. Independent index
and parameter relations now characterize both index loops, the exact successor
count around `fzero`, and the complete `param` syntax in both directions.
Parameter validation includes the same cap, arity, and full-consumption
conditions. Scope remains an admission/lowerer premise; syntax acceptance alone
does not establish `index < arity`. `TermSpells` composes every constructor,
including branch children in their exact order. `validate_term_iff` proves full
structural recognition for any finite generated term. `checked_lowering` binds
actual lowering and validation success on the shared term to scope, the node
bound, meaning preservation, and the accepted byte grammar. Exact axiom guards
cover eighty-six declarations, including the indexed bridge below.

The indexed Lean bridge constructs a canonical `Term arity` from the scoped
extracted term, preserving exact numeric parameter positions in `Fin arity`.
Its encoding relation preserves structure, node counts, and evaluation under
agreeing inputs; every source valuation supplies a declaration-ordered finite
environment. Spelling equivalence preserves original bytes and endpoints.
`checked_indexed_lowering` composes actual lowering and checking successes and
indexes its subject by the submitted arity. It follows from `CheckedLowering`,
which retains that term as computational data indexed by the exact source,
scope, extracted term, submitted arity, and original bytes. Its successful-call
equations and canonical encoding support witness transport over indexed syntax,
including data-bearing families and inverse/composition laws. It does not retain
refusals, outer failure or divergence, or parsed cursor state as data.
The certified `validate` and `lower` compositions return that checked subject
from the actual generated calls through the existing dependent-certification
primitives. Erasure recovers the returned term and preserves the exact domain
refusal, outer failure, and divergence. This is a Lean composition, not a newly
extracted Rust pipeline or a native proof capability.
This Lean value's correspondence to the value Agda elaborates still requires
a separate bridge; Lean equality transport is not a Cubical path.

The Agda module `Vav.Encoding`
defines the separate mathematical encoding relation: it matches constructors,
Boolean values, exact natural parameter indices, and inputs. Its
`meaning-corresponds` theorem proves equal evaluation for related targets and
environments. This does not prove that the printer emits the encoding of its
actual Rust input, or mechanically connect a Lean value to an Agda value.
Parsing, native execution and extraction adequacy, printer representation,
and that cross-prover contact remain separate assumptions. The bounded
[Verus comparison](../../../proofs/Vav/checker/README.md) reaches the same runtime
checker source but does not discharge its literal soundness obligation.

```sh
proofs/Vav/extract.sh
proofs/Vav/verify.sh
```

Extraction is read-only by default and refuses generated-file drift. Use
`proofs/Vav/extract.sh --write` to adopt an intentional change. The verifier
then runs Issy's shared Lean dependency, import, and axiom-provider checks.
Set `ELAN` and `ELAN_HOME` when Elan is installed outside the default location.
The complete extraction verifier and default Lake build include Vav.

## Assurance boundary

The Agda judgment is about the **generated function**. The Boolean relation
maps Rust `false`/`true` to Agda `false`/`true`, pointwise on inputs and output.
Transferring the theorem to Rust requires the stated correspondence of the
admitted source, its compilation context, and this translator. That relation
has not been mechanized. The source digest identifies input bytes; it neither
pins the full build/proof closure nor establishes translation correctness.

This experiment does not extend the claims of `proofs/MinervaCubical`, create a ledger claim, or
construct any Minerva runtime capability.

## Verification

```sh
cargo +1.98.0 test -p vav -p belle -p issy --features belle/frontend,issy/macros,issy/cli --locked
cargo +1.98.0 clippy -p vav -p belle -p issy --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo +1.98.0 doc -p vav -p belle -p issy --features belle/frontend --no-deps --document-private-items --locked
python3 issy/verify.py
```

Tests check the compiled Rust fixture, a bounded refusal corpus, generated
Boolean truth tables across arities zero through eight with proptest, source
selection and digest coverage, command failures, and compile-time rejection.
The explicit replay exercises
six emitter file/syntax refusals and twelve saved-artifact source/artifact
refusals, including oversized files, invalid UTF-8, long prefix chains,
writerless FIFOs, and symlinks. Every emitted replay artifact passes the
structural checker before Agda sees it. A deliberately weak Agda predicate
admits both an equal-meaning replacement and a changed-meaning replacement;
the encoding checker rejects both against the actual lowering.
Agda checks encoding correspondence, the original three positive contracts,
and all 54 constant/projection contacts across the admitted arities. Negative
controls reject changed operations, missing proofs, out-of-scope slots,
incorrect environment lengths/order, and incorrect encoding witnesses. All
checks deny warnings, including unsupported Cubical indexed matches. The replay
applies per-process timeouts and removes its scratch tree.
The replay also checks both contract-transfer directions and transport along
an extensional commutativity path. Each of the 57 positive emitted functions
is checked against the curried indexed interpreter, with generic contract
transfer in both directions instantiated with its actual named proof. A swapped
projection environment is rejected by this contact even when its deliberately
weak contract checks.
Two further controls reject a false function path and reversed input order.
The replay also proves equality between each recovered named witness and the
actual emitted obligation, and checks path independence at each emitted arity.
Separate contracts retain a Boolean tag and a universe-polymorphic carrier
with its value. They exercise identity, composition, both inverse directions,
reindexing, and projection of the contract while preserving its index. Negative
controls reject changing the recovered tag and reconstructing discarded data
with an arbitrary fixed tag.
All 57 emitted terms also instantiate canonical erasure recovery and encoding
uniqueness. Additional controls reject an unscoped numbered parameter, an
equal-meaning replacement with different syntax, and a branch-root witness
for a literal. The scoped-syntax replay derives its numbered subject from the
emitted Agda term; it does not establish identity with an extracted Lean value.
These artifact checks do not constitute a theorem about all emitter executions
or establish Lean-to-Agda correspondence.
The replay initializes its project sources from a freshly produced bundle,
independently recomputes the framed identity, compares embedded support with
the checkout, and checks the bundled obligation. Eight controls refuse a stale
identity after source, support, contract, artifact, checker-policy, path, or
module-set changes before writing any changed files. Rust tests cover the
resource endpoints, module/path validity with proptest, namespace collisions,
input-order/location independence, and unpublished bundle refusals.
Ordinary Cargo workspace tests do not require Agda or Lean.

### Retained pure rewriting experiment

[`VavRewriteSpec.agda`](VavRewriteSpec.agda) uses the existing scoped
`Term n` type. Steps and sequences retain their endpoints and rule choices.
The three pure rules select a constant branch or remove a conditional with
identical branches. Generic proofs cover value preservation, term substitution
and its identity/composition laws, path concatenation, contextual insertion,
and composition of one-hole contexts. Substitution can contract variables or
replace them with composite pure terms; it cannot introduce an owned operation.

Raw `Comparison` constructors retain a selected root overlap, the residual
reductions needed by a duplicated branch, erasure of a pure condition, and
independent branch reductions. They also record contextual insertion, pure
substitution, whiskering, and pasting. Reducing only one repeated occurrence
does not permit the identical-branch rule; the residual path reduces the other
occurrence first. The constructors express selected joining diagrams and closure,
not completeness of those diagrams. The separate endpoint confluence theorem
below does not enlarge this retained comparison vocabulary.

The two root paths remain distinct under any context and pure substitution.
A primitive comparison and its pasting with an identity also remain distinct
as raw syntax, while Boolean interpretation erases that distinction. Thus the
comparison datatype has no imposed unit, associativity, interchange, inverse,
or higher coherence equations. It is an experiment for selecting a later
presentation, not already a category of comparisons or a Squier completion.
With terms as objects, reductions are arrows and these comparisons are candidate
2-dimensional data. Reading them as 3-cells requires a separate algebraic
presentation with composable operations one dimension below reductions.

[`VavRewriteContact.agda`](VavRewriteContact.agda) instantiates the
root paths around the actual checked emitted term: both reduce a newly wrapped
redundant pure conditional back to that term. It retains the comparison under
nested contexts, a coordinate diagonal, and a closed constant substitution.
The replay checks these standalone fixtures after the existing source-bound
bundle corpus; bundle contents, identities, support sources, and the required
checker invocation remain unchanged. It adds four intended refusals: a wrong
endpoint, identification of distinct paths, replacing a comparison with its
semantic equality, and omitting the nonlinear residual reduction.

[`VavComparisonSpec.agda`](VavComparisonSpec.agda) gives these raw
comparisons a separate vertical composition interface. `Atom` retains the four
primitive families and explicit substitution, context, and whiskering labels;
it excludes raw identity and pasting constructors. `Chain` is an endpoint-typed
list of these atoms. `normalize` removes identities, flattens pasting, and
maps each action over the list. `decode` returns raw syntax, and
`normalize-decode` recovers every chain. The reverse round trip is deliberately
absent: normalization forgets structural pasting history.

The interface proves vertical unit and associativity laws. Each fixed action
preserves the empty chain and concatenation; this does not identify a composite
substitution label with nested substitution labels, or the empty context label
with no label. `Interpretation.fold` extends an interpretation of atoms into any
supplied `Vertical` algebra, preserves generators and composition, and is unique
among such extensions. `Vertical` requires unit and associativity equations;
it assumes no hom-set truncation, horizontal interchange, or higher coherence.
No simplicial nerve or cross-checker interpretation is constructed here.

The remaining interchange obligation is witnessed concretely. For comparisons
`u : p ⇒ q` and `v : r ⇒ s` on consecutive reduction paths, acting first on the
left and then on the right gives a chain distinct from acting in the opposite
order. Both chains have endpoints `p ++ r` and `q ++ s`, and Boolean evaluation
erases their difference. This remains true for two nested root overlaps around
the checked emitted term. Thus vertical normalization supplies composition laws
without silently treating all parallel comparisons as equal.

The emitted contact checks normalization, its chain round trip, retained context
labels, diagonal/closed substitutions, and the interchange counterexample.
Four additional rejection controls prevent reversed endpoints, forgotten action
labels, interchange by reflexivity, and a purported raw-syntax inverse. These
run after the same source-bound bundle corpus, with no change to admission.

[`VavComparisonEquations.agda`](VavComparisonEquations.agda) makes
the structural theory explicit. `Rules R` requires reflexivity, symmetry,
transitivity, congruence under pasting and the four actions, vertical units and
associativity, and preservation of unit/paste by each action. `Equation u v`
is evidence interpretable in every small proof-relevant relation carrying
these rules. This model-polymorphic encoding lives in `Set₁`; raw comparisons,
chains, and each relation's evidence live in `Set`. It avoids the checker
resource growth of the deeply indexed inductive derivation presentation while
keeping the pinned checker flags and replay limits unchanged.

`normalize-respects` proves soundness by supplying a model of all rules in
normal-form equality. Independently, `normalization-derivation` constructs
rule evidence from each raw witness to its decoded normal form. `normal-complete`
then derives equation evidence from any equality of normal forms. Thus equation
evidence exists exactly when the normal forms are equal. Normal-form equality
is a theorem's premise, not an assumed rule of the theory.

An observation respecting these equations factors through normalization;
`Descent.factor` proves the equation and `Descent.unique` proves pointwise
uniqueness. `factor-respects` supplies the converse condition. The codomain is
fixed within a comparison fibre; this is not dependent-type descent or a
quotient/HIT construction. No equivalence of equation-witness types is asserted:
a Boolean-tagged rule model proves reflexive evidence distinct from its
transitive self-composite. Empty-context labels and opposite whiskering orders
remain unrelated even in this theory.

The emitted contact exercises constructive completeness, diagonal and closed
substitution of equation evidence, and descent of normalization itself. Four
more rejection controls prevent forgetting a label, deriving interchange from
normalization, treating equation evidence as raw equality, and identifying all
equation witnesses.

`VavComparisonTarget.agda` packages a family of small vertical algebras over
all scoped sequence endpoints and an interpretation of every labelled atom.
`Interpret.run` folds chains into this target; `raw` first normalizes raw
comparisons. `respects` preserves every structural equation, and `decoded`
computes the observation of a decoded chain. `sandwich` proves that equality
in the target survives vertical composition on both sides.

`AtomicInterchange` is a separate capability requiring equality of the target
interpretations of the two atomic whiskering orders. `Interchange.raw-commute`
transfers it to decoded comparisons, and `contextual-commute` permits any
well-typed vertical prefix and suffix. It asserts neither equality of source
chains nor interchange of arbitrary composite comparisons. Here “contextual”
means vertical composition, not the term-context action.

The `retained` target recovers each chain, reflects equality of raw
observations back to structural equation evidence, and cannot carry this
interchange capability. The `counting` target interprets each labelled atom as
one and composition as addition. It admits atomic interchange while retaining
multiplicity, but forgets labels and order; `counting-not-reflecting` proves
that its equality cannot generally recover structural equations. The emitted
contact exercises both targets and a four-atom comparison with nonempty
vertical prefix and suffix. Two additional rejection controls prohibit
interchange in the faithful target and target equality used as chain equality.

`VavComparisonAction.agda` adds separately lawful target maps for pure
substitution, term contexts, and both whiskerings. `VerticalMap` preserves
vertical units and composition. `Lift` adds compatibility on labelled atoms;
`Lifted.equivariant` derives compatibility for all chains, and `respects`
transports equality of interpreted chains through the map. Identity and
composite maps/lifts are explicit, with nested edge labels retained.
`Actions` bundles the four families of compatible lifts. `Equivariance`
specializes the generic theorem to chains and raw comparisons.

Both retained and counting targets have these maps. The former uses the
existing labelled chain maps; the latter uses identity on counts. Lawful maps
do not imply atomic interchange, and the empty term-context map in the retained
target is provably not identity. Thus this interface does not assert identity,
composition, or interaction laws between the supplied action parameters.
The identity lift is distinct from requiring an empty-context lift to equal it.

`TransportedInterchange` maps a supplied target equality through each of the
four actions. It compares the images of the original two chains. For example,
substitution retains `substituted-atom σ (after-atom u r)`; canonical horizontal
composition of transformed atoms instead uses
`after-atom (substituted-atom σ u) (substitute-sequence σ r)`.
Identifying these requires additional label and endpoint compatibility laws.
The mapped-square theorems do not supply those laws.

Emitted contact exercises all four maps on both targets, noninjective and
closed substitutions, composition of a context lift with substitution, and
mapped interchange. Two rejection controls distinguish an atom-dropping
vertical map from a compatible lift and reject an empty-context identity law.

`VavSquareCoherence.agda` distinguishes endpoint alignment from coherence of
chosen interchange witnesses. `reindex` transports a target value along both
sequence-endpoint paths. `Alignment` relates the reindexed mapped routes to
the canonical routes; `Aligned.path` then converts a path between mapped
routes into a path between the canonical routes. `Coherent` asks whether that
path equals the particular canonical witness already supplied.

`Alignments` specializes this interface to all four maps. Substitution and
term contexts transform both atoms, using `substitute-append` and
`under-append`. Prefixing transforms the first atom and uses inverse
associativity paths; suffixing transforms the second and uses forward
associativity paths. `Coherence` is separate evidence comparing the aligned
`TransportedInterchange` path with the chosen `AtomicInterchange` path.
It is not derived for arbitrary targets merely from `Actions` or `Alignments`.

The counting target provides both records, with all four coherence proofs
computing to reflexivity. `Aligned.from-unique` also shows that uniqueness of
paths at the destination suffices for coherence. This makes counting a coarse
sanity model, not a demonstration of distinguishable higher witnesses.
The retained target cannot supply the alignments: even identity substitution
preserves a substitution label that the canonical whiskered chain lacks.
The obstruction cancels endpoint transport and discriminates the first atom.

Emitted contacts cover diagonal and closed substitution, nontrivial term
contexts, and nonempty prefix/suffix paths. Rejection controls refuse a false
retained alignment and reflexivity as a proof that arbitrary selected paths
agree. The latter is a typing control; the higher-witness model below supplies
an explicit nonimplication theorem for fixed supplied parameters.

These small target hom types remain an exploratory observation interface.
`VavAlignedTransport.agda` proves that aligned path transport respects identity
and composition of supplied aligned maps. The composite alignment concatenates
the mapped first endpoint path with the second alignment's endpoint path, at
both ends. `Composition.coherent` compares successive witness transport with
transport through that composite. `compose-coherence` then composes two supplied
chosen-witness coherence proofs. `reindex-compose` proves the corresponding law
for transport in the endpoint-indexed hom family. These theorems quantify over
arbitrary small types and paths and assume no uniqueness of path witnesses.
Emitted contact checks identity transport and composition with an identity
alignment after diagonal substitution.
Coherence between different composites of these comparison proofs remains
a separate obligation.

`VavWitnessCircle.agda` supplies a circle with a loop distinguished from
reflexivity by a Boolean double cover. The cover uses the checker's built-in
`Glue` primitive and an explicit Boolean-negation equivalence; transporting
`true` around the loop computes to `false`. It adds no postulate or external
Cubical library and does not classify all circle loops.

`VavHigherWitness.agda` uses lists of circle points as target hom types, with
append as vertical composition and every atom interpreted as `[base]`. Its
underlying action maps are identity functions and all four endpoint alignments
exist. The interpretation forgets source labels and order at the value level,
but its path witnesses retain the circle loop.

For this same target, actions, and alignments, `plain` chooses reflexive atomic
interchange and `plain-coherent` proves all four coherence fields. `winding`
uniformly chooses the nontrivial circle loop and also has all four coherence
proofs; `winding-distinct` proves these two coherent choices differ. `twisted`
instead traverses the loop in the first list entry when the first atom has a
substitution label. Identity substitution on two root atoms changes that
selection. `IdentitySubstitution.obstruction` proves the resulting witness
coherence impossible; `no-twisted-coherence` refutes the full record and
`interchanges-distinct` separates the two choices. `coherence-not-automatic`
rules out a uniform supplier of coherence for arbitrary supplied choices.
This does not rule out repairing the example by changing its alignments or
its selected interchange. The coherent reflexive choice is already present.
Emitted contact instantiates both coherent choices and the local obstruction;
two rejection controls prohibit collapsing the circle loop and reusing plain
coherence for the twisted choice.

`VavComparisonProduct.agda` combines two comparison targets using homs indexed
by a two-element type. Projection lifts preserve vertical unit/composition and
atoms; chain and raw folds project to the corresponding factor interpretation.
The four action families combine componentwise, with raw equivariance after
projection. Atomic interchange and endpoint alignments combine when both
factors supply them, and either capability projects back to each factor.
Chosen coherence likewise combines and projects for the componentwise actions,
interchanges, and alignments. This is not a categorical product universal
property for a category of targets.

`VavObservedWitness.agda` pairs the retained-chain target with the circle-word
target. Its left projection recovers the normalized comparison, retaining
atomic action labels and horizontal order; equality of raw product values
reflects the existing `Equation` relation. At a root comparison, a nontrivial
loop varies the circle component while its chain observation remains fixed.
Nevertheless this product has neither unrestricted atomic interchange nor the
full endpoint-alignment family: either would project to the retained target's
proved obstruction. A higher factor cannot repair an incompatible observation.
These observations concern normalized pure comparisons, not raw syntax or
execution traces.

A separate counting/circle product combines the two coherent interchange
choices and proves they differ. Its twisted choice still has no coherence for
the fixed componentwise actions and alignments, by projection to the circle
factor. Emitted contact checks observation recovery, label distinction, the
nontrivial loop, closed-substitution projection, and coherent winding after
diagonal substitution. Three rejection controls cover retained interchange,
loop collapse, and incorrect reuse of product coherence.

`AtomicSquare` now names a witness for one atomic pair. `TransportedSquare`
transports that supplied witness under all four actions; `LocalCoherence`
compares it, after a supplied endpoint alignment, with a specified destination
witness. The existing global interchange and coherence interfaces specialize
these local definitions without changing their obligations.

`VavSelectiveSquare.agda` records a word of four primitive constructor kinds:
root, duplication, condition erasure, and exchange. This observation deliberately
forgets term/step parameters and recursive action wrappers. A square exists
precisely when its two primitive kinds agree: `admit` constructs the kind-word
path, `classify` recovers the equality, and the combined target's
`project-admission` recovers the same necessary evidence. These are existence
and classification directions, not inverse maps on all higher witnesses.
A composable root/duplication pair refutes unrestricted interchange.

Pairing this observation with circle words admits local squares with either
of two uniform witness choices. `Choice` is explicit finite data with a checked
interpretation and coherence proof. The choices remain distinguishable on a
root pair. For every admission proof, both choices have substitution, context,
prefix, and suffix coherence; kind equality survives those actions
definitionally. An admission proof does not repair a twisted higher choice:
its local coherence still fails under identity substitution. Emitted contact
exercises an admitted square, diagonal substitution, mixed-kind rejection,
choice distinction, and the twisted obstruction. Three rejection controls
check missing admission, collapsed choices, and incorrect coherence reuse.

This is a pure comparison observation and a selective-cell example, not a
source-admission policy or execution observation. `Choice` supplies an example
of explicit witness data for a future bridge; no Rust representation or
Aeneas/Charon correspondence is provided.

`VavSequenceActions.agda` supplies the dependent route laws needed to compare
action parameters. `VavActionParameters.agda` bundles both term endpoints and
both parallel routes as a `Boundary`. Its `Laws` interface compares each action
with its identity and each successive pair with its combined parameter, after
transport along the specified boundary path. `MapAgreement.witness` derives
the corresponding hom-path comparison from the pointwise agreement, retaining
the chosen endpoint homotopies without path uniqueness.

`VavSelectiveParameters.agda` supplies all eight laws for the selective product
and applies their witness comparisons to either admitted choice. The component
carriers ignore boundary indices, but constant transport is justified by an
explicit path. Emitted contact checks all four identities and compositions, including diagonal
substitution, nested contexts, and two nonempty prefixes or suffixes. The retained target cannot satisfy these laws because it
retains a hole-context label. The selective target proves the converse boundary:
parameter laws still do not imply unrestricted interchange. Three rejection
controls catch omitted term-endpoint transport, transport of only one route,
and collapse of the winding witness through an identity law.

`VavFramedMap.agda` packages a hom carrier with its two distinguished endpoints.
A map carries its endpoint alignments. `Compatible` requires the two endpoint
triangles relating a pointwise homotopy to those alignments; it then proves
agreement on every supplied witness. `VavFramedCounterexample.agda` uses the
circle to show why identical carrier maps alone are insufficient.

`VavCanonicalSquare.agda` factors each actual canonical square transport into
the fold-equivariant map and the boundary reindexing/alignment. Its `apply`
theorems identify the composite with the transport used by `LocalCoherence`.
`VavSelectiveCanonical.agda` proves endpoint compatibility for all four actions
in the selective product, using the same constant-word transport homotopy as
the parameter instance. It preserves every supplied square path, including its
higher component. The common carrier retains both components, has inverse
encoding/decoding maps, and reflects witness equality.

The eight concrete laws compare identity and successive/combined canonical
transports in that common carrier. Emitted contact covers diagonal substitution,
nested contexts, two nonempty prefixes/suffixes, and distinct higher choices.
Two rejection controls catch missing endpoint compatibility and collapsing a
winding witness through canonical identity transport. `VavWordTransport.agda`
shares the actual two-atom fold contraction and constant transport homotopy.

These laws compare transported witnesses, not proofs of `LocalCoherence` or
labelled destination atoms. Arbitrary dependent targets, compatibility with
all specified parameter-boundary paths, coherence among law proofs, mixed
actions, a full 2-category, simplicial nerve, Rzk translation, and effectful
commutation remain separate. An effectful interpretation must preserve its
declared execution observations.

`VavContextSubstitution.agda` supplies the mixed pure action: it substitutes
all context side terms and proves the plug equation and dependent step/route
paths. Context substitution respects identity, composition, and context
composition. `VavMixedActions.agda` moves both endpoints and both routes in
`mixed-boundary`, then exposes the additional `MixedLaws.substitution-context`
contract for targets.

Given that contract and the existing parameter laws, the generic `Derived`
module proves insertion identity and composition. Applying `(C,σ)` followed
by `(D,τ)` gives `(D ∘ C[τ], τ ⋆ σ)`. The proof uses transport naturality and
composition for dependent hom carriers; the combined law is derived rather
than added as a field. `VavSelectiveMixed.agda` supplies the concrete mixed
law, retains supplied higher paths, and refutes it for retained action labels.
The latter is an obstruction for `Actions` alone, not an independence theorem
for the eight existing parameter laws.

Emitted contact covers all three hole positions with live side terms, a
compound substitution from one variable into two, insertion composition, and
identity. Three controls reject forgotten side substitution, equality of raw
wrapper orders, and collapse of a winding witness. These comparisons use the
map laws' endpoint homotopies. Matching canonical local-square alignments and
coherence among law proofs remain separate; no source rule or effectful
substitution is introduced.

`VavResiduals.agda` constructs a join for every pair of one-step reductions.
The case split follows shared child positions, handles all root/nested cases,
and exchanges reductions at distinct child positions. It covers the report's
nine residual kinds, including both duplicate orders and all three disjoint
child pairs. Source equalities are transported explicitly, avoiding unsupported
cubical indexed matching. Each join retains two actual `Sequence` tails.

`VavTermination.agda` proves strict tree-size decrease, accessibility, and
`length p ≤ size source` for every reduction sequence. `VavConfluence.agda`
uses strict size decrease and local joins to construct a common reduct for arbitrary
divergent sequences. It also proves uniqueness of supplied normal reducts and
transports an existing join through pure substitution. This is endpoint
confluence: it does not compare the two complete paths, choose a normalizer,
or prove coherence of the join construction under substitution.

`VavConfluenceContact.agda` covers the nine residual kinds using the emitted
term, nested contexts, sequences of different lengths, the duplicate tail's
two required steps, termination, the length bound, normal reduct uniqueness,
and substituted joins. Two rejection controls refuse a skipped duplicate
and an attempted conversion from `Join` to retained `Comparison`. The latter
still needs the missing false-root and selected/erased-branch cases, generic
condition/branch exchanges, and a separate comparison-completeness argument.
An all-normalizing-path theorem must explicitly handle comparison orientation;
the current directed language and targets supply no inverse capability.

The [extracted effect example](../../../proofs/MinervaExtract/Desc/Vave/FiniteObservation.lean)
separately proves that equal write/stop projections can conceal different
receipts. These pure rewrite witnesses do not authorize erasing effectful
conditions or changing effect order. No Rust rewrite checker, runtime optimizer,
Lean-to-Agda interpretation, or general higher-dimensional filler is added.


Licensed under either Apache License 2.0 or the MIT license.
