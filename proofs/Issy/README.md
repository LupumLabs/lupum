# Issy extraction contact

`root.rs` selects six operations from the shipped `belle` modules: implication,
assumption, introduction, elimination, conclusion, and hypotheses. The shim
contains wiring only. Parsing, formatting, and a proof-term frontend are outside
this contact.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract.sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract.sh --write
cd proofs
./verify-lean.sh +Issy +Minerva.Verification.Issy
```

The script verifies the repository's existing Aeneas/Charon source, binary, and
Rust toolchain pins. `--source-built` keeps the clean source and toolchain checks
and tests byte identity with independently rebuilt binaries; it cannot adopt
output. Generation runs in scratch storage, rejects unexpected artifacts, and
compares both the definitions and their external signature templates, with
trailing blank lines normalized. Enum
discriminants use the same checked qualification pass as Vav.

`Issy.Types` and `Issy.Funs` are generated. `FunsExternal` imports the shared
`Desc.StringModel` definitions for equality and copying over Aeneas's existing
`String` carrier. Extraction checks this binding as well as the generated
signature inventory. The definitions and Rust symbol names are unchanged; other
extracted callers can reuse them without importing Issy's formula types.
These are primitive
contracts, not proofs about native `alloc`, allocation availability, or translator
adequacy. The unused `MaybeUninit` template receives no carrier definition and
must remain absent from the generated operational definitions. Template files
are drift snapshots, not imported axiom providers.

`lifecycle/root.rs` is a separate provider boundary used by the proof-local
dependent writer. `extract-lifecycle.sh` first runs `proofs/Issy/extract.sh` to
enforce the existing pinned Issy checks, then extracts the selected protocol,
delivery, lease, recording, and release-field roots to
`Issy/Lifecycle/Types.lean` and `Funs.lean`. It applies
the shared native `MinervaExtract/native-replay.sh qualify` discriminant
qualification to the generated types and
drift-checks both files against the canonical lifecycle provider. It does not
change the Issy API or turn that provider into a proof of native resource effects.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract-lifecycle.sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract-lifecycle.sh --source-built
```

Use `--write` only to adopt an intentional lifecycle model change. The dependent
writer replay invokes this lifecycle check itself before extracting its caller.
The writer and both Issy provider replays use the pinned Rust utility for their
qualification controls, `MaybeUninit` exclusion, and template normalization.
The complete writer replay runs without Python.

`Issy.Formula` proves copying and structural equality for every finite generated
tree, successful implication shape, and exact formula-application results.
`Issy.Assumption` identifies the actual singleton sequent and its witness.
`Issy.Certified` uses `ResultModel.Dependent.certifyType` to attach caller-supplied
derivations to the actual returned formula. Its erasure law preserves the Rust
refusal, outer failure, and divergence cases; its beta law preserves interpreted
data under substitution. These theorems do not recover proof traces from opaque
Rust sequents.

`Issy.Resources` states canonical node/depth metadata recursively, relates it
to structural measures, and proves bounded construction with exact limit
precedence. Atom spelling and length are separate parser/admission obligations.
`Issy.Contexts` and `Issy.Union` prove total membership, ordered filtering, and
bounded stable union against the generated loops. Existing hypotheses retain
their order; unseen right hypotheses append on their first occurrence.

`Issy.Inference` gives total introduction and elimination contracts. Introduction
requires canonical formula inputs and a bounded context. Elimination requires
only a bounded left context for model totality; matching precedes the context
budget check. Their success and refusal predicates pin the actual conclusions,
hypotheses, and refusal precedence. These are totality claims about the generated
functional model, subject to the primitive and translation assumptions above.

`Issy.Preservation` composes the rules into `SequentValid`: canonical formulas,
distinct hypotheses, the 32-hypothesis budget, and logical derivability. `Inferred`
tracks successful selected calls from canonical formula inputs; its validity
theorem closes preservation over arbitrary finite inference histories. Logical
contraction uses explicit first-match position maps. No agreement between
independent data environments, computational proof recovery, or Vav authority
is inferred from this Prop-valued reachability relation.

`Minerva.Issy` owns the independent semantic language. It imports neither these
generated models nor Aeneas. `Minerva.Verification.Issy` exposes implementation
correspondence separately from the public semantic umbrella.

`Issy.Subject` composes the existing Vav quotation, indexed lowering, and
generated evaluator laws for one arity-two program: return the second Boolean
input. Its canonical bytes are `(param (fsuc fzero))`; the first input is the
evaluator's head and the second is its sole capture. Quotation construction
precedes execution, and both generated calls return successfully for every
input pair. Certification retains the actual returned bit and erases to that
same modeled computation.

`Issy.Replay` validates candidate bytes and arity with Vav's existing checker,
then checks a fixed four-field outcome table. Acceptance returns the indexed
lowering for those actual bytes and the complete result relation. Every input
pair has one mandatory field. Missing or duplicate rows cannot be represented
in this Lean type; the bounded transport decoder below enforces that boundary.
Validation and replay are total in the generated model, preserve typed refusals,
and reject wrong arity, a wrong outcome, and bytes selecting the first slot.
Forty-seven exact axiom guards cover these two modules. Their dependencies are
limited to the recorded subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The source theorem starts at Vav's numbered quotation. Rust regression tests
cover the corresponding Belle definition, checked bytes, existing record
binding, and compiled Rust projection on all four inputs; they do not prove
general parser or emitter correctness, native translation adequacy, or the
record witness/readout relation. The certificate transport below now feeds
this Lean replay model. The explicit Isabelle process lane below records separate provenance.
No runtime proof status or owner authority follows from this milestone.

`Issy.Bound` now composes the subject with actual assignment/record constructors,
Boolean witness binding, and the endpoint-entry continuation. The new
`record::Program::bind_boolean` derives its readout from its borrowed witness;
`Vav.RecordBinding.bind_boolean_eq` relates that selected source operation to
the existing generated binder for every result branch. The generic binder's
independent witness/readout contract remains unchanged.

The exact example returns length zero or one according to the second input,
retains the first input as its witness, and specifies every entry and out-of-range
lookup. The prepared continuation reads the actual returned record and returns
the second bit while retaining the complete package. Binding and continuation
are total for every model capture slice, with exact capture-count refusal.
Dropping the selected bit recovers binding, and dropping the refinement recovers
the full record/bit pair. Replayed subject evidence agrees with that actual
return. Twenty-nine exact guards cover this composition; the source-operation
equation has its own guard under the same recorded standard axiom profile.

Rust tests check the actual witness reference, unchanged borrowed inputs on
refusal, all supported capture counts, and Belle's four complete record cases.
The source-level Boolean readout premise is closed for `bind_boolean`; a generic
native owner, consumed authority, parser/emitter correspondence, and native
translation adequacy remain separate. The Lean model represents borrowed
witness values without Rust pointer identity. It adds no general dependent
effect rule or runtime proof-status API.

## Parametric guard-carrier transfers

`check-carriers.py` extracts three actual Rust functions from
[`guard_order.rs`](../../horatio/tests/fixtures/guard_order.rs): moving a poison
error, swapping two guards, and relaying both alternatives of a lock result.
It checks generated value-transfer laws for an arbitrary interpretation of the
external guard type, including the guard carried by an error.

```sh
python3 proofs/Issy/test-carriers.py
AENEAS_ROOT=/path/to/pinned/aeneas python3 proofs/Issy/check-carriers.py /existing/build/new-run
# Add --write to adopt an intentional generated-model change.
cd proofs
./verify-lean.sh +Minerva.Verification.Issy.Carriers
```

The same source is captured as precise-drop ULLBC and Aeneas-oriented LLBC.
The external run directory retains both artifacts, control and storage views,
raw and prepared Lean, proof logs, tool pins, and source hashes. A second capture
reverses the Rust tuple order: native compilation and model generation succeed,
but the swap theorem must fail. Default runs also require byte-identical tracked
models. A separate compiled-declaration audit requires all six axiom-free laws;
commenting out a law and its local guard must fail that audit. Write mode saves
the complete evidence bundle before adopting models. Rust fixtures are compiled
only; no blocking operation is executed.

The pinned Aeneas template declares one external `MutexGuard` type family and
no external functions. Preparation replaces that family in signatures with an
explicit `Carrier : Type → Type` parameter, removes its unused import from the
generic `PoisonError` declaration, and normalizes source comments. Function
bodies are retained. An unexpected external signature or a reference to the
family inside a body is refused. No external type axiom is imported.
[`Carriers.lean`](../Minerva/Minerva/Verification/Issy/Carriers.lean) proves six
laws without axioms. The inner Rust `Result` keeps both success and poison
payloads; the outer Aeneas `Result` describes modeled execution.

These laws describe returned values. They do not establish native linearity,
pointer identity, acquisition, destruction, exclusion, or liveness. Matching
source captures do not prove operational equivalence between ULLBC and LLBC.
The type-parameterization adapter and pinned translation remain part of the
correspondence boundary. Precise-drop observations are retained for the separate
guard-held-at-blocking analysis; they do not upgrade these value theorems into
lock-safety claims.

## Per-definition assertion proofs

`check-assertion.py` accepts one ordinary Belle definition, up to 64 KiB, and
checks its universal Boolean truth through both native constant evaluation and
an actual extracted caller. For example, `input.issy` may contain:

```text
definition reflexive (value :: bool) where if value then value else True
```

```sh
AENEAS_ROOT=/path/to/pinned/aeneas python3 proofs/Issy/check-assertion.py input.issy /tmp/new-caller-proof
AENEAS_ROOT=/path/to/pinned/aeneas python3 proofs/Issy/test-assertion.py --integration
```

Set `TMPDIR` to the intended build volume; each caller's Cargo output stays in
its temporary directory. The existing
Vav extraction checks enforce tool/source pins before the caller is processed.
The runner uses native Rust 1.98, the pinned Charon nightly, and the repository's
Lean toolchain. It requires Unix and an initialized proof workspace. Source
symlinks, nonregular files, excessive bytes, unsupported definitions, and false
assertions are refused. Every subprocess has an output limit, timeout, and
process-group cleanup through the existing Isabelle runner.

The production macro compiles `assert definition` with the submitted binders.
A fresh ASCII wrapper calls the original function by a qualified Rust path,
retaining raw and Unicode names without collision with the wrapper's arguments.
Charon resolves that actual call; the generated theorem states
`extractedCaller b₀ ... bₙ₋₁ = Result.ok true` for every Boolean argument. There
is one case for arity zero and at most 256 for arity eight. The kernel checks the
finite cases, and an exact axiom guard requires the theorem to have no axioms.

The pinned Aeneas backend can print Rust raw identifiers such as `r#match` as
unescaped Lean keywords. The runner retains original `caller.llbc` and produces
`named.llbc` using the backend's existing function-rename metadata and anonymous
local display names. Function identities, signatures, local identities, call
targets, arguments, and bodies remain unchanged. A separate validator compares
the complete JSON after erasing only those two display-name fields, then checks
the exact canonical aliases. This adapter and the backend's interpretation of
name metadata remain trusted; it is not a generic LLBC transformation proof.
Generated Lean bodies are never rewritten. Only source-location comments may
be normalized to `root.rs` after checking their actual source contact.

Artifacts are published only after the generated theorem compiles and source,
binary, tool-checkout, emitted-input, and model snapshots remain unchanged.
The output contains the original source, exact macro caller, locked consumer manifest, both LLBC
files, generated Lean model and theorem, and `verification.json` written last.
The directory must be new and outside this checkout, preventing generated files
from entering the source inventory. Publication failure can leave an incomplete
new directory; a complete report is required to inspect a successful run.
Existing files are never overwritten. The report records reproducibility,
including the validated translator commits and Charon toolchain; it does not
convey transferable proof authority.
Replaying requires the corresponding repository/toolchain;
consumer manifests retain their exact source dependency paths.

The integration controls cover closed definitions, raw/Unicode names, wrapper
and argument-name collisions, every admitted arity, false assertions,
changed source/model refusal, and independent rejection of a false Lean model.
Unit controls reject name-adapter changes to bodies, types, calls, and IDs.
The guarantee remains about the extracted pure caller under the existing
translation and compiler trust boundaries, not arbitrary Rust, effects, or
native compiler adequacy. Native checks and Lean proofs use the same submitted
source; neither is substituted for the other.

## Postconditions on submitted Rust

A standalone Rust file can contain an ordinary annotated mutation:

```rust
#[issy::post(|returned|
    returned == old(target) && target == requested)]
pub fn update(target: &mut bool, requested: bool) -> bool {
    let before = *target;
    *target = requested;
    before
}
```

```sh
AENEAS_ROOT=/path/to/pinned/aeneas python3 proofs/Issy/check-postcondition.py \
  /absolute/update.rs update /absolute/new-proof-directory
python3 proofs/Issy/test-postcondition.py
AENEAS_ROOT=/path/to/pinned/aeneas python3 proofs/Issy/test-postcondition.py --integration
```

The runner supplies Charon's registration prelude, freezes the submitted bytes,
creates a locked standalone consumer, and checks native Rust compilation. It
extracts the selected function both without and with `issy_verify`, using
separate build directories. Horatio checks the compiler-linked observation
profile and compares the complete executable declaration sets before Aeneas
translates them.
A configuration-dependent write is refused even when its postcondition is true.

This profile admits one safe, synchronous, monomorphic top-level function with
one through eight Boolean inputs, at most one `&mut bool`, and a `bool` or
`Result<bool, bool>` return. Pure profiles use `boolean-pure-v1` and
`boolean-result-pure-v1`; cell profiles retain `boolean-cell-v1` and
`boolean-result-cell-v1`. Pure predicates receive entry values and the return;
cell predicates additionally receive the final mutable value. Horatio
validates the standard Result declaration and preserves it in native comparison.
The extraction may include local pure Boolean helpers, single-cell Result helpers
for Result/cell subjects, and shared scalar `Fn` closures, within 64
retained function slots excluding the predicate. The annotated extraction has at
most 65 function slots, including the predicate and any inert helper predicates.
Pure helpers take zero through
eight Boolean inputs; cell helpers take one mutable Boolean reference and Boolean
values within the same eight-parameter bound. Closure environments contain shared
Boolean fields; captures and explicit arguments together have an eight-value
bound. This includes the empty-environment closure emitted
by `issy::issy! { term if enabled then requested else previous }`: the referenced
values travel as explicit arguments, not fields in a closure environment.

An inline Isar annotation may also select `u32-result-cell-v1`: Bool/U32 value
inputs, exactly one `&mut u32`, and standard `Result<u32, u32>`. Matching U32 cell
helpers and pure helpers with Bool/U32 inputs and a Bool or U32 return are admitted.
Closure captures, arguments and results may also use U32 under that profile.
The Boolean root profiles keep Boolean-only helper and closure signatures.
The `entry_types` array in the compiler context is mandatory
and ordered; display names do not supply type evidence. Horatio's contract API
and CLI now use `ScalarContract`/`scalar_contract` and `inspect-scalar-contract`/
`compare-scalar-contract`. The Boolean observation profiles keep their behavior.

`test-two-cell-shape.py` pins the extraction of two `&mut u32` cells before any
profile admits them. Charon gives each reference its own signature region:
`Free 0` and `Free 1` in parameter order, with body regions `Body 1` and `Body 2`.
The pinned Aeneas returns both given-back values inside the result tuple,
right-nested in source order: `Result ((core.result.Result U32 U32) × U32 × U32)`
is `(returned, final_left, final_right)`. The integration mode extracts an
unannotated fixture and compares these facts exactly. Lean then accepts the
right-nested ascription and refuses the left-nested one.

```sh
python3 proofs/Issy/test-two-cell-shape.py
AENEAS_ROOT=/path/to/pinned/aeneas \
  python3 proofs/Issy/test-two-cell-shape.py --integration /absolute/new-two-cell-shape
```

Every retained body and closure/trait link is compared across extraction modes.
Direct references are renumbered only to account for the inserted predicate;
sparse declaration identities remain intact. Execution order covers live functions,
and every live dependency must precede its caller. Generated auxiliary function
trait methods and drop glue remain compared but cannot be live callees.
When Charon selects nested declarations through its root-name prefix, their
auxiliary order is compared separately; the generated inventory includes the
selected Fn/FnMut/FnOnce definitions. Aeneas eliminates the unused drop glue. The naming adapter
changes only explicit names and preserves the original annotated IDs for Aeneas.
Generated modules must contain exactly the expected record and closure types, live functions,
and selected auxiliary definitions.

Closure admission checks the compiler's field order, shared reference types,
capture region parameters, receiver outlives relations, and Fn implementation
links. Body receiver regions and call-site region arguments must stay within
their compiler bounds. It does not infer captures from Rust identifier spellings.

Local records have a separate admission rule: transparent structs with one through
eight owned scalar or local-record fields. Declaration graphs must be acyclic,
with at most eight record levels and eight expanded scalar leaves matching the
root profile. Fields may be scalar type parameters instantiated with Bool/U32;
each parameter must occur directly or as a nested record argument. Declaration
identities, generic arguments, field order and layout remain in native/annotated
comparison. Recursive, external and opaque records, record interfaces and
whole-record captures are refused. Record applications
must supply exactly the declared scalar type arguments and no region, constant
or trait arguments, including when both documents contain the same mutation.
Record lifetime parameters, const parameters and generic constraints are refused.
The existing trait inventory excludes custom Drop and other
record implementations. The naming adapter assigns record aliases and verifies
that restoring display names reproduces the complete original model.

Recursive groups, indirect or unresolved trait calls, mutable or moved captures,
globals, and arbitrary user types or traits remain unsupported. This verifies a
supplied standalone source under the recorded configuration, not arbitrary Cargo
projects or all build configurations.
Compiler translation, primitive semantics, and native compiler adequacy remain
trust boundaries. No concurrency guarantee is inferred.

The theorem retains both the actual return and final mutable value and proves
the predicate on all admitted input combinations. A Rust `Err` is observed with
its payload and final cell, rather than treated as backend failure. Outer failure or divergence cannot
satisfy its required `Result.ok true`. Generated Lean definitions are unchanged.
The naming adapter canonicalizes declaration display paths, rename metadata, and
local display names; it retains all numeric identities and checks that every other
JSON field is unchanged. This also handles nested predicates under raw or Unicode
source names. Horatio binds the source identities before that adapter runs.

The generated theorem's actual axiom set must be empty or exactly `[propext]`.
The latter occurs when the pinned backend uses proposition-to-Boolean coercions,
including Boolean negation. `Axioms.lean` records and checks the exact set; other
axioms, including `sorryAx` or choice, are refused. `verification.json` records
the set explicitly. This logical dependency is separate from translation trust.

Artifacts include submitted and compiler source, manifest and lockfile, native
and annotated LLBC, the compiler-derived context, the naming-only LLBC adapter,
Lean definitions, theorem, and axiom guard. Publication uses the existing new
output directory policy and writes the report last. It rechecks submitted source,
Horatio and verification inputs, models, translators, and tool origins before
publication. Existing output is never replaced; an interrupted write may leave
an incomplete directory without a report. These artifacts describe the checked
extraction; their hashes do not prove equivalence to another build.

## Isar properties over generated observations

The submitted-source runner accepts a statement directly in the Rust annotation:

```rust
#[issy::post(r#"lemma replace: "returned = entry_target \<and> final_target = entry_requested""#)]
pub fn update(target: &mut bool, requested: bool) -> bool {
    let previous = *target;
    *target = requested;
    previous
}
```

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/check-postcondition.py /absolute/update.rs update \
  /absolute/new-proof-directory
python3 proofs/Issy/test-isar-postcondition.py
```

The decoded string literal travels on the compiler-linked predicate as bounded
`charon::issy::isar_v2` metadata: decimal start/end offsets followed by hexadecimal
source bytes. Offsets describe the literal in compiler-normalized source; `0:0`
means unavailable. Horatio admits it only on the unique
linked predicate, refusing duplicates, unsupported versions, invalid encoding,
and oversized payloads. Native comparison retains its previous rules; no subject
metadata is ignored to accommodate the new form. The Rust predicate is an internal
observation anchor. Its trivial body cannot discharge the Isar obligation: the
runner always checks the attached statement before publishing success.

The existing `--isar /absolute/replace.isar` option remains available alongside a
Rust closure predicate. Both obligations must pass. Inline text and `--isar`
together are refused, so external text cannot replace an attached obligation.
Inline Isar is capped at 16 KiB of decoded source, matching external files and
decoded compiler metadata. Rust raw delimiters and escape spelling do not consume
that decoded-source allowance. The signature and closure-predicate syntax retain
the shared Vav token budget; retained function attributes and body tokens are
outside that parser budget. Inner attributes remain first and the generated
predicate has its own lexical block. Every body's statements keep a separate
block, so the types the predicate copies from the signature resolve where the
signature's do. Stacked postcondition attributes are refused.
Closure predicates preserve recursive depth 0 through 32, or 33 levels including
the root. Vav's Boolean expression reader retains its separate 32-level contract.

Belle parses one named statement header and retains an optional native `proof`
or `by` body verbatim. Isabelle elaborates the embedded proposition using its own
HOL syntax, with compiler
parameters fixed as `entry_<parameter>`, the result as `returned`, and each final
cell as `final_<mutable_parameter>` in parameter order. These names come from
Charon's admitted parameter slots before the naming adapter erases display names.
Shared Vav signature admission removes raw prefixes and applies Unicode NFC to
binder identity, preserving ordered slots and refusing normalized duplicates.
Belle bounds parameter spellings to 64 UTF-8 bytes including a raw prefix before
normalizing; closure-predicate references allow 66 bytes. Each observation profile
still owns its type, mutability, lifetime and cell rules. No caller builds an
observation graph. This optional contact requires named ASCII observation names;
the underlying Rust/Lean postcondition checker still supports Unicode and raw
identifiers. Additional free variables, schematic variables, and free
type variables are refused. A well-formed property that the bounded simplifier
cannot prove is refused without a claim that it is false.

[`profiles.json`](profiles.json) lists each observation profile once. A row gives
the carrier, the cell count and scalar, a sample signature, the ordered spellings,
and Horatio's observation list. Three readers check the rows.
`horatio/tests/profiles.rs` builds each signature as LLBC and compares the admitted
context. `belle/tests/post_profiles.rs` compares the spellings that `issy::post`
offers. `test-isar-postcondition.py` compares `Profile` and `binding_names`.
A new profile adds a row. The `lifecycle-outcome-v1` row is read through
`outcome_contract` in Horatio and through `lifecycle-property.py` in Python.

A Rust `Result<bool, bool>` becomes HOL `bool + bool`: `Inl` means `Ok`, and `Inr`
means `Err`. Both retain the payload and final cell. For example:

```isabelle
theorem replace: \<open>
  returned = (if entry_reject then Inr entry_cell else Inl entry_cell)
  \<and> final_cell = entry_requested
\<close>
```

Inline `Result<bool, bool>` functions with one Boolean cell now use a symbolic
contact when their compiler body consists of direct reads, writes, constants,
Boolean branches, returns, and direct calls to pure Boolean or single-cell Result
helpers. The first example is
[`contract/try_replace.rs`](contract/try_replace.rs):

```rust
pub fn try_replace(target: &mut bool, requested: bool, allowed: bool) -> Result<bool, bool> {
    let previous = *target;
    if allowed {
        *target = requested;
        Ok(previous)
    } else {
        Err(previous)
    }
}
```

Its existing Isar annotation asks for the complete result/state equation. Users
write no summary or witness. `symbolic-observation.py` derives a candidate from
the admitted compiler body, including state at early returns. Its typed grammar
contains Boolean literals, parameters and conditionals, Rust result alternatives,
and result/cell pairs. `Minerva.Verification.Issy.Symbolic` reuses
`Vav.Indexed.Term` for the Boolean portion; Vav's Boolean-only result type cannot
itself represent the complete observation. Lean checks
`assertion0 inputs = Result.ok (observations inputs)` against the actual Aeneas
function, splitting on program branches without enumerating input assignments.
The preliminary Rust-predicate proof uses that equation too. Rust `Err` remains
inside backend `Result.ok`; backend failure cannot satisfy this theorem.

Isabelle's independent typed ML interpreter supplies this fact:

```isabelle
execution:
  "(returned, final_target) =
   (if entry_allowed then (Inl entry_target, entry_requested)
    else (Inr entry_target, entry_target))"
```

Both header-only and structured obligations are checked under this premise.
The checker substitutes the summary's projections for the output observations,
proves and discharges the resulting execution premise, then universally
quantifies the entry values. It checks the exact conclusion and rejects remaining
hypotheses or skipped proofs. This exports a closed symbolic proposition, with
no per-input instances.

The same equation is available for [`contract/try_replace_u32.rs`](contract/try_replace_u32.rs)
and [`contract/try_replace_twice_u32.rs`](contract/try_replace_twice_u32.rs).
The typed Lean context denotes words as Aeneas `U32`, not unbounded naturals;
its slot indices carry the slot's scalar type. Vav's Boolean terms interpret
guards over the Boolean projection of that context. The generator supplies a
full-context slot to `Value.booleanParam`; Lean computes its Boolean index.
Structural laws prove lookup preservation and both index/slot round trips for
arbitrary mixed contexts. This includes contexts extended by pure and cell calls.
The constructor's evaluation law keeps the full scalar context attached to the
slot. These laws have guarded `propext` dependencies; they do not certify the
wire codec or equate the Lean and HOL interpretations. Helper argument lists are
indexed by the callee's parameter types. A cell call binds its payload and final
state even on refusal. The HOL adapter uses `32 word` and checks helper signatures
and branch types. The runner imports the pinned `HOL-Library.Word` sources in a
HOL child session, keeping the existing 120-second session and 180-second process
limits. No separately built HOL-Library heap is required.

U32 contexts never use table generation, including for the preliminary predicate
proof. An unsupported body or failed symbolic equation is a refusal. This profile
contains no arithmetic, loops, general aliasing, or mixed Result payload types.
The frontend admits U32 only with an Isar statement and the complete cell/result
signature; the user supplies no summary or translation witness.
U32 literal constructors in the pinned Aeneas model depend on Lean's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms. The U32 audit admits that
exact dependency list, the `propext`/`Quot.sound` subset used by direct record
equations, and the existing empty/`propext` cases. It records the actual list in
every proof report. Boolean profiles retain their narrower
audit. Custom axioms, `sorryAx`, and unexpected proof output are rejected.

The correspondence between the Lean and Isabelle interpretations is **still
trusted**. HOL term construction is now checked locally, as described below;
both local contract encodings are also checked against one canonical artifact.
These checks do not establish primitive realization or a cross-logic bridge.
The generated Lean theorem proves execution
against the Lean interpretation; the Isabelle kernel proves the user property
against the HOL interpretation. Matching expressions in the two artifacts do not
prove that these interpretations agree. Native/annotated comparison and the
existing translation assumptions are unchanged.

### Aeneas specification interfaces

Every symbolic helper and root exports a standard Aeneas postcondition:

```text
WP.spec (generated_execution inputs)
  (fun outcome => outcome = symbolic_summary inputs)
```

`Helper<ID>Spec` and `ObservationsSpec` contain `AssertionRun.specification<ID>`
and its checked equation projection `specification<ID>_exact`. Callers use these
projections with callee implementations closed. The root projection also supplies
the preliminary annotation proof and the independently reconstructed exact Isar
property. `verification.json` records every specification under
`isar.aeneas_specifications`, including source size, checking time and actual
axiom dependencies for both the specification and its projection. Both theorems
must pass their audits. Missing or misnamed stages prevent publication. The checker
compiles the axiom guards and retains their sources with the proof artifacts;
published packages do not retain the compiled `.olean` files.

Lean clients can derive partial guarantees using consequence and compose through
Aeneas's `WP.spec_bind`. `Minerva.Verification.Issy.AeneasSpec` supplies constructive
conversion, consequence and observation-projection proofs over the existing Aeneas `WP.spec`; its four
lemmas have guarded empty axiom dependencies. The pinned upstream conversion and
consequence proofs use additional axioms, so directly applying them would exceed
the existing Boolean policy. The generated interfaces keep that policy unchanged.

Mutable helpers and the symbolic root additionally export final-state interfaces:

```text
state<ID> inputs : Bool or U32
WP.spec (generated_execution inputs)
  (fun outcome => outcome.2 = state<ID> inputs)
```

`Helper<ID>State` and `ObservationsState` contain these scalar summaries and three
checked theorems. `state<ID>_exact` equates the scalar expression with the full
summary's state projection. `specification<ID>_state` derives the state contract
from the existing exact specification. `state<ID>_execution` proves that observing
the generated execution's final state produces backend success with this value.
The last theorem consumes the state specification, so weakening that specification
to `True` cannot silently pass the boundary. Each theorem has a mandatory exact
axiom audit. The checker also generates independent expected-type obligations
against the actual function and original full summary; correctly named theorems
about unrelated propositions cannot satisfy this interface.
`isar.aeneas_state_specifications` records the contract, its `summary`
and `projection` evidence, source bytes and checking time; the existing exact
specification receipts remain unchanged.

Projection removes only terminal return components. Named calls, argument slots
and both Rust-result continuations remain, including any dependence of the final
state on a returned value. Callee summary bodies stay closed while checking the
projection, preserving sharing. Pure helpers receive no artificial state contract.
These are native Lean interfaces derived from the existing checked computation;
they add no annotation syntax or portable contract encoding.

`WP.spec` requires backend success and applies the predicate to the observation,
including ordinary Rust refusal and its final state. Backend failure and divergence
cannot establish a specification, even with postcondition `True`. `WP.dspec`
permits divergence and is not the interface used here. A partial description of
the output remains compatible with this total-execution requirement.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-aeneas-specs.py --integration /absolute/new-spec-tests
```

The consumer regressions prove refusal preservation, successful return of the
previous value, and retained intermediate state through a caller. They also
reject false partial guarantees and check the two result layers. These are Lean
clients of generated interfaces, not automatic translation of those partial
properties from Isar. The portable property profiles below retain their stated
language and interpretation boundaries.

`Minerva.Verification.Issy.ContractExamples` additionally proves a caller from
state-only callee contracts, for any payload type and helper implementation:

```text
WP.spec (replace initial requested true)  (fun outcome => outcome.2 = requested)
WP.spec (replace initial requested false) (fun outcome => outcome.2 = initial)
```

For two calls with permissions `true, false`, these imply that the final cell
contains the first requested value. No hypothesis constrains either Rust result
tag or payload. The first call may return early with `Err`; the enabled-call
contract still supplies the required state. On `Ok`, the disabled-call contract
preserves that state. Both contracts require backend success, including on Rust
refusal; weakening the observed property does not permit backend failure or
divergence.

The integration control imports the generated helper state module. Its
`StateOnlyCaller` proof unfolds the actual generated root and identifies it with
the abstract call skeleton. It specializes `specification<ID>_state` at the two
permission values and applies the abstract theorem, keeping the callee
implementation and full summary body closed. No handwritten contract provider is
needed. Bool and U32 callers are checked; the original exact-summary consumer
remains covered. This does not automatically extract or choose other weaker
contracts from helper annotations.

The abstract module proves state preservation for arbitrary return functions,
including success on denial and refusal on permission. Checked counterexamples
show that dropping either state guarantee loses the caller property, and that
the contracts imply neither rollback nor a particular return tag. Integration
controls reject weakened provider guarantees, reversed call arguments, a rollback
claim and an attempt to recover an exact return from the state-only interface.
Generated-state controls also reject exchanged result continuations, changed call
arguments, false scalar summaries, missing or misnamed evidence, missing audits,
weakened state postconditions and forged proofs. Publication failures leave no
output package. A coherent substitution of three axiom-free `True` theorems also
fails the independent type obligations. The rendering controls validate discarded branches before
projection and check mixed pure/stateful helper inventories.
`contract/try_restore_nested.rs` exercises nested calls with a payload-dependent
restoration on refusal. Its generated state proof must retain a successful case
split even when simplification makes no progress. An isolated Lean model exercises
that proof-driver boundary without the backend's broader tactic imports, accepts
the repaired proof and rejects the former backtracking tactic. The actual Rust
fixture separately passes the source-linked verification pipeline.
These examples are built by the consumer runner and the `Minerva` library glob;
they are not re-exported by the public verification umbrella.

### Reuse across independent extractions

`test-contract-linking.py` checks a standalone U32 replacement and a two-call
caller in separate verification runs. The provider is root `assertion0`; the
caller's callee has a different artifact-local ID. Aeneas regenerates the caller's
retained `named.llbc` under its supported `-namespace` and `-subdir` options, so
both generated models can coexist without rewriting Lean declarations.

The link theorem equates the actual callee application with the provider's
application for all inputs. This fixture's link checks definitional equality of
the source-linked extracted Lean functions and is axiom-free. Their connection
to Rust comes from the separate verification runs. Using the link does not reopen
their implementations. A separate module transports the provider's checked
final-state specification, with both callee bodies and the exact provider summary
closed. The caller then
uses the existing abstract retained-state proof. Its proof imports none of the
caller extraction's helper or root summaries.

The regression checks maintained-source identity, retained artifact hashes,
Aeneas binary identity and the Lean toolchain, and recompiles the evidence.
Controls reject exchanged arguments, inverted permission, a same-signature
decoy, weakened link and provider evidence, reversed call order and an assumed
link outside the axiom policy. Stale compiled candidate modules are removed
before each check. This is fixture-specific semantic linking, not a general
contract package importer or a source/candidate Rust optimization pipeline.
It does not avoid the separate source verification runs or discover declaration
identity for arbitrary types, closures, configurations or dependencies.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-contract-linking.py --integration /absolute/new-link-tests

AENEAS_ROOT=/path/to/pinned/aeneas \
  python3 proofs/Issy/test-contract-linking.py \
  --retained /absolute/verified-provider /absolute/verified-caller /absolute/new-link
```

### Inert helper postconditions

A caller extraction can contain helpers with their own `#[issy::post]`. Horatio
admits such an annotation only as inert metadata of that run. The helper must be
top-level. Its `HasPostcondition` link, the predicate's `IsPostcondition` link and
the predicate's specification source must agree uniquely. Neither side has a
precondition role, and no other declaration names either side in one. No retained
declaration, trait method or shared node refers to the predicate. Native
comparison then drops the predicate slot and the helper's link from the annotated
projection and renumbers the remaining slots. The predicate's Isar metadata is
neither decoded nor checked. The contract context lists the pairs as
`"helper_postconditions": [[helper, predicate], ...]`; a context without them is
unchanged. `derive` keeps each helper and removes exactly the listed
predicates from its inventory equation. A `src: Spec` label alone does not make a
declaration inert.

Inert links need a symbolic Result/cell root; the runner refuses them on other
roots. The caller's `verification.json` repeats the links under
`helper_postconditions` with `"checked": false`. The run proves the caller's own claim from the derived
helper summaries. It neither checks nor uses a helper annotation; each annotation
needs a run with that helper as root.

[`contract/rollback_contracts.rs`](contract/rollback_contracts.rs) keeps the
composed-update body and annotates all three functions with result-alternative
contracts. `stage` returns its entry value on success and preserves it on refusal;
`commit_or_restore` does the same for `previous`; `update` states the rollback
guarantee. The example under `issy/examples/rollback` is unchanged.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/check-postcondition.py proofs/Issy/contract/rollback_contracts.rs \
  update /absolute/new-rollback-caller --lean-property guarded
```

### Helper contracts consumed by a caller

`helper-contracts.py` (retired) makes checked helper annotations the
only helper facts in a caller proof. Each root is checked in its own run on the
same source: one guarded run per annotated helper (the provider) and one guarded
run for the caller. No multi-root inventory exists; the consumer composes the
retained packages.

The consumer checks every receipt digest and decodes each provider's
`property.bin` with the guarded decoder. It keeps those verified bytes and writes
the caller package's Lean sources from them, so a later edit to a package file
cannot reach the proof. Receipt names must stay inside their package, and only
`AssertionRun/<module>.lean` names are written. It pairs each root callee with the
provider whose `rust_entry` names it, then requires equal `entry_types`, payload
and final cell, and equal `source_sha256` across packages. Pairing only attributes a
provider to a callee. The weakened and state-only controls below come from edited
sources, so only they lift the source-digest check. In a copy of the caller package it generates:

- `ContractPredicate<ID>` imports only `SymbolicPredicate`. It defines
  `contract<ID>Predicate` from the provider claim and proves `contract<ID>_wire`,
  whose encoding equals the provider bytes, by `⟨by decide, rfl⟩`.
- `Contract<ID>` re-proves that claim about the caller package's own helper, from
  its checked specification with implementations closed.
- `ContractCaller` renders the root's `call-cell` nodes as a skeleton over abstract
  helpers. `caller_of_contracts` proves the caller's property from the contract
  hypotheses alone. The module may import only `SymbolicPredicate`,
  `AssertionRun.PropertyWire` and the `ContractPredicate` modules; the runner checks
  this list exactly. Helpers are variables, so no body or summary is reachable.
  The skeleton keeps every caller input, including one that no call or leaf reads;
  the unused-variable lint is disabled for that definition only. A compiled
  regression adds one unused input and also checks that the lint refuses it
  without that scope.
- `ContractInstance` proves `contract_shape`, the generated root equals the
  skeleton at the actual helpers, then `contract_property`, a `WP.spec` of the
  generated root.

A runner-owned module then checks each theorem's type against the generated
function and the expression bound to its decoded bytes, as the receipt interface
guards do. Every theorem has an exact axiom audit. A contract is re-proved in the
caller package rather than linked by `rfl`, because two provider packages both
define `AssertionRun.*`. The guarantee rests on those proofs and byte equalities; a
profile label selects a decoder and decodes nothing. The caller receipt still lists
the helper annotations as unchecked in its own run.

This slice admits cell calls and observation leaves at the root; pure calls and
branches there are refused. A root with no helper call needs no provider; the
integration checks one such root.

```sh
python3 proofs/Issy/test-helper-contracts.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-helper-contracts.py --integration /absolute/new-helper-contract-tests
python3 proofs/Issy/test-helper-contracts.py --retained \
  /absolute/update /absolute/stage /absolute/commit_or_restore /absolute/new-consumer
```

The integration checks `stage`, `commit_or_restore` and `update` from
`contract/rollback_contracts.rs` as roots and proves the caller from the two helper
contracts. The caller's own `execution_property` also compiles. Three controls
change only the `stage` annotation. A false success payload is refused by its
provider run, and a `Contract<ID>` built from those bytes fails in the caller
package. A true but weakened annotation, and a state-only annotation that takes
the provider's state route, both pass their provider runs but fail
`caller_of_contracts`. The state-only contract still proves a state-only target at
the `stage` call site. No state-only claim about `update` follows from it, because
every branch of the rollback caller depends on the staged payload. Each failure is
an unsolved goal or a type mismatch, never an unknown constant. The false control
is also the end-to-end regression for the annotated example: on its source the
`update` run passes and lists `stage` as unchecked, and the `stage` run refuses.

### Validate an emitted scalar alternative

`test-staged-specialization.py` takes the maintained two-replacement caller's
checked symbolic summary and emits a branch-only Rust alternative. Expansion has
a work budget and retains the same scalar function signature. This is a bounded
generation experiment; it does not select an implementation in application builds.

The original is verified independently. The generated function is then added to
the same source, and both roots are extracted again. Horatio compares the original
native LLBC with the original root's final annotated LLBC using its existing
structural comparison. Lean proves equality between the original extracted
execution and the actual emitted candidate, using the source's checked equations
with its function bodies closed. Candidate extraction uses Aeneas's namespace
option; generated Lean definitions are not renamed by text substitution.

The candidate carries only a trivial Isar property. It must separately pass the
execution equality, so this experiment cannot mistake successful property checking
for preservation. Four changes to the emitted Rust challenge the return value,
write, permission branch and state retained after the second refusal. They pass
ordinary extraction and the trivial property but must fail that equality.
Another control retargets the original caller to a same-named, same-signature
helper in a generated module and requires a structural context mismatch. The
combined source also compiles as an independent `no_std` consumer. This does not
test arbitrary generated trait implementations or configuration changes.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-staged-specialization.py --integration /absolute/new-specialization-tests
```

`--retained VERIFIED_SOURCE NEW_OUTPUT` reuses a verified package for the exact
maintained caller, then performs the remaining source checks afresh. This is a
fixture regression, not a portable certificate importer. The observation is the
Rust result and final scalar cell, with backend failure and divergence excluded.
Fusing intermediate scalar writes does not preserve a general effect trace, volatile
access, destruction schedule, heap behavior or concurrency semantics. The experiment
makes no runtime performance claim and does not establish general compiler adequacy.

### Bounded ownership and lifecycle candidate

`lifecycle/root.rs` is an allocation-free `no_std` candidate, outside the public
Issy runtime and scalar postcondition grammar. One owner and one callback share
an incarnation; neither can be replaced independently. Infrastructure allocation
is absent; no transitive storage bound is imposed on state, captures or capabilities.
The queue holds one
inert notification with a `u32` payload. State and captures stay in an ordinary
typed scope. This deliberately does not model independently replaceable
registrations, arbitrary closure storage, asynchronous callbacks or interrupts.

`with_runtime` introduces an invariant domain brand. `with_group` lends a restricted
session, then closes admission and destroys the callback on normal return. The
returned `Retiring<S, X>` owns state and the release capability, but no callback.
Borrows held only by the callback can therefore end while release is pending.
Borrows retained by `S` or `X` still have their ordinary Rust lifetimes. Dispatch
requires the actual session borrow and a matching live incarnation. A stale
notification cannot invoke a replacement, even if it remains queued across reuse.

Admission failure returns state, callback and capability. Queue failure returns
the exact event. Release is a capability interface: its implementer supplies the
resource-specific meaning of completion, retryability and uncertainty. A retry
retains ownership; an uncertain result moves into a type with no retry operation.
No resolution policy is supplied yet. Normal detachment does not need queue space.
Forgotten retirement values retain their reservation. A scope guard also closes
admission on unwind, so its queued notification becomes stale. Unwinding drops
the owned inputs without producing a resumable retirement value, and the slot
stays reserved. External-resource recovery on panic, eventual cleanup and progress
are separate obligations; the candidate makes no such guarantee.

`protocol.rs` is the actual kernel called by this Rust candidate. Pinned Charon
and Aeneas produce `Issy.Lifecycle.Types` and `Issy.Lifecycle.Funs`; the existing
discriminant qualification pass is the only generated-source adaptation. There
is no replacement slot carrier, bespoke heap interpreter or new primitive axiom.
`Minerva.Verification.Issy.Lifecycle` proves exact readiness, retirement, refusal
and reclamation equations over those generated types. Successful generation
advance is strictly increasing, and an exhausted slot never reopens. A composed
retire/dispatch proof uses the callee contracts with their bodies closed. It is
a composition of extracted operations, not a theorem about the whole native
controller.

`LifecycleQueue` checks the actual `enqueue`, `poll` and `take` Rust callers using
those dispatch contracts with the dispatch body closed. Refusal preserves the
queue, a live head waits for its owner, stale heads are discarded, and successful
consumption returns the exact event and empties the queue. Further composition
uses the queue equations with their bodies closed: enqueue followed by take
returns the admitted event, and a second take observes an empty queue.

The native queue is private to its branded root and holds only scalar events.
Its public ingress still requires an invariant branded notification. Direct
extraction of that lifetime marker is unsupported by the pinned Aeneas backend;
its function-pointer marker is rejected as an arrow type. The separate lifecycle
preparation described below admits this lifetime pattern for the borrowed
retirement adapter. Horatio's `Released` type-parameter repair remains separate.
Rust's domain and borrowing
checks therefore remain separate from the extracted queue contracts.

`delivery.rs` defines the actual callback capability used by the scoped runtime.
The candidate's callback bound is now `Callback<S>`; ordinary `FnMut(&mut S, u32)`
closures implement it, and concrete handler types can implement it directly.
Delivery consumes through `take` before invoking the callback. Charon/Aeneas
generate the trait's nominal Lean type and return both mutated callback and owner
state. `LifecycleDelivery` composes a callback's `WP.spec` postcondition with the
queue contract. Ordinary refusals preserve both states. Backend failure and
divergence remain unsuccessful executions; no queue-state observation on native
unwind follows from those backend results.

The concrete `Recorder` retains the previous and latest payload and conditionally
writes owner state. Its extracted `record_next` caller applies the delivery and
recorder equations with both bodies closed. The callback contract concerns the
state and callback values in the generated model, not arbitrary external effects.
Native tests separately cover panic consumption and the borrowed-closure adapter.

This capability boundary also makes a pinned lowering limitation explicit.
Direct `FnMut(&mut S, u32)` calls and `FnMut(u32)` instances with borrowed mutable
captures produced incompatible Lean result shapes in isolated probes. Aeneas's
builtin callable model does not supply the extra mutable-borrow results in those
cases. The Rust-defined trait lowers through the existing custom-trait machinery;
no generated function, builtin callable model or primitive axiom is replaced.
The blanket closure adapter and the branded scope are compiled and tested natively;
the concrete recorder implementation and generic delivery are extracted and proved.

`release.rs` makes the standalone candidate's release API consume its capability:
`Release::try_release(self) -> Attempt<Self>`. `Retryable` returns the remaining
capability; `Uncertain` holds it in a private `Quarantined` wrapper with no retry
operation. This replaces the mutable capability and separate status result.
`Then<A, B>` releases in order. If the first step completes, subsequent retry or
uncertainty contains only the second step. Completed resources are not retained
for another release attempt. Native destructor-counting tests check that completed
steps are dropped and unfinished steps remain owned.

The branded retirement delegates to the extracted `release::finish`. This checks
the matching reservation before invoking the capability. A `ReservationMismatch`
returns state and capability untouched. Native construction maintains the matching
association, but the extracted operation checks it explicitly. Retry and uncertainty
preserve the reservation; completion applies the existing reclaim equation.
`LifecycleRelease` proves twenty exact or WP contracts, including shared reservation,
sequential release and resumed completion with helper bodies closed. Their resource meaning
is conditional on the supplied capability contract. Aeneas reduces `Quarantined<X>`
to `X`, so Lean's value model does not establish Rust privacy or affine access.
Those remain native compiler boundaries, checked with rejection tests. Arbitrary
resource destruction, panic recovery and external completion are not proved.
The trait does not prohibit `Copy`, cloning or aliases held before admission.
Implementers must supply unique authority or justify shared/repeated release in
their resource contract. Quarantine prevents access through the returned wrapper;
it cannot revoke independent aliases. The consuming API alone proves no global
one-shot property.

`lease.rs` interprets one concrete borrowed obligation: completion clears a `u32`
cell, while a deferred attempt preserves it and readies the next attempt. Aeneas
generates `CellLease`, its constructor, its concrete release method and the
callers. The constructor and method return backward functions that carry writes
back to the original borrow. `LifecycleLease` proves six guarded equations,
including completion after retry and an arbitrary write through the retained
lease. Only readiness is split; both cell values remain symbolic. Caller proofs
keep the constructor and release bodies closed. `release_once` deliberately ends
the borrow on refusal; its false result does not claim that the cell obligation
was completed. No device, destructor or foreign resource is modeled by this cell.

Native retirement can use `CellLease`, and a regression exercises its retry and
completion. Generic extraction remains unsupported: the generated `Release`
trait method returns only `Attempt X`, whereas the concrete borrowed method also
returns a backward function. The maintained `unsupported/borrowed_finish.rs`
control must compile in Rust, extract successfully and have accepted generated
types, then fail Lean checking at this exact function-type boundary. It is an
unsupported lowering, separately recorded from semantic mutation controls.

`release/borrowed.rs` explores a separate resource interface. `ReleaseResource<R>`
consumes a capability and takes an explicit `&mut R`; its generated trait returns
the outcome and updated resource. A private `Borrowed<'a, R, X>` retains that
resource borrow across retry and uncertainty. Its inherent method keeps the
generated backward function. It does not implement the unsupported generic
`Release` interface or replace the native retirement API. `LifecycleResource`
proves eleven guarded laws over the generated types: constructor, completion,
retry, uncertainty, backend failure/divergence, arbitrary provider-postcondition
composition, concrete readiness equations and caller composition. The scalar
caller and its comparison with `CellLease` keep helper bodies closed. Values are
symbolic; only readiness and outcome structure are split.

The constructor associates later attempts with the same borrowed cell. It does
not prove a provider's authority over an external resource: any such association
is an explicit contract premise. Arbitrary hidden borrows inside generic resource
or capability arguments are not admitted by the successful generated dictionary.
Quarantine has no native retry operation, but dropping a quarantined owner ends
its borrow and does not establish completion. Native tests check retention while
the owner lives and destruction when dropped. The scalar observation equality
with `CellLease` establishes neither ownership equivalence nor native refinement.

`borrowed::finish` carries that same owner through retirement. The owned and
borrowed paths share `reservation_matches` and `protocol::reclaim`; the resource
operation runs only after reservation validation. The generated function returns
a `Finish`, its backward function and the slot. Ten `LifecycleRetirement` laws
compose the existing resource and reclaim equations without reopening either
implementation. They preserve returned state, the retry/uncertainty reservation
and the restored resource, and distinguish backend failure from an ordinary
returned outcome. The actual `finish_cell` Rust caller proves symbolic completion
after up to two attempts, including generation exhaustion, and preserves the cell
and slot on reservation mismatch. Its helper bodies remain closed in the proof.

The native `Retiring<Borrowed<...>>::try_finish_resource` adapter calls the new
operation. Both native finish adapters share result reconstruction, retaining the
incarnation, brand, state and unfinished capability. Tests cover capture detachment
before retry, completion and slot reuse, uncertainty retaining its reservation,
and panic preserving an intermediate write without reclaiming. These native checks
complement the extracted equations; they do not prove the branded controller's
full correspondence. The existing generic borrowed-`Release` rejection remains.

`Then<A, B>` also implements `ReleaseResource<R>` when both stages implement
that trait for the same resource type. First-stage completion passes the resource
as updated to the second stage. A first-stage refusal retains both stages; a
second-stage refusal retains only the second. Resuming cannot repeat the completed
first capability. Sixteen `LifecycleResourceSequence` equations prove these
transitions and compose retry, uncertainty, resumed completion and backend failure
through borrowed retirement, with provider and retirement bodies closed. The
equations retain the actual generated backward functions; their reconstructed
logical capabilities do not grant native release authority.

Five further `WP.spec` laws lift arbitrary provider postconditions through second,
first and resumed stages. A state-only caller can use the first provider's
guarantee and the second provider's preservation of that predicate; it need not
specify either returned capability. The retirement theorem carries this predicate
to the resource restored from the observed result, including retry and uncertainty.
These laws use the stage and retirement equations with their implementations
closed and the existing constructive consequence rule. They do not admit a
backend failure or divergence as an ordinary successful outcome, or add a new
property grammar or runtime representation.
The concrete readiness-provider instance establishes that the resource is zero
after the first stage clears it, whether the second stage completes or retries.
Its caller proof applies the state interface without specifying the pair's exact
returned outcome.

These state predicates describe the observed result. A later write through a
returned owner requires the exact restoration equations and the continuation's
contract; the predicate alone does not establish preservation after that write.

Native properties use independent writes to distinguish ordering, preserved
intermediate state and exactly which capabilities remain. Regressions cover
retirement retry, uncertainty, slot reuse and a second provider that writes before
panicking. A compiler control rejects conflicting access while the second stage
retains the original borrow. If both release traits are in scope, direct calls on
`Then` use `Release::try_release` or `ReleaseResource::try_release`; the native
borrowed-owner method remains inherent. This extension does not admit arbitrary
hidden borrows in generic stage arguments or prove external completion.

`borrowed::field::finish_left` exercises a concrete aggregate caller. A two-phase
provider writes the left field and returns its owner for retry. The caller updates
the disjoint right field, writes a later value through the retained owner, then
finishes retirement. Four `LifecycleFieldRestoration` equations cover the provider
phases, successful restoration and reservation mismatch. The success theorem
quantifies over both initial fields and every replacement value, including equal
initial fields. It restores the latest owner value into the latest sibling frame
and reclaims or exhausts the matching slot. A mismatch preserves both fields and
the slot. Provider, owner and retirement bodies remain closed in the caller proofs.

The field caller lives inside the borrowed wrapper's defining module tree, where
its field access is permitted. It adds no public owner-mutation interface. Its
native properties and compiler control distinguish disjoint sibling writes from
conflicting access to the retained field. This admits the concrete static-field
example into the extracted proof suite, not arbitrary reference identities,
reborrowing shapes or lifecycle Isar properties.

`LifecycleRuntime` includes ten contracts for the branded
`Retiring::try_finish_resource` and its result reconstruction helper. Its
additional replacement contract reuses `Borrowed::replace_resource`, returns the
previous value, and preserves the original owner and future restoration. Its
mutable accessor contract composes `Borrowed::resource_mut` and preserves both
generated restoration functions. Charon's
`--monomorphize-mut=except-types` exposes the helper's borrowed result shape.
The pinned CLI additionally requires explicit `--remove-adt-clauses` and
`--lift-associated-types=*` during option validation. The original generic
borrowed-`Release` negative remains unsupported; specialization does not make
every borrowed trait instance admissible.

This contact is captured separately because the combined graph hits a pinned
trait-implementation naming failure. `lifecycle-runtime.py` checks exact shared
declaration agreement, excluding leading source comments, then imports the
existing generated model. Only the five new types and five new functions enter
`Issy.Lifecycle.Runtime`. Namespace qualification avoids the generated `runtime`
local shadowing its module. The guarded adapter laws reuse existing retirement
contracts with helper bodies closed. They preserve the queued notification and
the original borrow's restoration function across all ordinary result branches,
and propagate backend failure and divergence separately. Six source mutants
exercise wrong reservations, result alternatives, retained owner identities and
queue loss.

`LifecycleRuntimeRetry` proves the actual `retry::finish_twice` caller with the
adapter and accessor bodies closed. The first attempt either returns directly
or retains a retry owner. That branch writes through `resource_mut`, then attempts
release once more. Ten equations preserve
the state, reservation, queued event, and later restoration across ordinary
outcomes; backend failure and divergence remain distinct. The second provider
premise observes the replacement, not the first attempt's post-state. A second
reservation mismatch is unreachable because the accessor cannot change the slot.
The symbolic equations quantify over values and provider contracts without
enumerating inputs. Seven additional Rust mutants exercise skipped attempts,
missing or incorrect writes, accessor panic, and corruption of the owner's
incarnation through replacement or mutable access.

The candidate exposes `replace_resource` and `resource_mut` on `Borrowed` and
live `Retiring` owners. Both retain the original cell borrow and capability.
Replacement returns the previous value; the accessor lends a mutable reference
for the receiver borrow. Semantic updates must preserve the capability's required
resource contract. Quarantined owners have neither operation. Compiler controls
reject access through quarantine, conflicting access to the original cell, and
consuming an owner while its accessor borrow remains in use. Native property
tests cover first/second result combinations, later writes through a retained
owner, and disjoint sibling writes when both fields initially have equal values.
The lifecycle compiler pin includes the reviewed returned-reborrow fix described
in toolchain/README.md (`toolchain/README.md`, retired). The experimented `FnOnce` updater
and arbitrary nested reborrow patterns remain outside this admitted profile.
No native pointer-identity, controller-history, or provider-completion theorem is
implied by these value/restoration contracts.

The admitted `lifecycle/scheduled_retry.rs` extends the native
caller to a finite replacement schedule. Only a `Retryable` return permits the
next write and attempt; exhaustion returns the last owner, and all other outcomes
stop immediately. The caller allocates nothing and uses no recursive stack.
The call bound does not bound a provider's execution time or guarantee completion.
Its replacements must satisfy the retained capability's resource contract.
Native property tests check the observed call prefix, final resource and state,
later writes through a retained owner, sibling preservation and slot admission.
Named cases cover empty and exhausted schedules and uncertainty with unused work.

The scoped compiler includes the reviewed phantom-region and loop-join fixes.
The lifecycle gate captures the schedule with the existing native adapter and
enables Aeneas sanity checks. Its generated body is retained in `Runtime.lean`;
shared definitions must still agree exactly with the base lifecycle model.

`LifecycleRuntimeSchedule` proves exact equality between that generated loop
and a structurally finite specification over replacement lists. The equality
preserves the complete `Result`, including backend failure and divergence.
Only a retryable return consumes a replacement; uncertainty stops with the
remaining owner and its reservation. Exhaustion returns the last owner. The
restoration function retains the entry incarnation, state and capability while
restoring the resource from the final matching returned owner, including later
writes. Its total equation also records the generated fallback for other
result variants. Mismatched reservations preserve inputs without entering the
schedule. No native ownership, provider-history or completion theorem follows.

Nine guarded laws cover arbitrary finite slices and provider outcomes. Seven
source mutation controls skip the initial attempt or write, change the written
value or replacement index, fail to advance, stop early, or retry a mismatched
reservation. Each control must extract and then fail its generated-body proof.
The gate retains precise-drop ULLBC and original/prepared LLBC alongside the
fresh model. The existing two-attempt caller and its contracts are unchanged.

`AeneasLoop` relates finite paths in the canonical transition system to the
generated `loop` combinator. A transition records an input whose body returns
`cont`; a separate final-body equation gives `done`, backend failure or
divergence. `LifecycleRuntimePath` instantiates this relation with the actual
generated schedule body. Continuation is equivalent to a retryable return with
an available replacement. It preserves the owner, state, queued event and
restoration function, threads the returned capability, writes the indexed
replacement and advances the cursor exactly once.

Every admitted caller has such a path. The continuation word has at most as
many entries as the replacement slice; it excludes the final body. A mismatched
reservation has an empty word and returns without calling the provider. Path
erasure gives the complete generated caller result, including its restoration
callback on normal return. Thirteen guarded laws cover the loop relation and
its schedule instance. Ten example laws check exhaustion, immediate completion
or uncertainty, and prefixes followed by failure or divergence.

These paths are generated-model iteration histories. They do not recover
native I/O from a final value, certify external effects, or supply a returned
owner after failure or divergence. Each of the seven schedule mutations must
independently fail both the final-observation and iteration-path contracts.
The path proof imports the generated adapter contracts without relying on the
collapsed schedule specification.

`AeneasLoop.callSystem` records every successful generated body call over
`ControlFlow`, including the final `done` call. `LifecycleInterpretation` uses
`Process.Scoped.CoordinationGraph.Interpretation` to project scoped process
markers to those actual calls and erase a returned endpoint to the complete
`finish_scheduled` equation. The initial endpoint and final returned endpoint
are explicit premises. Graph terminality alone supplies neither return nor
settlement, and the call labels are complete loop inputs rather than authenticated
provider events.

`LifecycleCoordinationExamples` realizes retry exhaustion through both generated
calls. It rejects omission of the final call, retains the returned owner's
reservation and restores the final pending resource. Separate failure and
divergence examples realize their completed prefixes and exclude every later
returned path. Eight additional loop-call laws, two adapter laws and thirteen
example laws have exact guards. These laws remain enrolled in the runtime inventory.
Its dependency build explicitly includes
the process interpretation, including on a fresh project build. Runtime scratch
trees carry those built process objects because a partial `Minerva` tree shadows
the same namespace on later Lean library paths.

`LifecycleRuntimeMatching` gives completed calls a fixed constructive selector.
Five independent normal-return rules describe retry with an indexed replacement,
release, exhausted retry, uncertainty and reservation mismatch. Their equivalence
to the exact generated body retains the current reservation, remaining capability,
queue and restoration callback. Cursor admission is separate from reservation
permission. The selected event distinguishes continuation from return and projects
to the original recorded input; it does not fabricate a provider observation.
Suffix composition resumes the same selector, and erasure reuses the existing
complete caller theorem with its original restoration frame. Failure and divergence
retain completed prefixes and supply no returning event or returned owner.

The core has 27 exact public axiom guards, and its examples have 19. Controls cover
stale capabilities, wrong replacements, the required final call, queue preservation,
later callback resources and wrong-tag fallbacks, provider bypass on mismatch,
repeated equal-valued replacement occurrences, incarnation exhaustion and stopped
prefixes. The runtime inventory now enrolls 165 theorem laws; the complete lifecycle
inventory enrolls 311. Fresh scratch trees also carry the explicitly built generic
transition modules. Both matching leaves have exact import inventories. This is
completed generated-model safety; native partial effects, outstanding provider calls,
authority transfer and progress require their own correspondence evidence.

`LifecycleRuntimeComposition` supplies the same matcher with its actual singleton
reached-state fragments. Projection recovers the existing selector. A second
fragment matcher indexes each completed call from its reached state, retains the
whole event and callback in memory, and increments the index once. Closed generic
composition certifies the stored trajectories, ordered inputs, actual endpoint
and exact completed-call count. Suffixes resume both matching memories and the
intermediate lifecycle endpoint. Empty memory is admitted at relative index zero;
retained event memory must end at the current indexed endpoint. Initialization
and folding establish its history provenance.

The core and examples have 25 and 15 exact guards. Controls include retry and
final-return occurrences, both memories at suffix entry, constant and
payload-dependent restoration callbacks, stale/reset/premature memory and wrong
indices, and completed prefixes before failure or divergence. The checker builds
the generic composition module and carries its objects into each scratch tree.
Both consumer leaves have exact import inventories and use unchanged generated
carriers. Pure fragment composition belongs in `Minerva.Transition`.


`LifecycleRetryConnector` relates a historical indexed retryable return to the
exact owner and runtime passed to a fresh method call. The existing event keeps
the complete return and restoration callback. The proof-only connector stores no
replacement return carrier. Historical return legality derives the reservation
for the supplied fresh arguments. Under an explicit provider-result equation,
`fresh_released` proves the new generated method's complete return using the
remaining capability and current resource, preserving queued data and checked
incarnation advancement.

This is continuity across two distinct method applications. The original indexed
`.done` endpoint remains terminal. The recorded body callback stays historical
and returns a resource. The old method restoration callback rebuilds an owner
with the prior capability and supplies no owner for the fresh call. Exact owner/runtime
agreement rejects changed resources, queue, slot or incarnation. Fifteen controls
include an actual generated `WriteOnce` retry followed by a fresh release, old
and restored capability rejection, historical callback retention, nonretryable
and continued-event rejection, and closure of the original terminal cursor.

The core and examples have 12 and 15 exact guards. Eight connector theorem laws
and fifteen controls are enrolled in native regeneration, bringing the runtime
and complete inventories to 165 and 311. Both leaves have exact import inventories
and reuse unchanged generated carriers. The connector establishes conditional
fresh-call equations in the generated model. Native invocation identity, custody,
intervening environment permission, suspended-call resumption, progress and any
conversion to dependent packet data require separate correspondence evidence.

The checker also imports both accessor bodies with
`horatio inspect-lifecycle-borrows`. The typed context retains nominal field
selectors, instantiated helper identity, all reference regions, two-phase autoref,
ordered reborrows and storage events, and the call's unwind continuation.
Method selection uses the resolved impl owner rather than fixed declaration IDs.
Original and prepared contexts must agree on both complete methods, source files,
target information and extraction options. Original declarations remain available
with the native marker. The report records both contexts with artifact hashes.
`emit-lifecycle-origins` projects these same bodies into `ReferenceBodies.lean`.
`BorrowOrigins` interprets their normal reference flow. `LifecycleOrigins` proves
that both return the location associated with the resource field, with the inner
body closed in the caller proof. The location is independent of its scalar
contents: a different equal-valued cell still fails the origin contract. Local
initialization, moved arguments and storage death are interpreted; clearing a
parent local preserves the child's reference. An abstract write observation
combines the origin theorem with the existing generated accessor equation and
preserves the owner, state, capability and other unequal location keys in its store.

These are eight additional guarded Lean laws, without input enumeration. Four
LLBC fixture controls omit return assignments or read dead/uninitialized locals;
their emitted bodies compile but their origin proofs must fail. The maintained
positive proof uses the fresh full compiler capture, including hash-consed nodes,
and original/prepared projections must be identical. Source text is never inserted
into generated Lean terms, and property tests cover declaration renumbering.

The reference-origin projection is a trusted adapter. Its interpretation does not
validate loans or inference regions, distinguish reservation from activation,
execute unwind cleanup, or establish native adequacy. The abstract update has no
permission predicate; applying it to a native write requires a separate permission
and store relation, including aliases and overlapping places. Neither a `StorageDead` event nor an origin
theorem proves restoration of a native borrow. The next paragraphs give a restricted
loan relation for suspended parents, surviving children and call-bound restoration.

`BorrowLoans` interprets the same emitted bodies with loan identities. It mirrors
these pinned Aeneas rules; they were inspected, not imported. `InterpExpressions.ml:1187,1244`:
a two-phase borrow makes a shared loan and a reserved borrow, and a mutable borrow
makes a loan and an active borrow with a fresh ID. `InterpPaths.ml:188,472`: access
through a reservation first activates it. `InterpStatements.ml:23,284,925`:
`StorageDead` moves the value into a dummy binding, and the returned borrow leaves
the popped frame. `InterpBorrows.ml:401,848`: give-back finds the loan by its ID.
Reserved and active borrows stay distinct. Where Aeneas would end a blocking loan
automatically, the fragment refuses.

`LifecycleLoans` runs both bodies from one explicit client context. The owner and
its resource cell are root slots, and contents are symbolic atoms. `erase` maps a
frame to origin locals; a reserved borrow erases like an active one. Each step of
both traces commutes with erasure, and `simulation` lifts this to the runs.
`borrowed_origin`, `retiring_origin` and `other_resource_rejected` then follow from
the loan runs at this receiver and resource. The only premise is the reference
association that the origin model reads. The
returned child is a fresh borrow. Its reborrow chain ends at the resource field's
borrow, whose loan is the cell. The release field holds the loan of the suspended
two-phase parent, and the owner slot stays lent. Activation is a separate step
and keeps the erased frame. `StorageDead` keeps every context value, so the chain
survives the death of each intermediate reference local. Ending the chain child
first rebuilds the owner with the child's written value in exactly the resource
field. After the call only the child can end: a wrong ID, a parent, the field
borrow and the callee's returned borrow are refused. A consumed continuation is
refused. With two call instances, the second call's continuation cannot rebuild
the first owner. When both owners and cells hold the same atoms, the two children
differ only by ID, and the sibling's child still cannot rebuild the first owner.
No step compares scalars.

This is a conditional projection along two traces, not an embedding of LLBC. The
start context, the association premise and the client write and restore operations
are explicit. No native adequacy is claimed. These are 24 guarded Lean laws. One
LLBC control makes the returned reborrow two-phase. Three interpreter controls
relabel the returned child, return into the outermost frame, or discard the value
at `StorageDead`. Each control passes the origin laws and fails the loan laws.
`python3 proofs/Issy/lifecycle-origins.py <new-directory-outside-checkout>` checks
the tracked projection and all controls without a fresh extraction.

`BorrowLoansStep` states one `endBorrow` step as a change of context values.
Outside borrow contents and shared payloads, exactly one active borrow of the
identity becomes `bottom`. Its content passes the clean check, and exactly one
loan of the identity becomes that content; the frame layout and every other
value stay. Every successful step has this form (`endBorrow_restoresOnce`). The
converse holds when every context value has depth below the interpreter's bound
64 (`endBorrow_eq_some_iff`). A step creates no loan, so after a restoration
list that starts with an identity, `endBorrow` of that identity is refused
(`restore_consumed`). This generalizes the consumed-continuation law of
`LifecycleLoans`. No uniqueness of identities is assumed. The module imports
only `BorrowLoans` and is outside the `lifecycle-origins.py` replay.
Fifty-eight guards cover every declaration.

`BorrowLoansForest` states the D8 restoration law intake.
`restore` is the monadic fold of `endBorrow` (`restore_eq_foldlM`). A
`ForestCert` lists selected identities, child first, each with the borrow whose
payload holds its loan, or with no parent when the loan is on the surviving
boundary. `ForestCert.check` decides on the full context: each selected borrow
is the one borrow of its identity and no borrow content holds it; each selected
loan is the one loan of its identity; each payload holds exactly the loans of
its children and no selected borrow; the payloads rebuilt in list order pass
the interpreter's clean check; every child precedes its parent. One step on a
filled context reduces to the two rewrite scans of `endBorrow`
(`endBorrow_fill`). Under a passing check, every child-first permutation
restores to `ForestCert.rebuild` (`restore_eq_rebuild_of_check`), and a schedule
that ends a parent before a child is refused with `none`
(`restore_eq_none_of_parentFirst`). The depth premise bounds only the contexts
before each step. The check reads no atom (`check_mapAtoms`). The client
`called` passes it with parents 6, 5, 4, 3, 2, 0 (`called_check`); loan 3
restores into borrow 2 while `lineage` gives borrow 1
(`called_parent_not_lineage`). The lens laws are per-step lemmas:
`endBorrow_putGet` for a clean written value, `borrow_endBorrow_getPut` for a
clean view, and `endBorrow_consumed` for the one-shot law. `borrow` admits a
view that holds a loan or a shared loan, and its immediate close is refused
(`nested_view_refused`). The module imports `BorrowLoansStep` and
`LifecycleLoans` and is outside the `lifecycle-origins.py` replay. Sixty-seven
guards cover every public declaration.

`BorrowLoanIdentity` states raw loan-id provenance (Q62, the interpreter half of
O13). `ids` lists the loan ids of a value structurally, with no fuel;
`contextIds` lists the ids of locals, caller locals, dummies and roots. A
successful `borrow` advances `next` by one (`borrow_next`), and every id after
it is an id before or `⟨context.next⟩` (`borrow_ids`). `StorageLive` and
`StorageDead` add no id and keep `next` (`live_ids`, `dead_ids`). A call runs
the `calls` oracle, which may set `next`; under the stated hypothesis
`MintsAbove calls`, a call, a step and a run add only ids with an index in
`[context.next, next.next)` (`call_ids`, `step_ids`, `run_ids`). `fresh` mints
`⟨next⟩` only when no value holds it (`fresh_not_mem`), and `hasId` finds every
held id (`hasId_of_mem`). Ids are unique among the live values at each mint,
not along a run. `LoanId`, `fresh` and `hasId` are unchanged. The module imports
only `BorrowLoans` and is outside the `lifecycle-origins.py` replay.
Thirty-seven guards cover every public declaration.

`BorrowLoanOrigin` names the origin of each loan id along an interpreter
history. An edge is an instruction or the end of a borrow, and `walk` runs a
history of edges. Under `MintsAbove calls` every edge keeps `NextAbove` (every
held id is below `next`), and an edge adds only ids in `[c.next, c'.next)`
(`apply_ids`, `nextAbove_walk`). `originOf` returns the last mint edge of an id
along the history, or the start context; `originOf_minted` certifies it as a
`LoanOrigin`. Equal origin data give equal raw ids across any two histories of
one start context (`originOf_injective`). Under `MintsAbove` and `NextAbove`
of the start, a held id keeps its origin in every extension and in every fork
(`originOf_stable_live`, `originOf_fork`), and every held id has an origin
(`originOf_live`). Pins show that one raw id can have two origins on a fork,
that no origin exists without a mint, and that ids are reused without
`NextAbove`. The module imports only `BorrowLoanIdentity` and is outside the
`lifecycle-origins.py` replay. Forty-three guards cover every public
declaration.

`BorrowLoanObservation` observes loan restorations on every history prefix. No
non-call step is a `RestoresOnce` (`step_not_restoresOnce`); under the call
hypothesis `RestoresNone`, no instruction edge is a restoration. A successful
`endBorrow y` restores only `y`, and the restored value is the fuel-free scan
of the borrow content (`restoresAt_finish`, `borrowContent_of_restoresAt`).
The profile collects the restorations of a history, and the observer `available`
adds the emissions of each admitted edge. Under `RestoresNone`, `available`
equals the profile on every history, admitted or not, with no depth bound
(`available_iff`); the depth bound matters only for declarative restorations
(`finish_of_restoresOnce`, `deep_restoration_refused`). Under `MintsAbove` and
`NextAbove` of the start, an end that removes its id makes every later end of
that id refuse (`oneShot_of_gone`, `restored_once_of_gone`). `twice_restored`
shows that `MintsAbove` alone does not give the one-shot law: a call that copies
a reserved id lets one origin be restored twice. The module imports only
`BorrowLoanOrigin` and `BorrowLoansStep` and is outside the
`lifecycle-origins.py` replay. Fifty-four guards cover every public declaration.

`BorrowLoanLedger` proves the one-shot loan ledger. `PairUnique` says that for
every id the counts of `loan`, `mutable`, `shared` and `reserved` holders over
all values of a context, at every depth, are `(0,0,0,0)`, `(1,1,0,0)` or
`(0,0,1,1)`. Every non-call step keeps it with no hypothesis
(`pairUnique_nonCall`). `NoCopy` is the same transfer for each call of the
oracle, and with it the invariant holds along every run (`pairUnique_run`).
Under `PairUnique`, an end removes its id (`endBorrow_removes`). Under
`MintsAbove`, `NoCopy` and `NextAbove` and `PairUnique` of the start, two end
edges on one path never restore one origin (`restored_once`). With `KeepsIds`
added, every minted origin is outstanding or restored, and not both
(`ledger_partition`, `outstanding_not_restored`); with `RestoresNone` added,
the observer has one entry per end edge and no duplicate (`occurrence_exact`).
Pins show that `NoCopy` is independent of `MintsAbove` and `RestoresNone`, that
`DummiesGrow` gives `RestoresNone`, and that the partition needs `KeepsIds`.
That real calls satisfy these laws is not proved here. The module imports
`BorrowLoanObservation` and `BorrowLoansForest` and is outside the
`lifecycle-origins.py` replay. Seventy-three guards cover every public
declaration.

`BorrowLoanCalls` closes the loan call contract over body tables. `Contract`
is `MintsAbove`, `NoCopy`, `KeepsIds` and `DummiesGrow`, and it gives
`RestoresNone`. `callOf table calls` runs the callee body with `execute`, and
`tableCalls table depth` iterates it from the refusing oracle. Each law of
`calls` gives the same law of `callOf table calls` with no body premise,
because a mirror body has no end instruction (`contract_callOf`). So the
contract holds at every depth (`contract_tableCalls`), and observer exactness,
the one-shot law, the ledger partition and occurrence exactness hold for body
tables under `NextAbove` and `PairUnique` of the start only
(`table_available_iff`, `table_restored_once`, `table_ledger_partition`,
`table_occurrence_exact`). For a callee given as a history with ends,
`NoCopy` and `DummiesGrow` still hold, and `ending_call_breaks_keeps` shows that
`KeepsIds` fails when the callee ends a caller borrow. A two-call instance
checks the four statements end to end (`demo_*`). The module imports
`BorrowLoanLedger` and is outside the `lifecycle-origins.py` replay. Fifty-seven
guards cover every public declaration.

`horatio prepare-lifecycle-marker` changes only admitted phantom arguments in an
LLBC copy. It requires the native invariant region, private wrapper fields, the
resolved core marker declaration and a closed hash-cons graph. Arrows outside
phantom arguments, references escaping erased nodes and unexpected marker shapes
are refused. Native source, lifetime metadata and original compiler artifacts
remain available. The generated marker is unit; this is a trusted preparation
step, with no proved pre-image semantics or native ownership correspondence.
It creates no nominal lifetime brand in Lean. Rust still supplies construction,
privacy and lifetime restrictions, and the provider supplies external completion
semantics. The laws describe modeled normal-return values and restoration, not
native execution histories, unwind behavior or eventual cleanup.

```sh
OPAMSWITCH=<existing-switch> \
  python3 proofs/Issy/lifecycle-toolchain.py /absolute/new-lifecycle-tools
AENEAS_ROOT=/absolute/new-lifecycle-tools/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/check-lifecycle.py /absolute/new-lifecycle-check --source-built
cargo +1.98.0 test --locked --offline -p belle --test lifecycle_probe
cd proofs
./verify-lean.sh +Minerva.Verification.Issy.LifecycleDelivery
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRelease
./verify-lean.sh +Minerva.Verification.Issy.LifecycleLease
./verify-lean.sh +Minerva.Verification.Issy.LifecycleResource
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRetirement
./verify-lean.sh +Minerva.Verification.Issy.LifecycleResourceSequence
./verify-lean.sh +Minerva.Verification.Issy.LifecycleFieldRestoration
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntime
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimeRetry
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimeSchedule
./verify-lean.sh +Minerva.Verification.Issy.AeneasLoop
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimePath
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimePathExamples
./verify-lean.sh +Minerva.Verification.Issy.LifecycleInterpretation
./verify-lean.sh +Minerva.Verification.Issy.LifecycleCoordinationExamples
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimeMatching
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimeMatchingExamples
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimeComposition
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRuntimeCompositionExamples
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRetryConnector
./verify-lean.sh +Minerva.Verification.Issy.LifecycleRetryConnectorExamples
./verify-lean.sh +Minerva.Verification.Issy.LifecycleOrigins
./verify-lean.sh +Minerva.Verification.Issy.LifecycleLoans
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoansStep
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoansForest
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoanIdentity
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoanOrigin
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoanObservation
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoanLedger
./verify-lean.sh +Minerva.Verification.Issy.BorrowLoanCalls
```

The checker compiles the `no_std` root, runs runtime/property regressions and
requires compiler rejection of conflicting captured access, retired invocation,
mixed root brands, an escaping session, uncertain or quarantined retry, access to
the quarantined payload, reuse of a consumed move-only release capability, and
conflicting access while a refused lease retains its borrow. The resource-owner
controls also reject conflicting access during retry or uncertainty, resource
retargeting, a mismatched resource type and retry through its quarantine. The
retirement controls check its retained retry/uncertainty borrow, uncertain-retry
exclusion, root brand and retained aggregate field. The checker freshly captures
precise-drop ULLBC and Aeneas-oriented LLBC, checks the Lean contracts
and their exact axiom guards, and compares the generated models with tracked
files. Source-built checking binds the recorded compiler outputs and hashes,
including `charon-driver`, and cannot adopt generated files. With the exact
binary pins, `--write` adopts regeneration only after all controls pass. Ninety-four actual
Rust mutants must compile and extract but fail their Lean contracts. They cover
notification and owner checks, admission after retirement, generation reuse,
queue writes on refusal, payload corruption, refusal precedence, missing-owner
consumption, repeated delivery and retained stale events. Callback controls cover
invocation before admission, changed payloads, duplicate or missing invocation,
changed recording history or permission, and caller owner forwarding. Release
controls challenge reservation checks, skipped release or reclamation, reclaim on
retry or uncertainty, wrong-owner reclaim, uncertain results made retryable, and
skipped unfinished steps. Borrowed-cell controls challenge completion, writes,
readiness, retained updates, argument forwarding and skipped retry. Resource
controls reject skipped provider calls, retry promoted to completion, uncertainty
promoted to retry, completion changed to panic, incorrect writes/readiness and
incorrect caller sequencing or results. Borrowed-retirement
controls also challenge admission, skipped release, premature/wrong-owner
reclamation, promoted uncertainty, and incorrect caller forwarding or retry.
Sequential-resource controls reject skipping either stage, advancing past first
refusal, turning uncertainty into retry, treating second retry as completion,
skipping the resumed stage and replacing second completion with panic.
Field-restoration controls change the borrowed field, restore a stale owner or
sibling value, skip either attempt, or corrupt the provider's initial write.
Each mutation must fail its designated proof module after the preceding modules compile. Artifacts and
input hashes stay in the requested external output directory.

These evidence classes remain distinct. Rust compilation enforces the shown
ownership paths; tests exercise the controller; Lean proves the extracted slot,
queue, callback, owned-release, concrete borrowed-cell, explicit resource,
borrowed-retirement, sequential-resource and aggregate-field operations parametrically.
The current theorem boundary does not establish native
destructor effects, external release semantics, full-runtime trace refinement,
general compiler adequacy or a dCBPV interpretation. Callback invocation follows
successful queue consumption; a native panic regression checks that unwinding
does not redeliver that event. The next connection is full native controller
correspondence and lifecycle property admission, reusing existing types and
callee contracts. A status supplied by an arbitrary
trait implementation is not itself evidence that an external effect completed.

### Exact Isar properties reconstructed in Lean

`--lean-property` additionally requires a Lean theorem for the exact observation
equation written in a compiler-linked Isar annotation. The current profile accepts
`(returned, final_target) = observation`, using the actual mutable parameter name.
It also accepts the two complete projections, in either conjunct order:

```isabelle
returned = (if entry_allowed then Inl entry_target else Inr entry_target)
\<and> final_target = (if entry_allowed then entry_requested else entry_target)
```

Each output must occur on the left of exactly one equation. The HOL anchor proves
the original conjunction equivalent to the reconstructed pair equation; it does
not discard a conjunct or replace the stored original proposition. Missing,
duplicate or additional conjuncts are refused. This normalization uses the same
observation representation, canonical bytes and Lean theorem as an explicit pair.
The right side may contain entry parameters, Boolean or bounded U32 literals,
conditionals, result injections and result/state pairs. It cannot mention the
output observations. Boolean expressions also admit negation and conjunction,
including conditions and Boolean result payloads. Exact and guarded profiles share
this reader: these operations quote to the existing conditional constructors.
HOL checks the normalization with `choose_not` and `choose_conj`; no wire tags or
Lean value constructors are added. Other top-level conjunctions, partial implications and properties such as
`True` remain available through the default native Isar path but are refused when
exact reconstruction is requested. The guarded profile below admits selected
partial guarantees. There is no fallback from requested reconstruction.

The [composed update](../../issy/examples/rollback/workflow.rs) places an `issy!`
policy expression in each of two mutable helpers. The caller stages a candidate,
then either commits or restores the saved value. Its complete contract covers both
policy refusals, including rollback after a successful first write. Compiler-linked
closure and helper equations establish the caller with implementations closed.
The property proof simplifies these equations before splitting branches, avoiding
duplicated conditional contexts. Impossible branches are discharged by contradiction.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-composed-update.py --integration /absolute/new-composed-update-tests
```

The integration checks the complete property in both kernels and rejects mutations
to each policy, the rollback write, the return value and the saved state passed to
the second helper. The same source runs as
`cargo run -p issy --features macros --example rollback` and is compiled by the
`no_std` consumer regression. No user-authored helper
contracts are imported; the verifier derives and checks their execution summaries.

The same integration also consumes smaller relational contracts in
`Minerva.Verification.Issy.RollbackContracts`. Staging must return the entry state
as its successful checkpoint, or preserve it on refusal. Finishing must restore
the supplied checkpoint on refusal. Either return tag is permitted; successful
payloads and final states are unconstrained. A generic theorem over independent state, success and
error types composes these guarantees using Aeneas `WP.spec_bind`.

The compiler-linked consumer derives these two providers from the generated
helper specifications and checks the actual root's call shape. Its caller proof
uses only the relational providers, with helper implementations and exact summary
bodies closed. Controls reject a wrong checkpoint argument, either provider
weakened to `True`, and an unjustified final-state claim on success. Abstract Lean
counterexamples separately show that each rollback premise is necessary. No
policy formula, exact success result or root summary is needed by this consumer.
The theorem's guarded axiom set is `[propext]`; counterexamples are axiom-free.
The module belongs to the existing verification build glob, not its public umbrella.

To replay the consumer on the maintained demo's existing verified package:

```sh
python3 proofs/Issy/test-composed-update.py \
  --retained /absolute/verified-composed-update /absolute/new-rollback-consumer
```

This regression checks source identity and all retained artifact hashes before
recompiling the providers and consumer. It is not an importer for arbitrary helper
packages or a cross-run declaration-identity protocol.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/check-postcondition.py proofs/Issy/contract/try_replace_twice_u32.rs \
  replace_twice /absolute/new-property-proof --lean-property
python3 proofs/Issy/test-property-observation.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-property-observation.py --integration /absolute/new-property-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-property-observation.py --growth /absolute/new-property-growth
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-projected-property.py --integration /absolute/new-projected-tests
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-projected-property.py --hol-controls /absolute/new-projected-controls
```

`Property_Observation.ML` fixes the actual parsed HOL proposition before native
proof execution. A closed anchor theorem equates it with the quoted observation
equation; an interpretation theorem checks the quotation. The proposed encoding
is reduced inside HOL, converted to exported integers, and checked again against
a literal rebuilt from those exact integers. The resulting `property.bin` uses
the existing canonical wire grammar with one root definition and no helpers.
It is separate from the program's complete `contract.bin`.

Lean reconstructs that property using the existing typed `Observation` and Aeneas
`U32` carrier. `PropertyWire.property_wire`, `PropertyQuotation.property_quotation`
and `Property.execution_property` are separate generated modules and audited
stages, with theorem names under `AssertionRun`. Their sources and the sources of
their compiler-checked guards are retained. The last theorem has the form:

```text
forall inputs,
  generated_execution(inputs) = Result.ok(propertyObservation(inputs))
```

It composes the existing exact execution theorem with a proof about named helper
equations, keeping Rust implementations and callee summary bodies closed. Splitting
permission branches does not enumerate stored or requested values. A second-call
refusal retains the first call's final cell. `verification.json` records the
`exact-observation-v1` profile, all three Lean stages, the property artifact, and
HOL anchor, interpretation and wire exports. Missing evidence or a failed audit
prevents publication.

Each stage also has a checker-owned expected-type obligation. The wire obligation
uses the decoded input/payload sorts and literal artifact bytes. The quotation
obligation checks interpretation of the typed property expression, and the final
obligation relates that expression's evaluation directly to the generated function.
These checks apply to both exact and guarded profiles. They avoid relying on the
generated `propertyArtifact`, `propertyObservation` or `propertyPredicate` wrappers
to identify the requested claim. Correctly named axiom-free `True` theorems,
coherently substituted artifacts and weakened predicate wrappers are rejected.
An additional `PropertyInterfaces` guard imports the canonical semantic libraries,
all three property modules and the original generated function together. This fixes declaration identity: dropping
an upstream import and redefining the property expression cannot disconnect the
execution theorem from its canonical artifact. State-interface guards likewise
import the original function and full summary independently of their candidate
module. Counterfeit same-named functions and summaries are refused.
The guards are compiled before their sources are retained and hashed; a failure
prevents publication of the package.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-property-interfaces.py --integration /absolute/new-property-interface-tests
```

This is restricted property reconstruction, not arbitrary Isar proof import.
Lean proves the reconstructed equation without assuming the HOL theorem's truth.
Its identification with the source Isar property still has explicit primitive
cross-realization, annotation-elaboration, extraction and operational-provenance
boundaries. Shared bytes identify syntax; they do not themselves prove agreement
between the two actual logics. No Rust syntax, observation schema, target runtime
machinery or axiom policy changes.

### Guarded observation predicates reconstructed in Lean

`--lean-property guarded` reconstructs selected partial guarantees through the
same source-property anchor and canonical encoding checks. For example:

```isabelle
(\<not> entry_allowed \<longrightarrow> final_target = entry_target)
\<and> (entry_allowed \<longrightarrow> returned = Inl entry_target)
```

The grammar contains final-cell equality, returned-result equality, conjunction,
and implication from an entry Boolean expression. Equality has the selected output
on the left and an entry-only expression on the right. Scalar and result expressions
reuse parameters, bounded literals, conditionals and result alternatives, adding
Boolean negation and the six U32 comparisons. Guards also admit conjunction.
Quantifiers, output-dependent
guards, arithmetic and unrelated propositions such as `True` are refused. A false
guard does not bypass quotation or type validation of its consequent.

A claim can also depend on the Rust result alternative:

```isabelle
(isl returned \<longrightarrow> returned = Inl entry_target)
\<and> (\<not> isl returned \<longrightarrow> final_target = entry_target)
```

`isl returned` selects `Ok` and `\<not> isl returned` selects `Err`. The tag is the
complete condition of its implication. It binds no payload; a `returned` equality
states the payload. The reader refuses a tag inside an entry conjunction, a bare or
equated tag, double negation, free payload variables, quantifiers, `case returned of`,
`projl`, `projr` and output-dependent payloads such as `returned = Inl final_target`.
HOL interprets the tag through the payload embedding with `isl_map_sum`. Lean reads
`Outcome.succeeded`; `embedReturned_isLeft` relates it to the raw `Sum.isLeft`.
The automatic method does not split the execution premise for a tag claim. Use a
structured proof, for example `by (auto split: if_splits)`.

`Symbolic.Postcondition` is indexed by the existing scalar context and
cell payload. Its interpretation is a predicate on the existing Aeneas observation;
it introduces neither a second result carrier nor a second execution semantics.
Lean proves quotation correctness for all inputs and outcomes, then derives:

```text
forall inputs,
  WP.spec (generated_execution inputs) (propertyPredicate inputs)
```

The proof applies the root's checked specification. Predicates without any
returned-result equality or result alternative use `AssertionRun.specification0_state` from the
`ObservationsState` module, proving:

```text
forall inputs rust_result,
  propertyPredicate inputs (rust_result, state0 inputs)
```

`Postcondition.spec_of_state` transports this universal-result obligation through
the root's final-state `WP.spec`. A predicate containing a returned-result clause
or a result alternative uses the exact summary and `spec_of_summary`,
even when that clause has a false guard. The state route quantifies over every Rust
result, so it cannot decide a tag. Full predicate validation precedes
interface selection. The state projection retains internal result-dependent
control flow and named helper calls. Callee implementations and helper summary
definitions stay closed; their checked equations discharge the property.

Partial describes how much of the output the property states: backend failure
and divergence remain excluded by `WP.spec`. Ordinary Rust `Err` retains its state,
including an earlier mutation when a later call refuses.

The predicate artifact binds ordered input sorts, payload sort and predicate syntax.
It reuses the existing bounded tree codec, with tags 19–22 for state equality,
result equality, conjunction and guard, tag 24 for the result alternative (flag atom
`1` for `Ok`, `0` for `Err`), and tag 23 for the versioned predicate contract. Both
kernels prove injectivity of their local encoding. Program
`contract.bin` is unchanged; `property.bin` contains the predicate artifact.
`property-predicate.txt` replaces only this profile's quotation export. The HOL
anchor, interpretation and wire exports, and the three independently audited Lean
property stages remain mandatory. The report identifies `guarded-observation-v2`
when tag 24 occurs and `guarded-observation-v1` otherwise, because a v1 decoder
cannot read tag 24. The version atom of tag 23 is `1` for operator-free claims and `2` when a value
contains negation or comparison. All pre-existing schema1 bytes remain unchanged,
including result-alternative claims. The guarded profile label still selects the
alternative-aware reader separately from the scalar wire schema; decoded tags fix
the claim.
The predicate and its scalar expressions share a 4,096-node, depth-64 budget;
existing byte limits, prover timeouts and axiom policies apply.

`--lean-property` and `--lean-property exact` retain exact reconstruction. The
internal Python checker API now takes `PROPERTY.Mode.EXACT`, `PROPERTY.Mode.GUARDED`
or `None`; Boolean switches and arbitrary strings are rejected. Rust annotation
syntax and executable behavior are unchanged. This remains restricted property
reconstruction with the same primitive cross-realization, annotation elaboration,
extraction and operational-provenance boundaries as the exact profile.

```sh
python3 proofs/Issy/test-guarded-property.py
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-guarded-property.py --hol-controls /absolute/new-guarded-hol-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-guarded-property.py --integration /absolute/new-guarded-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-guarded-property.py --growth /absolute/new-guarded-growth
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-guarded-property.py --state-growth /absolute/new-state-property-growth
```

The maintained controls cover complete source-linked Bool/U32 runs, captured record
contexts, literal outputs, second-call refusal and Bool/U32 result alternatives. Separate mutations challenge
return alternatives, payloads, final state, guards, quotation, encoding and the
original claim. State-interface controls reject a vacuous state contract and an
unconditional return claim forced through the state-only route. Lean controls flip
each alternative tag. HOL controls refuse eleven alternative shapes, one for each
refusal above and a tag of an entry value. They also reject
three false alternative claims, and reject a reader that exchanges the tags or drops
`isl_map_sum` from the interpretation proof. Growth runs retain
the same partial property over 1/2/4/8 named helper chains and record property-stage
times, source sizes and artifact sizes. `--state-growth` checks the final-state-only
variant through the generated state contracts.

### Lifecycle outcome predicates

`lifecycle-outcome-v1` admits one Isar statement on `protocol::dispatch`. The
statement relates entry values to the returned `Decision`. Isabelle reads and
quotes the statement. It does not prove it. Lean proves the quoted predicate for
the Aeneas-generated `protocol.dispatch`, from `dispatch_live` and
`dispatch_stale`, with the body closed. The result is a property of the generated
function. It is not a refinement of the native controller. It does not state
brand, borrow, privacy, unwind or queue-ownership facts. It does not state that a
callback ran or that a resource was released.

The annotation in `lifecycle/protocol.rs` is:

```rust
#[cfg_attr(issy_verify, issy::post(r#"lemma dispatch_decision: "returned = (if entry_slot = Slot.Active entry_notification then (if entry_owner = Some entry_notification then Decision.Ready else Decision.NeedsOwner) else Decision.Stale)""#))]
```

`cfg_attr` keeps plain `rustc` builds, the mutant replays and belle's
`lifecycle_probe` free of the proc macro. The claim grammar:

```text
claim := returned = d | g \<longrightarrow> claim | claim \<and> claim
d     := Decision.Stale | Decision.NeedsOwner | Decision.Ready | if g then d else d
g     := bool entry | True | False | \<not> g | g \<and> g | s = s | o = o
s     := slot entry | Slot.Free w | Slot.Active w | Slot.Retiring w | Slot.Exhausted
o     := option entry | None | Some w
w     := u32 entry | literal below 2^32
```

There are 1 to 8 entries. Each entry has the kind `bool`, `u32`, `Slot` or
`Option<u32>`. `returned` has the kind `Decision`. A constructor needs its qualified
name. `Lifecycle_Predicate.thy` hides the short names, so `Active x` reads as a
free variable, and the reader refuses it. The reader also refuses quantifiers,
equalities of words, Booleans or decisions, `returned` inside a term, a swapped
equation, disjunction, implication inside a guard, a Boolean `if`, an `if` of
slots, options or words, `case`, `the`, arithmetic, literals from 2^32, and free
names other than the entries and `returned`.

`Lifecycle_Predicate.thy` declares HOL images of the generated `Slot` and `Decision`.
Their variants have the Rust declaration order. `Lifecycle_Predicate.ML` reads the
claim and proves three facts: the anchor (the statement equals its reconstruction),
the interpretation (`eval_claim` of the reified claim gives the reconstruction), and
the wire agreement. It reuses the budget, the closure check and the byte export of
`Property_Observation.ML`. HOL proves no property of the Rust function or of its
extraction.

`Minerva.Verification.Issy.LifecyclePredicate` interprets the kinds as `Bool`,
`U32`, the generated `protocol.Slot`, `Option U32` and the generated
`protocol.Decision`. `Claim.eval` is a proposition about the returned value.
`Claim.eval_quote` proves quotation correctness for all entries and results.
`contract_encode_inj` proves that the canonical bytes determine the entry kinds and
the claim. `dispatchClaim_eval` states the meaning of the `dispatch` claim.
`dispatchClaim_wire` pins its 281 bytes. The unit test compares these bytes with the
Python encoder, and the HOL controls compare them with the HOL export. The module
has 13 guarded theorems. Their axioms are at most `propext` and `Quot.sound`.

The claim reuses the bounded tree codec. Tags 2 to 5 (literal, word, entry, branch)
and 20 to 22 (returned equation, conjunction, guard) keep their layout. New tags:

| Tag | Node | Fields |
| --- | --- | --- |
| 25 | `Slot` constructor | variant, payload; `Exhausted` is variant 3 without payload |
| 26 | `Decision` constructor | variant |
| 27 | `Option` | `0` for `None`; `1` and the payload for `Some` |
| 28 | equality | kind, left, right |
| 29 | contract | version `1`, entry kinds, returned kind, claim |

Kind atoms are `bool` 0, `u32` 1, `Slot` 2, `Option<u32>` 3 and `Decision` 4. Tags
19, 23 and 24 do not occur. `\<not> g` is `if g then False else True`, and
`g \<and> h` is `if g then h else False`. The Python decoder accepts exactly these
two Boolean branches. The HOL images of `Slot` and `Decision`, and the agreement of
the two raw interpreters, remain trusted, as for the scalar profiles.

```sh
python3 proofs/Issy/test-lifecycle-property.py
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-lifecycle-property.py --hol-controls /absolute/new-lifecycle-hol-tests
cd proofs && ./verify-lean.sh +Minerva.Verification.Issy.LifecyclePredicate
```

The HOL controls quote the `dispatch` claim, a false claim, a weakened claim, a
conjunction with negated guards and a claim over a Boolean entry. They refuse 18
shapes, including `final_slot` and unqualified constructors. Three reader mutations
must fail: a permuted `Slot` table, a permuted `Decision` table and a changed
negation. A changed JSON quotation must fail the byte comparison.

`lifecycle-property.py` checks the annotation:

1. It builds a scratch cargo package `issy-lifecycle` from the lifecycle sources,
   the verification prelude and an `issy` path dependency. The lock may add only
   that package.
2. It captures `crate::protocol::dispatch` twice with `charon cargo`: native, and
   with `--cfg issy_verify`.
3. `horatio inspect-lifecycle-outcome` admits the annotated capture. The entries
   must be `slot`, `u32` and `option`, in this order.
4. The lifecycle Aeneas translates both captures. Both `protocol.dispatch`
   definitions must equal the reference definition, source comments excluded. The
   reference is the tracked `Issy.Lifecycle.Funs` for the standalone runner. In
   `check-lifecycle.py` it is the model of its own positive run, with the lifecycle
   contracts and `LifecyclePredicate` compiled beside it; `--write` can therefore
   adopt a regenerated `dispatch` after the stage passes. Lake objects of the
   kernel's other `Minerva` imports are linked there; none may import the
   lifecycle model. The reference contracts then apply to this run.
5. belle's statement parser reads the annotation. A proof body is refused.
6. The Isabelle session of `Lifecycle_Predicate` quotes the statement. Python
   accepts the quotation only with its canonical bytes.
7. Lean compiles four stages: `property_wire`, `property_quotation`,
   `execution_property` and `take_stale`. `execution_property` states
   `WP.spec (protocol.dispatch slot notification owner) (propertyPredicate ...)`.
   Its proof makes `dispatch` locally irreducible. It splits on
   `slot = .Active notification`, rewrites with `dispatch_live` or
   `dispatch_stale`, and simplifies. Each stage has a fixed import list, an exact
   axiom guard and an interface guard that restates its type from the decoded
   bytes and the generated `dispatch`. The accepted axiom sets are none,
   `propext`, `propext, Quot.sound` and `propext, Classical.choice, Quot.sound`.
8. `take_stale` states that the generated `take` discards a stale event. The
   native capture also starts from `take`, and its generated body must equal the
   reference. The proof uses `LifecycleDispatchConsumer`: it rewrites with
   `take_shape`, applies `take_stale_of` to `protocol.dispatch`,
   `propertyPredicate` and `execution_property`, and proves the requirement from
   `propertyPredicate` alone. `dispatch` stays irreducible, and the stage imports
   no `dispatch_*` contract.

`Minerva.Verification.Issy.LifecycleDispatchConsumer` holds the caller side.
`takeWith` is the generated `take` body with the decision function as a variable,
and `take_shape : protocol.take = takeWith protocol.dispatch` holds by `rfl`.
`take_stale_of` quantifies a decision function `d` and a predicate `P` with
`WP.spec (d s n o) (P s n o)`. It requires `s ≠ .Active n → P s n o r → r = .Stale`
and concludes that `take` discards a stale event. `dispatchClaim_forces_stale`
shows that the pinned claim meets the requirement. The module has three guarded
theorems: `take_shape` and `take_stale_of` depend on no axioms, and
`dispatchClaim_forces_stale` depends on `propext`.

Three controls run with the positive case. A false claim,
`\<not> entry_slot = Slot.Active entry_notification \<longrightarrow> returned = Decision.NeedsOwner`,
passes the anchor, the quotation and the first two stages. `execution_property`
must then fail with a contract diagnostic (unsolved goals), not with an unknown
name. An unexposed projection, `... \<longrightarrow> final_slot = entry_slot`,
must fail at the annotated capture: belle refuses it at expansion and lists the
offered observations. A weakened claim,
`entry_slot = Slot.Exhausted \<longrightarrow> returned = Decision.Stale`, is true, so
its first three stages pass. It says nothing about the other stale slots, such as
`Slot.Retiring n`, so `take_stale` must fail with unsolved goals. `check-lifecycle.py`
runs the same stage after the origin checks, so it requires `ISABELLE_ROOT`.

Refusals happen before any Lean proof. belle refuses receivers, methods, generic
functions and closure predicates. Horatio's inventory refuses other records,
closure environments and other returns, so a variant test on an outcome that
carries a payload cannot arise. The HOL reader refuses field reads, arithmetic and
every shape outside the grammar; the Isar parser admits one statement. The profile
makes no claim about external completion or native adequacy.

```sh
AENEAS_ROOT=/absolute/new-lifecycle-tools/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/lifecycle-property.py /absolute/new-outcome-check --source-built
```

The annotation shifts the `Source:` comment lines of later `protocol.rs`
declarations in the tracked `Issy/Lifecycle/{Types,Funs}.lean`. Their definitions
are unchanged.

### Two-cell outcomes

`u32-result-two-cell-v1` is the profile for a root function with two `&mut u32`
cells. This part defines its outcome in both kernels. The outcome is
`(returned, first, second)`: the Rust result, then both final values in source order.
`test-two-cell-shape.py` pins this nesting for the pinned Aeneas. Only the root has
two cells; no callee observes them.

`Minerva.Verification.Issy.SymbolicTwoCell` defines `Outcome₂`, the observation
`Observation₂.triple` and a claim `Postcondition₂`. `after (i : Fin 2)` compares the
final value of cell `i`. `Postcondition₂.spec_of_states` takes both finals from an
Aeneas state specification; `spec_of_summary` takes the whole outcome.
`Observation₂.eval_quote`, `eval_quoteRoot₂` and `Postcondition₂.eval_quote` prove
quotation correctness. The encoding theorems prove injectivity, and
`Wire.module₂_ne_module` proves that no one-cell module has the tree of a two-cell
module. `exchangeClaim_wire` pins the 377 bytes of the exchange claim. The module has
21 guarded theorems. Their axioms are at most `propext` and `Quot.sound`.

`Symbolic_Two_Cell.thy` gives the HOL images, and `Symbolic_Two_Cell.ML` holds the
kernel code. `Issy_Two_Cell.observation` replays a two-cell root program and proves
the wire agreement with `contract.bin`. `Issy_Two_Cell.prepare` reads a claim with
the `readers` of `Property_Observation.ML`. An equation whose left side is a final
binding becomes tag 31 with that binding's position: the first final binding is cell
0. It proves the anchor, the interpretation and the wire agreement, as the one-cell
reader does. A final value on the right side, a tuple equation, a swapped equation,
arithmetic and disjunction are refused.

Tags 2 to 8, 10 to 18 and 20 to 22 and 24 keep their layout. Tags 9, 19 and 23 do not
occur in a two-cell artifact. New tags:

| Tag | Node | Fields |
| --- | --- | --- |
| 30 | two-cell observation | result, first final, second final |
| 31 | final-cell equation | cell position `0` or `1`, value |
| 32 | two-cell claim contract | scalar schema `1` or `2`, entry sorts, payload sort, claim |

A two-cell module keeps the one-cell layout (tags 18, 17 and 16) with tag 30 leaves.
The tag 32 header separates a two-cell claim from a one-cell claim with the same
atoms. This header keeps its original role when schema2 adds value tag 32;
constructor roles disambiguate them; existing schema1 claim bytes are unchanged.
The Python decoder refuses positions other than 0 and 1; the HOL
interpretation of such a position fails. The agreement of the raw interpreters
remains trusted, as for the one-cell profiles.

The Isar theory fixes the entries, `returned` and one final per cell, in this order.
The compiler context must list both finals with strictly increasing parameter
indices, and both parameters must be `u32`. Both finals have the HOL type `32 word`.
The execution relation is `(returned, (final_a, final_b)) = summary`, where parameter
`a` precedes `b`. The summary must observe exactly the profile's cells: its leaves
are triples, and `Issy_Two_Cell.observation` replays it. The guarded Lean property
uses `Issy_Two_Cell.prepare`. The exact Lean property observes one cell and refuses
this profile.

```sh
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-isar-postcondition.py --two-cell-hol /absolute/new-two-cell-theory
```

This control checks the exchange statement with a native proof and automatically,
and refuses the statement with swapped finals.

`symbolic-observation.py` derives a two-cell summary when the context lists two
finals. Each reference local has its own cell key, `cell0` or `cell1`. A store
through a reference updates its key, and the return builds
`["triple", returned, cell0, cell1]`. A call that passes a cell to a helper is
refused. The generated Lean evaluates `Observation₂`. `state0` is the pair of
finals, and `state0_exact` compares it with `.2.1` and `.2.2` of the summary. The
contract stage quotes the root as `Raw.Root₂` over the helper table, and the wire
stage proves `Wire.module₂`. The runner requires the summary to observe exactly the
profile's cells.

```sh
python3 proofs/Issy/test-two-cell-summary.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-two-cell-summary.py --integration /absolute/new-two-cell-summary
```

The integration extracts the unannotated exchange with the pinned tools and derives
its summary. It proves every generated stage and audits its axioms, then checks the
Isar statement in HOL. A state theorem with swapped finals and a statement with
swapped finals must fail. The unit tests pin the one-cell generator output.

[`contract/try_exchange_u32.rs`](contract/try_exchange_u32.rs) swaps its two cells
when `allowed` holds and returns the first entry in both results. Its Isar statement
relates `returned`, `final_left` and `final_right` to the entries, and the runner
checks it against the symbolic summary. With `--lean-property guarded`, a guarded
form of the same claim is reconstructed in Lean. `Postcondition₂.spec_of_summary`
proves it from the Aeneas specification; a claim without `returned` or result
alternatives uses `spec_of_states`. The receipt profile is `guarded-two-cell-v1`. The
artifact is the 377-byte tag 32 claim that `exchangeClaim_wire` pins.

A claim gains independent `final_left` and `final_right` observations. Isabelle
proves HOL relations between them from `execution`, for example that the finals
swap. The replayed guarded lane compares a final only with a term over the entries.
A direct `final_left = final_right` in that lane needs a final-valued atom, which is
deferred.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/check-postcondition.py /absolute/proofs/Issy/contract/try_exchange_u32.rs \
  try_exchange /absolute/new-exchange
python3 proofs/Issy/test-two-cell-exchange.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-two-cell-exchange.py --integration /absolute/new-exchange-tests
```

The integration checks the fixture in both modes and compares both artifacts with
`TWO_CELL_DIGESTS`.
[`contract/try_exchange_helper_u32.rs`](contract/try_exchange_helper_u32.rs) gives
the same claim through a pure `u32` helper that the root calls twice. It passes in
both modes with the same claim bytes; its contract and wire stages include the
helper definition. It refuses the exact Lean property, a statement with swapped
finals, a derivation that writes `cell0` for the `*right` store, and a state theorem
with swapped components. The derivation mutation fails in Lean, and in HOL alone it
gives `Unverified obligation`. The unit tests refuse position 2 in the two-cell and
the one-cell decoders, and unordered, equal and out-of-range finals.

```sh
python3 proofs/Issy/test-two-cell-property.py
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-two-cell-property.py --hol-controls /absolute/new-two-cell-hol-tests
cd proofs && ./verify-lean.sh +Minerva.Verification.Issy.SymbolicTwoCell
```

The HOL controls quote the exchange claim, a second-cell equation, a guarded claim,
and a claim whose final bindings are in reverse name order. They refuse six shapes.
Two mutations must fail: a reader that reverses the positions and a theory that
swaps the final cells. The replay control reads the exchange body and refuses the
bytes of the same body with swapped finals.

### Dependent bounds

[`contract/try_bounds_u32.rs`](contract/try_bounds_u32.rs) admits a joint update
when `policy` holds and `requested_lower <= requested_upper`. Acceptance writes
both requested values and returns the previous lower value in `Ok`. Refusal
returns that same payload in `Err` and retains both cells. Its compiler-linked
Isar statement checks the result and both final cells against the entries, using
the existing `u32-result-two-cell-v1` and guarded schema2 lanes.

`test-dependent-bounds.py` derives seven guarded facts from the actual generated
root and its complete `Outcome₂ .u32`. They establish normal totality, complete
acceptance and refusal, preservation of `lower.val <= upper.val`, the successful
output's invariant, refusal retention, and a dependent refinement whose erased
value is the complete actual return. Preservation requires ordered entry cells;
success establishes ordered final cells even when the entries were unordered.
The refinement retains the Rust result and both finals, including the previous
lower payload. It does not replace execution with an independently specified
expected outcome. Each fact has an exact `[propext]` axiom guard.

```sh
python3 -B proofs/Issy/test-dependent-bounds.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 -B proofs/Issy/test-dependent-bounds.py --integration /absolute/new-dependent-bounds
```

Keep the generated evidence directory outside the source checkout. The integration
checks native and annotated LLBC agreement, fresh pinned Aeneas output, the complete
execution and state specifications, Isabelle's property, guarded Lean
reconstruction, and the derived refinement. Named controls challenge reversed
admission, partial writes on refusal, wrong payloads, swapped finals and stale
observations. Equal, zero and maximum U32 bounds exercise the endpoints. The
exchange counterexample shows why owning both cells alone does not preserve order.

`--derive VERIFIED OUTPUT` rebuilds a previously verified package and the derived
facts. `--controls OUTPUT --verified-production VERIFIED` also reruns its controls.
Both check the supplied package's source bytes, artifact hashes and guarded receipt;
they rely on the prior production check for source correspondence. Use
`--integration` to obtain fresh source verification as well as these rechecks.

This is a finite contract for a direct scalar root. No property grammar or
mutable-helper admission is added. Compiler/decoder correspondence and primitive
Lean/HOL realization retain the existing trusted boundaries. The value theorem
does not establish a native loan, current association of an old observation,
callback permission or external release completion. The following additive
candidate supplies a protected whole-resource phase and actual accessor/restoration
correspondence for one bounded caller, with those proof boundaries kept explicit.

### Protected bounds observation and renewal

`lifecycle/bounds_root.rs` is an additive standalone candidate. Its private
`Bounds` wraps the existing `release::borrowed::field::Pair`; construction and
whole-resource updates invoke the maintained `contract/try_bounds_u32.rs` body.
The frozen-observation layer introduces no new scalar grammar, effect language,
runtime brand or release capability. Unordered construction returns the supplied pair in `UnorderedBounds`.
Update acceptance returns the actual previous lower in `Ok`; policy or ordering
refusal returns that payload in `BoundsRefusal` and retains both fields.

`bounds::observe` reborrows the existing `Borrowed` owner and returns `&Bounds`.
The complete resource stays borrowed while that view is used. Separate `lower`
and `upper` reads therefore project one protected resource, rather than independently
supplied cells. Private ordinary fields and safe sequential access prevent an update
through this interface during the observation. Protection assumes no uncontrolled
interior mutability, unsafe aliases or external writers. Rust checks the native loan;
Lean's value equality does not prove allocation identity or loan exclusivity.
`Borrowed`'s existing capability contract must also admit an update or replacement
when the resource-specific meaning of that capability imposes further conditions.

`observe_update_observe` reads both fields through the first view, ends that phase,
invokes one update, retains its complete actual result, and reads both fields through
a fresh view. `BoundsRenewal` contains the historical `before`, actual `outcome` and
renewed `after`. Copied snapshots carry no current-resource association. Their order
can survive a later update while their values cease to describe the resource.
The mutable owner is available again after the observation ends. The caller's
consumer handles `Ok` and `Err` without rerunning the update.

Pinned Charon/Aeneas generate `Issy.Lifecycle.Bounds` from those actual sources.
The Rust `issy-bounds` tool checks the closed additive inventory and byte-equivalent shared
`Pair`, `Borrowed` and `resource_mut` definitions before importing the canonical
lifecycle carriers. It does not replace generated function bodies or use opaque
operations. `BoundsObservation` proves constructor and accessor equations, the
complete update and actual caller returns, readback of the returned resource,
capability retention and the actual restoration function. Its dependent refinement
retains the same returned renewal, owner and restoration function. Ordered entry is
required for ordered snapshots on refusal. Model-level backend failure and divergence
are proved absent for this bounded caller; no post-state is invented for either
channel. These equations do not infer general rollback or external release completion.

`BoundsObservationExamples` checks accepted, policy-refused and unordered-refused
calls, equal bounds, invalid construction, a copied ordered pair that differs from
fresh data, and a second call using the first call's actual returned owner. A fabricated
unordered model entry illustrates why refusal does not establish the entry invariant.
All public declarations have exact axiom guards and a maintained guard-count inventory.
The example leaves are built independently of public umbrella imports.

`BoundsRenewalIntuit` realizes a tiny deduction through the existing
`Minerva.Integration.IssyIntuit` semantic bridge. Its index contains the modeled
entry owner, request, policy and complete actual return. Constant valuations over
arbitrary information preorders describe fixed historical call facts; mutable
resource transitions are not information growth. The checked-contract atom denotes
the imported generated caller theorem, rather than an unchecked revision label.
Its implication proof is reusable but supplies no native identity, scope brand,
mutation permission or release authority. Actual invocation authority follows
`Borrowed` and the view's Rust lifetimes. The maintained leaf retains its existing
compiler-linked Isar statement and Isabelle/HOL provenance; this adapter adds no
new Isar caller theorem or executable Intuit certificate bridge.

`lifecycle/bounds_scope.rs` adds one concrete expansion-only scope for the existing
`Borrowed<Bounds, ()>` owner. `with_expansion_scope` lends that actual owner to a
private endpoint under a fresh invariant lifetime brand. Neither endpoint rebinding,
raw owner access nor release is exposed. `member` reads both fields through the same
whole-resource view and issues a constant-size, copyable `Member`. The member is a
logical fact, without a storage reference or execution authority. `contains` requires
the same live endpoint and reads its current resource. `observe` still retains the
actual immutable view until its last use; membership stability cannot authorize a
mutation under that loan. Scope closure ends the current-use endpoint without
claiming release completion. The plain scalar from `Member::index` can escape, but
does not certify a later resource.

`bounds::expand_observe` reads the current bounds, admits only requests satisfying
`requested_lower <= old_lower && old_upper <= requested_upper`, and invokes the
canonical `observe_update_observe` exactly once with the caller policy gated by that
condition. Equality is permitted. A policy or preservation refusal retains the
actual refusal payload and both old fields. The helper returns the complete
`BoundsRenewal`; no synthetic receipt or second invocation reconstructs an outcome.
The Unit capability closes this first policy boundary without imposing preservation
laws on arbitrary existing capability types. There is no attempt budget, new
`NotInvoked` channel, witness registry or effect interpreter.

`BoundsExpansion` proves the complete generated helper return, including its actual
owner and composed restoration function, exact refusals, fresh readback and member
preservation. Successive-call preservation starts the second call with the first
call's returned owner. Its all-members theorem identifies interval inclusion as
exactly the transitions preserving every member of a valid entry range; merely
preserving orderedness is insufficient. `BoundsExpansionExamples` checks constructor-
backed success, equality, policy and shrinking refusals, U32 extremes, changed
historical snapshots, out-of-range indexes, successive actual calls and nonconfluent
expansion requests. Eighteen and nineteen exact guards cover these separate proof
leaves. They import the canonical observation proof rather than duplicate carriers.

`BoundsExpansionIntuit` interprets membership through the existing reachability
frame and IssyIntuit soundness theorem. Each labelled edge requires one complete
actual generated expansion return and retains its request, returned owner and
restoration function. Refusal is a recorded self-loop. Worlds include every raw
owner; orderedness is not assumed by the frame. Membership persists along these
actual-return paths, and forcing at their endpoint agrees with its resource and
returned `after` fields. Issy deductions over membership can be transported along
the same path. This state-dependent valuation supplements the fixed historical
facts of `BoundsRenewalIntuit`.

The examples compose actual returns, retain copied facts after expansion, reject
a fabricated return, and distinguish an admitted expansion from an ordered
replacement that loses membership. They also show why pointwise absence is weaker
than intuitionistic negation: a permitted future expansion may admit the index.
Logical issuance and association with the same live native endpoint remain
explicit premises. The model mints no scope, reference or mutation authority.

`BoundsFiniteObserver` connects one actual `Bounds::contains_index` read to the
existing generated Intuit evaluator. The two-world, one-atom frame records absence
followed by presence. Atomic agreement and forward preservation alone would not
justify implication or negation. An exact back condition supplies every abstract
future through a complete actual expansion return; full-range expansion also
repairs invalid raw entries. The existing forcing-transport theorem then applies
to every formula over this one atom. The observer describes the current unbudgeted
expansion relation, without adding an attempt allowance or a global effect model.

Generated frame, model and query constructor equations connect those finite
carriers to Intuit's checked preconditions. The actual evaluation outcome retains
its query, formula, world, work and scratch contract. Logical truth is transferred
only on success; resource refusal supplies no logical answer. Constructor-backed
examples distinguish historical absence from intuitionistic negation and show why
the same membership-bit quotient does not automatically work for two atoms.
The core and example leaves have twenty-nine and fourteen exact axiom guards.

The third native consumer acquires both valuation bits from the same actual scope,
retains an existing member across policy and shrinking refusals and a successful
expansion, and evaluates atom, negation and double-negation formulas. Its current
whole-resource view remains live through evaluation and subsequent use. It checks
exact work, storage and cell boundaries, the returned judgement's query and scratch
suffix preservation. The supplied native finite frame does not certify outgoing
native coverage; the back theorem concerns the generated expansion relation.

`lifecycle/bounds_intuit.rs` joins those component contracts in an actual caller.
`evaluate_observed` initializes caller-owned access and valuation arrays to the
canonical observer tables, reads the protected resource's membership once, then
invokes each reached constructor or evaluator once, stopping at the first error.
`observe_evaluate` obtains its view from the canonical `bounds::observe` helper.
The private `BoundsAnswer` retains the actual `&Bounds` and selected index through
every outcome. It exposes borrowed accessors, without mutation or release
authority. A copied judgement remains a historical answer after that loan ends.

Constructor errors retain their actual `Error` and stage. Evaluation refusal
retains its actual `Refusal` and returned scratch, including any written prefix.
Successful answers retain the actual query, formula, selected world and work.
Construction and evaluation limits are separate, and each constructor retains
an independent work allowance. Neither limit bounds subsequent expansion possibilities.
The fixed observer still describes the unbudgeted generated expansion relation.
A tighter future policy requires a new coverage argument before using the same
implication and negation interpretation.

Pinned extraction starts from both Bounds and bounds_intuit and explicitly
includes the reached Intuit bodies. Preparation admits two new carriers and six
functions, with exact reconciliation of the shared Bounds bodies.
`BoundsIntuitShared.lean`
retains fifty reached function, loop and instance bodies over canonical carriers.
Each has a kernel-checked definitional equality and an exact axiom guard.
The fourteen reached Intuit carriers have a closed identity and structural-layout
check; this reconciliation remains part of the trusted source/model boundary.
No opaque callee substitutes for an actual captured body.

`BoundsObserverCaller` proves complete actual caller returns for every stage,
including malformed formula and construction or evaluation refusal. It threads
the returned arrays, scratch, owner and restoration function through the proof.
Success transfers truth to the observed resource via the existing forcing
equivalence. The core and examples have twenty-two and fourteen exact guards.
Native controls use the answer after attempted owner mutation or retirement,
table overwrite and formula mutation. The positive consumer ends its retained
borrow, expands, and evaluates a fresh observation. These controls do not prove
native future coverage or the higher-ranked scope shell's execution semantics.

The generative scope, private owner association and native frame discipline remain
Rust API obligations, tested by positive and compile-fail consumers. Selected
`crate::bounds` and `crate::bounds_intuit` extraction includes the sibling source in its actual native root but
does not translate the higher-ranked scope shell or its `Member` carrier. Generated
helper equations therefore do not prove that native brand/owner association. The
same sequential-memory, no uncontrolled interior mutability, no unsafe aliases and
no external-writer assumptions apply. The raw-pointer owner-guard extraction
failure remains a separate frontier. The new Intuit interpretation proves
generated-value persistence, with no native scope execution or new Isar caller
theorem. The joined evaluator caller has generated-value correspondence,
without a joined native scope-execution proof. Persistent logical evidence and exclusive invocation authority retain
their distinct boundaries; Isabelle/HOL provenance is unchanged.

Scoped membership admission delegates once to the captured `member_index`
worker and brands its actual optional scalar. `BoundsScopeAdmission` proves that
`Some` contains exactly the requested index iff it belongs to the observed owner;
`None` means it does not. Both outcomes preserve the complete actual owner,
capability and restoration function. Sixteen core and fifteen example guards
cover totality, absence, endpoints, singleton and word extremes, and renewal
through accepted and refused expansions using the owners actually returned.
The successful admission also supplies the existing Intuit atom interpretation
and persists along actual generated expansion paths.

This closes the generated admission decision and payload equation, not the
native brand-to-owner mapping. The optional-scalar-to-brand shell, generative
brand, Rust loans, native identity and compiler adequacy retain the assumptions
above. The admission theorem constructs no endpoint or mutation authority.

`BoundsObserverConsumer` postprocesses the actual successful judgement in Lean.
Its three-way case split returns a pair describing forcing of the checked formula
and its intuitionistic negation at the call-world. Local constant, pair and case
compatibility prove this relation; the actual-return theorem retains the owner,
restoration function, canonical buffers and complete outcome. Errors retain their
exact payload instead of becoming `Neither`. Thirteen core and eight example
guards include exclusion of `(true,true)`, actual caller answers and a rejected
Boolean-complement decoder. This is a pure Lean consumer, without a new
Rust-to-Lean correspondence claim for the postprocessing.

The contract theorem is reusable. A copied pair describes its captured call-world;
false flags do not assert negation or retain a complete classification after an
update. Forced formulas persist along the admitted relation, while a `Neither`
classification can change and requires renewed evaluation.

The consumer examples compare the current expansion relation with a hypothetical
relation admitting no updates. Current membership agrees, but negation differs.
Thus narrowing permitted futures needs new coverage before retaining the old
logical answer. No runtime budget or charging policy is introduced.

`BoundsIndependentOwners` composes the actual generated expansion callers in
both orders and returns complete records in owner order. Twenty-one core and six
example guards cover acceptance and refusal, returned owners, restoration
functions, tagged paths and exact componentwise reachability. Equal final owner
pairs have equal future forcing under this fixed expansion policy. The shared
owner controls distinguish different endpoints and, separately, equal endpoints
with different historical receipts. The fifth native consumer uses separate
mutable resource borrows, including equal-valued resources, and retains each
whole-resource view while updating the other owner. Independence also requires
fixed per-owner requests and policies and absence of shared mutable observer
storage or order-sensitive external effects. This handwritten composition over
generated callees does not establish native composition adequacy.

The local compatibility proof borrows the method of
[Xu's monadic logical relation](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2020.25);
its case proof is checked here. [Femić's premonoidal Kleisli construction](https://arxiv.org/abs/2401.17494)
provides sequencing context. Interchange here follows the explicit independent
product transition semantics and its checked complete-return theorem.

```sh
CARGO_HOME=/Volumes/helio/quiv-articulation/review-state/issy-dependent-bounds-20261008/integration/cargo-home \
CARGO_TARGET_DIR=/Volumes/helio/rs-tgt/issy-bounds \
TMPDIR=/Volumes/helio/quiv-articulation/tmp \
  cargo +1.98.0 test -p horatio --locked --offline --lib --bin issy-bounds
CARGO_HOME=/Volumes/helio/quiv-articulation/review-state/issy-dependent-bounds-20261008/integration/cargo-home \
CARGO_TARGET_DIR=/Volumes/helio/rs-tgt/issy-bounds \
TMPDIR=/Volumes/helio/quiv-articulation/tmp \
  cargo +1.98.0 test --locked --offline --test bounds_observation
CARGO_HOME=/Volumes/helio/quiv-articulation/review-state/issy-dependent-bounds-20261008/integration/cargo-home \
CARGO_TARGET_DIR=/Volumes/helio/rs-tgt/issy-bounds \
TMPDIR=/Volumes/helio/quiv-articulation/tmp \
  cargo +1.98.0 run -p horatio --bin issy-bounds --release --locked --offline -- \
    --root . native --output /Volumes/helio/review/new-native-bounds
AENEAS_ROOT=/path/to/reviewed/lifecycle/aeneas \
MINERVA_LEAN_PACKAGES=/path/to/pinned/external/lean/packages \
CARGO_HOME=/Volumes/helio/quiv-articulation/review-state/issy-dependent-bounds-20261008/integration/cargo-home \
CARGO_TARGET_DIR=/Volumes/helio/rs-tgt/issy-bounds \
TMPDIR=/Volumes/helio/quiv-articulation/tmp \
  cargo +1.98.0 run -p horatio --bin issy-bounds --release --locked --offline -- \
    --root . integration --output /Volumes/helio/review/new-bounds-observation --source-built
cd proofs && ./verify-lean.sh \
  +Minerva.Verification.Issy.BoundsObservation \
  +Minerva.Verification.Issy.BoundsObservationExamples \
  +Minerva.Verification.Issy.BoundsRenewalIntuit \
  +Minerva.Verification.Issy.BoundsExpansion \
  +Minerva.Verification.Issy.BoundsExpansionExamples \
  +Minerva.Verification.Issy.BoundsExpansionIntuit \
  +Minerva.Verification.Issy.BoundsExpansionIntuitExamples \
  +Minerva.Verification.Issy.BoundsFiniteObserver \
  +Minerva.Verification.Issy.BoundsFiniteObserverExamples \
  +Minerva.Verification.Issy.BoundsObserverCaller \
  +Minerva.Verification.Issy.BoundsObserverCallerExamples \
  +Minerva.Verification.Issy.BoundsObserverConsumer \
  +Minerva.Verification.Issy.BoundsObserverConsumerExamples \
  +Minerva.Verification.Issy.BoundsIndependentOwners \
  +Minerva.Verification.Issy.BoundsIndependentOwnersExamples \
  +Minerva.Verification.Issy.BoundsScopeAdmission \
  +Minerva.Verification.Issy.BoundsScopeAdmissionExamples
```

Output destinations are resolved onto `/Volumes/helio`; unit controls honor the
configured temporary directory and inject their storage roots. Package revisions and tracked-clean state must match
the Lean manifest pins. Loaded package and standard-library trees are streamed into
before/after hash censuses, with file counts, bytes and elapsed costs recorded. This
binds prebuilt object identity; their compilation correspondence remains trusted.
The integration uses the reviewed lifecycle compiler pin, checks fresh annotated
native/ULLBC/LLBC/Aeneas captures, quietly compiles the entire local proof import
closure with strict flags, checks twenty-four generated declaration guards and
fifty captured-callee guards, and runs all five native consumers. Native controls reject access to the private pair (`E0616`),
update or replacement under a live view (`E0499`), and consuming release or retirement
under a live view (`E0505`). Each view is used after the conflicting operation so
non-lexical lifetimes cannot silently end the protection. The positive consumer
ends the view before updating and distinguishes old values from a fresh observation.
Expansion consumers additionally reject private construction, endpoint cloning,
movement, escape, foreign or nested scope association, owner rebinding, raw owner
mutation or replacement, and mutation under a frozen view. Three brand-isolation
cases require exactly two `E0521` closure-escape diagnostics; other cases require
their sole intended compiler error. The positive expansion consumer retains copied
members through expansion, closes the scope, then shows that a valid unrestricted
update can exclude an escaped historical scalar. The maintained native inventory
contains five positive consumers, twenty-four negative consumers and thirty-seven
commands, including setup, compilation and positive execution.

Eleven source controls are recaptured with the same real compiler path: projecting
the wrong upper field, writing part of the resource on refusal, and returning stale
values after the update, reversing the expansion guard or bypassing its policy,
and reversing the actual membership-read comparison. The joined caller controls
reverse world selection, substitute a stale membership bit and relabel an
evaluation refusal as a frame-construction error.
The scoped admission controls independently reverse the worker's admission
branch and replace its successful scalar payload. Both must fail the unchanged
`member_index_complete` equation after successful native/ULLBC/LLBC extraction.
The unchanged correspondence proof must fail at its designated declaration
during elaboration, with no proof artifact. The report's `kernel contract` stage
names that boundary; it does not establish logical negation or rejection of a
submitted proof term by the kernel. A source digest mismatch, extraction
refusal, missing import or guard-only diagnostic does not count as that semantic
control. The cheap parser/reconciliation tests are separately labeled and do not
stand in for actual source extraction. Reports bind input bytes, commands, logs,
generated bodies, proof artifacts and native control diagnostics.
The shared compiler-input census includes Vav's six embedded Agda/rzk support
files as well as Rust sources and manifests. Both actual consumer dependencies,
Issy and Intuit, enter the maintained source and resolved Cargo custody checks.
Native, capture and integration
rechecks apply the same byte ceilings to those embedded inputs.

The release runner avoids debug-mode hashing costs in the full artifact census.
The tool owns filesystem and process effects. Horatio's bounded validation core
is filesystem-free, and admitted model outputs have private constructors and fields.
Each native or capture package uses a fresh private offline Cargo cache containing
only authenticated lock-selected archives and sparse index inputs. Unpacked outer
cache sources and `.cargo-ok` markers are never copied. Pinned Cargo materializes
the actual metadata-resolved source closure; its paths, complete regular-file trees,
archives and resolved lock are bound before compiler use and rechecked on success
and failure. Cargo unpacking and compiler correspondence remain trusted.
Capture also seals the copied source and manifest inventory against the admitted
inputs and intended mutation. The initial lock and the lock resolved by successful
Cargo metadata are separate phases. Complete copied-input checks run before
generated-model admission and after success or failure; an observed mismatch
cannot be cleared by a later restoration.
Pinned Charon's driver lookup beside its canonical CLI must select the recorded
driver. Byte and selection checks bracket Charon metadata and extraction calls;
an observed mismatch remains a refusal after restoration.
Native and capture Cargo invocations also reject both modern and legacy Cargo
configuration in their resolved working-directory ancestors and private Cargo
home. Checks run before and after each invocation, including Charon's Cargo use,
and at finalization. An observed refusal remains sticky; a later cleanup cannot
erase it. These checks observe configuration at command boundaries and do not
claim immutable custody against concurrent changes between checks.
No authentication, configuration or writable cache link is copied. Every leader
completion signals its owned process group before reaping and final log binding.
Oversized logs retain their observed size and an explicit bounded prefix binding;
their complete `log_sha256` is null. Cache admission, copying and rechecks enforce
byte ceilings before reading. Failure evidence collection has a separate byte and
entry budget; census refusal is recorded without suppressing the failure report.
Input opens are nonblocking and reject final-component symlinks. The opened
descriptor must still name the admitted regular file with the captured metadata.
Copying retains that source descriptor through hashing and copying; supervision
retains the original command-log descriptor. Path replacement cannot make these
operations reopen an admitted input as a FIFO. Byte and metadata rechecks still
refuse changed artifacts rather than granting immutable-file custody.
Timeouts and terminated processes are infrastructure failures, never successful
semantic controls.
SIGINT and SIGTERM request cooperative cancellation. The runner terminates and
reaps its active process group, records cancellation separately from child exit,
and refuses subsequent commands. Bounded input and census checks also observe the
request. Cleanup and failure-report publication remain available. This contract
does not cover SIGKILL or descendants that escape the owned process group.

`minerva/bench/benches/bounds_verification.rs` measures the actual validation APIs with
Criterion against retained capture and control inputs. Its documented A/A and
baseline comparison commands keep artifacts on the external disk. Short runs screen
changes; small differences require longer quiet-machine measurements. Compiler,
library-census and full verifier-matrix wall times remain separate phase costs.
Criterion test mode runs two tracked-source smoke cases without loading an external
corpus, so `cargo test -p minerva-bench --all-targets` remains self-contained.
The current forty-case corpus admits the joined capture and nine
semantic logs against their exact owning theorem modules before timing. The
documented earlier A/A spread belongs to the preceding twenty-two-case corpus;
changing the corpus requires a fresh performance baseline. List-only admission
checks run without timing or a speed claim.
`minerva/bench/benches/bounds_io.rs` separately includes the actual private file-binding
module without publishing a filesystem API. Its nine Criterion cases cover empty,
small, chunk-boundary and multi-chunk files, plus a batch of 32 distinct small files.
Fixed input digests are checked before timing; the timed path retains admission,
hashing, cancellation and final metadata checks. Generated inputs warm the filesystem
cache, so these are resident-file measurements rather than cold-storage results.
The target documents external-disk output, A/A screening and baseline commands.
Its test mode generates and removes its own bounded corpus without retained artifacts.
The fixture matrix uses at most four available scoped workers, retains every full
script invocation and diagnostic check, and joins all workers before propagating a panic.

This milestone proves generated semantic correspondence and checks Rust ownership
enforcement separately. Primitive models, pinned compiler/backend correctness,
proc-macro transformation and generated-carrier reconciliation remain trust
boundaries. The native raw-pointer owner-guard extraction refusal in the separate
Potentia/Vav path remains unchanged: this bounded caller does not establish full
native path/fold execution adequacy. Dropping a view ends its loan; dropping an
obligation does not prove release. Panic, cancellation, external mutation and
cleanup progress are not supplied by this synchronous in-memory example.

### Closed shared-authority futures

`lifecycle/shared_bounds_root.rs` enrolls two canonical ordered Bounds with one
private, non-copyable allowance. The aggregate lends an observation borrowing
the whole owner. Consuming `invoke` returns the actual request, decision,
canonical result and owner; `invoke_twice` threads the first returned owner into
the second call. `invoke_with_followup` selects the second request from a borrow
of the first canonical result and returns both complete invocations. Success
uses the returned previous lower bound; refusal targets the other side with a
full-range request whose payload is the returned refusal's previous lower bound.
Accepted containing updates cost one credit, including identity
updates. Unordered, non-containing and exhausted requests refuse without changing
either Bounds or the allowance. Retirement consumes this in-memory owner; it
does not certify completion of an external release.

The closed policy has no refill, shrink, selected-index replacement or external
writer. Its two predicates are membership of 5 in the left interval and 9 in the
right interval. If `S` is the current membership mask and `k` the remaining
credit, its finite observation is `(S, min(k, 2 - |S|))`. The eight-world order is
`(S,r) <= (T,u)` exactly when `S` is a subset of `T` and `|T - S| + u <= r`.
These are futures under this shared policy, rather than a product of separately
owned grants. With both predicates initially absent, one shared credit forces
`P -> not Q`; two shared credits force neither that formula nor its negation.
Complete-call examples also retain the
different returned evidence when the two selected updates compete for one credit.

`SharedBoundsGenerated` proves the complete actual generated returns, including
the refusal branches, retained payload, other component, exact credit and
sequential threading. `SharedBoundsFutureCore` builds the existing path carrier
from those returns. `SharedBoundsFutureCoverage` constructs every required
abstract future using at most two full-range acquisitions followed by charged
identity calls. Its witness length is at most the initial grant. Forward
preservation and rooted lifting give agreement for every intuitionistic formula
over the two selected predicates, including nested implication and negation.
The witness construction is a mathematical coverage proof, not a runtime loop
performed by the classifier.

The maintained `issy-bounds --shared-policy` profile now captures the actual
`shared_bounds_observer_root.rs`, also used by the native checks. Its closed
joined qualifier checks all 31 types and 96 definitions: four canonical carriers
and six functions, eleven policy carriers and 31 function and instance
definitions including two constants, fourteen Intuit carriers and fifty callee
functions, and two adapter carriers and nine definitions. It checks the reached
Intuit inventory before canonical reuse and emits fifty mandatory kernel
equality guards. The prepared policy Types and Funs remain byte-identical to
their canonical shared-policy outputs. After exact raw validation, the retained
policy enums use `desc_discriminant isize`, in this order: `HistoricalClass`,
`Side`, `RefusalReason`, `Decision`. The existing `Desc.Discriminant` helper
reuses the pinned reader generator, preserving each fully qualified reader,
its body and default values while placing its anonymous instance under the
full enum name. The serialized policy inventory adds
`qualified_discriminants`, containing those four `shared_bounds.*` names in
retained order. Raw capture attributes and the canonical body comparisons stay
unchanged. The existing Bounds capture, observer and mutation profile remain
the default.

`SharedBoundsWeightedExecution` connects complete generated request/reply pairs
to the independent scalar observer. Its receipt subtype certifies the returned
owner's validity; forgetting the proof preserves each actual step and labelled
path. Effect classification reads the source and retained reply. Accepted
acquisition spends one credit, other accepted updates are charged neutral
steps, and refusals preserve the membership mask and remaining balance.

`SharedBoundsWeightedRealization` supplies uniform acquisition and unit-neutral
spending with actual full-range and identity calls at every valid generated
state. Rooted lifting returns a path of the same complete receipts. The final
theorem establishes all-formula agreement directly for the existing actual-call
model, using the generic weighted observer rather than assuming the separate
eight-world adequacy theorem. Native owner decoding and compiler adequacy remain
the same explicit boundary.

`SharedBoundsFollowup` proves the actual captured continuation equation and its
two-event path through complete returned records. The helper follows the existing
primitive policy's path relation and introduces no additional permitted futures.
Starting with both intervals
at `[1,2]` and two credits, a left full-range call returns previous lower 1. Its
selected `[1,MAX]` continuation refuses against the returned `[0,MAX]`, retaining
class L1. An unordered first request instead selects the other side and returns
R1. Replacing the canonical lower with the requested lower accepts an identity
update and returns L0: membership is unchanged, but `P -> not Q` becomes forced.
The actual source control must fail at `followup_complete` after structural
owner-flow admission succeeds.

`SharedBoundsCompositional` realizes that caller through `ResultModel.State.retain`,
the retained sequencing semantics used by the dependent-effect prototype. Both
accepted and refused policy decisions are normal invocation data. The selector
reads the actual first invocation and consumes its returned middle owner. The
unconditional caller equation preserves both complete invocations and the final
owner for every generated input. Generic primitive laws separately characterize
outer failure and divergence. The three example controls retain a refused first
call's credit, distinguish entry-owner reuse by the second canonical receipt and
returned bounds, and show that producer replay spends the last credit and changes
class L1 to L0. This is a concrete fold, not a general dependent-bind theorem or
a native custody proof.

The maintained `shared-retained-composition-20261010/integration-1` run rebuilds
76 modules without positive artifact reuse, including the retained-sequencing
closure. All twenty-two shared-policy leaves and 161 guards, fifty-five generated
declaration guards, fifty callee equalities and nine actual source controls pass.
Native checks pass fourteen policy tests, three positive consumers and sixteen
targeted compiler refusals. Rehashing matches 260 source bindings and 1,961
retained files. The 78-case verifier matrix, 58 proof-hygiene tests, import audit
and reviewed ledger renewal also pass. Helen acceptance for this fold is pending.

Shared-policy capture also inspects the retained structured LLBC before Aeneas.
`shared_bounds_owner_flow::inspect` binds both current policy buffers to their
embedded source bytes and follows the consuming receiver through every supported
normal branch, `Reply::into_owner`, and both actual results of `invoke_twice`
and `invoke_with_followup`. The current closed profile requires all eight roles;
older captures without the followup role require their recorded source revision.
The followup role permits only immutable borrows of the first invocation's
canonical result or its payload before consuming that invocation's returned owner.
Reached mutable canonical callees have reviewed scalar-only write footprints.
The report retains the input hash, exact function identities and body hashes,
branch and return census, the named opaque `Option::is_none` summary and the
followup's immutable `core::num::<u32>::MAX` contact. The latter admits only its
named u32 constant and bound zero-argument initializer; its numeric value is
established by the generated equation. Scalar request selection is outside the
owner-lineage interpreter and is proved separately by that equation.
Unsupported instructions, aliases, owner replacement and exhausted bounds refuse
admission. Type expansion, substitution, copying and comparison share a bounded
document allowance, including repeated shared generic arguments. This is
structural evidence under the compiler, type and loan
assumptions, without native authority uniqueness, progress or unwind guarantees.

An independent actual source control returns a newly issued allowance with the
same remaining credit and component values. Its native policy tests still
pass, but capture must refuse at an `OwnerOrigin` instruction in the positively
identified invocation. That control ends before Aeneas. The four scalar-policy
controls remain structurally admissible and fail their unchanged generated
contracts. Neither test success nor structural admission proves native identity.

```sh
AENEAS_ROOT=/path/to/reviewed/lifecycle/aeneas \
MINERVA_LEAN_PACKAGES=/path/to/pinned/external/lean/packages \
CARGO_HOME=/Volumes/helio/quiv-articulation/review-state/issy-dependent-bounds-20261008/integration/cargo-home \
CARGO_TARGET_DIR=/Volumes/helio/rs-tgt/issy-bounds \
TMPDIR=/Volumes/helio/quiv-articulation/tmp \
  cargo +1.98.0 run -p horatio --bin issy-bounds --release --locked --offline -- \
    --root . --shared-policy integration \
    --output /Volumes/helio/review/new-shared-bounds --source-built
```

The generated value model proves neither native owner identity nor compiler
adequacy. Safe Rust enforces the live whole-owner borrow under the stated absence
of uncontrolled interior mutation, unsafe aliases and external writers.
Crate-private issuance is a crate-level policy assumption, since sibling modules
can call it. A copied historical class is reusable data, without mutation
authority or a current-resource certificate. Forced formulas and forced
negations persist along the fixed admitted relation; a `Neither` answer requires
renewed evaluation after an update. Truth transfer uses the established
mathematical finite evaluator.
The raw-pointer owner-guard extraction frontier remains separate.

`shared_bounds_observer_root.rs` joins the actual policy and Intuit for both
maintained shared-policy capture and native checks. `shared_bounds_intuit`
evaluates the historical class read from an actual whole-owner observation.
Its private, non-copyable answer retains that
view and the complete constructor error, evaluator refusal or successful
judgement. A successful judgement also borrows the canonical tables and the
caller's formula. Construction and evaluation have distinct work limits;
neither spends an invocation credit. Evaluation runs once and retains its exact
scratch changes, including a written prefix on work refusal.

The positive native consumer checks all eight classes, both atoms and
`P -> not Q`. Charged identity updates leave membership unchanged while renewing
the class and a future-sensitive answer. Dependent continuations inspect the
actual first request, decision and canonical payload, then consume precisely its
returned owner. Refused-first and exhausted-second branches retain their actual
payloads and remaining authority. Every final owner is retired. Six additional
compiler controls reject invocation or retirement while the retained answer is
used, overwriting borrowed tables or formula, and private answer construction.

`SharedBoundsNativeObservation` is a conditional contact theorem for complete
decoded returns. Its premises identify the decoded owner value, the actual
observation and class, the canonical tables and intended formula, and precisely
the generated calls reached in the returned branch. It derives the public Intuit
resource and scratch contract from those calls and transfers successful truth
through the proved shared-policy future coverage. Constructor and evaluation
failures keep their stage and payload; a refusal supplies no logical answer.
The premises do not assert the resulting truth. Establishing that every native
execution supplies the decoding and call equations remains outside this theorem.
Owner-value equality does not prove native identity, brand association, issuance
discipline, destruction or unwind custody. Native execution checks corroborate
the selected example under the compiler and loan assumptions above.

`SharedBoundsFollowupJudgement` composes that conditional contact with the actual
`invoke_with_followup` return. Its target is the retained returned owner, and its
path keeps both full invocation receipts. The original stage outcome, query,
work and scratch contract stay associated with the source observation. Forced
truth and forced negation transport along this path under the fixed invocation
policy. A separately completed successful observation at the target agrees with
that decisive evidence; a fresh refusal supplies no replacement judgement.

The native followup consumer copies actual successful judgements before ending
the answer's owner loan, then invokes the actual continuation. Separate table
buffers keep historical and fresh queries distinct. Two controls resolve an
initial `Neither` answer for `P`: acquiring left membership makes it forced,
while two charged identities leave membership absent and force its negation.
Neither the retained judgement nor the transport theorem renews executable
authority or changes the old query's reference world.

The joined qualifier retains the adapter's actual error carrier, answer and
definition bodies verbatim, including semantic source mutations. Its only
adapter attribute adjustment uses the same pinned discriminant generator with
a scoped instance name to avoid a collision between equal basenames; the four
policy enum qualifications are recorded separately above. Four new actual
adapter source controls target the unchanged contracts: a table-bit mutation
must fail at `canonical_tables_exact`; wrong observed-world use, first-error
stage and actual evaluator-refusal mutations must fail at `reached_calls_exact`.
The five preceding owner-origin and scalar-policy controls remain enrolled.

`SharedBoundsObserverGenerated` is the new proof boundary for deriving the
observed class, canonical tables, all five error branches, and the actual
payload, outcome and scratch from complete generated normal returns, then
composing with the actual followup. Formula interpretation remains a premise.
Native owner identity, compiler and issuance fidelity, prefix custody and unwind
behavior remain external assumptions.

The preceding judgement-transport slice is accepted as `292d89af`; its private
receipt is under `shared-followup-judgement-20261010`. The new leaf's focused
kernel build passes its four exact guards and three imports; the helper and
scoped discriminant instance have exactly `propext`, `Classical.choice` and
`Quot.sound`. Fresh source-built integration under
`shared-observer-capture-20261010/integration-2` passes all fifty-five generated
declaration guards, fifty callee equality guards, twenty verification leaves
with 149 guards, and all nine actual source mutations. It rebuilds 69 modules
without positive artifact reuse. Native checks pass fourteen policy tests,
three positive consumers and sixteen targeted compiler refusals. All 253 source
bindings and 1,884 retained files rehash exactly, with source, tool, copied-package
and dependency custody unchanged. Supported ledger renewal preserves metadata,
prior reviews and the accepted checkpoint. Helen accepted this capture as
`ffcb8ce5` after fresh workspace checks and a clean independent review;
user-authorized `approba` accepted its additive fixture API and protected-path
risk flags. Post-commit hashing matches the accepted source and retained evidence.
The earlier exploratory capture under `shared-observer-lowering-20261010/probe-1`
is separate evidence and supplies no general native correspondence.

The ordinary root-library regression
`test_compose_super_beats_a_stale_supersede_snapshot_after_absorb` exercises the
same maintenance concern in a causal register. After a remote write is absorbed,
`compose_super` derives its supersede context from the current owned state.
Keeping an earlier snapshot leaves the remote sibling alive. The regression
checks the actual delta, context, final values and idempotent remote replay.
Applying the eight-world theorem to that operation would require a closed
resource policy and its own owner/transition correspondence.

### Bounded scalar operators

The compiler-derived scalar language admits Boolean negation and U32 comparisons
`eq`, `ne`, `lt`, `le`, `gt` and `ge`. Negation takes a Boolean; each comparison
takes two U32 operands and returns a Boolean. Comparisons require a U32 root
carrier, including Boolean-valued helpers in that root. A Boolean root with local
word comparisons retains its existing finite fallback when eligible; mutable
helper inventories retain their existing controlled-refusal policy. Admission
checks operand sorts and the shared depth/node bounds before recursive use. Typed/raw values, quotation, named pure and mutable
helpers, exact properties, guarded predicates and both one-cell and two-cell roots
share these operations. Named and `Option<u32>` outcome profiles retain their own
separate interpretation boundary. No new arithmetic constructor is admitted.

`Symbolic.Value.eval` uses actual `Bool.not` and Aeneas U32 equality/order primitives.
`compareWords_raw` in `SymbolicQuotation` relates these comparisons to the generic
raw interpreter; `compare_wire` relates them to comparisons of `U32.val`.
[`isabelle/Symbolic_Words.thy`](isabelle/Symbolic_Words.thy) proves the corresponding
`32 word`/`unat` equation in HOL. Boolean negation uses each kernel's Boolean
primitive. These are local refinement laws over the abstract scalar domain, not
compiler/provider authenticity or a complete cross-logic semantics theorem.

The generic Lean evaluator family requires `[DecidableEq Word]`, `[LT Word]`,
`[LE Word]`, `[DecidableLT Word]` and `[DecidableLE Word]`. This changes exactly
`Raw.Value.eval`, `Raw.Returned.eval`, `Raw.Observation.eval`, `Raw.evalArguments`,
`Raw.Program.eval`, `Raw.Body.eval`, `Raw.Definition.eval`, `Raw.definitions`,
`Raw.Postcondition.eval`, `Raw.Observation₂.eval`, `Raw.Root₂.eval` and
`Raw.Postcondition₂.eval`. The word-parametric HOL evaluators require `linorder`.
Wire encoders and scalar type/argument matching remain unconstrained by these
capabilities. Concrete U32 and unit-word Boolean callers satisfy the new boundary.
The existing theorem statements and exact axiom profiles remain unchanged.

The seven Symbolic leaves retain 72 existing guards and add two `[propext]` guards
for `compareWords_raw` and `compare_wire`: `SymbolicRaw` has 0, `Symbolic` 8,
`SymbolicQuotation` 14, `SymbolicModule` 7, `SymbolicWire` 15,
`SymbolicPredicate` 9 and `SymbolicTwoCell` 21, totalling 74. The existing
`issy_owned_theorems_are_guarded` hygiene test discovers these leaves and checks
every public theorem, so no fixed Rust census requires renewal.

`test-symbolic-operators.py` (retired) exercises comparisons
and negation across helpers and both cell counts, type/refusal mutations, predicate
alternatives, depth/node limits and positional `ContractWire` compatibility.
Existing wire controls retain schema1 byte hashes. External staging checks with
native Isabelle covered all six comparisons, negation, helpers, result alternatives
and both cell paths, rejecting changed schema, comparison and result alternatives.
Private Lean controls checked actual Boolean/U32 primitives and rejected the
corresponding mutations.
The integrated control also extracts six negated Rust comparisons, checks their
native and annotated LLBC equality modulo compiler metadata, and proves exact
returned-result/final-cell properties through Isabelle and Lean. It exercises the
remote-reading caller and a Boolean-root negation helper, and rejects a changed
Rust comparison before publication.
A Boolean-root caller with a local word comparison selects the complete eight-input
finite proof. Its mixed-word theorem retains the pre-existing Boolean axiom refusal
before publication; the control preserves that guard rather than widening it:

```sh
python3 proofs/Issy/test-symbolic-operators.py --integration /absolute/new/output
```

Compiler correctness and primitive cross-realization remain trusted. These finite
caller checks do not establish external-provider effects or general heap semantics.

### Symbolic verification artifacts

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/check-postcondition.py proofs/Issy/contract/try_replace.rs \
  try_replace /absolute/new-symbolic-proof
python3 proofs/Issy/test-symbolic-u32.py
python3 proofs/Issy/test-symbolic-scalars.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-scalars.py --integration /absolute/new-scalar-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-closures.py --integration /absolute/new-closure-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-fields.py --integration /absolute/new-field-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-records.py --integration /absolute/new-record-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-records.py --generic /absolute/new-generic-record-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-records.py --generic-growth /absolute/new-generic-record-growth
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-nested-records.py --integration /absolute/new-nested-record-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-nested-records.py --fallback /absolute/new-record-fallback-test
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-records.py --growth /absolute/new-record-growth
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-u32.py --integration /absolute/new-u32-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-u32.py --regressions /absolute/new-u32-growth
python3 proofs/Issy/test-symbolic-observation.py
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-replay.py --integration /absolute/new-hol-replay-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-observation.py --integration
```

`observations.json` records schema `issy-symbolic-result-cell-v6` for one-cell
symbolic observations and `issy-symbolic-result-two-cell-v1` for two cells.
It carries ordered `entry_types`, a scalar `payload`, and
the caller expression. Named helpers carry typed `inputs` in dependency order;
pure helpers carry a scalar `result`, while cell helpers identify their `mutable`
parameter. These alternatives are disjoint. A pure call binds its declared result
type in the continuation; both interpreters check the argument and result types.
Pure closure helpers also retain a `closure` source adapter with the compiler
type ID, implementation ID and capture count. Their scalar inputs put captured
fields before explicit arguments. The Lean theorem applies the actual Fn method
to Aeneas's environment and argument products; the symbolic interpreter uses the
same flattened scalar context as ordinary pure helpers. No new user syntax or
runtime environment is generated. Each call applies the checked equation with
the callee implementation and summary locally irreducible.
Rendered normal forms eliminate branches with literal Boolean guards. The full
candidate is validated first, including discarded branches and helper bodies;
its original tree remains in `observations.json` and the typed Lean computation.
The interpretation theorem checks the simplified normal form against that original
computation. Helper dependencies and equations remain complete, including calls
in discarded branches. Isabelle receives the original tree and checks its
rendering after kernel simplification of literal guards. Rendering never inlines a helper or
changes continuation bindings. Unit controls cover admission bounds and all
rendering entry points; the generic integration also requires Lean to reject an
incorrect fold with the original typed computation unchanged.

`Symbolic_Semantics.thy` defines a word-parametric HOL observation language and
partial evaluator. Its `None` denotes failed interpretation; an observed Rust
refusal remains `Some` containing `Inr` and the final cell. A cell call introduces
payload and final state in both continuations, retaining intermediate mutations.
Internal types and constructors require qualification, preserving native HOL
names such as the product constructor `Pair` in user propositions.
`Symbolic_Replay.ML` reifies each original body and checks an equation of the form
`eval_program ... (reify body) = Some (embed generated_term)` for every entry
value. The generated term is the actual normalized term used by `execution`.
Helper types come from resolved HOL constants, and replay uses a simplifier
captured before generated helper definitions exist. Callee bodies therefore
cannot rescue an incorrect call translation. Only directly referenced helpers
enter each replay environment.

The session exports `interpretation.yxml` and one
`helper<ID>-interpretation.yxml` per helper. These are kernel-checked proposition
statements, not portable proof objects. Sources, exports and digests are retained;
the report lists the interpretations and their total byte count. The replay
controls use the user property `True` while corrupting result tags, parameter
selection, branches, continuation slots and abstract callee identities. Positive
controls include word endpoints, pure helpers, literal normalization and chains
of one, two, four and eight named stateful summaries.

This establishes local HOL translation validation. It does not prove that
reification represents the serialized candidate, that word serialization agrees
with Lean, or that the Lean and HOL semantics correspond. Those assumptions,
compiler adequacy and the existing generated execution equation remain distinct.

Tuple temporaries have at most eight scalar fields. Nested tuples are refused
before shifting call contexts, preventing expansion of shared aggregate trees.
Direct scalar field assignments and pure-call destinations replace the tuple or record
value, preserving copies and independent branch states. Reads and writes check
the compiler's tuple arity or ADT/variant identity and field index; Boolean JSON
values cannot stand in for numeric identities. Field writes require an initialized
flat scalar tuple or owned record. Nested record writes rebuild each ancestor
without changing earlier copies; every projection and replacement must agree
with the instantiated field type. Shared references cannot be installed in fields.
`contract/try_replace_projected_u32.rs` exercises a closure capturing three scalar
fields while its caller writes a fourth field. Its field integration also covers
a call result assigned into a field, a conditional write, and a Boolean instance.
Negative controls exchange same-typed captured fields in a proposed Lean equation,
change the uncaptured field's value in actual Rust, and attempt to write a captured
field before the closure's last call. The last control is a Rust borrow-checker
refusal, not an Issy ownership theorem.
`contract/try_replace_record_u32.rs` uses named record fields for the same precise
captures and disjoint write. Record integration covers direct field computation,
a call result assigned into a field, a Boolean instance, and a two-call caller
that consumes the record-based helper's equation. Negative controls exchange
same-typed captures, remove the caller's helper equation, change the Rust write,
alter native/annotated field order or layout, add matching type arguments to a
nongeneric record in both extraction documents, and introduce custom Drop or a
whole-record capture. The direct projected LLBC call destination is covered
separately with synthetic input. Records remain internal derivation values;
the symbolic wire grammar, typed interpreter and user observations are unchanged.
`contract/try_replace_generic_u32.rs` instantiates one `Context<T, U>` declaration
as `Context<u32, bool>`, `Context<bool, u32>` and `Context<bool, bool>`. Candidate
record values retain both identity and arguments. Constructor operands, local
places and field projections must agree with substituted field types, including
across writes and helper-call context shifts. The generic integration covers a
single-parameter declaration, mixed instances, direct computation, a call assigned
into a field, a Boolean root and a composed caller. It rejects swapped same-typed
captures, a missing helper equation, an incorrect Rust write, reference arguments
and aggregate capture. Native comparison also rejects a one-sided exchange of the
record fields' type-variable references. These internal instances add no observation wire node.
`contract/try_replace_nested_u32.rs` uses a two-parameter `Context<T, U>` containing
`Values<T, U>`. A closure captures three scalar leaves while the caller writes a
disjoint nested field and assigns the call result to another nested field. The
nested integration covers direct computation, a closed outer record, a Boolean
root and a composed caller. Controls reject changed nested type arguments,
swapped captures, a missing callee equation, an incorrect Rust write, a write to
a borrowed field and aggregate capture. Shared declaration graph controls bound
both nesting and expanded leaf count before instances are built; matching
malformed metadata, cycles and out-of-scope scalar arguments remain refusals.

`Minerva.Verification.Issy.RecordContext` specifies scalar type templates and
nominal record applications under a fixed declaration inventory. Its Lean laws
cover substitution identity/composition, interpretation after substitution,
checked scalar elaboration and binder-arity scope reuse. Reusing a scope check
does not reuse a concrete interpretation: the same parameter can instantiate to
Bool or U32. Theorems about carrier interpretation quantify over scalar arguments;
the existing admission boundary separately enforces the root's scalar profile.

Runs containing owned records add `AssertionRun/RecordContexts.lean`. Its model
uses the actual Aeneas-generated record types. Lean checks each field template's
scope and type, both value round trips, and a constructor-order equation.
The latter rejects matching permutations in both conversions, which inverse laws
alone would permit for same-typed fields. The new artifact is bounded at 512 KiB
to cover the admitted 64 declarations with up to eight fields and parameters.
Other generated modules retain their existing bounds. Exact axiom guards reject
unexpected dependencies. Nested integration covers generic and closed carriers
and rejects incorrect parameters, nominal references, argument order and field
order without enumerating scalar values. It separately checks the existing
Boolean table fallback, where the same carrier evidence accompanies the rows.

`RecordTraversal` separately proves the two-phase worklist invariant: scheduling
a shared `(node, binder arity)` key is not evidence that it passed. A successfully
exhausted run checks every reachable obligation. The compiler metadata decoder,
the correspondence from Rust's JSON walk to this graph, and the association of
metadata with generated declarations remain adapter obligations. The existing
execution equations continue to check the actual function bodies. These modules
add no semantic cache, observation syntax, runtime machinery or admission feature.

The record growth mode checks 1, 2, 4 and 8 named stateful layers. Each layer
calls its predecessor twice on success and retains the first call's previous
value; the root makes two replacements with separate permission flags. It keeps
one closure summary and one summary per stateful layer, checks the number of
named call nodes, and records complete Lean artifact sizes, observation sizes,
and helper/root/Isabelle checking times in `growth.json`. Doubling the number of
layers must increase artifact and observation bytes by less than 2.4 times in
this regression. Negative equations discard the intermediate cell or error
payload on the second refusal, or remove the caller's helper equation.
The generic growth mode runs the same matrix and negative equations with the
mixed-instance leaf. Its leaf has two permission branches with a named closure
call in each, so the bundle contains `2 * layers + 2` call nodes; the nongeneric
leaf retains `2 * layers + 1`. Both modes require one closure summary and one
summary per stateful layer, preserving sharing as successful execution doubles.
Generated Lean keeps callee implementations and summaries locally irreducible
before specializing the abstract interpretation theorem as well as during the
execution proof. This prevents elaboration from expanding a shared helper chain
while instantiating an already-proved interpretation equation.
The closure integration covers empty and captured Boolean environments, U32
captures with explicit arguments and repeated calls, and closures inside mutable
helpers. `contract/try_replace_shadowed_u32.rs` also destructures flat tuples and
shadows local names inside a closure. Its negative Lean control exchanges the two
U32 captures, preserving their types while changing the successful write. Matching
native/annotated metadata mutations and changed Lean equations
are negative controls. These tests are regression evidence; the generated
`Helper<ID>.lean` and `Observations.lean` equations are the kernel-checked proofs.
The scalar-helper integration checks mixed inputs, nested U32 selectors, zero-argument
word helpers, and reuse inside a mutable helper, with enumeration disabled. It
also rejects missing callee equations and substituted values of the same type.
Earlier symbolic
schemas require regeneration. `verification.json` records the representation,
equation size, artifact size, Lean equation checking time, and Isabelle time.
The regression suite disables the table enumerator during real symbolic runs,
rejects changed summaries and backend failure in Lean, and rejects return,
write, condition and sequencing changes in actual Rust through Isabelle.
The U32 regression mode checks Boolean compatibility, closure fallback, zero and
maximum word literals, mixed helpers, and chains of 1, 2, 4 and 8 named mutable summaries.
It records generated sizes and checking times in `growth.json` and bounds size
growth between successive chain lengths.

[`contract/try_replace_helper.rs`](contract/try_replace_helper.rs) computes the
next cell with an already-admitted pure selector. Every helper has a separate
`Helper<ID>.lean` module with its symbolic definition and an equation against its
actual generated function. Calls use those equations in dependency order. The
caller marks each direct callee's implementation **and summary definition**
locally irreducible, then rewrites with its equation. Removing the equation must
leave an unsolved goal. Helpers with dependencies follow the same rule; collecting
multiple generated functions into one extraction is not the evidence of reuse.
Each equation receives its own exact axiom audit and artifact hash.

The internal Lean `Computation` API uses a `HelperInventory` with unique nominal
IDs. Calls contain typed references into that ordered inventory, and evaluation
receives a separate `HelperEnv`. The reference fixes the argument context, result
type and scalar-versus-cell call kind; lookup selects the callable. This replaces
function-valued call nodes throughout generated root and helper modules. The
authoring syntax, v6 observation format and Isar context are unchanged.
The inventory describes the erased evaluation signature. Rust mutable-argument
positions remain checked by admission and the generated execution equations.
Lean proves that equal IDs select the same position and that pointwise equal
helper environments produce equal observations. Neither law equates different
helpers merely because their Rust signatures match.

These laws establish the typed call interface. The complete table and canonical
encoding below bind its signatures, bodies and selected root to the existing
execution equations. References alone cannot connect their denotations across
Lean and HOL.

`SymbolicQuotation` now proves the preceding local step: erasing typed values,
observations and computations to first-order syntax preserves their evaluation.
The raw interpreter uses full-context numeric slots and nominal helper IDs. Its
word parameter is abstract; the Lean correspondence instantiates it with Aeneas
`U32`. Helper lookup decodes the exact argument types and arity, then selects the
same callable as the typed reference. Unique IDs are a premise carried by the
inventory. Cell calls retain payload and final state in both continuations;
interpreter failure remains distinct from Rust `Err`. The fourteen quotation
and comparison laws carry exact guards; two helper-inventory laws are axiom-free
and the others have `[propext]`. The twelve pre-existing profiles are unchanged.

Every generated helper and root has a separate `*Quotation.lean` module. Lean
checks the proposed raw expression against quotation of the existing typed
expression, then proves evaluation agreement for arbitrary helper environments.
The runner requires the complete quotation inventory, applies the existing
65,536-byte module bound and profile-specific axiom audit, and retains each source
and audit guard in the hashed artifacts. The receipt adds `isar.lean_quotations`.
These artifacts leave the execution equations and source annotations unchanged.

This is a Lean-to-Lean correspondence. The raw syntax follows the HOL interpreter's
shape, but no theorem yet equates their primitive meanings or decoders. Isabelle
still receives separately rendered ML syntax. A complete shared artifact must
also bind helper definitions and the original property across that boundary.

`SymbolicModule` closes the helper-definition association within Lean. The raw
table carries each definition's identity, parameter types, result kind and quoted
body. A definition evaluates against only the preceding dependency prefix.
Argument arity/type mismatches and invalid result tags return interpreter failure;
an observed Rust `Err` still carries its final state. A realization relation ties
every typed call reference to the corresponding raw table entry.

Each generated `HelperNContract.lean` extends that relation using the existing
helper quotation and named summary. `Contract.lean` checks the root, proves that
identities are unique, and relates table evaluation to the actual generated
function's backend-success equation. The proof projects each local call inventory
into the full table, preserving identity when order differs or signatures coincide.
Callee implementations and summaries remain closed while proving their callers.
The final proof uses a generic cell-entry lemma so kernel conversion does not
expand a concrete observation through the accumulated helper lookup.
One module per definition retains sharing and the existing 65,536-byte bound.
All contract modules and their axiom guards are required, hashed and reported in
`isar.lean_contracts`; missing evidence refuses before receipt publication.

The complete table is a Lean artifact over Aeneas `U32`. The canonical encoding
below connects its syntax to the HOL quotation. Lean/HOL semantic realization
and source-property transport remain separate obligations.

### Canonical contract encoding

`contract.bin` contains one versioned encoding of the selected root and its
complete definition table. Lean checks the encoding of the execution-anchored
table. Isabelle checks the encoding of the reified bodies used by local replay.
The Python serializer proposes these bytes; each kernel checks its own terms
against them. A coherent change to the HOL builder and reifier must therefore
also agree with the unchanged Lean execution anchor.

The grammar has two tree constructors: an atom is byte `0` followed by a
four-byte little-endian unsigned integer; a pair is byte `1` followed by its
two children. Each endpoint proves prefix uniqueness for bounded trees and
injectivity of the complete contract representation, assuming an injective word
projection. Per-artifact theorems require every atom to be below `2^32` as well
as exact encoding equality. An oversized atom cannot pass through modular
truncation. All emitted elements are proved to be bytes.

Lists use atom `0` for nil and pairs for cons. A constructor is a pair of its
numeric tag and its field list. Schema1 keeps all existing tags and byte layouts;
schema2 adds only the scalar operator nodes:

| Tags | Constructors, in order |
|---|---|
| 2–5 | Boolean literal, word literal, parameter, value branch |
| 6–8 | Rust success, Rust refusal, result branch |
| 9–10 | Observation pair, observation branch |
| 11–14 | Done, program branch, pure call, cell call |
| 15–16 | Scalar body, cell body |
| 17 | Definition: identity, ordered parameter sorts, body |
| 18 | Module: schema version, primitive-model version, selected root, definitions |
| 32 | Value negation: Boolean operand (schema2) |
| 33 | Value comparison: code, left U32 operand, right U32 operand (schema2) |

Comparison codes are `eq=0`, `ne=1`, `lt=2`, `le=3`, `gt=4` and `ge=5`.
Schema selection inspects the complete root and helper table, including otherwise
unused or discarded operator-bearing branches; claim schemas inspect the complete
claim. Operator-free artifacts retain schema1 exactly. Operator-bearing artifacts
select schema2 independently of their cell count. Alternative tag 24, observation
triple tag 30, final-cell tag 31 and the two-cell claim header 32 keep their existing
roles. Schema1 two-cell exchange claim/module bytes remain unchanged.

`ContractWire(data, definitions, cells=1, schema=1)` retains the third positional
argument and default as cell count; schema is a separate fourth field. Program,
property, predicate and two-cell renderers and kernel checks propagate this schema
independently. `isar.wire_schema` records the selected program schema.

Scalar sorts are atoms `0` and `1` for Boolean and word. The primitive-model version
remains `1`, the selected root is `0`, and definitions are stored newest first. Calls
retain identities and argument order; cell continuations retain payload before
final state. Source borrow and capture metadata determines the extraction and
execution equations; it is not encoded as a general Rust borrowing or heap
interface. This artifact describes the resulting ordered scalar computation.

Each `HelperNWire.lean` checks one definition and extends a named encoded table.
`Wire.lean` checks the complete selected artifact. Every stage and its exact
axiom guard is mandatory. The receipt adds `isar.lean_wire`, `isar.hol_wire`, and
`isar.wire_schema`. The original observation schema and Rust/Isar syntax are
unchanged. `wire.yxml` retains the closed HOL encoding theorem separately from
the existing interpretation and property theorems. Its byte vector is a named
HOL definition loaded from the retained `contract.bin`, preserving sharing in
the exported proposition. The retained session sources reproduce that definition.
The final observation premise uses the product-collapse law with helper bodies
closed. Automatic checking closes `True` directly before considering helper equations.

Encoding is capped at 256 KiB, with checks before concatenation. The HOL reader
reads at most the limit plus one byte through a managed stream. Generated wire
modules have a 1 MiB source bound. Their recursion-depth allowance is
`max(16_384, 8 * bytes + 4_096)` to cover conversion of byte-list concatenations.
Each helper uses its own definition size; the root uses the complete artifact.
The byte cap bounds this allowance. Other module bounds, prover timeouts and
theorem axiom policies remain unchanged.
These are host checks and add no target runtime machinery.

The artifact closes the selected syntax/serialization obligation. It does not
establish a theorem relating the actual Lean and HOL evaluators or transport the
source property. File loading, theorem selection and artifact provenance also
remain operational boundaries. In particular, the native Isar property's
Rust-side `True` placeholder is not an independent property anchor.

```sh
ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-wire.py --large-contracts /absolute/new-large-wire-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-wire.py --integration /absolute/new-wire-tests
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-contract.py --integration /absolute/new-contract-tests
```

Contract controls alter signature metadata, definition identity/body, the selected
entry and table completeness while keeping the original execution and quotations
fixed. Kernel-checked raw-evaluator examples cover invalid arguments, unknown and
cyclic calls, result-kind mismatches, and refusal with retained state. QA files stay
outside completed verification packages.
The integration suite includes an eight-helper mutable chain with repeated calls
to each predecessor, checked under the normal per-process timeout.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-quotation.py --integration /absolute/new-quotation-tests
```

The quotation controls keep the typed Rust-linked expression fixed while changing
raw parameter positions, result tags, final state, same-signature helper IDs,
helper bodies, call kinds and the maximum word literal. Mutation sources and
compiler outputs stay in separate QA directories. Missing quotation evidence
must refuse before publishing a receipt.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-helper-references.py --integration /absolute/new-helper-reference-tests
```

This regression uses distinct same-signature helpers in Boolean and U32 Rust
callers. Invalid IDs, references, duplicate names and signature changes fail Lean
checking. A coherent switch to the other callee remains well typed and passes
local normalization, but fails the equation against the unchanged Rust model.
Zero-argument helpers and a single inventory containing both pure and cell calls
also run through the complete pipeline. Equation rewrites follow first-use order
so an earlier call is reduced before rewriting its later continuations.

Each module also proves a small interpretation lemma with arbitrary helper
functions as parameters. It normalizes that module's typed expression and splits
helper Result alternatives before substituting concrete summaries; it never
splits stored U32 values. Context type calculations are reducible, so case-split
proofs retain the same environment types at low transparency. A specialized equation presents the
normal form using concrete product types, keeping type-level environment
reduction out of the caller's rewrites. This matters even with tactic-level
irreducibility: the kernel's definitional equality can otherwise expand nested
summaries while checking a proof. The caller uses the interpretation lemma and
callee equations; both remain kernel checked under the existing axiom policy.

The interpretation step names the pre-order simproc `↓reduceIte` in its
`simp_all only` set, because `simp only` and `simp_all only` load no default
simprocs. Without it, `ite_congr` also enters an arm whose condition a split
hypothesis decides. The context `¬True` of that dead arm gives the rewrite
`True ↦ False`. A nested branch on the same fact adds `False ↦ True`, and `simp`
stops at `maxRecDepth`. The generic `direct` record case has this shape: the
inlined closure branches on `allowed` inside a branch on `allowed`, above a
literal branch. `↓reduceIte` selects the live arm before `simp` enters an arm.

Generated equation and state drivers use `;` with `all_goals`, never `<;>`. The
runners compile with `-DwarningAsError=true`, so a warning from the Batteries linter
`linter.unnecessarySeqFocus` is fatal. It reports `a <;> b` when each run of `a`
leaves one goal. That count depends on the body: `split` on a one-arm match gives
one goal, and `simp_all` leaves one goal on each branch of the record fixture's
closure helper. `try` takes a tactic sequence, so the helper-equation step is
`(split; all_goals try (simp_all only [bind_tc_ok]; all_goals try dsimp! only))`:
`dsimp!` runs only after `simp_all` succeeds. `test-symbolic-rendering.py` refuses
`<;>` in each generated equation and state module.
Property drivers keep `split_ifs <;>` in their final loop. The contextual
`simp_all` before each pass removes each `if` that a hypothesis decides, so
`split_ifs` there always makes two goals.

The typed `Computation` adds a pure call binder to Vav Boolean terms and the cell
observation grammar. Arguments retain the callee's arity, and the continuation
receives the result at a new parameter slot. The compiler adapter shifts saved
values and the modeled state across that binder. A helper body appears once in
the bundle; callers retain references and bound results. Lean modules import
only direct dependencies. Isabelle creates ordinary named HOL definitions and
preserves call-result sharing with `Let`. Its proof context shows the definitions
separately from `execution`; the same trusted interpretation boundary applies.

```sh
python3 proofs/Issy/test-symbolic-helpers.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-helpers.py --integration /absolute/new-growth-run
```

This extracts chains of 1, 2, 4 and 8 helpers, with two calls to the previous
helper at each level. It verifies every chain without the table enumerator,
records actual source sizes and checker timings in `growth.json`, and checks
that doubling the chain does not double-expand the generated artifacts.
Controls remove the callee equation, change call arguments, and corrupt a helper
summary or interpretation lemma. This measures retained syntax and proof reuse; Isabelle simplification
may still expand definitions while checking a property, so arbitrary proof-time
scalability is not claimed.

A local pinned-toolchain run on 2026-09-23 grew from 6,354 to 23,987 total
generated Lean bytes and from 1,217 to 6,278 observation JSON bytes between one
and eight pure helpers. The root equation remained 2,220 bytes and took 1.6–1.7
seconds to check across the four lengths; aggregate helper checking grew from
2.4 to 13.4 seconds. Isabelle took 4.6–11.4 seconds. These timings include Lean
imports and Isabelle session startup; the benchmark retains each measurement.

[`contract/try_replace_twice.rs`](contract/try_replace_twice.rs) calls a replacement
helper twice. Cell helpers take one `&mut bool`, Boolean value arguments, and
return `Result<bool, bool>`. Signature admission checks the reference's lifetime
binder and the standard Result carrier. A helper receives the caller's modeled
cell directly or through a direct reborrow; general reference aliases are outside
the symbolic profile.

The typed `callCell` node has separate success and refusal continuations. Each
receives the return payload and the updated cell in distinct parameter slots.
Both alternatives retain the helper's final state. If the second replacement
refuses, the first replacement's write remains visible. The Lean caller applies
helper equations with their implementations and summary definitions locally
irreducible. Isabelle keeps the named call in a `Let` and branches on the complete
Rust result. It does not assume rollback or identify refusal with backend failure.

```sh
python3 proofs/Issy/test-symbolic-cells.py
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/pinned/isabelle \
  python3 proofs/Issy/test-symbolic-cells.py --integration /absolute/new-cell-run
```

The cell regression checks intermediate state and payloads, removal of the callee
equation, mixed pure/cell helpers, and mutations to actual Rust returns, writes,
conditions, second-call arguments and rollback. Chains of 1, 2, 4 and 8 mutable
helpers retain named summaries and checking-time measurements. These tests disable
the table enumerator.

The corresponding mutable run grew from 7,577 to 33,002 generated Lean bytes and
from 1,994 to 12,165 observation JSON bytes. The root equation remained 3,092 bytes
and took 1.6–2.2 seconds; aggregate helper checks grew from 1.5 to 18.0 seconds.
Isabelle took 4.9–11.3 seconds. These are measured finite chain lengths, not an
asymptotic guarantee about arbitrary proof workloads.

The original Boolean experiment above retains its eight-parameter limit; the
current profile also supports the typed U32 and shared closure cases described
above. General aliases, loops and arithmetic remain outside its symbolic profile. Existing pure
helper cases can retain the explicitly reported table path; an unsupported
mutable-helper candidate is refused. A failed symbolic proof is always a refusal,
with no retry through enumeration. Candidate traversal is bounded to 4,096 visits per body;
the complete symbolic bundle is bounded to 4,096 nodes and depth 64 per body.

For the other admitted profiles, the runner enumerates the generated Lean caller on the complete Boolean domain,
then proves `AssertionRun.observations_exact`: on every input, that caller equals
the literal table result, including final state. Enumeration is candidate data;
the equality proof checks it independently by reduction. Isabelle proves the
supplied proposition for every table row. This contact is deliberately bounded
to at most 256 inputs; it is not a strategy for unbounded program state.

Artifacts retain the statement, binding/observation data, exact Lean correspondence
and axiom audit, Isabelle session sources, and kernel-checked proposition export.
The YXML export contains the proved proposition, not an independently replayable
Isabelle proof object; the retained session sources reproduce the kernel check.
For table profiles, the observation codec remains trusted alongside the existing
translation assumptions. Symbolic profiles additionally check canonical contract
encodings at both endpoints, while retaining the semantic correspondence boundary.
Isabelle success does not create a Belle theorem or a Lean proof of the HOL
statement. There is no
runtime parser, table, or proof object in the submitted Rust. This is a bounded
property-checking contact; it does not establish concurrency properties outside
the admitted Rust fragment.

A supplied table-path proof runs once in Isabelle's native context. Let `E` be the disjunction
of complete table rows, each expressed as equalities for the fixed observations.
The checker supplies `execution: E`, obtains `E ==> P`, and requires exactly that
premise and conclusion after context export. It then instantiates every row,
proves its instance of `E`, and discharges the premise. Local assumptions must be
discharged by the proof; no extra hypothesis or skipped-proof dependency may
remain. Header-only obligations keep the existing per-row simplifier.

The admitted native commands are `proof`, `qed`, `by`, `have`, `show`, `from`,
`with`, `then`, `using`, `unfolding`, `note`, `let`, `fix`, `assume`, `next`,
`case`, and scope braces. Methods are `-`, `assumption`, `auto`, `cases`, `rule`,
`simp`, and `simp_all`. Native method expressions are inspected recursively;
repetition, goal selection, unknown methods, attributes, formal comments, and
control antiquotations are refused. Every command and method is admitted before
any transition runs. Theory commands, embedded ML, `sorry`, and `oops` are excluded.

Proof source is bounded to 16 KiB, 4,096 tokens, 128 command spans, and method
nesting depth 32. A token-level parenthesis depth bound of eight applies before
method parsing, including redundant parentheses erased from the method AST.
Inline Rust strings use the same 16 KiB decoded-source bound.
Isabelle runs in an isolated process with a 120-second session timeout and
180-second tool deadline. These limits define a supported profile, not a different
meaning for accepted Isar commands. Native proof source and the exact ML checker
are included in the hashed replay artifacts. The input snapshot covers ML files.

The native checker accepts Isabelle's `Input.source` within the complete
decoded declaration. `Statement_Source.ML` uses native outer tokens to recover the
proposition's inner syntax and position, verifies it against the retained text,
and refuses decoded internal YXML markup. The actual `Syntax.read_prop` call
consumes that positioned source, including in `Property_Observation.ML`.
`Source_Positions.ML` records proposition elaboration and proof diagnostics.
Isabelle's symbol-position logic advances through the exact prefix, so UTF-8,
encoded symbols and line endings use its own coordinate convention. Admission
errors, command execution and unfinished proofs retain these positions. The
snapshot fixture explicitly challenges all three ML sources. Main-runner diagnostics
refer to `property.isar`; direct body-only checks use `proof.isar`. The exact source
is copied into the session, checked for drift, and hashed with the other artifacts.
The proof must equal the supplied declaration's final bytes before tools consume it.

Inline annotations also retain the compiler's literal byte range and spelling.
The runner binds these to the predicate's source file, compares that file with the
frozen Rust input, and requires exact agreement between the decoded literal and
the attached Isar statement. It never searches for matching annotation text or
inverts display columns. Native Isabelle position markup selects Isar byte ranges;
the validated literal map projects them through escapes and CRLF normalization to
the original Rust bytes. Rust diagnostic columns count UTF-8 bytes and are labelled
accordingly. Missing positions fall back to the validated annotation location;
unavailable provenance retains the Isar diagnostic. Reporting failures and source
drift cannot replace the original proof refusal. Successful inline verification
hashes `source-map.json` with the other artifacts. The map supports diagnostics,
not proof admission or execution correspondence.

The private extraction metadata version intentionally changes from v1 to v2;
regenerate old LLBC inputs. Public annotation syntax and runtime behavior are unchanged.

Successful verification retains `isabelle/context.txt`: the fixed observation
names and types, the requested proposition, and the checked closed proposition.
Structured proofs also show their sole `execution` premise. Automatic checking
reports no assumptions and checks each observation instance separately. Isabelle
uses its native Isar type-annotation machinery to render actual terms with
sufficient type constraints, then reparses them in the same context to check that
the displayed meaning is unchanged. The artifact is hashed with the theorem exports.
After goal elaboration, Isar proof errors include the unverified context;
automatic failures also identify the failing instance. Diagnostic previews are
limited to 4 KiB at Isabelle symbol boundaries and marked when truncated. Original
error locations are retained; process interrupts are rethrown unchanged. The
runner's byte bounds govern diagnostics instead of Isabelle's default line tail.
These previews do not establish the obligation or publish a successful artifact.

```sh
python3 proofs/Issy/test-isar-proof.py
ISABELLE_ROOT=/path/to/Isabelle2025-2.app \
  python3 proofs/Issy/test-isar-proof.py --integration
AENEAS_ROOT=/path/to/pinned/aeneas ISABELLE_ROOT=/path/to/Isabelle2025-2.app \
  python3 proofs/Issy/test-isar-postcondition.py --integration
```

Native controls cover intermediate facts, discharged and leaked assumptions,
method composition, complete Result carriers, unfinished or skipped proofs,
commands after completion, and non-execution of embedded ML even in unused
method alternatives. Submitted-source controls exercise a structured inline proof
through the compiler metadata, extraction, Lean correspondence, and Isabelle.

With the pinned tool environment, `test-isar-postcondition.py --integration`
checks actual submitted Boolean and Result callers in both forms, false inline
properties, attempted overrides, observation mutations, unbound context names,
and changed Isabelle session inputs.

## Compiler-linked contract context

```sh
AENEAS_ROOT=/path/to/pinned/aeneas python3 proofs/Issy/test-contract-context.py
```

This integration control exercises an ordinary Rust Boolean mutation annotated
with the public `issy::post` attribute. Issy elaborates named
parameters, `old(parameter)`, and the return binder into a nested Charon predicate.
Native compilation omits the specification function;
the pinned extraction configuration enables Charon's existing specification
attributes. Charon derives the parent/predicate declaration links. Horatio's
`boolean-cell-v1` profile then interprets entry inputs in source order, the normal
return, and the final mutable cell as the predicate arguments. Its report supplies
the argument wiring used to generate a Lean obligation over the actual translated
functions. Horatio uses declaration positions, not local display names, for these roles.

The control checks first and last positions for the mutable input, generated-name
collisions and Unicode bindings, native
observations, axiom-free positive proofs, and rejection of both a false predicate
and a changed write at the proof body. It reuses the pinned extraction checks and
checks that source and tool inputs remain unchanged. Each consumer's dependencies
are locked against the workspace versions. Native Rust and pinned Charon compile
the actual procedural macro separately in distinct target directories. Generated
artifacts stay in temporary build storage. Set `TMPDIR` and `CARGO_TARGET_DIR` to
the build volume.

This is a maintained integration test, not a general user contract runner. Its
Boolean predicates are authored explicitly; it does not infer arbitrary invariants
from ownership or establish an effect/concurrency interpretation. The observation
argument order is an explicit profile convention. Compiler and translation
adequacy remain trusted. The next verification step is to accept an independently
supplied annotated source and produce reviewable proof artifacts, using this
compiler-linked mapping rather than fixture-specific names.

## Exact emitted definition

The separate emitted-definition lane runs the production Belle parser/emitter
and Vav quotation admission on `emitted/source.issy`. Its Cargo example writes
the emitted Rust, checked quotation bytes, and arity into a fresh directory.
The native four-case test and Charon both include that same `subject.rs` file.
The same caller also invokes the production `issy::issy!` macro:

```rust
pub fn scoped_second(first: bool, second: bool) -> bool {
    issy::issy! { term if first then second else second }
}
```

This reaches Rust's actual lexical bindings, evaluates a conditional, and uses
one binding twice. Cargo expands the actual procedural macro before extraction;
there is no replacement implementation in the extraction wrapper. The temporary
consumer uses Issy's macro re-exports and also imports Vav/Vave for the cell
caller below. Cargo builds the Issy target library beside the host macro crate.
The per-definition assertion runner keeps the consumer profile that depends on
Issy alone.
Offline lockfile resolution must retain repository-pinned package identities and
checksums. Both native compilation and extraction then use that same locked
resolution, and the source/manifest/lockfile snapshot must remain unchanged.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract-emitted.sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract-emitted.sh --write
python3 proofs/Issy/test-emitted.py
```

The runner reuses Vav's source, binary, and toolchain pin checks, admits exactly
the expected generated modules, closure declarations, and six selected roots, and refuses primitive
templates or unexpected imports. Only the generated source-location comment
is normalized. `Issy.Emitted.Artifact` represents the actual emitted arity and
bytes; their exact-subject equations must compile alongside the emitted
function's behavior. Source and emitted-input snapshots must remain unchanged
through verification. `emission.json` records reproducibility hashes, not proof
status or native provenance. `--write` adopts artifacts only after all checks.

`replace_selected` is an actual state-changing Cargo caller. A scoped Belle term
selects the requested Boolean when enabled and the previous value otherwise.
It feeds the existing `vav::cell::Replace` to `vave::cell::replace`, targeting
the first field of a borrowed pair. The returned pair records previous/current
values; the generic second field is untouched. The source calls replacement
even when disabled. The theorem observes values, not physical store instructions.

`replacement_return` proves the complete return and final state for every
Boolean input and arbitrary frame type. `replacement_agrees` relates that
observation to `Vav.Cell`'s existing framed replacement model. Both are axiom-free.
The lane transparently extracts the two production cell modules and rejects
external templates; only their source-location comments are normalized.
The two extraction instances retain their generated native types and agree
through ordinary observations, without a new evidence carrier or type adapter.

Native controls cover all eight Boolean cases and retain the frame's allocation.
Mutated selection and previous-value reads fail both native tests and the Lean
contract; a stale returned-state model independently fails the same theorem.
This is a proof of this caller's mutation, not a general effect checker or a
dependent sequencing extension. Native borrowing and translation remain trusted.
The pure selector is a nongeneric helper because the pinned backend cannot infer
an erased frame parameter on a closure nested in the generic mutation caller.

`replace_twice` calls that production operation twice. The second call uses the
first call's returned previous value and its updated state. Its complete return
and final-frame equation follows by reusing `replacement_return`; no second
hand-written execution model is introduced. `try_replace_selected` returns a
named Rust `SelectionError::Rejected` after the mutation when requested. Its
contract proves an outer extraction `ok` containing either Rust `Ok` or `Err`,
always retaining the updated state and arbitrary frame. A source-level error
therefore does not imply rollback or an extraction failure.

Native controls exhaust all Boolean inputs for both callers using a non-Copy
frame. Three additional source mutations use the wrong first-call result,
restore the old state before the second call, or roll back on rejection. Each
must fail both its native observation check and its precise extracted theorem.
These are maintained caller proofs, not a general postcondition annotation API.

[`Issy.Emitted`](Issy/Emitted.lean) proves that this generated function returns
the second input for every Boolean pair and agrees with `Subject.run`. Its
Boolean result equals the selected bit of the complete record continuation,
with validity retained for that actual record. Further laws connect accepted
replay evidence and certification erasure. `scoped_return` proves the actual
expanded caller returns the second input, and `scoped_agrees` connects it to the
same Vav subject's result. Its three occurrence slots receive
`(first, second, second)`; the theorem does not identify that three-slot
quotation with the existing two-slot quotation. The fixture also uses
`assert definition implication_reflexive` with explicit Boolean binders. Rust
checks all its inputs in an anonymous constant; `assertion_return` independently
proves its actual extracted function returns `ok true` for every Boolean pair.
Eighteen exact guards cover the sixteen theorems and emitted metadata. The emitted return equation needs no axioms; the compositions retain
the recorded `propext`, `Classical.choice`, and `Quot.sound` profile. No external
primitive model is added.

Nine artifact-admission tests include dependency profiles, malformed arities, wrong roots/imports,
unexpected primitive templates, source-location drift, symlinks, and oversized artifacts.
Eleven semantic controls deliberately change the emitted Rust body, a macro
capture, cell observations/state, sequential data/state flow, rollback, arity,
the extracted asserted-function result, or bytes. The wrong Rust projection, capture, and cell observations go through the
actual compiler and Charon/Aeneas again and fail both the native test and their
precise Lean return equations. A false extracted assertion result fails
`assertion_return`; the remaining controls fail their exact metadata equations.
During replay, artifact controls read the current generated candidate so additions
are checked before adoption; standalone unit tests use committed fixtures. These checks compile fresh models and
do not import the previously checked `Issy.Emitted` module.

This proves the emitted definition's existing correspondence and the actual
scoped caller's behavioral agreement with `Subject.run`, subject to the existing
translator/model assumptions. The macro
caller's return equation adds no axioms or primitive models. It does not prove
general Belle parser/emitter correctness, Rust macro hygiene adequacy, or native
compiler adequacy. General closure captures and authority consumption remain
separate boundaries; the later sections cover the exact subject's transport and
Isabelle provenance. The artifact inventory is a drift check on pinned backend
output, not a sandbox or a complete primitive-dependency analyzer. The hash
record is meaningful with a successful run of this pipeline; it is not a
standalone toolchain or native-execution attestation.

The pinned Isabelle contact below checks an external export for this same subject.
General scoped-term correspondence is proved, and the candidate is now public
as `belle::term`. See
[the owning progress notes](../../belle/DESIGN.md) and
[the literature questions](../../belle/RESEARCH.md).

## Scoped-term feasibility probe

The probe extracts Belle's public [`term`](../../belle/src/term.rs) module.
`probes/root.rs` includes it under its probe name `scoped`, so generated Lean
names do not change. The module keeps a private tree over explicit de Bruijn
positions and the production bounded `Formula` type. It supports variables,
introduction, application, and substitution of the leading binder. Free contexts
contain at most 32 positions; expanded trees contain at most 255 nodes at depth
32. Repeated formulas keep distinct occurrences. Context equality expresses
compatibility of symbolic positions, not equality of capture owners. This is a
simply typed term API, not a dependent elaborator. Erasure to `Theorem` and term
equality are not extraction roots.

```sh
PROPTEST_CASES=4096 cargo +1.98.0 test -p belle --test term_representation
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/probe-scoped.sh /tmp/issy-scope-new
```

The runner requires a fresh output directory. It tests Rust, reuses the
production pin and drift gate, extracts six explicit wrapper roots, checks the
generated roots, imports, declarations, and primitive inventory, audits the Lean
boundary and axiom provider, and compiles the generated modules and all twelve
handwritten probe modules with warnings denied. It records source and artifact
hashes only after success and compares the complete input inventory before and
after verification, including the shared semantic proofs. Generated output stays
detached from the public semantic and extraction
libraries. The only supplied primitive models remain string equality and clone.

The pinned tools impose concrete constraints: method selectors can match no
roots without failing; a root named `variable` collides with Lean syntax;
passing an enum constructor to `map_err` creates a generated name collision;
and the `Vec::is_empty`/`Vec::as_slice` convenience paths lack usable models.
Explicit wrapper names, a direct `match`, and coercion to an existing slice
model avoid those paths without adding primitive assumptions.

The eleven Rust tests include 7/9 witnesses, nested binders, function replacement,
scope/type refusals, formula budgets, and immutable inputs on expansion refusal.
The property test independently evaluates terms and measures substituted output,
checking exact first resource refusal, acceptance within budgets, exact output
scope, and immutable inputs. Test-only preorder snapshots expose each stored
conclusion, node count, and depth for comparison with independent syntax
recomputation. Named controls distinguish competing child refusals, shifts beneath
one through sixteen binders, and substitution at the formula depth limit.
`Representation.lean` defines `TreeRep`, recursively indexed by the actual
intrinsic derivation, and `ScopedRep`, which adds the ordered context and its
32-position bound. They retain each variable occurrence, every cached formula,
and exact node/depth measurements. Equal-typed positions remain distinct.
`Formula.lean` reuses the production formula validity invariant through a
field-preserving bridge between the separately extracted nominal types.

`Variables.lean`, `Introduction.lean`, and `Elimination.lean` prove general
constructor correspondence and exact acceptance/refusal contracts. Successful
construction retains the corresponding intrinsic derivation. Ordered classifiers
identify the first scope, binder, type, or resource error. Correctly typed
application in the same canonical context can refuse only its node or depth
budget. `Operations.lean` supplies exact copying and scope equality laws.

`Shift.lean` proves agreement with intrinsic renaming while retaining exact cached
formulas and resource counts. `Substitution.lean` distinguishes replaced and
surviving occurrences and defines an independent recursive first-error classifier.
`Replacement.lean` proves capture-avoiding replacement, including safe extracted
index arithmetic. `Instantiation.lean` discharges those arithmetic premises from
`ScopedRep`, preserves exact output scope, characterizes acceptance/refusal, and
relates the actual returned term to intrinsic substitution and its interpretation.
Canonical same-type substitution can refuse only term nodes or depth; formula
budgets remain valid. Reconstruction uses the cache laws in `Rebuild.lean`.

One hundred ten exact axiom guards cover the probe contracts, wrapper laws, and
named regressions in `Checks.lean`, including a full-term nested witness example.
Two further guards cover generic renaming identity/composition in the semantic
`Minerva.Issy.Derivation` module. Reconstruction from arbitrary raw terms and a
Vav owner relation remain open. Totality assumes the stated bounded, canonical
representation and arithmetic room for low-level operations; it makes no native
allocation or stack-availability guarantee.

## Bounded certificate transport

`belle::certificate::decode` accepts at most 266 bytes and returns a candidate
borrowing the sender's exact quotation. Version one has a seven-byte header
(`ISSY`, `1`, arity, quotation length), the quotation, and four separate Boolean
bytes for `ff`, `ft`, `tf`, and `tt`. Unknown versions, malformed Booleans,
missing bytes, and trailing input receive typed refusals. A candidate grants
no semantic acceptance or external prover provenance.

`certificate/root.rs` reaches the production decoder and observations directly.
`Issy.Certificate.Decode` proves that every input has a normal modeled return.
`decode_framed_iff` characterizes acceptance of the exact candidate; framing
determines every field uniquely. The independent `refusal` classifier gives
the first violated wire invariant: byte budget, short header, magic, version,
packet length, then the first non-Boolean outcome. `decode_refused_iff` proves
both directions for its exact error kind and offset. Its literal 266-byte limit
fixes the version-one contract independently of the generated decoder constant.

`Issy.Certificate.Replay` attaches the existing subject proof to the candidate
actually decoded. Its indexed evidence retains both the raw decode equation
and the accepted Vav quotation. Evidence erasure recovers the entire
decode/validate computation; transport errors and replay errors remain separate.
`validate_transport_iff`
and `replay_transport_iff` preserve the same exact refusal classification
through validation and proof-carrying replay. These theorems retain the modeled
distinction between a typed refusal, execution failure, and divergence.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Issy/extract-certificate.sh
```

The script reuses the existing Issy tool pins, refuses new primitive templates,
drift-checks the generated decoder, runs native decoder tests, and builds its
proof boundary. These checks retain the existing translator and primitive-model
adequacy assumptions. The decoder neither starts a prover nor promotes its
candidate to a Rust theorem.

## Pinned Isabelle contact

The separate lexical comparison runs Belle's `isar::lex` against Isabelle2025-2's
strict outer lexer under the same explicit keyword table:

```sh
python3 -B proofs/Issy/test-isar-lexing.py
ISABELLE_ROOT=/path/to/Isabelle2025-2.app python3 -B proofs/Issy/check-isar-lexing.py
```

It checks token kinds, decoded bytes, and original UTF-8 ranges, translating
Isabelle symbol positions back to source offsets including CR/CRLF normalization.
The corpus includes nested delimiters, keyword prefixes, Unicode embedded text,
all decimal escapes, malformed tokens, and valid syntax outside Belle's profile.
The same run compares named `lemma`/`theorem` headers with Isabelle's actual
short-statement grammar and Pure keyword table. It preserves the selected command,
binding, and proposition bytes; every reserved Pure identifier is tested as a
refused binding. Statements accepted only by the wider Isabelle grammar remain
explicitly outside Belle's profile. Input and executable drift refuse the run.
These comparisons establish neither inner proposition typing nor a discharged
proof or source-to-execution correspondence.

`check-isabelle.py` verifies the actual export from the retained
`isabelle/Exact_Subject.thy`. Its Isabelle/HOL program selects the second of two
Booleans; the theory proves both the selector law and the complete serialized
packet, rejects proof oracles, and exports the packet plus theorem statements.

```sh
ISABELLE_ROOT=/path/to/Isabelle2025-2.app AENEAS_ROOT=/path/to/pinned/aeneas \
  python3 proofs/Issy/check-isabelle.py
```

Use `--write` to adopt checked Isabelle artifacts. This still checks both
extraction lanes without updating them. If frontend inputs changed, first renew
the affected artifacts with `extract-certificate.sh --write` or
`extract-emitted.sh --write`, then run the Isabelle writer. The default mode
reproduces the run and refuses drift. `isabelle/profile.json` pins the macOS arm64 distribution
and extracted installation tree. An isolated user configuration bounds JVM/ML
heaps and threads; runs bound elapsed time, captured output, and artifact sizes.
Cancellation first sends SIGINT so Isabelle's bash supervisors survive long
enough for JVM shutdown hooks to stop the separate ML groups. The runner then
escalates to TERM/KILL with bounded waits and reaps its launcher. This is a
pinned local tool lifecycle, not a sandbox for arbitrary daemonizing commands.

The native `check_certificate` example reads the exported packet through the
production decoder and checks the selected Vav quotation plus all four emitted
Rust outcomes. `Issy.Isabelle` imports the packet generated from those same
bytes and proves acceptance, exact indexed evidence, replay, framing, and
agreement with Vav and the emitted model. Eight guards retain the existing
`propext`, `Classical.choice`, and `Quot.sound` profile. Prover success alone
cannot supply this evidence.

The retained `run.json` records input, installation, settings, packet, and
statement hashes after verification. It is reproducible local provenance,
not signed historical attestation or proof of native translation adequacy.
The crate API, transport schema, and default build do not invoke Isabelle.

`python3 proofs/Issy/test-isabelle.py` runs artifact and lifecycle controls.
With `--integration` and `ISABELLE_ROOT`, it also makes Isabelle prove and export
a different valid selector that both local controls reject, then cancels an
active ML worker and checks that it stops without exporting a candidate.
The full runner first refreshes the extracted-model checks needed by these
controls. General source-to-Isabelle emission and public proof-status design
remain later boundaries.

## Production guard-state operations

`Minerva.Verification.Issy.GuardState` proves total removal over the actual
Charon/Aeneas translation of Horatio's guard-state operation. Removal filters
held places by local/field-prefix containment. It clears a discriminant slot
exactly when the slot is the removed local or its recorded source overlaps the
removed place; all other entries and the vector length are preserved.

`Minerva.Verification.Issy.GuardJoin` proves total branch joining for states with
equal discriminant-vector lengths. Held membership becomes the union of both
inputs. Each cached origin survives exactly when both branches agree at that
slot. The returned change flag detects differences in stored contents. The
pointwise cache operation is associative, commutative, and idempotent. These
facts do not yet establish those laws for whole states or the worklist analysis.

Both operations have Aeneas `step` rules, exercised together in a removal/join
example. Twenty exact axiom guards exclude additional axioms beyond `propext`,
`Classical.choice`, and `Quot.sound`. Reusable collection laws belong to
`Minerva.Verification.CollectionModels`.

```sh
TMPDIR=/path/to/build/tmp AENEAS_ROOT=/path/to/pinned/aeneas \
  python3 proofs/Issy/check-guard-state.py /path/to/new/replay-output
```

The runner copies current workspace sources, preserves Cargo resolution and the
pinned sibling source dependency, and extracts with a detached Cargo target.
It recompiles fresh generated modules, collection laws, and both proofs. Five
actual Rust mutations must fail their respective semantic lemmas: reversed
retention, incorrect overlap, reversed cache agreement, reversed change reporting,
and union with the wrong input. A missing `join_spec` must also fail the compiled
declaration audit. Extraction, proof, and control artifacts are published before
optional `--write` adoption. The default mode rejects generated-model drift.

Equal local domains are an explicit join premise. Relating stored-list equality
to native set identity requires canonical entries and collection-model adequacy.
The shared external modules supply executable library models; their laws do not
establish native allocation, destruction, or unwind semantics. These results
prove analyzer operations, not the transfer/worklist analysis, its relationship
to native lock ownership, or deadlock freedom of analyzed Rust programs.

## Bisimulation certificates

Pinned Charon extracts `spoiler_check_extraction_root` from `issy/src/lib.rs`.
It calls the same raw checker as `Spoiler::check`. A second root selects
`Steps::empty` and `Steps::connect`. The replay extracts Or's `plan`,
`write_nodes` and two free functions selecting `Model::query` and
`Query::evaluate`. This includes `evaluate_all` and the evaluator kernel.
The `issy` build retains dependency
MIR for `Steps::states` and `Steps::targets` with rustup's `nightly-2026-06-01`.
Both pairs of generated `Types` and `Funs` modules are compared byte for byte.
The replay pins Or's generated external interface. `Writer.FunsExternal`
imports `OptionModel` for `Option::ok_or`, counts set bits for `u64::count_ones`
and uses Lean's `BitVec.ctz` for `u64::trailing_zeros`.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/MinervaExtract/extract.sh --spoiler
(cd proofs && lake build Issy)
```

Import `Issy.Bisimulation.Certificate` for finite-round agreement, sharp rank
and size bounds, and soundness of shared certificates over `MinervaOrder.Spine`.
`Issy.Bisimulation.Native` proves raw checker totality and ranked apartness on
acceptance, assuming translation adequacy. Each accepted challenge cites an
earlier, shallower row for every reply. The Rust budgeted wrapper separately
binds the query and checks resource limits before traversal. Accepted depth
is an upper bound on the least apartness rank. Import either Lean leaf directly.

`Readout` turns the finite graph into an atom-free modal formula. For a
left challenge, take a diamond over the conjunction of the child formulas.
For a right challenge, negate each child and then the diamond. The result
holds on the left and fails on the right. The distinction between two
certificate contracts matters here.

- `SpoilerGraph.Valid` covers all replies but allows extra citations. Keep
  children with the challenged target on the moving side. The resulting
  depth is bounded by the recorded depth. `coverage_alone_insufficient`
  shows why using all children can fail.
- `Quotient.Exact` permits taking every citation, and the resulting modal
  depth equals the recorded height. External graphs can overstate the
  minimum distinguishing depth.

Import `Issy.Bisimulation.NativeReadout` for `Native.accepted_separator`.
It applies the first result to the graph denoted by an accepted return of
the extracted checker. For the unfiltered construction, `NativeExact` proves
`Native.accepted_exact`. Acceptance entails unique pair keys, precisely the
legal replies without duplicates, and exact heights.

Import `Issy.Bisimulation.Writer.Soundness` for `Writer.accepted_writer`.
`Writer.Bridge` identifies the two extractions of Issy's records field by
field. Checker acceptance supplies the bounds for the reverse bitmap pass.
The planner marks exactly the rows reachable from the root. A row with
`k` replies costs `max(1, k)` nodes, plus `k + 1` for a right move. Shared
children contribute once. The plan adds one shared truth node.

Given the planned prefix with truth at index zero and at least `root + 1`
scratch entries, the forward writer fills the prefix exactly. All references
point backward. Unreachable scratch entries retain their old values.
The sequence of diamond labels matches the reachable rows in index order.
The final node has the checked depth and separates the root pair under
forward table evaluation. The proof models the wrapper's truth assignment
directly.

Import `Issy.Bisimulation.Writer.Separation` for `Writer.accepted_evaluation`.
The same emitted buffer runs through Or's extracted packed kernel on both
systems. All intermediate cells agree with the forward table, and the root
offset selects the two opposite Boolean results. The planned length is at
most 528,385 nodes, so even a 64-world table fits a 32-bit cell count.
This bound does not imply the caller has supplied enough storage or budget.

- `Steps` proves that every connection preserves the state count and keeps
  every set bit in range. Raw checker acceptance alone does not establish
  this invariant for arbitrary forged words. The theorem takes histories
  of the public constructors on both sides.
- `Writer.Scan` relates nonempty iterations of the generated loop body to
  visits in ascending bit order. A successful test counts once. An empty
  mask costs no visits. This is bounded by the full edge charge.
- `Writer.Fill` proves termination and preservation of the unused suffix.
  In `Writer.Evaluation`, the theorem `Writer.evaluate_packed`
  covers all six node forms, including unused nodes, on any well-formed
  DAG with a correctly sized world-major valuation and sufficient scratch.
  Boolean output is node-major. A box searches for a counterexample.

`Writer.accepted_queries` in `Writer.Separation` also covers
binding and the public evaluation result. On either side, work equals the
cell count plus one full label charge per reachable challenge. Repeated
labels count again. At most 4,096 challenges contribute at most 4,096 edges
each. Including the table gives a conservative bound of 50,593,856 units.

- `Writer.Budget` proves model limit precedence and checked arithmetic.
  The row directory, valuation and query table each use the cell limit
  separately. Overflow precedes the limit check for that quantity.
- `Writer.Edges` proves the packed label count from all source masks.
  In `Writer.Accounting`, `charges_refused` locates
  the first invalid or unaffordable node after a successful prefix.
- In `Writer.Binding`, `query_spec` gives the exact ordered result, including
  error payloads. `query_exists` characterizes admission by the model,
  selected world, vocabulary, node count, cells and total work.
  `query_ok` identifies the stored inputs and both cached costs.
- In `Writer.Contract`, `query_execution` connects successful binding of any
  nonempty backward-referencing DAG to `Writer.Execution`. Both public calls
  recheck limits before scratch length. Refusal preserves all scratch.
  Success computes every cell, selects the last row and preserves the
  suffix. `recheck_iff` relates evaluation under new limits to rebinding.
  Work errors can differ because rebinding stops at the first excessive
  prefix and evaluation checks the cached total.

Binding starts with existing model and formula records. The model's edge
limit uses its stored frame total. Per-node work is computed independently
from the selected relation. Frame and valuation construction, formula
validation, sparse execution and search remain outside the correspondence
proof. Translation adequacy and the external primitive contracts are assumed.

`Readout.apartAt_iff_separator` identifies the first separating round with
minimum modal depth on finite carriers. `finite_label_separator` gives the
same equivalence on arbitrary carriers at each finite round for a finite
alphabet. Its finite model groups successors by their previous round's
behavior. This construction can grow by a powerset per label per round.

Two limits are independent. In `infinite_fan` a two-step formula works,
but listing every concrete reply needs infinitely many rows. Exact finite
images recover a bounded graph by `finite_image_readout`. In
`infinite_alphabet` the roots split at round two yet agree on every
finitary formula. One successor offers all labels. Its potential matches
each omit one label, which can always be chosen outside a given formula.

`Quotient` transports a valid certificate along maps with exact labelled
successor images at each source state. It caches a least-depth source row
per mapped pair and prepares replies for the selected rows. Deduplication keeps
each redirected reply's last occurrence. One pass computes exact depths.
`packCoded` uses injective coordinate codes and returns the same result as
`pack`. The equality-only fallback can take quadratic coordinate comparisons.
`QuotientBounds` bounds rows, citations, and depth. `QuotientExamples` checks
shared depth, non-injective transport, 4,096 distinct left coordinates,
and a single row with 65,536 distinct replies.

`ReplyWindows` retains exact multiplicities under projection and adds lower
bounds for disjoint alphabets. `sixSource_optimum` verifies the injective
source, its single identification, and the optimal seven-cell destination
for all projected intervals. The general construction covers nonempty arms
and middle. Repeated source identifiers can defeat that construction.

`QuotientWire` transports an actual accepted raw return to another accepted
raw return. It uses indexed label and reply tables checked against the
generated denotation and keeps the mapped root pair. The flat target buffer
fits the old logical citation count. A source with overlapping reply windows
can use fewer raw cells. The native controls check a 12-cell source and a
13-cell target at the same depth. They also check rejection of a reused
certificate when the destination table adds a defender reply.

`ReplyEmbedding` gives a raw lower bound from exact leaf windows and
distinct nonleaf citations, and proves that the extracted checker can only
use a designated move when competing challenges have bisimilar defenders.
The lower bound needs the exact decoded window premises of the application.
