# Invariant-checked Petri integration probe

Run from the repository root, supplying the clean pinned Aeneas checkout:

```sh
python3 proofs/MinervaExtract/probe-petri-lowering.py \
  --aeneas-root "$AENEAS_ROOT" \
  --output /tmp/petri-checked-new
```

Add `--candidate /absolute/path/to/aeneas` to compare a diagnostic executable.
Repeat `--root transition`, `--root prepare`, `--root validation`, `--root commit`,
`--root arc-weights`, `--root assembly`, `--root place-map`,
`--root initial-binding`, `--root coverage`, `--root assembly-rows` or
`--root assembly-kernels`, `--root expression`, `--root expression-lookup` or
`--root expression-parent`, `--root assembly-alignment` or
`--root assembly-event-trace`, `--root assembly-event-loop` or
`--root assembly-event-bounds` or `--root assembly-boundary` to select cases.
The default runs all nineteen.
`assembly-kernels` extracts the four flat slice roots together and additionally
compiles `Minerva.Verification.PetriAssembly` against their fresh generated types.
`assembly-alignment` extracts the same production roots, freshly builds the
canonical net carrier, synchronization and alignment laws, then checks both the
assembly specifications and `Minerva.Verification.PetriAlignment`. This tests the
row interpretation over actual returned mutable slices, with no cached project
proofs. The temporary legacy carrier is compiled under its own module root.
`assembly-event-trace` extracts those same source kernels and also freshly
compiles finite composition, the alignment bridge and `Minerva.Verification.PetriEvent`.
Its nine Lean stages per translator check the finite trace's denotation over
generated calls. It does not select or certify the production `add_event` loop;
the remaining task is to establish that loop's descriptor/selection correspondence
and construct a trace of its actual returned buffers.
`assembly-event-bounds` adds the aggregate admission proof and its four boundary
examples to that fresh source chain. Eleven Lean stages per translator check
that a successful trace exists exactly when both complete sums fit, and that
the bound constructs the compiled net from zeroed rows. This proves totality of
the admitted source-call trace; it does not select the outer descriptor loop.
`assembly-boundary` extracts the same four production kernels and freshly checks
the transition foundations, contextual replacement, dense-layout interpretation,
optional action selection, and `Minerva.Verification.PetriBoundary` with its four
omission examples. Eighteen Lean stages per translator connect returned event-row
families to the shared/private interface and transfer contextual replacement
between independent layouts. Each event can select an action or omit it from
each component's own local alphabet. None contributes no source call; Some
retains its admitted call and actual intermediate buffers. Replacement follows
from equivalence of the original local interfaces before selection.

The production descriptor/selection loop must still construct these witnesses.
An all-None trace has no row calls, but does not establish public event admission:
Rust separately rejects it with `EmptyEvent`. Provider checks, costs, admission
and first-error observations remain outside this adapter. Neither its layout
witness nor its row family is an alternative source executor.
`assembly-event-loop` selects that actual production loop separately. Its first
checked replay is retained in `/Volumes/helio/verifications/petri-event-loop-20260922`:
Charon extracts it, but both pinned and runtime-regions Aeneas stop at the indexed
option match (`assembly.rs:458`, `InterpExpansion.ml:293`). No Lean model is
admitted for this root.

The detached `petri-event-selection-controls-20260922` replay separates this
failure from descriptor traversal. All three recorded profiles reject a direct
indexed option match, with or without a loop; copying the option to a local
before matching passes. The copied read's two exact guarded theorems preserve
both the tag and payload, including the distinction between `None` and `Some(0)`.
A single nested descriptor read also passes, while the descriptor-selection
loop hits a second boundary: pinned/runtime-regions fail `Invariants.ml:910`,
and the older shared-reborrow experiment reaches `InterpAbs.ml:150`.

`petri-descriptor-loop-controls-20260922` removes optional selection completely.
A loop over a slice of borrowed row descriptors still fails: pinned/runtime-regions
at `Invariants.ml:910`, older shared-reborrow at `InterpBorrows.ml:2047`.
A by-value row read and the scalar-slice loop pass. These are separate compiler
repair targets. The controls are not replacement implementations, do not justify
combining candidate toolchains, and do not extend production correspondence.
`expression-parent` freshly compiles its lexical dependency followed by
`Minerva.Verification.PetriParentAdmission`; dependency hashes are recorded and
checked along with source and proof hashes.
The output directory must be new and
outside the source checkout. No pin, retained model or claim ledger is written.

Every Aeneas invocation uses `-checks`, `-sequential`, `-warnings-as-errors` and
`-abort-on-error`. A successful translation must contain the requested function;
the generated types and functions must then compile in Lean with warnings denied.
The preparation case additionally compiles the unchanged
[`Minerva.Verification.PetriPreparation`](../Minerva/Minerva/Verification/PetriPreparation.lean)
against the fresh generated `Kripke` modules. The project's cached proof modules
are removed from the search path, so retained proofs cannot satisfy this check.
The same correspondence module is covered by the normal `Minerva` build and its
seven exact axiom guards are enrolled in `minerva/tests/proof_hygiene.rs`.

`report.json` distinguishes Charon extraction, Aeneas translation and each Lean
compilation. It records commands, return codes, logs, source contents and binary
hashes. Dirty workspace contents are recorded rather than represented by HEAD
alone. Mutation of the selected source/proof or tool binaries during the run
invalidates the report. The candidate's hash identifies an executable; this
probe does not attest its build provenance or adopt it.

Exit 0 means all selected profiles compiled. Exit 1 means at least one root was
blocked; a known translator failure is still a failure, never a passing source
check. Exit 2 means a probe/setup failure. A report always has `assurance: false`.
Read the failing stage's log to distinguish expected limitations from new ones.

## September 22 integration result

At Minerva `cfddd553` with the recorded Petri worktree contents, pinned Aeneas
`daa85d7e` and Charon `340b1af4`, the comparison is:

| Production root | Pinned executable | Shared-reborrow candidate |
| --- | --- | --- |
| `PetriNet::transition` | Missing loan projection, `Invariants.ml:910` | Checked translation and fresh Lean pass |
| `PetriExecution::prepare` | Same missing loan projection | Checked translation, fresh Lean and all seven correspondence guards pass |
| `PetriNet::check` | Unsupported nested borrows | Unsupported nested borrows |
| `ExecutionState::commit_firing` | Checked translation and fresh Lean pass | Checked translation and fresh Lean pass |

Candidate SHA-256:
`004d36a3cf35a2f4d154257a740975ae85ac8432447a574951b093d18a31146d`.
The final local replay is `/tmp/minerva-petri-checked-roots-final-20260922/report.json`,
SHA-256 `94d5a77154a5ffc8125967dccfd1967a3e3c588bed0b72016d8dd2658915c8fb`.
This is the existing isolated shared-reborrow package, not a newly installed
compiler. Its archived review and build evidence live alongside that package.
The production constructor's iterator fails at `InterpBorrows.ml:2009`; the
separate indexed-loop control still fails at `InterpBorrows.ml:2047`. Changing
iterator syntax alone does not resolve constructor admission.

The fresh preparation proof establishes exact equations over the generated
types, including the returned backward function. Its ready/refused laws retain
an explicit `firing.prepare` equation as a premise. Kernel arithmetic,
constructor validation, native ownership, translation adequacy and the complete
Mary/Navier callers require their own evidence. The ordinary extraction pipeline
does not yet enable these invariant checks, and this diagnostic does not change
that pipeline or renew the assurance ledger.

The process-interface roadmap (`docs/petri-process-interfaces.adoc`, archived) explains
how these returned-owner equations constrain a high-level compiler and
contextual replacement proof.

## Production parent admission

`expression-parent` selects `expression::valid_parent`, the production helper
used by scope validation. It admits a parentless root and requires every supplied
parent to precede its scope. This extraction has no external operation templates
and passes invariant-checked translation and fresh Lean compilation with both
the pin and runtime-regions compiler `81ef3220`.

The initial diagnostic bundle
`/Volumes/helio/verifications/petri-parent-admission-20260922` includes
`ParentAdmission.lean` and `check-parent.py`. These equations now live in
`Minerva.Verification.PetriParentAdmission`, and the production helper is selected
by the canonical Kripke extraction recipe. Its source equations characterize
acceptance exactly, establish totality and preservation of the old branch
predicate, bound every accepted parent by the scope and table size, and exclude
parents at the root. `checkedForest` supplies `Process.Lexical.Forest` from finite
parent coordinates, a coordinate-preserving machine encoding, and successful
production predicate calls for every entry. Those are explicit adapter premises;
the full Rust validation loop, duplicate-name checks, and complete resolver are
not certified here. The ordinary integration probe now builds the lexical
dependency and unchanged correspondence file freshly for both generated models.
The normal `Minerva` target and proof-hygiene inventory cover its six theorems;
the forest adapter also has an exact axiom guard. Canonical integration retains
the existing compiler pins and does not extend claims to whole-expression
validation, lookup, or assembly.

## Finite assembly roots

The new `arc-weights` case selects the production `assembly::accumulate` helper.
Explicit checked branches translate with `-checks` and compile freshly in Lean
under both the pinned and candidate executables. The earlier `ok_or(...)?`
form translated but required unmodeled external `Option`/`Try` operations;
no external axiom or hand-written replacement was added to make it pass.

The production assembler separates descriptor traversal from flat slice
operations. Each phase has one loop, and the row kernel uses an explicit
`Result` match instead of an external `map_err` operation. Native tests retain
selection-before-initial-agreement ordering and the first event, component,
place and input/output-side overflow order.

| Production operation | Pinned executable | Shared-reborrow candidate |
| --- | --- | --- |
| `check_place_map` (including prefix membership) | Checked translation and fresh Lean pass | Same |
| `bind_initial` | Checked translation and fresh Lean pass | Same |
| `check_coverage` | Checked translation and fresh Lean pass | Same |
| `add_rows` (including scalar accumulation) | Checked translation and fresh Lean pass | Same |
| Complete `PetriAssembly::assemble` | Missing loan projection, `Invariants.ml:910` | Unsupported nested borrows in `check_events`, `InterpBorrows.ml:2047` |

These phases remove the earlier unsupported outer-loop control flow. They do
not remove the descriptor borrowing limitation. In particular, successful flat
kernel translation does not establish whole-assembler admission or allocation.
The comparison after this refactor is recorded in
`/tmp/minerva-petri-flat-rows-v2-20260922/report.json`; the earlier control-flow
failure is retained in `/tmp/minerva-petri-assembly-lowering-final-20260922`.

The four flat roots are now included in the canonical Kripke extraction recipe.
Regeneration adds only the assembly declarations: all pre-existing generated
types and function bodies are unchanged. No alternate net carrier is introduced.
`Minerva.Verification.PetriAssembly` proves total coverage checking with the
first uncovered index, exact successful arc sums and input-before-output overflow
classification. Place-map validation now has bounded prefix membership, an exact
first-refusal specification, a success equivalence with range and injectivity,
and a finite embedding witness built from successful native validation. All
fifteen public theorems have exact axiom guards and are covered
by the existing Petri hygiene check. The proof uses the actual generated loops
and scalar definitions; it does not introduce an external stub or a shadow Rust
implementation. Initial binding now has a total specification under the checked
map and slice widths. It initializes exactly the processed image, preserves the
complement, and succeeds exactly when every already assigned place agrees with
the incoming value. Refusal identifies the first conflicting coordinate and the
returned partial buffers. Already assigned tokens and flags are preserved even
on refusal. Mapped row accumulation has the corresponding exact-prefix and
preserved-complement specification for both rows. Success is equivalent to all
mapped input and output sums fitting in `u64`; the first overflow preserves both
rows at that coordinate and records the input/output-side priority. These are
conditional kernel specifications over validated maps and matching slice widths.
Descriptor traversal, allocation and the complete constructor remain outside them.

The new assembler has no assurance ledger claim. Existing claims whose whole-file
anchors change are renewed without extending their scope to assembly.

The final fresh replay is
`/tmp/minerva-petri-source-kernels-final-20260922/report.json`, SHA-256
`4e1275bd3cfec37398442b1af53255b9059dcefd09b9af18f51484915aeeeb7b`.
Both profiles compile the combined assembly kernels and all four correspondence
guards with warnings denied. The existing preparation, transition, validation and
commit results remain as recorded above. The report is correctly `blocked`
because the full constructor and other known roots still fail; its successful
kernel cases are reported separately. The canonical Petri/Minerva proof build,
14 assembly tests, 34 no-default-features Petri tests, assembly doctest,
27 hygiene checks, Clippy and 109 ledger checks also pass.

The subsequent place-map proof replay is
`/tmp/minerva-petri-place-map-final-20260922/report.json`, SHA-256
`be8d791421218e481dc3a65140b53e860acee9f875678574c961d9ad4eca4f0b`.
Its combined assembly-kernel case compiles with both translator profiles and all
eight correspondence guards, with warnings denied. The production Rust and
generated models are unchanged from the prior replay. This map embedding is per
component: different components may share a target place. Initial-value agreement
and global coverage are separate obligations, not consequences of injectivity.

The binding and mapped-row proof replay is
`/tmp/minerva-petri-binding-rows-final-20260922/report.json`, SHA-256
`fd56f65a420cd9d6631a0e61c2ffb01b7c36101b8ca92278d78012251960b690`.
Both translator profiles compile the combined flat roots and all fifteen
correspondence guards with warnings denied. Production Rust, the extraction recipe
and retained generated models are unchanged. The verification library and all
27 hygiene tests pass. The four flat operations now have source-model
specifications; this does not close the descriptor, allocation or full-constructor
gaps recorded above.

## Named expression front end

The `expression` and `expression-lookup` roots select the production named
compiler and lexical link lookup. The first replay is
`/tmp/minerva-petri-expression-lowering-20260922/report.json`, SHA-256
`cd9060ef7b3e8bb03a0b17a25bfdc02e6f84d22d8f09e438b3d48f90936eacd6`.
Charon extracts both roots, but invariant-checked Aeneas does not admit either:

| Production operation | Pinned executable | Shared-reborrow candidate |
| --- | --- | --- |
| `PetriExpression::compile` | Returns inside nested loops, `PrePasses.ml:658` | Same |
| `resolve_link` | Missing loan projection, `Invariants.ml:910` | Unsupported nested borrows, `InterpBorrows.ml:2047` |
| Combined flat assembly kernels | Fresh Lean compilation and all fifteen correspondence guards pass | Same |

The compiler's symbolic validation and layout construction need their own
source correspondence. Flattening their control flow alone would not settle
the existing descriptor-borrow and allocation obligations in the assembler.
The named language currently has native regression coverage, including consistent
private renaming and comparison with direct flat assembly; those tests are not
a compiler-preservation theorem or a contextual replacement proof.

Canonical Kripke regeneration after adding the public expression exports changes
only three source-location comments. Every pre-existing generated type and
function term remains identical. Twelve expression tests, fourteen assembly
tests, the shared-permit example, warnings-denied Clippy, 27 hygiene checks and
the 2852-job Petri/Minerva verification build pass. Existing whole-file claim
anchors are renewed without extending their scope to the named compiler or
adopting the diagnostic translator candidate.
