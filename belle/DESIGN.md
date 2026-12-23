# Issy design and progress

## Direction

Issy should let a programmer write Rust and a claim, with the system deriving the
context needed to check that claim. The resulting evidence must identify the
computation, observations, assumptions and remaining trust. Convenient authoring
must not hide the meaning of the theorem.

Two current interfaces pursue this direction. `issy::issy!(...)` admits a bounded
Boolean language through Vav and emits ordinary Rust. Its Isabelle-like syntax is
an opinionated embedded language, with no promise of general Isabelle source
compatibility. `issy::post` carries a property beside an existing Rust function;
the external verification pipeline connects its compiler-derived execution to a
native Isar proof. Compiling an annotation alone does not prove it.

Belle owns the bounded annotation frontend and explicit evidence interfaces. Its
implication kernel remains separate from program parsing and elaboration. The
macro crate delegates to `belle::frontend`; neither macro expansion nor the kernel
has an external prover capability. Compiler-linked verification uses the existing
Charon/Aeneas path rather than reconstructing Rust semantics from source tokens.

## Current annotation boundary

Vav owns shared signature admission, declaration-ordered parameter views, raw-name
removal and Unicode NFC binder identity. Belle adds each observation profile's
types, return carrier and cell policy through its single `Target` reader.
It bounds identifier spellings to 64 UTF-8 bytes, including `r#`, before binder
normalization; closure-predicate references allow 66 bytes. Bare primitive paths
remain subject to compiler type checking. Shared shape admission does not resolve
user types or supply a behavioral proposition.

The post frontend separates the bounded function signature and closure-predicate
syntax from retained function attributes and body tokens. Inner attributes stay
first, and the generated predicate has its own lexical block. Every body keeps
the block that prevents local items from shadowing the predicate's types, which
are copied from the signature; the predicate writes no `::core` path, names `Ok`
and `Err` through the signature's `Result` path and returns the bare `bool`.
A second postcondition attribute is refused. Inline Isar uses a 16 KiB decoded
source bound, including raw strings and escapes. Closure postconditions retain
recursive depth 0 through 32: 33 levels including the root. Vav's Boolean
expression `Depth` still admits 32 levels; that consumer contract is separate.
One-cell, two-cell and named/`Option<u32>` observation profiles keep their existing
type, lifetime and extraction boundaries.

`Statement_Source.ML` obtains the proposition and position from Isabelle's native
statement tokens, verifies agreement with the retained decoded declaration, and
refuses decoded YXML before exposing native inner syntax. `Syntax.read_prop`
elaborates that positioned source; `Source_Positions.ML` records diagnostics from
proposition elaboration and native proof checking. Validated compiler provenance
projects those locations back through Rust string decoding. Positions improve
reporting; the kernel still checks typing and truth.

The scalar observation language adds Boolean negation and six U32 comparisons.
The canonical schema is selected independently of cell count: operator-free
artifacts retain schema1 bytes, while operator-bearing artifacts use schema2.
Value tags 32 and 33 encode negation and comparison. The existing result-alternative
tag 24, two-cell observation tag 30 and two-cell claim-header tag 32 retain their
roles. Typed Lean interpretation uses actual `Bool.not` and Aeneas U32 primitives;
HOL uses Boolean negation and `32 word` order. Their local comparison refinements
relate operands to `U32.val` and `unat` wire atoms.

The single generic Lean evaluator family now requires decidable equality, `<` and
`<=` capabilities for its abstract word carrier; the HOL family requires `linorder`.
The exact twelve affected Lean declarations and five capabilities are listed in
[the owning proof guide](../proofs/Issy/README.md#bounded-scalar-operators).
The existing 72 theorem statements and exact guards are preserved; the two new
comparison refinement theorems each have exactly `[propext]`. These local laws
and bounded controls do not establish compiler/provider authenticity or a general
Lean/HOL semantic bridge.

## Design philosophy

### Derive context without inventing assumptions

A proof context is a typed interface to a particular computation. Include the
entry values, admitted state, return carrier, type instantiations and callee
contracts needed to interpret a claim. Retain source locations and readable names
for explanation, while compiler identities and scoped positions determine what
each reference denotes. Collecting every lexical binding would not establish
which bindings matter or what may be assumed about them.

Metadata describes structure. A resolved type or captured field does not establish
a behavioral invariant, ownership authority or a proposition about its value.
Decoded metadata, admitted interpretations, proof obligations and checked evidence
must remain distinct. Rust continues to own name resolution, type checking,
ownership and lifetimes; the proof context needs an explicit semantic account of
the facts it uses from that boundary.

### Generate plumbing that Rust can check

Static metaprogramming should produce ordinary typed Rust and precise obligations.
It can make state carriers, argument wiring and proof interfaces convenient
without asking authors to assemble witnesses or translation records. Generated
code must preserve the intended evaluation order, borrowing, capture modes and
drop behavior. Moving a body into a generated closure is a semantic change unless
that preservation is justified.

The current token macro preserves hygienic occurrences and lets Rust check their
types. Richer surrounding context comes from compiler extraction. A future syntax
extension must explain which of these boundaries supplies its information; macro
convenience is not a substitute for resolved compiler evidence.

Keep the compiler's concrete closure or future type when ordinary ownership and
generics already express the required interface. A generated wrapper can require
a call trait and expose a borrowed lifetime without reconstructing its captures.
Descriptive capture metadata does not authorize changing retention, destruction,
auto traits or the authority of a borrowed view. Reconstruct an environment only
for an admitted transformation with a checked relation to its source behavior.

### Separate execution generation from verification

The observational annotation leaves ordinary execution unchanged. A future
specialized implementation would be a separately selected candidate behind an
independently compilable typed interface. Freeze the source and its admitted
context, generate once, then compile and extract the actual emitted Rust. Check
both the source/candidate relation and that adding the candidate did not change
the source's resolved context. A context change rejects the transaction; it does
not start an unbounded regeneration loop.

Keep preservation evidence, user-property evidence and implementation selection
distinct. Retaining the original implementation after a failed optimization does
not establish its requested property. Matching hashes establish freshness within
the recorded provenance, not semantic equivalence between different extractions.
The normal verifier is not an alternative Rust implementation generator. A bounded
regression now experiments with emitting a fused scalar caller from its checked
summary. It extracts the actual emitted Rust, proves execution equality using the
source's helper equations, and compares the original root before and after adding
the candidate. This checks the proposed staging boundary without introducing
implementation selection, a general specialization API or a performance claim.

Specialization stops at an opaque operation, unsupported ownership behavior or an
explicit resource budget. A checked contract can justify a call without exposing
its implementation. Dynamic selection can remain an ordinary branch or borrowed
capability; an arena, scheduler or shared owner needs its own domain requirement.
Record build/proof costs separately from runtime costs. No added proof machinery
does not imply allocation freedom for callbacks or a measured machine-code gain.

### Keep runtime ownership explicit

A runtime extension should preserve ordinary ownership around the dynamic
boundary. Fixed resources can remain fields accessed through borrowed views.
When an owner may disappear before queued work, a shared router can retain inert
identities and scalar events while a typed owner retains state and captures.
Dispatch then requires validation and an actual borrow of the matching owner.
A key alone supplies neither that borrow nor authority to release a resource.

Domain membership, current identity and access permission are separate facts.
A fresh invariant brand can constrain domains; deletion still requires a liveness
rule. Validate an identity when entering a borrow, then use direct references
through that stable interval. A later turn must validate again. Identity exhaustion
must prevent reuse, rather than saturating a counter and issuing its last value
repeatedly. A queue that requires its live head's owner can block if the controller
cannot supply that owner; this is an explicit scheduling tradeoff.

Closing admission, ending active access, detaching captures, releasing external
resources and reclaiming storage have distinct contracts. A retirement value may
omit the callback type after detachment, allowing its captures to end while
unrelated release obligations remain pending. Refusals retain the inputs or
remaining obligations specified by their contract. Cleanup needs reserved
capacity, and an uncertain external effect is not permission for a blind retry.
Memory safety must survive forgotten values; eventual cleanup needs stronger
control-flow and environmental assumptions.

These are constraints on a proposed extension, not capabilities of the current
scalar verifier. Equal returns and final cells do not establish equal retention,
event order or release behavior. A lifecycle profile needs explicit transitions,
footprints and observations linked to actual Rust primitives through the existing
compiler path. The bounded candidate in `proofs/Issy/lifecycle` now exercises a
captured local reused after detachment while a stale notification and unresolved
retirement remain. Its slot and queue transitions use actual Charon/Aeneas enum
and scalar types. Extracted enqueue, poll and take callers apply dispatch
contracts with the dispatch body closed; further proofs compose their queue
equations. Native compiler checks cover capture ownership separately from those
Lean contracts. A separate extraction contact now reaches the native borrowed
retirement adapter through guarded marker preparation and borrow specialization.
The complete branded controller still has a separate native boundary.
This is not a refinement proof of the complete runtime, nor admission
of lifecycle properties into the Isar frontend. Establish that connection before
adopting a general router or generating closure environments.

The candidate's callback capability now has an ordinary Rust trait boundary.
Its generated Aeneas type accounts for mutable callback and owner state, and the
delivery proof composes the callback postcondition with queue consumption. A
concrete recording handler and its Rust caller reuse those equations with helper
bodies closed. Closures remain accepted through a native blanket implementation;
that adapter and borrowed captures retain a separate compiler/test boundary because
the pinned builtin callable model does not admit their mutable-borrow results.
This adds neither a handwritten callback carrier nor an external-effect theorem.

Release now consumes its capability and returns unfinished ownership explicitly.
Retry returns a capability; uncertainty returns a private quarantine wrapper with
no retry operation. Sequential release retains only the unfinished step after its
predecessor completes. The actual Rust finish operation checks the retirement
reservation before attempting release, then applies the existing reclamation
contract only on completion. Lean checks these owned-result transitions and their
composition over Aeneas-generated types. Rust still enforces quarantine privacy
and native domain association: the backend reduces the quarantine newtype to its
payload. External completion, destructor effects and reconciliation require the
specific resource's interpretation; the generic release result cannot supply it.
The consuming trait does not establish unique external authority. Implementers
must provide uniqueness or model shared/repeated release; quarantine blocks only
access through its returned wrapper, without revoking independently held aliases.

A concrete borrowed `CellLease` now gives completion a modeled meaning: clear
its `u32` cell. A deferred first attempt preserves the cell and readies the next
attempt. Its generated method returns an outcome and a backward function; that
function carries subsequent writes through the returned lease back to the original
borrow. Lean proves the retrying caller and retained-write caller from these
equations with the constructor and release bodies closed. This is a cell-value
interpretation, not an external-resource completion theorem.

The concrete path does not establish generic borrowed-trait admission. Native
retirement accepts this lease, but the pinned generated `Release` interface omits
the backward function required by its borrowed implementation. A maintained
unsupported-lowering control compiles the actual Rust and generated types, then
requires the specific Lean function-type rejection. No borrow result is erased
and no generated implementation is repaired to fit the interface.

The separate `ReleaseResource<R>` experiment makes the resource argument explicit.
A private `Borrowed<'a, R, X>` owner retains the actual `&mut R` and capability
between attempts. Its inherent release method reconstructs that owner on retry
and uncertainty; it does not implement the unsupported generic `Release` interface.
The generated resource trait returns the outcome and updated resource, while the
owner method retains Aeneas's backward function. Eleven `LifecycleResource`
contracts cover the three outcomes, backend failure/divergence, postcondition
composition, and a retrying scalar caller with helper bodies closed. Its equality
to the concrete lease is an observation equation, not ownership equivalence.

Construction fixes the borrowed resource for later attempts, but a capability's
authority over that particular resource remains a caller/implementation contract.
The generic theorem takes the provider's postcondition as a premise. Native tests
cover retained captures, writes through the same cell and compiler rejection of
conflicting access, retargeting, wrong resource types and quarantined retry.
A live uncertain owner retains its borrow; dropping it ends that borrow without
establishing release completion. This experiment provides neither a general
borrow-containing trait instantiation nor external-resource safety or full native
refinement. Those require their own admitted contracts and correspondence.

Borrowed retirement now composes the resource equations with reservation checking
and reclamation. Both release paths call one reservation predicate and the existing
reclaim primitive. `LifecycleRetirement` proves the returned state, slot and borrow
restoration for refusal, retry, uncertainty and completion, and propagates backend
failure separately. Its concrete Rust caller retries once and proves the final
cell and slot symbolically from those helper equations. Native
`Retiring<Borrowed<...>>::try_finish_resource` invokes this operation and shares
result reconstruction with the owned-capability adapter. Compiler controls retain
the brand and outstanding borrow through the native wrapper; regressions exercise
capture detachment, partial writes under panic, uncertainty and subsequent slot
reuse. The native branded controller still needs its own refinement connection.

Sequential explicit-resource release now reuses the existing `Then` stages.
Completion threads the first provider's updated resource into the second;
retry or uncertainty retains only the unfinished capabilities and their resulting
state. Sixteen generated-model equations cover this policy and compose it through
borrowed retirement with helper bodies closed. Native tests distinguish the
providers' writes, retention, drops and retry counts, including partial writes
before a second-stage panic. Both traits can apply to `Then`, so callers importing
both qualify direct calls with `Release` or `ReleaseResource`. The borrowed-owner
and retirement methods keep their existing signatures. This does not enlarge the
admitted generic borrow shape or establish a native-controller refinement theorem.

The sequence interface also derives Aeneas postcondition rules for arbitrary
provider guarantees. A caller interested only in a resource predicate can compose
the first provider's guarantee with the second provider's preservation rule,
without restating exact result values. A borrowed retirement caller carries that
predicate through the existing restoration equation. These proofs consume the
stage and retirement contracts with bodies closed, using the same result carrier
and constructive consequence rule. They strengthen the internal reusable contract
interface; lifecycle Isar admission and native correspondence remain separate.
The concrete readiness pair instantiates it with the predicate that the cell is
zero, leaving the second stage free to complete or retry. Its caller proof uses
the derived state interface and provider contracts, without an exact pair result.
The predicate concerns the observed result. Callers that subsequently mutate a
returned owner must also compose its exact restoration and continuation contracts.

The aggregate-field experiment checks that composition against actual extraction.
Its caller retains the left-field borrow through retry, updates the sibling and
the retained field, then completes retirement. The symbolic equation restores
both latest values; mismatch preserves both original values. Caller proofs keep
the provider, owner and retirement bodies closed. Source mutations distinguish
wrong association, stale restoration and skipped attempts. The caller lives
inside the wrapper's module tree and introduces no public mutation API or runtime
identity field. This is one admitted static-field shape, not a general ownership
correspondence or lifecycle property-language extension.

The actual branded `try_finish_resource` adapter now has ten generated-model
contracts. Charon's partial mutable-borrow specialization gives the shared
`finish_result` helper its required backward result without changing Rust source.
Full specialization and a combined capture encounter other pinned backend
failures, so the adapter uses a separate capture. Every shared generated
declaration must agree exactly, excluding source comments, before its existing
type and function are reused. Caller laws keep result reconstruction and borrowed
retirement closed, preserving the queue, reservation, retained resource and future
write restoration. Backend failure and divergence remain separate outcomes.

The branded retry caller now composes two adapter calls around a write through
`resource_mut`. The accessor lends a reference tied to the receiver borrow,
preserves the original resource association and capability in native Rust, and
leaves state and incarnation unchanged. Its generated contract includes both
restoration functions. Ten caller equations reuse the adapter and accessor
contracts with both bodies closed. A second attempt observes the intervening
write and carries its own post-state into future restoration. `replace_resource`
remains available when the caller needs the previous value. Both operations
require semantic updates to satisfy the provider's resource contract; neither
is exposed through the private uncertainty wrapper.

The lifecycle extraction uses a separate reviewed compiler commit that omits
only unused backward calls whose callees cannot fail or diverge. Its reproducible
source bundle leaves other extraction pins and the shared Lean backend unchanged.
The native accessor adds no allocation or runtime proof metadata. The closure
updater still encounters a specialized trait-naming failure; arbitrary nested
reborrows and native resource/context correspondence remain separate obligations.

The original accessor bodies now enter a typed Horatio context before extraction.
It preserves the resolved reference projections, helper instantiation, two-phase
receiver borrow, returned-reference reborrows and unwind cleanup. Method and field
identities remain attached to the input artifact, including its source and target.
The checker compares both method contexts before and after marker preparation.
An emitted reference-origin projection now has a symbolic Lean interpretation.
Given the initial association of the owner's resource field with a location, both
accessor bodies return that location. The outer proof applies the inner origin
theorem with its body closed. Clearing intermediate locals preserves the returned
child's origin. An abstract write observation combines that result with the
generated accessor equation, preserving the owner, state, capability and every
other location key in its store, independently of whether two cells contain equal values.

This is a normal reference-flow result. The projection preserves borrow kinds and
cleanup syntax but does not prove reservation activation, legal access, native loan
restoration or exceptional behavior. The LLBC projection adapter remains trusted,
as does the connection from native execution to this restricted interpretation.
Applying the abstract update to a native write requires a separate permission and
store relation, including the treatment of aliases and overlapping places.
The next relation must bind valid restoration to the actual loan and call frame;
an equal result or even the correct location alone does not establish that authority.

Horatio checks the original invariant region and private marker fields, admits
only shared-unit function types used as `PhantomData` arguments, and prepares
their LLBC arguments as unit. The native Rust marker stays unchanged. The original
LLBC, prepared LLBC, precise-drop capture and generated files remain in the report.
This preparation is an explicit trusted translation step, not a proved IR
transformation. Unlike a type-parameter brand, the lifetime supplies no nominal
Lean index after extraction. Freely constructible Lean values therefore confer
no native owner authority. Native/model reachability, panic histories and the
resource provider's external interpretation remain separate obligations.

### Treat a function contract as a reusable interface

Proofs should follow the computation's structure and compose at function
boundaries. For the current total single-cell fragment, an exact summary has the
shape `F : S × A → Result(B, E) × S`. For conditional replacement:

```text
F(x, v, true)  = (Ok(x), v)
F(x, v, false) = (Err(x), x)
```

A caller applies the checked callee equation with the implementation closed. Both
return alternatives carry the state actually produced. If a second call refuses,
the first call's mutation remains unless rollback is part of the implementation
and its contract. Backend execution failure is outside these successful
observations; it cannot be encoded as an ordinary Rust refusal to obtain a proof.

The symbolic Lean call interface separates a fixed inventory from its callable
environment. Each call reference fixes a unique nominal ID, argument context,
result type and call kind. The execution equation checks the chosen callees;
same-signature functions remain distinct. A portable contract must retain this
association when encoding helper tables and bodies. Serializing an ID alone
cannot establish the meaning of the function it names.

Quotation is another checked obligation. Lean now proves that the typed symbolic
program and its first-order form agree, including numeric slot lookup, helper
selection and state on refusal. Generated quotation modules check this relation
for every helper and root against the existing typed expressions. Their raw word
values still denote Aeneas U32. The canonical encoding uses these checked
quotations. Quotation does not equate Lean with HOL or replace the original
property with a quoted claim. Later interpretation steps must preserve those anchors.

The complete Lean contract now stores each helper definition once, with its
identity, argument types and scalar or cell result kind. A body sees only earlier
definitions. Checked projections connect that table to each body's existing call
interface; the root theorem connects the interpreted table to generated execution.
This closes the local association between helper names and bodies. A canonical
artifact now records that complete table and its selected root. Each prover checks
its local quotation against those bytes, using a bounded encoding with proved
injectivity. The actual Lean/HOL semantic correspondence and the source property
still need their own evidence.

Exact summaries suit this fragment. Larger interfaces may need abstract or
relational contracts, with explicit preconditions and framing obligations. That
extension must preserve the separation between establishing a contract and using
it. Named summaries and shared definitions are part of the design, with artifact
size and checking cost measured as callers grow.

The generated execution equations also supply Aeneas `WP.spec` interfaces for
every admitted helper and root. This reuses the backend's result carrier and
postcondition semantics. Callers consume the checked specifications; consequence
can derive a narrower property of the observation, and Aeneas's bind rule composes
executions. Both backend failure and divergence remain excluded. A property that
describes only part of an outcome does not require divergence-permitting `WP.dspec`.
Rust `Err` remains an ordinary observed value inside backend success.

Proof dependencies are part of this interface. The pinned Aeneas conversion and
consequence lemmas exceed the Boolean axiom policy. Four constructive bridge
lemmas prove conversion in both directions, consequence and observation projection over the same `WP.spec`,
without axioms or a second postcondition semantics. Generated specifications have
their own mandatory audits, and their equation projections are consumed by callers
and the final property proof. This establishes a Lean interface for partial
guarantees; interpreting a broader native Isar predicate still needs its own anchor
and translation evidence.

Contract consumption must also demonstrate independence from omitted information.
The replacement caller now has an abstract Lean proof that uses only two state
guarantees: an enabled call stores the requested value, and a disabled call
preserves the incoming cell. Neither guarantee constrains the Rust result. If
the first call returns early, its state already satisfies the caller's property;
otherwise the second call preserves that state. The extracted Bool and U32 callers
instantiate this proof using generated final-state contracts, with callee
implementations and exact summary bodies closed. Alternative helpers with arbitrary
return values satisfy the same contracts. This checks a weaker interface's
sufficiency. Importing user-authored helper contracts remains a separate design
boundary.

The cross-extraction regression checks a narrower reuse mechanism directly. A
standalone provider and a caller are extracted independently. Aeneas's namespace
option keeps their declarations distinct without rewriting generated Lean text.
An axiom-free equality links the caller's instantiated callee execution to the
provider execution; only then is the provider's state specification transported.
The caller uses that specification with both callee bodies closed and without
importing its own helper summaries. Numeric IDs are intentionally different.
This is a checked semantic link for the maintained fixtures, not general identity
discovery, a package importer or an optimization of the extraction pipeline.

Each admitted mutable helper and symbolic root now receives a scalar final-state
summary. Projection preserves named calls, argument order and both Rust-result
continuations, since returned values can still control subsequent state changes.
Lean checks the projected expression against the full summary, derives its
`WP.spec` contract, and checks the corresponding execution projection. All three
theorems require axiom audits before publication. Pure helpers retain their scalar
exact interface. This derived interface removes handwritten state-contract providers
without introducing a new property grammar, wire representation or runtime carrier.

Guarded properties that mention only final state automatically consume the root's
state contract. The Lean transport requires the property to hold for every Rust
result at the established cell value. A predicate with any returned-result clause
keeps the exact-summary interface, including clauses under false guards. The whole
predicate is validated before selecting an interface. Selection introduces no
logical assumption: an unjustified return guarantee cannot satisfy the universal
obligation. Internal return-dependent branches remain part of the state summary.

### Share structure, preserve the context of its meaning

Repeated types should share declaration structure with explicit instantiations.
An interpretation still depends on its use context: substitutions, binders,
relevant obligations and the admitted semantic profile. Reusing a declaration
does not discharge a new obligation. Any cache of semantic results must account
for every dependency of the judgment it reuses.

The owned scalar-record fragment now has Lean laws for binder scope and type
substitution. Each verification run also checks the field carriers against the
actual Aeneas record types, including constructor order and value round trips.
These checks validate the proposed interpretation; decoding compiler metadata
remains an explicit adapter obligation. The worklist specification distinguishes
scheduled checks from completed evidence: only successful exhaustion validates
every reachable obligation. It is not yet a refinement proof of the Rust walker.

Bounds belong at these boundaries: source and graph size, nesting, traversal and
generated output. Refusals should identify the unsupported construct or exhausted
budget. A supported alternative verification profile must remain visible; failed
verification must never become success through an implicit fallback.

### Make trust inspectable and reduce it with evidence

Lean checks the symbolic execution candidate against the generated Rust model.
Isabelle checks both its local symbolic interpretation and the user's property.
Local HOL replay rejects disagreement between a reified symbolic program and the
constructed observation term. The canonical artifact also rejects a coherent
serializer change that would otherwise alter both HOL terms together while
leaving the Lean execution fixed. Both local quotations must encode to the same
selected bytes. This fixes their syntactic subject; it does not establish the
cross-logic meaning of words, evaluation or the property. File loading, theorem
selection, artifact provenance and compiler adequacy remain explicit boundaries.

The property needs an equally precise subject. A proof about the right computation
can still establish the wrong claim. Native Isar annotations have a Rust-side
predicate placeholder of `True`, which cannot independently anchor the Isar
proposition. The opt-in `--lean-property` experiment instead fixes the actual
parsed HOL proposition before running the user's proof. It admits an exact
result/state equation whose right side uses entry values, scalar literals and
conditionals. Authors can write the pair equation or its two complete projections
in either conjunct order. HOL proves the original projected conjunction equivalent
to the pair equation, preserving both observations and the original claim.
This is presentation normalization, not admission of partial contracts.
HOL checks that proposition against its quotation and canonical
bytes; Lean checks the reconstructed observation against the same bytes and
proves the execution equation using existing named helper equations.

The final Lean theorem uses the generated Aeneas function and does not assume the
truth of an imported HOL theorem. Its interpretation as the source Isar claim
still relies on primitive cross-realization, annotation elaboration and provenance.
Three independently audited Lean stages cover encoding, quotation and execution.
Checker-owned type obligations connect those declarations to the decoded artifact
bytes, typed property expression and actual generated execution. The final obligation
interprets that expression directly, so an unrelated theorem or weakened convenience
wrapper cannot satisfy the advertised interface. Guard sources are compiled before
publication and retained with the evidence. A shared guard imports the canonical
semantic libraries, all three stages and the generated function module, preventing disconnected same-named definitions
from changing the claim between checks. State guards likewise import the original
function and full summary independently of the proposed state module.
Requested reconstruction refuses unsupported properties or missing evidence;
the default native Isar path retains its broader property language. This pilot
measures coverage and checking cost before choosing a general property interface
or an arbitrary proof importer.

Guarded reconstruction extends that same boundary to selected partial guarantees:
state and result equalities, conjunction, and implication from entry Boolean
guards. Its typed predicate refers to the existing Aeneas observation. Lean proves
the predicate on the named summary and applies the root's `WP.spec` interface;
it does not assume the truth of an imported HOL theorem. Both kernels check the
predicate's local quotation and canonical encoding, including ordered input and
payload types. The original HOL proposition remains separately anchored.

Exact and guarded quotations share their Boolean expression reader. Negation and
conjunction become existing conditional nodes, with HOL normalization theorems
anchoring their meaning. This permits a caller to state a compact conjunction of
policies without adding a wire constructor or a second Boolean semantics. The
composed update example derives summaries for two `issy!` policy expressions inside
mutable helpers, then applies those checked equations to establish rollback in the
caller. The programmer supplies one final contract, not the intermediate proof graph.

The rollback consumer additionally isolates the relations that make refusal safe.
On success, staging returns the original state as its checkpoint; on refusal, it
preserves that state. Finishing restores its supplied checkpoint on refusal. These
contracts leave the staged state and successful final outcome unconstrained. A
generic Lean proof composes them through Aeneas `WP.spec_bind`, and a checked call
shape connects that proof to the extracted Rust caller with helper bodies closed.
Counterexamples distinguish a wrong checkpoint, an early write on refusal, and
a missing late restoration. This establishes which information the caller needs;
it does not give artifact-local helper IDs meaning across independent extractions.

Exact and guarded reconstruction are explicit profiles. A partial output guarantee
does not weaken the backend-success requirement, grant rollback semantics, or
permit unchecked context references in an inactive branch. Existing source,
traversal, artifact and prover bounds remain in force. This profile is not a
general precondition, heap-framing or relational-contract language. Those require
their own semantic interfaces rather than additional annotation syntax alone.

Candidate generation and orchestration may use ordinary host tools. Their output
is evidence only to the extent established by the checks that consume it. Source
digests bind artifacts to inputs; they do not prove semantic correctness. Negative
controls must challenge return values, state updates, branches, call wiring and
the interpretation boundary, including claims whose user-level property is
trivially true.

### Keep runtime costs and authority explicit

Target usability under `no_std` is compatible with a host compiler and external
provers. Belle currently requires `alloc`; it is not an allocator-free kernel.
The current Boolean emission adds no runtime interpreter or proof object, and
`post` is observational. Future declarations may deliberately generate runtime
checks or refined interfaces, but their behavior, failure semantics and cost must
be explicit and covered by the claimed contract.

A theorem value does not itself grant permission to execute a program, access a
resource or invoke a prover. Richer ownership and resource judgments, including
eventual dCBPV integration, need their own interpretation and correspondence
results. An ambitious interface should make these obligations manageable without
making broader claims than its semantics supports.

The development criterion is a useful claim about real Rust, a checked connection
to its execution, reuse by a caller, and refusal of incorrect claims. Reuse existing
semantic representations where their meanings fit. Introduce a new representation
only when its interpretation and evidence boundary are clear.

## Language and evidence boundaries

The [Isabelle/Pure implementation manual](https://isabelle.in.tum.de/website-Isabelle2025/dist/library/Doc/Implementation/Logic.html)
distinguishes term functions, universal quantification, and implication.
Issy's first fragment selects implication between named propositions. HOL
Boolean implication, meta-implication, and Vav computation arrows must remain
distinct when later syntax introduces them.

The embedded language boundary is Rust token admission, Issy syntax, elaboration
into Vav-owned judgments, and separately checked evidence. Any future file input
should share that frontend and preserve source spans. Macro expansion must not
run a prover, read theory files, or execute a Vav program.
Any external checker requires a separate explicit capability and exact
subject/certificate relation.

The `belle::frontend` module admits the embedded token language and the separate
postcondition envelope. Admitting an Isar statement's envelope leaves inner
typing and proof validity to the external checker; it does not construct a
`belle::Theorem`.

## Elaboration and execution

Declarations may refine a Rust interface and generate executable support for an
invariant. Erasure is a property of a particular construct, not a requirement for
Issy as a whole. A generated boundary check must expose refusal and final state;
its proof must concern the elaborated execution. Static proof content can erase
without erasing values or discriminants needed at runtime. Behavior preservation
under a precondition, checked refusal, and deliberate interface restriction are
separate contracts. Additional runtime cost must be stated and measured.

The current `post` attribute only specifies observations of an existing function.
It does not generate a refinement wrapper or establish its predicate by itself.
The user-facing macro crate is `issy`; ordinary frontend logic lives in
`belle::frontend`. The dependency is one-way from `issy` to `belle`.

## Invariants

- Admitted formulas are immutable and bounded. A source spelling is never proof.
- A theorem retains its conclusion and every undischarged assumption. Only
  assumption, introduction, and elimination can construct it.
- Premise matching is structural, not Boolean equivalence or normalization
  supplied by a caller. Deduplication contracts reusable hypotheses only.
- A runtime theorem grants no resource ownership, support, or execution authority.
- Rust admission, Lean interpretation, and future Vav elaboration have separate
  correctness obligations. The first does not imply either of the others.

Vav currently has bounded Boolean, record, vector, telescope, and owned
sequencing fragments. None is a proposition kernel. Issy's initial formula
carrier therefore owns just atoms and implication; it cannot admit the other
constructors in Intuit's larger formula language. Its data-bearing Lean
derivations also differ from Intuit's Prop-valued derivability. The explicit
embedding reuses Intuit's soundness without widening Issy's grammar.
This kernel is a provisional logical foundation, not a second owner of Vav
conversion or an alternative Vav runtime.

`Minerva.Issy` is a new semantic project area in the existing unified Lake
package. It uses the pinned toolchain and import audit; it introduces no nested
package or dependency version. New definitions use `Minerva.Issy`, while the
cross-logic interpretation belongs to `Minerva.Integration`.

## First slice, 2026-09-14

Implemented bounded formula parsing and construction; opaque sequents with
typed inference refusals; property tests for parsing, canonical round trips,
and generated inference traces; named grammar, exact-limit, context-retention,
and refusal regressions. The Rust crate has no production dependency or
changes to existing Vav APIs. The Cargo lockfile adds only the local package.

Lean now supplies intrinsic derivations, structural substitution and identity,
weakening, formula discharge, context merging, and constructive Type-valued
interpretation. The interpretation preserves data-bearing atomic witnesses;
its identity law checks the actual returned witness. The integration module
embeds the derivations into existing intuitionistic deduction and inherits
Kripke soundness. These are semantic proofs, not Rust extraction proofs.

Verification passes Issy and Vav all-feature tests and Clippy, Issy rustdoc with
warnings denied, formatting, diff hygiene, and 18 local Markdown link checks.
The semantic import audit, 466-job axiom-provider audit, 828-job focused Lean
build, and 1,115-job public `Minerva` build pass. Ten exact guards cover the
new proof declarations and exclude `sorryAx`.

The first Helen run passed workspace formatting and Clippy, then stopped at
four stale manifest/lockfile anchors in the existing snapshot-reader and
prefix-selector proof-ledger claims. Its reviewer did not start. Comparison
against the base confirms every existing manifest field and locked package is
unchanged; only workspace membership and the local Issy entry were added.
The sanctioned renewal tools appended reviews 2983 and 2984, updated the
2,985-row history commitment, and regenerated its consistency proof against
the unchanged 323-row checkpoint. All 52 active ledger tests now pass; five
maintenance tools remain ignored by default. Historical evidence is retained
without promotion. No dependency version, prior review, or claim meaning changed.

The review boundary is
`helen elenchus "feat(issy): establish an implicational foundation for Vav"`.
Helen passed full-workspace formatting, Clippy, all-feature tests, and read-only
review after the renewal. The reviewer found no actionable defects and confirmed
the documented distinction between Lean semantics and the trusted Rust kernel.
Its automatic risk flags include the new crate, manifests, lockfile, public API,
and security-sensitive path; human risk acceptance is required before commit.
That reviewed candidate had no unresolved findings. The following continuation
supersedes it and requires a fresh review; the earlier risk token cannot approve
the enlarged diff.

## Data identity and extraction continuation, 2026-09-14

A hypothesis is now a typed position in a context, not a proof of list membership.
This intentionally changes the new Lean API: `Derivation.hypothesis` takes a
`Variable`, renaming takes an explicit position map, and environments return
witnesses by position. Equal formulas may hold different values. Introduction
extends the environment without capturing an earlier equal-typed hypothesis.
Formula-based discharge remains a separate, explicit contraction operation.
The Intuit embedding alone erases positions to logical membership.

Capture-avoiding derivation substitution now has a Type-valued interpretation
law. Renaming, substitution, and beta instantiation preserve the actual returned
witness. Named regressions distinguish witnesses 7 and 9 under equal formulas
and show that introducing or substituting a binder preserves the outer witness.
The semantic interpreter needs neither decidable atom equality nor choice.

The new [Issy extraction contact](../proofs/Issy/README.md) uses the repository's
pinned Charon/Aeneas pair and directly includes the production Rust modules.
Its six selected roots cover implication, assumption, introduction, elimination,
and the two theorem observations. The normal command checks byte identity of
generated definitions and external signatures; `--write` adopts an intentional
change. No inference operation is supplied by a handwritten extraction shim.

Aeneas required explicit recursive copying/equality, indexed context walks,
owned formula application, error matches, and a direct depth comparison. Those
refactorings preserve Rust public signatures, grammar, limits, context ordering,
and refusal precedence. A successful premise match clones the bounded consequent
before checking the context union; allocation availability remains outside the
functional contract. Formula matching owns its private two-case refusal type;
the kernel maps it to the existing public rule errors.

The extracted model proves exact formula copy/equality, the semantic shape of
successful implication construction, both formula-application refusals and its
exact successful consequent, and the actual singleton sequent returned by
assumption. Certified application carries the supplied derivations in `Type`,
uses the actual return equality, and erases to the original two-layer result.
Its interpretation agrees with application and capture-avoiding substitution.
No existential proof is chosen to fabricate a computational witness.

The only added primitive operation models are string clone and equality.
Their native `alloc` correspondence, allocation availability, and translator
adequacy remain assumptions. Charon's unused `MaybeUninit` template has no
modeled carrier; regeneration fails if the generated operations start using it.
Generated templates are signature snapshots and are never imported as proofs.
Exact axiom guards exclude `sorryAx` from the new correspondence declarations,
including when Aeneas's umbrella reports unrelated existing admitted lemmas.

This is not whole-kernel correspondence. Rust `Theorem` still erases derivation
traces and contracts equal hypotheses. The certified formula application takes
semantic derivations supplied by its caller; it does not recover them from an
arbitrary Rust theorem. Introduction and full context union are extracted but
their preservation and totality proofs remain the next assurance slice. Parser
correctness and the canonical resource-measure invariant also remain separate.

The focused Issy/Vav all-feature tests, Clippy with warnings denied, Issy
rustdoc, workspace formatting, and byte-identical pinned regeneration pass.
The extraction/correspondence build passes 1,712 jobs. Nineteen exact guards
cover its new model and correspondence declarations; 21 semantic guards and
the separate Intuit embedding retain their own boundaries. The new coverage
sentry passes with all 21 proof-hygiene checks.

The additive Lake target required 16 existing anchor renewals, 2985-3000. The
new guard-coverage test required another 25, 3001-3025. Sanctioned tools generated
the rows, the 3,026-row history commitment, and its consistency proof against
the unchanged 323-row checkpoint. Existing contracts and evidence scopes are
retained without promotion. All 52 active ledger tests pass; five maintenance
tools remain ignored by default. The semantic import audit, 466-job axiom-provider
audit, and 1,954-job combined public `Minerva` and Issy correspondence build pass.

Helen first refused trailing blank lines in Aeneas's signature templates before
review began. The extraction script now normalizes those trailing blank lines,
and regeneration remains byte-identical. Helen then passed full-workspace
formatting, Clippy, all-feature tests, and read-only review with no actionable
findings. The reviewer confirmed the documented assurance limits and preserved
ledger history. That run paused for human risk acceptance of the crate,
manifests/lockfile, public API, and security-path changes.
The user approved the exact reviewed candidate on 2026-09-14. Helen reran the
workspace checks and read-only review, found no actionable defects, and committed
`b9667b80` (`feat(issy): establish an implicational foundation for Vav`).

## Extracted inference preservation, 2026-09-14

The next assurance slice closes the selected sequent operations in the generated
model. `ResourceValid` relates each cached node/depth measure to its tree and
enforces both bounds recursively. Decoding is injective on this domain, so
matching cannot distinguish canonical formulas solely by hidden metadata.
Atom spelling and byte-length validation remain separate admission obligations.

The generated membership and discharge loops terminate with exact membership
and ordered-filter results. Stable union retains the left context and appends
unseen right hypotheses in first-occurrence order, preserves uniqueness, and
refuses exactly when its final size exceeds 32. In particular, a full context
still accepts an already-present hypothesis. Introduction preserves node-limit
precedence over depth-limit refusal. Elimination checks implication shape and
premise matching before the context budget.

`SequentValid` bundles canonical formulas, unique bounded hypotheses, and
logical derivability. Assumption, introduction, and elimination preserve it;
`Inferred.valid` extends the result to finite histories of successful selected
calls from canonical formula inputs. The proof supplies explicit context maps
for logical contraction. It does not reconstruct a computational derivation from
a Rust theorem or identify independent equal-typed values. No Rust behavior,
public signature, dependency, generated artifact, or semantic import changed.

These are proofs about the pinned generated model, with the existing translator,
string-operation, and allocation assumptions. They do not prove parser admission,
native allocator behavior, or source/owner adequacy for a Vav quotation. All
new public theorems have exact axiom guards. The 27 new guards exclude
`sorryAx`; a named counterexample distinguishes logical contraction from
preservation of environments carrying 7 and 9. The read-only contract audit
confirmed that resource validity excludes spelling admission and totality is
scoped to the generated primitive model, as documented above.

The semantic import audit and 466-job axiom-provider audit pass. The 1,959-job
public semantic/integration/correspondence build, seven Issy Rust tests and its
doctest, 21 proof-hygiene checks, and 52 active ledger checks pass. Five ledger
maintenance tools remain ignored. Pinned extraction is byte-identical; workspace
formatting, diff hygiene, and local documentation links pass. Helen passed full
workspace formatting, Clippy, all-feature tests, and read-only review without
actionable findings, then committed `7b3706d1`
(`feat(issy): prove bounded sequent preservation`).

The [research agenda](RESEARCH.md) records the unresolved decisions and small
formal experiments that should accompany external review. Binder retention is
the next language decision. Quantitative usage and dependent sequencing become
blocking only when the corresponding authority/effect judgments are admitted.

## Belle token frontend, 2026-09-14

The user's module request brings one bounded program frontend forward from the
macro milestone. `belle::frontend` owns admission of `proc_macro2::TokenStream` into
an exact Boolean-definition grammar: ordered typed parameters, `True`, `False`,
parameter references, parentheses, and total conditionals. It emits a Rust
function and admits that projection through `vav::boolean::Program::parse`.
Vav owns normalization, duplicate/scope checks, indexed lowering, and evaluation.
This sequencing change implements program syntax before retained proof terms;
it does not introduce proof syntax or assert a frontend correspondence theorem.

The opaque `Definition` retains immutable syntax and its admitted Vav program.
Borrowing or consuming that program reaches the existing quotation and owned
capture boundaries without introducing another evaluator or capture trait.
The Rust projection qualifies primitive Boolean types. All local bindings and
references use one hygiene context while preserving source locations; the
function name retains its supplied hygiene. This matches Vav's normalized-name
resolution even when input identifiers came from different macro contexts.

The shared Vav token budget runs before recursive parsing. Belle additionally
bounds expression depth and identifier bytes, including raw prefixes, and
reserves every grammar keyword consistently. Vav rechecks the generated Rust
under its own budgets; input admission alone does not guarantee that projection
fits. Errors distinguish token-budget, grammar, and Vav-admission phases and
retain diagnostics for a calling macro. Tokenization and source allocation
remain outside this token-stream API.

The additive `frontend` feature opts into the existing `proc-macro2`, `quote`, `syn`,
and local Vav dependencies. The default `no_std` core still has no production
dependencies. A test-only `tempfile` dependency supports actual procedural-macro
compilation. All packages were already locked; no version or existing package's
dependency list changes. No existing API, kernel behavior, or generated Lean
artifact changes in this slice.

Eight frontend tests cover admitted behavior, refusals, token and expression
limits, raw-prefix limits, generated-program limits, owner identity, and property
checks for meaning, alpha-renaming, and arbitrary tokenizable input. A compiler
fixture covers raw/Unicode identifiers, parameter order, shadowed primitive
types, mixed hygiene, and source locations for syntax and Vav diagnostics. It
first reproduced a real mixed-hygiene binding failure; the common-context fix
then passed the same fixture. Seven kernel tests and both doctests also pass.
The valid-input property generator has a hard three-layer bound; its desired
random size cannot accidentally generate a program beyond the admission budget.
Focused Clippy and rustdoc pass with warnings denied, as does a default-feature
check. Pinned extraction remains byte-identical.

The lockfile change renews two existing tool anchors through sanctioned reviews
3026 and 3027, the 3,028-row history commitment, and the consistency proof against
the unchanged 323-row checkpoint. Prior review rows and claim scopes remain
unchanged, with no promotion of evidence. All 52 active ledger checks pass;
five maintenance tools remain ignored. The review boundary is
`helen elenchus "feat(issy): add the Belle token frontend for Vav"`.
Helen passed full-workspace formatting, Clippy, all-feature tests, and read-only
review with no actionable findings. After tightening the property generator's
hard bound, the focused meaning/renaming test passed 4,096 cases and Helen passed
the final candidate again. The user approved its dependency, lockfile, public
API, and security-path risks. Helen verified the exact candidate, reran workspace
checks, reused its passing review, and committed `1e42f232`
(`feat(issy): add the Belle token frontend for Vav`).

The next language slice should retain bounded scoped proof terms and connect
them to one exact Vav quotation judgment before adding proof forms to Belle.
Closure captures, an `issy!` macro, Isabelle emission/checking, parser proof,
and a general dependent elaborator remain unimplemented. The staging and
cross-backend questions in the research agenda govern that later boundary;
successful Boolean admission alone carries no proof status.

## Research and next-slice decision, 2026-09-14

The source audit and focused literature review now feed a prioritized
[research agenda](RESEARCH.md). The immediate decision is a bounded Rust scope
representation preserving two equal-typed positions through introduction and
substitution. Compare candidates against the existing intrinsic Lean variables,
the 7/9 witness regressions, and the pinned extractor before committing to a
public construction API. Aeneas/Charon should reach the selected production
admission and substitution operations; the current six kernel roots do not
cover a retained proof term or Belle parsing.

After that representation, connect one term to the exact Vav quotation and
captured owner. Only then extend Belle's proof forms and the macro wrapper.
Runtime captures should initially be symbolic inputs to the exported theorem;
the Rust construction must preserve their evaluation order and ownership.
The external review must distinguish that contract from concrete-value export
and supply tests against an explicit Rust reference program.

Before Isabelle export, choose the actual Vav judgment and the evidence-checking
boundary. Usage/erasure and general dependent sequencing remain later decisions
triggered by authority-bearing terms and the concrete dCBPV prototype. This
continuation changes documentation only, adds no dependency or public API, and
does not claim new parser, backend, or capture correspondence. Validation checks
the local source links and diff hygiene; the documentation slice uses
`helen elenchus "docs(issy): prioritize proof and staging research"`.

## Scoped-term extraction candidate, 2026-09-14

The standalone [scope probe](https://github.com/almanaculum/wills/blob/b5a221096cbb69e3d3a991fa732098f407a806ee/proofs/Issy/probes/scoped.rs) tests a concrete
first-order representation before selecting the public construction API.
Private trees retain formula types and explicit de Bruijn positions. Checked
variables, introduction, application, and leading-binder substitution preserve
ordered symbolic contexts; repeated formulas never cause implicit contraction.
Substitution lifts free positions under binders and rebuilds bounded output.
Its borrowed inputs remain usable after any refusal. Scope, type, term-resource,
and formula-resource failures are distinct.

The candidate imports the production formula implementation. Its free context
limit is 32 positions, and its expanded term limits are 255 nodes and depth 32.
Intermediate trees are individually bounded; substitution may temporarily retain
several such trees while rebuilding. The model does not promise allocation
availability. Formula types are simply typed in this prototype; a dependent
telescope will need an explicit substituted-type and environment relation.
Structural context equality is not a runtime owner identity check.

The runner (`../proofs/Issy/probe-scoped.sh`, retired) reuses the production pin/drift gate
and generates a detached `ScopedProbe` model. It refuses missing wrapper roots
or changes to the two existing string primitive signatures, then compiles all
generated modules and the named witness contracts. No new Lake library,
dependency, production behavior, or public API is introduced. The ignored
Deep Research prompts remain outside this slice.

The pinned extraction experiment identified four avoidable paths: empty method
root selection, Lean keyword collisions in wrapper names, enum-constructor
function items passed to `map_err`, and unsupported `Vec` convenience methods.
Explicit wrapper roots, ordinary matching, and slice coercion keep the candidate
within the existing model boundary. Generated output is checked as Lean, not
accepted merely because the translators returned success.

The Rust checks cover distinct 7/9 positions, lifting and local binders,
function-valued replacement, scope/type failures, formula limits, and expansion
refusals without input mutation. The bounded property test independently checks
interpretation and expanded size, including acceptance within the limits.
The Lean checks tie named extracted tree operations to the existing intrinsic
derivations. Seventeen exact axiom guards also cover all six wrapper delegation
laws and their reachable model dependencies. Negative checks reject missing
roots, new imports, unsupported declarations, primitive changes, and a stubbed
introduction wrapper. This is feasibility evidence and named correspondence,
not a general construction or substitution proof.

Next: use this evidence and the scope/staging review to compare the private
checked representation with a scope-branded construction boundary, then select
the public API. Prove
that every accepted constructor yields an indexed derivation and that arbitrary
accepted substitution preserves interpretation and resource invariants. Connect
one resulting term to the exact Vav quotation and owner before adding Belle
proof forms or capture syntax. The judgment/evidence review governs the later
external judgment and proof-evidence protocol; the concrete dCBPV continuation remains a separate
consumer of those result and ownership contracts.

Validation: nine focused Rust tests, including 4,096 generated substitutions;
all-feature Issy tests and both doctests; focused Clippy with warnings denied;
workspace formatting; and 21 proof-hygiene tests pass. The complete probe runner
passes production byte-identity checks, the semantic import audit, the 466-job
axiom-provider build, the 1,705-job dependency build, generated Lean compilation
with warnings denied, and all seventeen exact axiom guards. Negative artifact
and wrapper-stub checks fail as intended. The read-only probe audit has no
remaining P1/P2 findings within this stated scope.

Review gate: `helen elenchus "test(issy): probe scoped-term extraction and witness preservation"`.
The user authorized `approba`; Helen reran workspace formatting, Clippy, and
all-feature tests, reused the passing review, and committed `b8b028ee`.
The next representation decision remains open; this slice does not mark the
retained-term or Vav-owner milestones complete.

## Exact-subject research assessment, 2026-09-14

The [ assessment](RESEARCH.md#assessment-2026-09-14) adopts an explicit
object subject and narrow local replay as the next experimental direction.
First compose an exact two-slot Boolean contract through the existing Vav
indexed lowering and evaluator. Prove its complete behavior on all four inputs;
separate source admission, runtime binding, and native execution claims. This
gives the retained-proof API a concrete consumer before promoting the scope
candidate. Its general constructor/substitution proof remains outstanding.
The two inputs are the evaluator's head and one capture; core parameter one
selects that capture. The unary vector site is a separate owner-retention
example. A record binding can support the two-slot example, but its
witness/readout relation remains a caller premise requiring a separate proof.

The important operational constraint is preparation before execution.
`certifyType_erases` preserves the generated model when given evidence; it does
not establish that a runtime proof search cannot add failure after execution.
Live owner binding, capture evaluation, and evidence attachment need their own
relations. Reuse existing Vav owners and dependent packages before adding
generic brands, profile types, or a general dependent effect rule.

The report's checksums and all 30 Python check groups pass, covering 359 finite
instances. A separate countercheck confirms that matching records with unbound
owner keys pass its toy checker, so those tests supply no native provenance
guarantee. Primary-source checks confirm Isabelle's kernel/theory boundary,
the scope of Aeneas's semantic simulations, and the limited subject-reduction
claim in Vákár's later thesis. The assessment records the resulting proof
obligations and distinguishes report proposals from implemented contracts.

This is a documentation-only decision slice. It changes no production behavior,
public API, dependency, generated proof, or checker configuration. The supplied
research bundle remains unmodified and intentionally untracked. The next
implementation slice is the exact Boolean model contract; Isabelle transport
and dependent owner-sensitive sequencing follow its acceptance criteria.

Validation: 19 local documentation targets and diff whitespace checks pass.
The review boundary is
`helen elenchus "docs(issy): apply exact-subject research to the proof roadmap"`.
Helen passed workspace formatting, Clippy, all-feature tests, and read-only
review, then committed `64c9e398`. The final bounded audit prompted explicit
head/capture indexing, the record readout premise, and the existing axiom
profile. Parameter one remains correct for the stated arity-two program; the
alternative index-two suggestion assumes a different, arity-three subject.
No live-owner or axiom-free guarantee was claimed. These clarifications use
the same documentation review boundary.

## Exact Boolean subject and local replay, 2026-09-14

[`Issy.Subject`](../proofs/Issy/Issy/Subject.lean) now composes the existing Vav
quotation constructor, checked indexed lowering, and generated evaluator for
the exact two-input program selecting slot one. Its arity is two and its bytes
are `(param (fsuc fzero))`. The theorem quantifies over both Boolean inputs:
the first is the evaluator's head, the second is its sole capture, and the
actual generated quote/evaluate sequence returns that second value. A returned
subtype retains this particular bit; erasure recovers the original computation.
Reordered inputs and the wrong selected slot have named distinguishing cases.

[`Issy.Replay`](../proofs/Issy/Issy/Replay.lean) supplies a fixed local certificate
model. Vav validates the candidate's bytes and arity against the expected
subject before checking four mandatory outcome fields. Accepted evidence
contains `CheckedLowering` for those bytes and the complete relation over all
four input pairs. The type excludes absent and duplicate rows; decoding an
external representation is still a separate obligation. Validation and replay
are total in the model, preserve typed encoding/outcome refusals, and erase
evidence back to validation. Negative theorems reject arity three, a wrong
output, and the shorter bytes selecting slot zero.

The Rust regression enters through Belle, checks exact quotation bytes and
arity, exercises the existing record binding, and compiles the emitted function
for every Boolean input pair. This is integration coverage, not a proof of
Belle parsing, Rust emission, native execution, or the relation between a record
witness and its separately supplied Boolean readout. The Lean subject begins
at Vav's numbered source. No owner capability or Isabelle provenance is claimed.
The replayer is a Lean model, not a production transport or checked-status API.
The private scoped-term candidate is unchanged and still needs general
constructor/substitution correspondence.

This additive proof slice changes no production Rust API, dependency, manifest,
generated extraction artifact, or independent `Minerva.Issy` semantics. The
extraction umbrella and `Minerva.Verification.Issy` expose the new contracts.
Forty-seven exact guards record each declaration's transitive axioms, limited
to subsets of `propext`, `Classical.choice`, and `Quot.sound`; none uses
`sorryAx`. Four pre-existing warnings in the imported Aeneas library remain
outside those dependencies.

Validation: the semantic import and 466-job axiom-provider audits, combined
1,977-job Issy/Vav/integration build, 25 all-feature Issy tests and two doctests,
focused Clippy with warnings denied, and workspace formatting pass. Pinned
Vav regeneration remains byte-identical, including three normalizer checks.
Both new modules compile with warnings denied; all 21 proof-hygiene checks,
22 local documentation targets, and diff whitespace checks pass.
The review boundary is
`helen elenchus "feat(issy): prove and replay the exact Boolean subject"`.

Next: bind the proved Boolean result to the actual owner-bound returned package,
prove the witness/readout relation at its source, and relate the selected emitted
operation to its extraction. Then add the explicit certificate transport and
Isabelle round trip with subject binding and separate provenance. The dependent
continuation should reuse Vav's existing result and ownership contracts; it
does not yet need a general effect-dependent typing rule.

## Boolean witness and dependent record, 2026-09-14

The additive `vav::record::Program::bind_boolean` API accepts a borrowed Boolean
witness and capture slice, reads that witness itself, and delegates to the
existing binder. Callers cannot supply an unrelated readout through this
specialization. The generic `bind` contract remains available for independent
observations. Capture-count refusal, borrowing, and on-demand entry evaluation
are unchanged; no owner, trait, allocation, or dependency is added.

The selected method and its wrapper join the pinned Vav extraction contact.
[`bind_boolean_eq`](../proofs/Vav/Vav/RecordBinding.lean) equates the actual
generated call to the existing binder with the same witness as readout,
including every result branch. This closes the arbitrary-readout premise for
the Boolean source operation. The model still erases Rust reference identity;
native pointer retention is exercised by Rust tests, not inferred from equality
of model values or equal Boolean payloads.

[`Issy.Bound`](../proofs/Issy/Issy/Bound.lean) composes the exact subject with
assignment lengths zero/one, an admitted first-position body, and the existing
record continuation. Constructor and quotation results are proved before
binding. Binding returns the first Boolean witness, actual body and captures,
second-input label, and dependent length. Every in-bounds entry and out-of-bounds
lookup is specified. An empty vector still retains its distinct witness.
`expectedRecord` names the normal form; `bind_return` and `run_return` prove
that the generated calls return precisely that form. Certification and the
continuation operate on those actual returned values.

The consumer is prepared before binding. It reads the empty case or actual
endpoint entries, selects the second Boolean, and retains the full record/bit
pair. Binding and continuation are total for every model capture slice; a count
other than one receives the exact typed refusal. Erasing selection recovers
binding even on refusal, and erasing refinement recovers the complete returned
pair. `checked_return` connects already-replayed subject evidence to this actual
package. These laws use ordinary sequencing and a fixed outer result type.
They do not claim a general effect-dependent typing rule or copied authority.

Twenty-nine exact guards cover the new module, with one more for the Vav source
equation. Dependencies remain the recorded subsets of `propext`,
`Classical.choice`, and `Quot.sound`; none requires `sorryAx` or a new primitive
model. Rust tests cover all supported capture counts, source-derived readout,
distinct equal-valued witness references, immutable refusal, and all four Belle
record/continuation cases. Existing APIs and semantics are preserved apart from
the additive Boolean binding method. Generated Vav definitions are refreshed;
the downstream Vave external template needs only its shifted source-line marker.

Validation: Issy and Vav all-feature tests and doctests, focused Clippy with
warnings denied, formatting, the ledger checks, canonical Vav regeneration,
and Vav client regeneration pass. Vave regeneration is byte-identical after
the source-marker refresh; its eight shared-type controls and the client's
twelve controls pass. Both touched proof modules compile with warnings denied,
all 21 proof-hygiene checks pass, and 25 local documentation targets resolve.
The semantic import and 466-job axiom-provider audits pass. The 2,040-job
Issy/Vav/Desc library build includes the downstream Vave continuation contracts.
The owning review boundary is
`helen elenchus "feat(issy): preserve Boolean witnesses through record continuation"`.

Next: extract and relate the exact emitted Rust operation, then exercise the
explicit Isabelle certificate round trip against the same subject. General
Belle parsing/emission, scoped-term constructor/substitution correspondence,
native translator/compiler adequacy, and authority-consuming dCBPV programs
remain separate obligations. The current Boolean witness is borrowed data,
not a capability consumed by the continuation.

## Exact emitted-definition correspondence, 2026-09-14

The [emitted-definition lane](../proofs/Issy/README.md#exact-emitted-definition)
now extracts the Rust produced by Belle for the exact arity-two selector. The
Cargo example calls the production parser and emitter, then Vav's quotation
admission, before writing into a fresh directory. The native test and pinned
Charon/Aeneas pipeline consume the same emitted Rust file. The selected model
has one total Boolean operation and no external primitive templates.

[`Issy.Emitted`](../proofs/Issy/Issy/Emitted.lean) proves the actual generated
return equals the second input for every pair. Generated metadata carries the
emitted arity and bytes; exact equations connect those values to `Subject`.
Further laws connect the actual operation to quotation evaluation, accepted
replay evidence, the full record continuation, and certification erasure.
The theorem about a returned record keeps `Bound.Valid` for that exact record
and equates the emitted call to its selected bit.

Eleven exact axiom guards cover nine theorems and two metadata definitions.
The direct return equation is axiom-free; compositions retain the existing
`propext`, `Classical.choice`, and `Quot.sound` dependencies. No `sorryAx`,
new primitive model, or independent semantic import is introduced.

The runner checks pins and generated inventories, normalizes only the source
location comment, and compiles fresh generated modules and correspondence
proofs before adoption. Source and emitted-input hashes must remain unchanged
during verification. The recorded hashes describe reproducibility; they do not
establish semantic adequacy or an external prover's historical execution.
Lean resolves modules by their top-level prefix, so the scratch build copies
the freshly built Issy dependencies while excluding any prior `Emitted.olean`.
Each mismatch check compiles its own generated module and the actual contract.

Seven artifact tests cover wrong or absent roots/imports, unexpected primitive templates,
source contact, malformed metadata, symlinks, and size bounds. Three semantic
controls change the actual emitted Rust projection, arity, or quotation bytes.
The wrong Rust body is compiled and re-extracted, then rejected by the native
four-case test and `emitted_return`. The metadata mutations fail `arity_exact`
and `bytes_exact`; an unrelated build failure does not satisfy these controls.

This is a tracked contract for one selected emitted definition. It does not
prove arbitrary Belle parsing or emission, rustc/native adequacy, live closure
capture staging, or consumed authority. The only Cargo change adds a proof
fixture example gated by the existing `frontend` feature. Production APIs,
dependencies, runtime behavior, and independent `Minerva.Issy` semantics are
unchanged. The research bundle remains intentionally untracked and untouched.

Validation: both adoption and default drift-check modes pass pinned Vav
regeneration, the native four-case test, semantic import and 466-job axiom-provider
audits, fresh generated-model/proof compilation with warnings denied, seven
artifact tests, and all three semantic controls. Emitted source, metadata,
models, and the hash record regenerate byte-identically. The complete
Issy/Vav/Desc/integration build passes 2,044 jobs. Issy's 26 all-feature tests and
two doctests, focused Clippy, workspace formatting, 21 proof-hygiene checks,
44 active ledger checks, 21 distinct local documentation targets, and staged
diff hygiene pass. Five ledger maintenance tools remain intentionally ignored.
The emitter also refuses malformed argument counts and existing destinations
without changing their bytes. Four pre-existing Aeneas warnings remain outside
the new exact axiom dependencies.

The review boundary is
`helen elenchus "feat(issy): verify the emitted Boolean subject"`.

Helen passed workspace checks, then found a valid P2: relative translator paths
were reused after entering `proofs/`, breaking the semantic controls. Both
selected executables now resolve through `PATH` and `realpath` from the repository
root before that directory change. The complete adoption run now passes with
`AENEAS_ROOT`, `CHARON`, and `AENEAS` all set to relative paths, including fresh
proof compilation and all three semantic controls. Only the pipeline input
hash changes; Rust, quotation metadata, and generated models remain identical.
The finding is fixed before the same-subject review rerun or risk acceptance.

The read-only audit confirmed the mismatch checks and identified three
potential overclaims. A general source-to-IR theorem remains absent, so this
lane issues no source-level proof status. The artifact inventory refuses new
primitive templates but does not analyze every imported primitive dependency;
the wording now states that narrower check. Pins and exact axiom guards apply
to the selected model. The hash record is a same-pipeline drift artifact, not
a standalone native/toolchain attestation. Those broader status requirements
are outside this slice and have not been adopted implicitly.

Next: an explicit Isabelle export and bounded certificate decoder/replayer for
the same four-case subject, with subject mismatch and process provenance kept
distinct. This needs a pinned external process and a precise transport contract;
the current model establishes neither. General scoped-term construction and
substitution remain separate obligations before promoting the private candidate.
The concrete dCBPV prototype can consume the existing complete-package laws
without assuming a general effect-dependent typing rule.

## Bounded certificate transport, 2026-09-14

The next coherent boundary gives external bytes no implicit logical status.
The additive public `belle::certificate` API decodes a borrowed `Candidate`;
its fields retain the sender's arity, exact quotation bytes, and four ordered
Boolean outcomes. The natural-deduction kernel and Belle frontend are unchanged.
No dependency is added. This deliberately adopts a small version-one transport
contract, following the explicit certificate round-trip milestone above.

The packet is `ISSY`, version byte `1`, arity byte, quotation-length byte,
quotation bytes, then four bytes for `ff`, `ft`, `tf`, and `tt`. Each outcome
must be `0` or `1`; the exact length is `11 + quotation length`, at most 266.
All fields are mandatory and trailing bytes are refused. Arity and quotation
remain untrusted, including empty or semantically invalid quotations. The
allocation-free decoder returns typed, bounded errors without retaining input
in diagnostics. Input borrowing and private fields make its framing guarantee
explicit without granting a theorem, execution capability, or prover provenance.

The direct-source Charon/Aeneas lane selects the production decoder and field
observations. `Issy.Certificate.Decode` proves general totality and exact input
framing, including the header, arity, length, quotation slice, and every outcome
byte. `Issy.Certificate.Replay` composes that actual return with the existing
Vav checker and complete four-case replay. Its dependent `Checked bytes candidate`
retains the successful decode equation and the checked subject for that same
candidate. Erasure recovers decode plus validation, including typed refusals,
outer failures, and divergence. Transport and semantic errors remain distinct.
These are generated-model laws, conditional on the existing translation and
primitive adequacy premises; they do not establish native allocation identity
or external prover history.

The concrete 31-byte fixture decodes to its exact candidate and replays
successfully. Twenty-seven exact axiom guards cover the new definitions and
theorems, with only recorded subsets of `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx` or new primitive model is introduced.

Focused verification passes: all-feature Issy tests and doctests, 4,096 cases
per property, the added refusal-precedence regression, Clippy with warnings
denied, private-item rustdoc, formatting, 21 proof-hygiene tests, 44 active
ledger checks, and 21 local documentation links. Seven decoder tests cover all
truncation positions, every unsupported version, every invalid Boolean byte
at each outcome position, maximum-size packets, and competing refusals. The
detached fuzz crate checks with `--cfg fuzzing`; its initially absent ignored
lockfile was generated locally. Both dedicated extraction checks pass pinned
regeneration, semantic imports, the 466-job axiom-provider audit, and the
1,918-job guarded transport build. The full Issy/Vav/Desc/integration build
passes 2,060 jobs. Refreshing the emitted lane passes all seven artifact tests
and three semantic controls; only its input-hash record changes.

The read-only review identified a valid snapshot gap: proof, test, shared
script, and Cargo/Lake inputs were absent from the initial before/after check.
The harness now snapshots those inputs and the repository Lean sources covered
by the shared audit, excluding only the two generated artifacts intentionally
replaced by `--write`. A changed proof or test can no longer pass as the same
verification run. Six scratch mutations exercise proof, test, shared script,
Cargo/Lake, and Vav input changes; planned generated replacements remain
excluded. The corrected harness passes a fresh full extraction/import check.

The review also noted that `decode_spec` is one-sided: success satisfies
`Framed`, while refusal is an arbitrary typed error. This is an accurate
coverage observation, assessed as outside the advertised formal contract rather
than a P2 correctness defect. Totality, exact successful framing, canonical
acceptance, and refusal propagation are proved; general acceptance completeness
and exact decoder error classification are not claimed. Native properties and
refusal regressions check the current implementation, and neither those tests
nor a stronger model theorem would discharge translation adequacy. A complete
formal refusal characterization remains a possible later strengthening. The
[exact transport outcome slice](#exact-certificate-transport-outcomes-2026-09-15)
below completes that strengthening.

A separately staged local Isabelle2025-2 experiment already proves an explicit
`Parameter 1` program selects the second Boolean and exports the expected
31-byte packet. The macOS distribution's published SHA-256 was verified before
installation. The actual export passes the production Rust decoder's exact
subject control. A second Isabelle run proves the first-slot program and
exports its matching packet; the selected-subject native control rejects it.
The initial active-ML cancellation probe passed, but a repeat exposed a race:
TERM killed the bash supervisor while the JVM was cleaning up, leaving the
separate ML group alive. The maintained lane below corrects that ordering. These experiments
are not yet a maintained process/provenance lane. The next adjacent slice must
retain the theory, installation pin, bounded
process lifecycle, actual export contact, and mismatch/failure controls before
reporting a reproducible Isabelle round trip.

The intended review boundary is
`helen elenchus "feat(issy): replay bounded certificate transport"`.

## Pinned Isabelle contact progress

The current slice retains the two-input selector theory, macOS arm64
Isabelle2025-2 installation pin, bounded runner, actual packet/statement exports,
and reproducible provenance. Native acceptance checks the exported quotation
against the selected Belle/Vav subject and all four outcomes against emitted
Rust. `Issy.Isabelle` retains the actual bytes in indexed Lean evidence and
proves acceptance, replay, framing, and execution agreement. Eight new axiom
guards retain the existing standard profile. No public API or transport schema
changes are intended; the native checker is a development example.

The reproduced lifecycle bug was shutdown ordering. Isabelle's pinned
`bash_process` ignores SIGINT while waiting for its separate ML group;
group-wide TERM can kill that supervisor before JVM cleanup. The runner now
interrupts first, waits for graceful cleanup, then escalates to TERM and KILL
with bounded waits. Controls cover an exited launcher, a worker ignoring both
graceful signals, and a separate-session worker whose supervisor must survive
the initial interrupt. The live ML cancellation control passes and produces no
candidate. A separate regression covers transient `EPERM` during group reaping;
Darwin's [group-signal implementation](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/kern/kern_sig.c#L1612-L1621)
can filter out zombie members and report `EPERM`. Cleanup retries within its
existing deadline and still refuses a persistent group. This runner relies on the pinned tool's shutdown hooks for its
separate groups; it is not a general process sandbox.

Read-only review identified output symlink writes, native input-open races,
and stale compiled Lean imports. Adoption now stages files through no-follow
directory descriptors and replaces them atomically, publishing the receipt
last. The native checker uses descriptor-based nonblocking/no-follow opens on
Unix, with the already locked `libc` crate added only as a Unix development
dependency. Replay dependencies are explicitly rebuilt after extraction checks.
Tests cover publication links, unchanged destinations after staging refusal,
native FIFO/link refusal, all four changed outcomes, malformed packets, and
verification-input snapshots.

Focused verification passes 11 artifact/lifecycle/snapshot controls, the live
Isabelle mismatch and ML-cancellation controls, all four changed native
outcomes, malformed transport, and FIFO/link refusal. Issy's 33 Rust tests and
two doctests, Clippy with warnings denied, rustdoc with warnings denied, and
workspace formatting pass. Emitted regeneration passes its seven artifact
tests, three semantic mutation controls, and 1,931-job build. The broader
Issy/Vav/Desc/integration build passes 2,061 jobs; its only warnings are the
existing pinned Aeneas primitive-model warnings.

The complete `check-isabelle.py --write` run passes both extraction lanes,
fresh replay-dependency builds, every negative control, the actual Isabelle
export, native subject/outcome checks, and Lean replay. It retains the 31-byte
packet, exact statements, generated packet module, and compact provenance
receipt only after the input and installation fingerprints still agree.
The default check-mode run also passed before the ledger-only renewal below:
both extraction lanes, current replay
imports, all controls, the actual packet, statements, generated module, and
provenance receipt reproduce without rewriting files. Verification logs are
retained locally under `.helen/issy-isabelle-contact/`.

Helen's first run passed formatting and Clippy, then stopped before review:
two assurance claims still anchored the previous shared `Cargo.lock`. This
finding was valid. Parsed lockfile comparison confirms that only Issy's edge to
already-locked `libc` changed; every package identity and prior dependency edge
is retained. The existing ledger maintenance workflow renewed those two hashes
and appended one history row per claim, retaining all prior history and evidence.
The new commitment has 3,030 rows and extends the accepted 323-row checkpoint.
All 52 Marcellus tests and the ledger schema check pass. The binding audit also
passes its 359-declaration comparison and all record, raw-body, and
extra-declaration refusal controls. A complete Isabelle `--write` run then
repeated both extraction lanes, fresh imports, live controls, actual export,
native checks, and local replay against the renewed ledger. The published
receipt and packet-module digests agree with the current inputs and artifacts.

All known in-scope read-only review findings above are fixed. General
source-to-Isabelle emission and public proof-status
or capture syntax remain a distinct architecture boundary. The next focused
strengthening available within the existing transport is a complete formal
refusal characterization; it is not required by the current successful-framing
and replay contract.

The intended review boundary is
`helen elenchus "feat(issy): verify the pinned Isabelle export"`.

## Dev integration progress

The 13 Issy commits through `d77de77b` were rebased onto `dev` at `8c5d74ec`,
including `50a2e98b`'s prepared-completion proofs and the subsequent funded-exit
review notes. The original tip remains available
as `codex/issy-pre-dev-d77de77b`. Only the ledger and checkpoint conflicted.
Each conflict was resolved with `proofs/MinervaExtract/reconcile-ledger.sh`,
using the preceding reviewed Marcellus receipt for successive ledger changes.
The reviewed reports and input snapshots are retained locally, outside the
repository, in the `d77de77b` rebase session directory.

The combined history retains every target review, replays all 47 source review
rows, and appends 33 explicit renewals. Its 3,209-row commitment extends the
unchanged accepted 323-row checkpoint. The changed live anchors concern the
shared lockfile and proof-hygiene source; no claim contract, assumption, or
evidence policy changed. Parsed lockfile comparison retains every target package
identity, checksum, version, and dependency list, adding only Issy's workspace
entry and its edges to already locked dependencies. The shared Vave template
retains the original source-location comment change and all target declarations.
No additional runtime behavior, public API, or transport schema change is
introduced by this integration.

Focused verification passed all 52 Marcellus tests after each reconciliation,
all 21 proof-hygiene checks at the first combined boundary, and all 33 final Issy
tests plus two doctests. The complete reader-binding audit passed its
359-declaration comparison and all refusal controls. Emitted regeneration passed
its seven artifact checks and three semantic mutation controls. The combined
Issy/Vav/Desc/integration build passed 2,079 jobs, including the new prepared
acceptance proofs. The complete Isabelle writer passed both extraction lanes,
fresh replay imports, all artifact and live failure controls, actual export,
native subject/outcome checks, and local Lean replay. No additional prover
process remained. The subsequent documentation-only rebase retained the exact
verified input snapshot. Both receipts were regenerated through their maintained
writers; an updated input hash alone is not evidence of replay.

Independent range comparison maps all 13 commits in order and finds identical
patches after excluding the reconciled ledger and checkpoint. Dedicated Issy
source, proofs, and theory files retain their original contents. Changes outside
the ledger match the additional `dev` baseline exactly.

The next integration-tooling priority is a resumable Minerva driver using
Marcellus's existing bounded merge and replay primitives. It should pin branch
tips, carry validated receipts across replay steps, distinguish new from retained
mappings, and adopt candidates only while their inputs still match. Routine
replay, receipt selection, file copying, and recovery should require no operator
bookkeeping. Genuine semantic conflicts and evidence failures remain explicit.
Receipt continuity must still allow intervening commits with unchanged ledgers.

Repeated source-import audits dominate the verification time. A lane-specific
verification plan should share prerequisites against the same immutable input
snapshot before introducing reuse across runs. Any reuse must cover the complete
source dependency closure, checker/tool pins, configuration, and required
artifacts. It cannot replace actual export replay or endorse an intermediate
renewal using checks of a different tree. The generic Marcellus engine should
retain its structural boundary and never infer evidence endorsement from
reconciliation or a supplied rationale.

The planned next proof slice was the decoder's complete formal refusal
characterization, now completed in the transport outcome section below. General
capture syntax and source-to-Isabelle emission remain separate architecture
decisions.

For dialect exploration, start with two equal-typed captures whose distinct
slots survive binder substitution. Show proposed syntax, resolved slots, the
explicit Vav construction, and its indexed judgment together. Connect retained
proof structure to that example before fixing public macro grammar. The decoder
strengthening is adjacent transport work, not a substitute for this bridge.

The final integration boundary is
`helen elenchus "chore(issy): refresh proof provenance after dev rebase"`.
Advance `dev` only after this gate passes against the combined tree.

## Reconciliation session progress

The first integration-driver slice adds `reconcile-ledger.sh --session DIR` for
paused ledger conflicts. It records the current worktree and rebase identity,
allocates immutable candidate bundles, and selects a prior receipt only after
Marcellus validates its retained history and exact replay mappings. The supplied
rationale remains review input, not proof evidence. The existing one-shot
interface and its read-only Git contract remain intact. No dependency or
production API change is introduced.

The session also binds the ordered rebase plan and checks tracked/index changes
before publishing. A lock excludes concurrent session writers; file and directory
synchronization make completed publication durable, and interrupted publication
can be retried. Bundle contents are bounded and committed by the directory name's
digest. Candidate creation leaves adoption, staging, evidence checks, and Git
continuation explicit.

Real temporary Git rebases cover automatic receipt selection across two ledger
conflicts with an intervening unchanged-ledger commit, idempotent preparation,
retained target history/checkpoint, tampered candidates, unretained candidates,
placeholder rationales, interrupted publication, concurrent use, changed rebase
identity/plan, repository output paths, oversized session metadata, malformed
committed ledgers, and linked journal members. Recovery refuses unexpected
pending files before removing anything. Receipt selection accepts validated
ledger views, so malformed source snapshots cannot reach unchecked row access.

The full Marcellus suite passes 62 tests with five maintenance tests ignored;
focused Clippy passes with warnings denied, and shell syntax/help checks pass.
The CLI refuses session preparation outside a paused rebase without creating
output or changing HEAD/index. Parallel tests exposed inherited file-lock
lifetime across fork; the session owner now explicitly unlocks before closing.
Retry paths synchronize existing publication directories as well as new ones.
The maintained Isabelle writer passes both extraction lanes, current replay
dependencies, artifact/mismatch/cancellation controls, the actual theorem/export,
native subject control, and local Lean model replay. Its refreshed receipt agrees
with the current input snapshot and exported artifact hashes.

This removes receipt-path and candidate-directory bookkeeping. The next driver
boundary is verified adoption with recoverable installation and guarded Git
continuation; shared verification prerequisites follow once the orchestration
owns an immutable input snapshot. Neither saved rationale text nor a local
session marker may substitute for evidence review.

The remaining driver work should proceed in this order:

1. Bind verified adoption to the exact candidate digest, source/target commits,
   index state, and live evidence inputs. Keep preparation, verification, and
   adoption as distinct states with checked transitions. Installation of the
   ledger and checkpoint needs a recoverable journal because two filesystem
   replacements do not form one atomic operation.
2. Continue Git only after installation and sentry checks succeed against those
   same inputs. Resume from recorded facts after interruption, stop at semantic
   conflicts, and retain the original tip. Advance the integration branch only
   if its expected tip and worktree state still match; report ancestry and replay
   mappings so author-date order cannot obscure the result.
3. Build a verification dependency plan for each immutable input snapshot. Share
   repeated source-import prerequisites within a run first, measure the savings,
   and consider reuse across runs only with complete dependency and tool pins.
   Actual export bytes must still pass local replay before their receipt is
   published.

These boundaries remove manual copying, receipt tracking, repeated setup, and
Git sequencing while preserving explicit decisions for semantic conflicts and
evidence failures. Git orchestration belongs in the Minerva driver; Marcellus's
generic engine continues to decide structural merge and replay validity.

The intended boundary is
`helen elenchus "feat(proofs): retain reconciliation sessions across rebase steps"`.

## Reconciliation adoption progress

The next driver slice adds explicit `reconcile-ledger.sh --adopt BUNDLE`.
Preparation remains read-only; adoption installs only the selected ledger and
checkpoint. A private checked-installation value retains the locked session,
rebase/index snapshot, original file bytes/modes, and immutable candidate. Its
constructor regenerates all candidate outputs against the current live anchors
using the saved date/rationale, then requires byte-for-byte equality. The same
checks run after installation. Git index entries and refs remain caller-owned.

The candidate's before/after snapshots bind a private journal in the worktree's
Git metadata. Both new files are written and synchronized before either live
file moves. Each live file is captured in the journal, checked, then replaced
using exclusive publication into the now-absent destination. The journal retains
the actual displaced inodes. A retry accepts the recorded original, installed
candidate, or absent destination with a validated retained capture. Unexpected
caller changes cause refusal. Each file and directory transition is synchronized.

Independent review found a valid editor-save race in ordinary replacement
rename. Capture plus exclusive publication closes that gap without a dependency:
saves racing either operation are preserved, as are writes through a previously
opened descriptor. Retained captures are not automatically deleted. A proposed
snapshot-authenticity finding was withdrawn: rewriting and rehashing a bundle
creates a different explicitly selected transaction, subject to the same exact
regeneration checks as fresh preparation.

Git's index lock is acquired by linking a complete, synchronized ownership
marker without replacing an existing lock. The held session lock permits
recovery of that exact marker after process death. Foreign locks and another
candidate's marker are preserved. Handled refusals release the owned lock.

Helen found a valid incomplete-UTF-8 recovery defect in the shared scratch
writer. A Unicode session-path regression reproduced it. Scratch recovery now
checks bounded byte prefixes; complete records still require UTF-8. Both the
ownership marker and journal identity have partial-character recovery controls.
Post-publication cleanup also verifies scratch identity, contents, and mode,
with replacement regressions for both files. The private journal namespace is
reserved for Marcellus while installation runs. Concurrent creation of reserved
capture names is outside that boundary; exact-prefix reuse of reserved scratch
names is intentional recovery, not a claim to authenticate arbitrary files.

Session format 2 intentionally replaces format 1 to retain index entries/flags,
the original working pair, file modes, and the deterministic preparation recipe.
Old session directories must be regenerated. The ledger schema, one-shot report,
evidence semantics, dependencies, and production APIs are unchanged.

All 78 Marcellus tests pass after the review fixes, with six maintenance/control
tests ignored in the ordinary run. Recovery controls invoke their worker in real
child processes and check
eight process-death boundaries from lock acquisition through capture and
publication of both files. Editor-save controls exercise both files at capture
and publication, plus writes through an open descriptor. Other regressions cover
exact outputs/modes, sequential rebases, idempotence, changed index/plan/files,
anchors hidden from Git's diff cache, altered but self-consistent bundles,
foreign/other-candidate locks, linked destinations/scratch, and interrupted
marker/scratch writes. Focused Clippy with warnings denied, formatting, shell
syntax/help, and actual CLI refusal controls pass.
The complete Isabelle writer passes extraction, fresh replay dependencies,
artifact/mismatch/cancellation controls, actual theorem/export, native subject
control, and local Lean replay. The refreshed receipt matches the current input
snapshot, exported packet/propositions, and settings. The final acceptance gate
is listed below.

Adoption currently requires Unix and caller-controlled storage supporting hard
links, file locks, and directory synchronization, with the ledger and Git
metadata on one filesystem. Journal storage is bounded to 512 installation
records; archiving reviewed captures remains explicit. Only Unix file modes
are promised, not ACL metadata. The Git lock excludes cooperating Git writers,
not editors or hostile filesystem writers. Detected input movement prevents
successful completion. A partial pair with unexpected caller edits requires an
explicit resolution; recovery does not discard them.

Evidence policies currently name evidence IDs without an authoritative mapping
to executable checks. Adoption preserves the existing explicit caller review
obligation; neither its successful exit nor a rationale attests proof evidence.
The next driver boundary is sentry-checked staging and guarded Git continuation.
It should carry evidence decisions separately from checker outcomes and retain
the actual input snapshot before sharing verification prerequisites.

The intended boundary is
`helen elenchus "feat(proofs): install reconciliation candidates with recovery"`.

## Reconciliation staging progress

The next driver slice adds `reconcile-ledger.sh --stage BUNDLE` after checked
adoption. A private index resolves only the exact candidate ledger/checkpoint
objects, retaining unrelated entries and flags. Candidate bytes bypass clean
filters; the installed executable modes are retained. Proof anchors must match
the proposed staged tree as regular files, so worktree-only evidence cannot
justify a ledger committed against different source bytes.

The seven ledger sentry duties now share root-aware helpers between the existing
test wrappers and selected-candidate validation. This includes canonical bytes,
structural coherence, anchors, renewals, the entire committed review chain,
checkpoint consistency, and checkpoint progression. No test-only bootstrap
exception hides missing or shallow Git history in the staging path. The
capability watch above the ledger module is unchanged.

Adoption and staging share the same private journal and Git-lock owner. Staging
retains synchronized standalone before/after index snapshots and their checked
tree ID before publication. The live index changes by one atomic rename under
the existing lock. Recovery classifies the index as original or staged and
refuses other entries, flags, permissions, rebase inputs, or installed bytes.
Partial record construction and binary index scratch writes are recoverable;
unknown journal files are preserved. No branch ref or rebase cursor advances.

Independent review found that basename-only lock markers could collide across
sessions after interrupted release. Markers now use the full canonical candidate
path digest, matching the journal key. A real process-death regression leaves the
first marker without its lock, then installs the same bundle from another session
while retaining the first marker. This changes the private marker filename;
interrupted attempts from the preceding implementation must finish with that
implementation before upgrading. Candidate and ledger formats are unchanged.

Private Git commands use explicit object durability controls before publishing
an index referring to new blobs/trees. Staging requires Git 2.36 or newer, Unix,
the normal worktree index, and the established local-filesystem guarantees.
Split-index configuration is retained while private snapshots are made
standalone. Each saved index is bounded to 64 MiB. No dependency or ledger/session
schema change is introduced.

Focused controls pass for exact/idempotent staging across two real conflicts,
unchanged refs and unrelated flags, hidden unstaged anchors, six process-death
boundaries, partial index writes, changed/unknown records, historical review
rewrites, checkpoint rollback, shallow history, canonical bytes, split indexes,
and the Git durability prerequisite. All 92 Marcellus tests pass, with seven
maintenance/control entry points ignored in the ordinary run; the recovery
tests invoke their workers explicitly. Focused Clippy with warnings denied,
shell syntax/help, and CLI refusal controls pass. The latter preserve HEAD and
the index and leave no lock. The complete Isabelle writer passes both extraction
lanes, fresh replay dependencies, artifact/mismatch/cancellation controls, actual
theorem/export, native subject control, and local Lean replay. Its receipt matches
the current input snapshot, exported packet/propositions, and settings. The Helen
boundary below records the remaining acceptance review.

Factoring the sentry changes its whole-file anchor in 16 claims. The capability
watch text is byte-identical to the preceding revision, and all 174 other
artifact files across those claims retain their recorded digests. Sixteen
renewals retain existing evidence without promoting its grade or claiming a new
proof. Existing ledger layout and prior review rows are preserved. The maintained
tools recompute the 3,225-row history commitment and its consistency proof while
retaining the accepted checkpoint.

The next boundary is guarded Git continuation from the recorded staged tree.
It must distinguish a replay step already committed from one still pending,
retain the original tip, and avoid repeating an ambiguous Git operation after
process death. Git's sequencer and hooks own further subprocess work; their
lifetime and recovery must be explicit before the driver advances refs.

The remaining driver order is unchanged: safe continuation and ancestry reporting,
then shared verification prerequisites. An executable evidence-check registry must
make the currently implicit command mapping explicit. The certificate and emitted
subject lanes both invoke the shared Lean boundary checks; identical prerequisite
inputs give the first concrete sharing target. Measure cold and warm integration
runs before claiming a speedup.

The intended boundary is
`helen elenchus "feat(proofs): stage checked reconciliation candidates"`.

## Reconciliation continuation observations

The next slice establishes read-only progress classification for a checked staged
step. Commit and tree identities have distinct types; a selected source always
occupies a valid position in its recorded source order. Capture checks the saved
candidate and staging receipt against the current replay inputs. Observation
requires two matching repository reads and checks the first-parent path, exact
checked tree, branch identity, and source cursor before reporting progress.
Every observed commit must have one parent, and the path cannot contain more
commits than the recorded cursor or remaining plan permits.

The outcomes distinguish a pending resolution, its commit created while the old
cursor remains, a later source conflict, and an attached completed source branch.
An empty resolution can retain its parent only after the cursor has advanced or
the rebase has ended. Repeated picks are distinguished by position. Staged edits
after commit creation or completion cause refusal. Later conflicts may retain
their staged and unstaged conflict state. Unexpected observations preserve all
repository state and return an error.

This boundary follows an isolated Git 2.55.0 interruption probe: killing Git at a
post-commit hook left the resolved commit at HEAD while REBASE_HEAD still named
the original source and neither rewrite mapping existed. Resuming retained the
commit without duplication. Process status and missing mappings therefore cannot
establish that the checked step remains uncommitted.

The observer currently accepts merge-backend, linear pick-only plans of at most
512 steps and reads at most 512 replayed commits. Commit history metadata is read
in one Git call per observation; source objects are also validated in one batch.
Plan collection stops at the step bound. SHA-1 and SHA-256 object identities are supported.
No CLI, dependency, or candidate format changes. The observer is
private and in-memory; manual Git continuation remains the documented workflow.
Matching reads detect movement but grant no exclusive ownership or permission to
launch Git. Observed completion does not certify the entire source replay, final
evidence, or permission to advance another branch.

Independent review identified hidden tracked edits under index suppression flags,
an alternate-index environment bypass and insufficient later-history bounds.
The observer now requires the normal worktree index and refuses assume-unchanged
or skip-worktree entries before returning progress. It preserves these flags and
caller edits. Adoption and staging retain their existing flag-preservation
contract; callers with suppressed entries must continue manually or prepare a
fresh candidate after explicitly clearing those flags. Linear-history and cursor
count checks apply to the whole observed path, including empty resolutions.

Helen additionally identified replacement-object interpretation and a spare
commit allowance after an empty resolution. Observation now refuses replacement
objects, grafts and shallow history rather than assigning virtual tree/parent
contents to an original object ID. Empty resolutions consume their selected
source position without retaining an allowance for a new commit. Regression
controls cover replaced trees/parents, newly grafted or shallow history and an
unexpected child after an empty final resolution. Refused Git metadata is
preserved.

The following Helen review found that ignored submodule changes could evade the
completed-index comparison. Session snapshots, saved-index tree checks and both
live-index/worktree comparisons now explicitly include submodule changes. Git's
ignore configuration is retained. A candidate whose prior snapshot hid changed
submodules must be prepared again. Real-submodule controls reject a hidden staged
gitlink after completion and a saved tree with a substituted gitlink.

The next review found optional index refresh during observation. Shared
reconciliation commands and private-index commands now disable optional Git
locks and diff's automatic index refresh without changing repository settings.
With refresh disabled, name-only output can report unchanged files solely from
stat differences, so worktree cleanliness uses content-checking numstat output.
A regression first demonstrates Git's refresh behavior, then changes only mtime
and verifies that capture and observation accept the unchanged contents while
preserving every live-index byte. Executable-bit changes are also covered with
Git's filemode tracking enabled.

Verification covers real pending, post-commit/pre-cursor, later-conflict and
completed states, staging-record prerequisites, source/plan/index/worktree
movement, hidden edits, alternate index selection in a subprocess, retained caller
edits, extra/merge commits, bounded plans, empty resolutions, repeated picks, and
property-based object-identity and checked-tree/parent controls. The shared
read-only journal loader also passes the existing adoption and staging controls.

The next execution boundary must persist this intent before launch, retain the
original source tip, and hold one worktree-wide lease across preparation,
adoption, staging and continuation. An owned supervisor must retain the lease
through Git completion and result publication if the frontend dies. A retry may
observe an active attempt but must not launch another one. An unrecorded owner
death remains an explicit ambiguity, not permission to reclaim a saved PID.

The existing Cubical runner gives a concrete foreground-helper contract for
bounded output, timeout and handled cancellation. Arbitrarily detached hook,
editor or signer workers require stronger containment. The unattended execution
contract remains a policy decision before connecting the observer to a launcher.
No hook, editor or signing configuration is silently disabled by this slice.

After owned continuation, finish the driver with exact-target advancement and
ancestry reporting, then schedule evidence checks through an explicit dependency
registry. Share prerequisite results only for identical inputs, tool settings
and checked artifacts; a successful external prover still requires local replay
of its actual exported bytes. Measure cold and warm runs, including conflict
recovery and late target movement, before claiming less work or faster execution.

The intended boundary is
`helen elenchus "feat(proofs): classify checked rebase progress"`.

## Vav and dCBPV boundary

The next Vav-facing judgment should certify an existing checked quotation at its
exact source, owner, and scope. `Vav.CheckedLowering` already carries a concrete
indexed term tied to the generated return and accepted bytes. Issy should attach
and compose that evidence, then reuse Vav's owner and substitution operations.
An arbitrary string atom or successful Boolean evaluation cannot manufacture
this judgment. The current propositional atom carrier is a prototype, not the
representation of these indexed Vav claims.

The existing `ResultModel.Dependent` boundary is useful immediately: a normal
Rust refusal, Aeneas failure, and divergence remain different outcomes, and
success evidence belongs to the actual returned value. It supports dependent
certification without changing the extracted function's result or selecting a
witness from `Prop`. The new application and beta laws exercise this discipline
before the general dCBPV prototype is available.

For later dCBPV elaboration, keep reusable proof hypotheses, Vav resource
ownership, values, and effectful computations distinct. `==>` currently denotes
only a reusable proof function. It does not silently become an effectful Vav
arrow, force a computation, handle a refusal, or grant authority. Effects and
ownership need explicit admitted forms and must use the existing Vav boundaries.
No general dependent elaborator, Isabelle replay, or implicit Bool-to-proof
coercion is claimed by this work.

## Captured Rust programs and proof generation

The user's capture clarification sets the product target, not a frozen macro
grammar. Issy should elaborate one bounded, scoped representation containing
program operations, capture references, and proof structure. A Rust backend
generates the executable construction through Vav; an Isabelle backend emits
the corresponding definitions and proof obligations. Their correspondence
must follow from that same representation and its admitted operations.
Generating two plausible texts is insufficient.

Captures are typed inputs to this representation. Rust evaluates capture
expressions once in a defined order. Moves and borrows retain their native
ownership and lifetimes; an Issy formula never grants permission to clone,
extend a borrow, or turn a reference into a static value. Vav remains the owner
of checked quotation, source, scope, and execution authority. Equal-typed
captures occupy distinct slots. Substitution must preserve both the selected
value and the owner relation required by the operation.

The initial capture slice can reuse existing concrete APIs:
`vector::Program::capture` owns a checked Boolean environment and returns
applications borrowing that owner; `capture_view` retains the telescope view's
source/target lifetimes. `record::Program::bind` already borrows its source,
witness, and capture slice. Start with the owned Boolean/vector form, then
exercise the borrowed view. These are finite admitted capture forms, not an
existing arbitrary-Rust-closure interface. No generic capture trait or second
ownership system is needed to establish the unary owner-retention example.

Ordinary runtime captures are unavailable during macro expansion. The initial
proof model should therefore quantify over admitted captures and expose its
preconditions. Generated Rust obtains the corresponding checked inputs through
Vav's admission rules. A proof specialized to one concrete value would require
an explicit staging/serialization boundary and is a separate extension. This
distinction prevents a compile-time theorem from silently certifying a later,
different runtime value.

The intended artifact path is:

```mermaid
flowchart LR
  S[Issy source and capture declarations] --> I[Bounded scoped program and proof representation]
  I --> R[Rust construction through Vav]
  I --> T[Isabelle definitions and obligations]
  C[Runtime Rust captures] --> A[Vav admission and ownership checks]
  A --> R
  T --> P[Explicit Isabelle checking]
  P --> B[Evidence bound to the exact program and capture contract]
  R --> B
```

The Isabelle artifact must identify the actual admitted program, capture schema,
assumptions, and backend/checker configuration. An unchecked export or unrelated
successful prover run cannot produce a trusted proof status. External checking
is an explicit build/tool capability; macro expansion itself has no prover,
network, or ambient theory-file execution. Certificate transport and replay
remain to be designed before any public certified-program API is introduced.

Aeneas/Charon and Lean retain a complementary role: verifying the selected Rust
admission, substitution, and generation implementation against its model.
They do not currently generate Isabelle or validate arbitrary Rust pasted into
a macro. The first useful example should capture two admitted values, preserve
their distinct positions through substitution, generate a Vav computation, and
check an Isabelle theorem about that exact computation under explicit input
conditions. The [research agenda](RESEARCH.md) now includes the staging and
cross-backend adequacy questions this introduces.

## Next milestones and acceptance criteria

### 1. Close the extracted inference contracts

Implemented for the selected generated kernel in the preservation slice above.
The remaining source admission and native primitive assumptions retain their
separate assurance scopes.

State the canonical formula invariant first: stored node/depth measures equal
the tree's actual measures, recursive children satisfy the invariant, and admitted
values meet their bounds. Prove context filtering and stable union retain exactly
the required hypotheses in the documented order, without duplicate formulas or
budget overruns. Compose these results with introduction and elimination using
explicit context renamings.

Why now: the generated Lean types admit raw states that Rust's private fields
exclude. A successful-return shape theorem alone cannot establish that an
admitted operation terminates with an in-budget result or the correct refusal.
The metadata invariant supplies the arithmetic premises needed for that claim.

Acceptance: each extracted inference rule preserves the canonical invariants;
its logical conclusion follows under every retained hypothesis; and its domain
refusals, including their precedence, agree with the implementation. Totality
claims state their admitted-input and primitive-model assumptions explicitly.
This closes the current sequent kernel's logical contract. It does not recover
a computational derivation from a proof-erased `Theorem`.

### 2. Retain scoped proof terms

Add a bounded, checked representation of proof structure and binder occurrences
on the Rust side, related to the existing intrinsic Lean derivations. Resolve
names to explicit slots and preserve the derivation through admission and
substitution. Capture references must retain distinct slots and explicit Vav
ownership modes, with no inference of identity from their formula types.
Formula-based contraction belongs to the logical sequent view;
it must not silently identify two program variables of the same type.

Why before proof syntax: the current Rust theorem stores only a deduplicated
context and conclusion. Its interface cannot distinguish two equal-typed values,
even though the Lean `Variable` and `Environment` types now can. An eventual
macro needs a program representation that preserves this distinction.

Acceptance: admitted terms construct the corresponding indexed derivation;
alpha-renaming and capture-avoiding substitution preserve interpretation;
equal-typed binders can return distinct witnesses; and unbound references,
invalid applications, and resource overruns receive typed refusals. Context
merging may identify slots only through an explicit contraction or environment
agreement, never through an unstated equality of values.

### 3. Admit one exact Vav judgment

The exact Boolean quotation, local replay, and emitted-definition contact above
close the selected numbered-source and generated-evaluation relations. The
detached scoped probe also has constructor and capture-avoiding substitution
correspondence. Binding that retained derivation to the exact Vav subject,
general frontend correspondence, and native owner binding remain open before
this broader milestone is complete. The
[fixed selector bridge](#capture-avoiding-substitution-correspondence-2026-09-15)
is the current next slice.

Connect the retained proof terms to an existing checked quotation, using
`Vav.CheckedLowering` and `Vav.Quotation` as the first semantic boundary. The
judgment must identify the actual source, scope, lowered term, accepted bytes,
owning quotation, and admitted capture relation. Source elaboration should call the existing Vav admission
and substitution operations and preserve their result behavior.

Why this target: its owner, scope, lowering, and meaning relations already exist.
It gives Issy a useful integration without inventing conversion rules or a second
Vav evaluator. A proposition name or true Boolean is insufficient evidence for
this judgment.

Acceptance: one end-to-end example constructs an existing checked quotation,
performs scoped substitution, and returns evidence about that actual result.
Success retains the indexed subject and its interpretation; erasure recovers
the original computation, including every refusal, outer failure, or divergence. The Rust
elaborator's selected implementation joins the pinned extraction contact; its
Lean correspondence is proved against the existing Vav judgment.

### 4. Put the opinionated syntax behind `issy!(...)`

Extend Belle's implemented Boolean definitions with a small set of explicit
assumptions and proof steps. Both file input and the macro feed the same bounded
admission and elaboration boundary. Keep proof syntax tied to the retained
terms and Vav judgment above; that additional grammar is a deliverable of this
slice, not already adopted by this roadmap. Add closure-style Rust
captures and Rust/Isabelle emission from the same admitted representation.
Before reporting proof status, establish the correspondence between both
backends and bind actual Isabelle checking to that exact subject and contract.

Why in this order: it lets syntax abbreviate established operations and gives
diagnostics a precise account of what failed. Unsupported Isabelle forms remain
explicit refusals. Macro expansion introduces no prover execution or ambient
filesystem/network capabilities.

Acceptance: a concise source example elaborates to the same checked Vav subject
as its explicit construction and emits a checked Isabelle theorem about it.
Capture tests pin one-time evaluation, ownership/borrow behavior, equal-typed
slot identity, and precondition refusal. Compile-fail tests pin invalid scope, ill-typed
proof steps, unsupported syntax, and budget diagnostics. Property tests cover
renaming, substitution, and admitted syntax round trips. Parser correctness
remains a separate proof obligation until actually established.

### 5. Extend through a concrete dCBPV program

Use a dependent record or vector example with a retained witness, dependent
length, and continuation chosen from the actual returned package. Reuse Vav's
existing owned and borrowed boundaries. Introduce computation syntax only when
the ongoing dCBPV prototype provides the corresponding admitted judgments.

Why defer generality: a dependent continuation can observe which witness and
which result it received, even when two lengths or proposition types coincide.
The current result-preserving certification and substitution laws are useful
now; they do not yet justify arbitrary dependent effects or computation arrows.
Aeneas/Charon model the selected Rust operations so those implementation laws
can be proved in Lean. They are not an Isabelle parser or a proof search engine.

Acceptance: the example preserves the complete dependent package through
substitution and sequencing, respects ownership, and keeps typed refusal,
outer failure, and divergence distinct. General quantification, conversion,
and additional effects follow their own explicit admission laws.


## Marcellus live integration trial (2026-09-15)

Helen approved the observer tree and `approba` committed it as `e2b1e211`.
All four Marcellus commits first replayed cleanly onto `20044fed`. Concurrent
Horatio work then advanced `dev` to `66e9416b`; the older receipt run was cancelled
and reached a terminal refusal before replay resumed against the new tip.

That second replay produced a real ledger/checkpoint conflict at the staging
commit. The retained reviewed executable prepared an immutable session candidate,
installed it with `--adopt`, and staged it with `--stage`. The reviewed candidate
retains every target review verbatim and maps sixteen source reviews to fresh
sequence positions. Its only metadata changes are the existing source renewals
of the shared Marcellus test-file digest. No new anchor renewal, claim scope,
assumption, or evidence promotion was needed. The classified source gates and
all seven ledger sentry checks passed before staging. The staged tree was
`3e88a505c67d0a58a2135f99e86353a3e2a70e01`.

Git continuation initially required an editor in the noninteractive terminal;
with no editor configured, it reused the original commit message. The completed
combined branch is `bd0c3a57`. Range comparison identifies all four patches as
unchanged after excluding the reconciled ledger and checkpoint. Dedicated Issy
and Vav code/proofs remain byte-identical to the accepted source branch.
The combined-tree Marcellus suite passes all 117 tests with eight ignored
maintenance/worker entries. The maintained emitted-definition writer and the
complete Isabelle writer both pass on the combined tree. Only their input
receipt digests change; emitted Rust/quotation/models, the Isabelle packet, and
theorem-statement hashes remain identical. Native exact-subject replay, local
Lean replay, malformed/mismatched artifacts and live cancellation controls pass.
Helen passed the integration record without actionable findings and committed
`5a2d1ee1`. A normal Git fast-forward advanced `dev` from `66e9416b` to that commit;
both branches then had zero commits ahead or behind. Three concurrent local
Desc proof edits were disjoint and preserved byte-for-byte, with the index
unchanged. Their before-state hashes accompany the trial artifacts.

Trial artifacts and the original main-worktree edit snapshots are retained in
that session directory's `live-sync-jcg662ss` subdirectory; the session report
records every source/target sequence mapping. The original source tip is retained
at `codex/issy-before-sync-20260915-e2b1e211`.

The maintenance path removes manual ledger edits, file copying and index
bookkeeping. Human evidence review and explicit Git continuation remain required.
The new continuation observer is private and in-memory. A durable execution
intent, worktree-wide writer lease, owned supervisor and bounded cancellation
remain the next Marcellus execution boundary. Target advancement needs a separate
completion/evidence check against an expected target tip. Shared verification
prerequisites should be keyed to identical inputs and tool settings; this trial
makes no cross-run cache or unattended-operation claim.

## Exact certificate transport outcomes (2026-09-15)

The next Issy slice completes the formal transport characterization identified
above. `Issy.Certificate.Decode.refusal` describes the version-one wire contract
independently of generated execution. It orders byte-budget, header, magic,
version, packet-length and Boolean errors, including each exact offset. The
266-byte protocol budget remains literal so generated-constant drift must be
proved against the retained contract.

The strengthened `decode_spec` replaces its previously unconstrained error
branch with that classifier. `decode_refused_iff` and `decode_accepts_iff` cover
both directions; `refusal_unique` derives uniqueness directly from classification.
`framed_unique`, `framed_no_refusal` and `decode_framed_iff` also complete the
positive direction for the exact candidate, including quotation, arity and all
four outcomes. `validate_transport_iff` and `replay_transport_iff` carry the same
error through validation and dependent proof replay without conflating transport
refusal, subject refusal, modeled failure or divergence.

This strengthens a Lean theorem contract. Rust API, decoder behavior, wire
schema, generated models, dependencies and the selected Boolean subject remain
unchanged. Each public definition and theorem retains an exact axiom guard;
the independent classifier and error uniqueness need only `propext`, while the
generated-model correspondence uses the existing standard three-axiom profile.

Native regression controls now assert every precedence offset. Two structured
properties cover competing invalid outcomes versus packet length and independent
declared/physical quotation lengths. The existing arbitrary-input admission and
round-trip properties remain. The installed slice passes all nine native tests
at 4,096 cases per property, formatting, diff hygiene and the 1,918-job
`+Issy.Certificate.Examples` build with exact axiom guards. The complete
`+Issy +Minerva.Verification.Issy` integration build passes 1,960 jobs.

The maintained Isabelle writer passes both pinned extraction lanes, current
replay dependencies, artifact/mismatch/cancellation controls, actual theorem
export, native subject checking and local Lean replay. Its refreshed receipt
changes only the input digest. The packet, propositions, emitted artifacts and
generated models remain unchanged. The translation and primitive-model adequacy
premises remain; these model theorems do not independently verify the native
compiler or the entire Belle frontend. All sixteen local documentation file
links resolve.

The review boundary is
`helen elenchus "feat(issy): prove exact certificate transport outcomes"`.

The next language boundary is general constructor correspondence for the existing
bounded scoped-term probe. An indexed relation must retain the ordered context,
conclusion, actual variable witness, derivation structure and canonical resource
metadata. Variable, introduction and elimination come first, followed by
witness-preserving shift/substitution and contact with the exact Vav lowering.
The existing equal-typed witnesses `7` and `9` must stay distinguishable by their
positions. This bridge should precede public Belle proof syntax or a general
dependent elaborator; the current export remains the exact two-Boolean selector.

## Scoped constructor correspondence (2026-09-15)

The detached scope probe now has a recursive correspondence invariant.
`TreeRep tree derivation` retains the actual intrinsic derivation at every node:
ordered context, numerical variable occurrence, constructor, valid cached
conclusion, and canonical node/depth measurements. `ScopedRep` adds the stored
context, canonical validity of its formulas, and its 32-position bound. Duplicate
formulas remain separate positions; no set-like context invariant is imposed.

The probe and production extraction have distinct nominal formula types.
`Formula.lean` maps every raw field to the production model and reuses
`Issy.ResourceValid`. Canonical decode injectivity then recovers raw equality
from semantic equality. This justifies exact scope comparison, variable lookup,
and introduction/application cache reconstruction without introducing a second
formula invariant or assuming semantic equality identifies arbitrary raw values.

`Operations.lean` proves exact scope copying, scope equality, and recursive tree
copying. `Variables.lean` proves total selection, scope-limit precedence over
unbound-variable refusal, and preservation of the selected intrinsic occurrence.
`Introduction.lean` proves binder removal, exact output scope, derivation
preservation, and acceptance/refusal in both directions. Its classifier orders
empty scope, term nodes, term depth, formula nodes, and formula depth.
`Elimination.lean` proves exact copying and context comparison, preserves the
application derivation, and characterizes scope mismatch, nonfunction, type
mismatch, node overflow, and depth overflow in order. Correctly typed inputs in
the same canonical context can refuse only node or depth budgets.

The arithmetic totality theorems use the representation's existing bounds of
32 scope positions, 255 term nodes, and depth 32. They exclude modeled failure
and divergence under their stated preconditions; they do not claim native
allocation or stack availability. No Rust behavior, public API, Belle grammar,
dependency, or generated production model changes in this slice.

The named 7/9 examples and substitution regressions now use `TreeRep` instead of
the former shape-and-root-conclusion relation. Sixty-five new exact axiom guards
cover the bridge and constructor contracts; seventeen existing guards cover the
wrapper and named regression contracts. Their profiles contain only the existing
standard logical axioms, with smaller profiles where sufficient. No new primitive
model is supplied. General shift, replacement, and instantiation correspondence
is still open; named substitution examples do not establish it.

The maintained runner compiles all seven handwritten modules against a fresh
detached extraction. Its before/after snapshots cover the Rust inputs, helper
scripts, pinned build configuration, and shared Lean sources, including inventory
additions and deletions. A failed or changed-input run emits no passing report.
The fresh maintained run passes all nine native tests at 4,096 property cases,
the shared dependency and axiom-provider audits, and every generated/handwritten
module with warnings denied. Its report retains 1,414 source hashes and 29
artifacts, including all seven compiled handwritten modules. Isolated controls
detect shared-proof edits, source additions, and source deletions while excluding
the output subtree. All sixteen local documentation links resolve. An independent
read-only audit found no P1/P2 constructor invariant or refusal-order issue.

The maintained Isabelle writer passes both pinned extraction lanes, current
replay dependencies, malformed/mismatched artifact and live cancellation controls,
the actual theorem export, native subject checking, and local Lean replay. Only
the receipt input digest changes; packet, propositions, installation, and settings
remain identical. The complete `+Issy +Minerva.Verification.Issy` build passes
1,960 jobs. Shell syntax and diff hygiene checks pass.

The review boundary is
`helen elenchus "feat(issy): prove scoped constructor correspondence"`.

The next coherent slice is witness-preserving shift and substitution. It needs
explicit cutoff, binder-depth, and index bounds so insertion cannot capture a
variable or overflow an extracted `usize`. After that, bind the represented term
to one exact Vav quotation and owner, then extend Belle with explicit proof forms
whose elaboration produces that representation. The ongoing dCBPV work should
inform the later value/computation and dependent-sequencing boundary; these
simply typed constructor proofs do not settle that design.

## Capture-avoiding substitution correspondence (2026-09-15)

The next planned bridge now covers general shift, replacement, and leading-binder
instantiation in the detached scoped model. `ShiftPositions` describes the numeric
action of an intrinsic renaming. `shift_rep` proves that generated execution
retains the exact cached conclusion, node count, and depth while representing the
renamed derivation. Cutoff/depth and target-context/depth bounds justify every
extracted `usize` addition, including descent beneath binders. `Rebuild.lean`
connects canonical caches to exact constructor results.

`ReplacementSlot` indexes the selected occurrence by the actual argument
derivation and surviving occurrences by their exact target positions. Its
selected constructor enforces the argument's formula type. `ReplacementPositions`
lifts this relation beneath binders and is established for concrete leading-binder
instantiation. Generic renaming identity and composition belong to the shared
semantic `Derivation` module and apply to every atom type. Existing intrinsic
replacement, instantiation, and interpretation remain the semantic definitions.

`replacementError` independently follows the intrinsic derivation's recursive
construction order. It checks the function child, argument child, then enclosing
application, and checks node limits before depth at each rebuilt node. This
retains the first refusal even when another subtree or parent would violate a
different budget. Replacement can expand the tree, so original or final root
measurements alone are insufficient. Canonical same-type replacement preserves
each cached formula; rebuilding cannot introduce a formula-limit error.

`replace_rep` proves total modeled execution and exact classified refusal under
explicit binder and context arithmetic bounds. `instantiate_rep` discharges those
bounds from `ScopedRep`, preserves the exact copied output scope, and relates the
returned tree to the actual intrinsic substituted derivation. Separate exact
wrapper laws retain ExpectedBinder, ScopeMismatch, and TypeMismatch validation
order. Typed instantiation has acceptance/refusal iff theorems and can refuse only
node or depth limits. `instantiate_retains_witness` connects an actual accepted
output to the existing interpretation law, including substitution beneath binders.

The native property now compares exact first-error resource classification using
independently observed syntax and verifies exact output scope and input immutability.
Test-only snapshots check every stored subtree conclusion, node count, and depth
against syntax recomputation. A shift control covers one through sixteen nested
binders. A named control
constructs two failing subtrees whose order changes the result between Depth and
Nodes. Another checks successful replacement beneath a binder already at the
formula depth limit. The named Lean 7/9 example now also exercises the general
full-term instantiation contract. Thirty new exact axiom guards cover the new
proofs and the two generic semantic laws; no primitive assumption is added.

The runner copies and compiles one ordered list of all twelve handwritten probe
modules against a fresh extraction. Its scope now includes general constructor
and capture-avoiding substitution correspondence with exact refusals. The Rust
implementation, public Rust API, manifest/schema, dependency set, generated
production models, and Belle grammar remain unchanged. Native compiler/allocator
adequacy and reconstruction from arbitrary raw model states remain outside these
conditional correspondence theorems.

All eleven native tests pass at 4,096 property cases. Fresh pinned extraction
compiles all twelve handwritten modules with warnings denied and all 110 probe
guards intact. The complete before/after inventory agrees across 1,419 inputs;
39 artifact hashes include all fifteen compiled generated/support/handwritten
modules. The final independent source audit reports no P1/P2 findings after
closing the native per-node cache coverage gap.

The maintained Isabelle writer passes both extraction lanes, export, native
subject checking, local Lean replay, and mismatch/cancellation controls. Only
its input digest changes; packet, propositions, generated production models,
installation, and settings are unchanged. The complete
`+Issy +Minerva.Verification.Issy` build passes 1,960 jobs. Formatting, shell syntax,
local documentation links, and diff hygiene pass.

The review boundary is
`helen elenchus "feat(issy): prove capture-avoiding substitution correspondence"`.

Next, bind this retained derivation to one exact Vav quotation and owner/capture
relation, reusing the existing checked lowering and result-preserving evidence.
Only then add Belle proof forms that elaborate into that representation. The
ongoing dCBPV prototype should supply the later value/computation judgments;
these simply typed substitution laws do not introduce dependent effects.

The first bridge should use the existing arity-two `Parameter 1` selector. Retain
its exact checked source, lowering, bytes, and occurrence, then relate the intrinsic
environment to the witness/capture ordering of `Bound.continued`. Refine the actual
returned record and selection through the existing result-preserving certification
combinators. Equal outputs alone do not establish that structural relationship.

Generalizing beyond that fixture requires a deliberate boundary: Issy terms
include lambdas and allow 32 free positions, while the current Vav Boolean contact
is first order with at most eight parameters. Extracted record-value equality also
does not prove native borrow identity. Those representation and ownership choices
precede public Belle proof syntax or a general compiler.


## Proof provenance after the dev refresh (2026-09-15)

The three reviewed proof slices now replay on dev's observed all-path scalar
completion work. Git's merge backend replayed transport, constructor, and
substitution commits without conflicts; range-diff identifies all three patches
as unchanged. The refreshed base contains `ac55d41f` and its subsequent observed
scalar/cumulative proofs. No ledger conflict required Marcellus reconciliation.

Fresh scoped extraction passes all eleven native tests at 4,096 property cases
and the complete constructor/substitution proof lane. All 1,424 source hashes
and 39 artifact hashes match the verified files. The combined
`+Issy +Minerva.Verification.Issy +Desc` build passes 2,052 jobs.

The maintained Isabelle writer passes both extraction lanes, actual prover
export, native subject checking, local Lean replay, and mismatch/cancellation
controls. Its receipt changes only the input digest; the exported packet,
propositions, production models, installation, and settings remain unchanged.
This refresh preserves the existing theorem scopes and native-adequacy limits.

The integration review boundary is
`helen elenchus "chore(issy): refresh proof provenance after dev sync"`.
After that gate, fast-forward dev only while preserving its concurrent staged
and unstaged work and verifying the target's committed tip remains an ancestor.

The next proof slice remains the fixed second-slot selector bridge above.
External research prompts and address the later general owner-binding
and staging decisions. The public proof/capture grammar and a general dCBPV+
source calculus remain separate boundaries.

## Usable macro frontend and extracted caller, 2026-09-21

The production entry point is `issy::issy!`. It accepts Belle's existing
Boolean `definition` form and a `term` form using identifiers from surrounding
Rust. The companion procedural-macro crate depends on `issy`; the default
implication kernel remains independent and `no_std`. This additive API supplies
a usable frontend before the older proof-only quotation bridge. It does not
promote that private probe or add structured proof commands.

Both forms pass the existing bounded token and Vav admission boundaries before
emission. Each term reference becomes a distinct typed Boolean parameter, with
its original Rust identifier supplied at the call site. Spelling cannot safely
deduplicate hygienically distinct Rust identifiers. Consequently, the existing
eight-parameter limit applies to occurrences, including repeated references.
Captures are Boolean copies evaluated in source order before the body, including
unselected branches. This contract must be reconsidered before admitting calls,
field access, dereferencing, non-Copy values, or effectful capture expressions.
The expansion adds no runtime parser, evaluator, allocation, or proof objects.

The existing emitted-subject lane now extracts a real Cargo consumer of the
procedural macro. `scoped_second` evaluates `if first then second else second`;
Charon retains its actual `(first, second, second)` argument tuple. Two Lean laws
state its exact modeled return and extensional agreement with the existing
second-slot selector. Its three occurrence positions are not identified with
the selector's two-slot quotation. The extracted return proof uses no axioms;
no primitive model is added. A mutated capture must fail both native execution
and the corresponding Lean equation after fresh extraction.

This is the integration shape to retain for the dCBPV prototype: elaborate a
bounded source form, extract its actual Rust caller, and connect the generated
return to an independently stated meaning. General elaboration correctness,
Rust binding/hygiene adequacy, and native compiler adequacy remain distinct
obligations. The dCBPV prototype must supply its value/computation formation and
sequencing laws before this frontend can claim those judgments. Aeneas/Charon
supplies an implementation model, not those laws automatically.

The focused Issy/macro/Vav run passes 183 tests and doctests. The full workspace
passes 2,541 tests and doctests with nine ignored. Workspace Clippy and focused
rustdoc pass with warnings denied; the default `no_std` build and runnable macro example
pass. The emitted lane passes pinned extraction, its 1,933-job dependency build,
eight artifact controls, thirteen axiom guards, and all four semantic mutations.
The eleven Isabelle artifact/lifecycle unit controls and all 117 active ledger
tests pass. Two manifest/lockfile anchors are renewed without changing package
versions or existing claim scope.

The workspace precheck exposed a stale Horatio fake-compiler fixture from the
proof reorganization: it omitted the experiment imports that the production
gate now distinguishes by lane. The fixture now returns the real research root,
so research acceptance and foundation rejection are both exercised before the
partial-producer failure controls. All four producer cases pass; production
gate behavior is unchanged. The same reorganization removed the English prose
inventory used by a guard-count test. A compact TSV preserves all 563 retained
modules' historical counts, checked against their sources, while rejecting
missing, stale, duplicate, or malformed entries. The separate theorem guard and
debt checks remain unchanged; all 23 proof-hygiene tests pass. The 28 existing
claims that anchor this test receive append-only hash renewals; their contracts,
evidence policy, translation assumptions, and previous reviews are unchanged.
All 117 active ledger tests pass with these renewals and the two frontend
manifest renewals.

The full pinned Isabelle writer passes actual prover export, native subject
checking, local Lean replay, and artifact/mismatch/cancellation controls. Only
its input digest changes; the exported packet and propositions are unchanged.
The final replay after the baseline ledger renewal and crate metadata fix
also passes, with the same exported packet and propositions.

The baseline repair committed separately as `9ebea4fb`,
`test(horatio): align verifier fixture with research imports`. Helen's full
workspace checks and read-only review passed without findings; the user accepted
the 28 test-anchor renewals through `approba`. The Issy feature's review boundary
is `feat(issy): expose scoped Boolean macros`.

The next language decision is a minimal assertion form tied to an exact admitted
Rust subject. The existing implication kernel supplies successful-construction
soundness through `Issy.Inferred.valid`. It does not supply a Boolean assertion
checker: `Formula.Witness` interprets atoms as types, and interpreting an atom
as `Bool` admits both `true` and `false`. The closed identity derivation can map
`false` to `false`. Likewise, `Issy.Emitted.scoped_return false false` proves an
actual return of `false`, consistently with every existing correspondence law.
Both boundary examples were checked by Lean without adding library objects.

For a proposed assertion about a term `t`, the missing bridge has this shape:

```text
successful inference of Gamma |- Phi
actual capture environment rho for the emitted subject t
(meaning_rho(Phi) -> observed_claim(Exec(t, rho)))
-------------------------------------------------------
(all assumptions in Gamma hold under rho) -> observed_claim(Exec(t, rho))
```

`meaning_rho` here is a proposition interpretation, not the Boolean carrier
interpretation. The frontend must construct and justify the bridge from the
admitted term and assertion; accepting the desired implication as a caller
premise would leave the central obligation unanswered. For an unconditional
Boolean assertion, the context must be closed and the selected observation can
be `Exec(t, rho) = ok true`. Retained assumptions remain explicit preconditions.

The binding must preserve actual capture positions and hygiene. Matching formula
names, matching Rust types, and extensional agreement with the fixed selector
cannot identify another subject. Negative controls must reject an undischarged
assumption presented as an unconditional proof, a valid identity proof attached
to a false-returning term, and a swapped equal-typed capture. Reuse the existing
implication and scoped-substitution laws where these judgments match; do not add
proof-command syntax or a new runtime proof carrier before this bridge is chosen.
Arbitrary Rust assertions and general backend translation remain separate work.

A bounded alternative for Boolean assertions is to check all formal input
valuations: eight parameters give at most 256 cases. `Vav.checked_lowering`
relates accepted lowering evaluation to `sourceMeaning`. At this checkpoint,
the n-ary evaluator was private and the public vector interface deliberately
unary. The exact-arity application slice below supplies direct evaluation without
extending Issy's implication kernel or adding a second evaluator.
Start such an experiment with `definition` and its explicit DSL parameters.
Independent occurrence slots in `term` conservatively lose equal-binding facts,
so exhaustive checking can reject identities that rely on repeated captures
being the same Rust binding. Neither enumeration nor lowering soundness supplies
the missing general correspondence for emitted Rust. This is a candidate for
the next language decision, not a new assertion guarantee in this slice.

### Receipt portability, 2026-09-22

Integration into the main checkout exposed an input-inventory defect: the
Isabelle receipt included ignored Creusot build metadata and the Cubical source
cache. All 1,835 verified inputs matched the reviewed worktree, but 29 unrelated
cache files changed its digest. Snapshot traversal now prunes `proofs/target`,
`proofs/MinervaCubical/.cache`, and the existing `.lake` exclusion before descent.
It still includes new, untracked sources and similarly named source directories
outside these explicit build roots. Artifact changes cannot silently remove
source files from verification through Git ignore rules.

The snapshot regression exercises changed verification inputs, cache creation
and replacement, new source discovery, and similarly named directories. The
next frontend step identified here was a checked, exact-arity call into Vav's
existing Boolean evaluator, implemented below. A finite assertion decision with
source-level counterexamples remains next. That decision must preserve the distinction between checking
the admitted semantic term and proving arbitrary emitted Rust correct.

A separate exact-arity evaluator probe translated successfully with the pinned
Charon/Aeneas pair. `split_first` requires an unmodeled primitive in that pin;
`is_empty`, index zero, and range-from-one use existing models. Checked Lean
lemmas reuse `Evaluation.evaluate` for nonempty environments and handle closed
zero-arity terms separately. They prove wrong-length refusal and the correct
Boolean result for every well-scoped term, using only the existing
`propext`, `Classical.choice`, and `Quot.sound` foundation. The probe remains
outside the library until the public wrapper is extracted from production code.

Verification: all eleven Isabelle unit controls pass. The full pinned replay
passes both extraction lanes, Lean guards and mutation controls, actual Isabelle
export, native subject checking, and local model replay. Only the receipt's
input digest changes; its exported packet, propositions, installation, and
settings pins are unchanged. Review boundary:
`fix(issy): exclude build caches from replay receipts`.

### Exact-arity Boolean evaluation, 2026-09-22

Belle definitions now reach Vav's existing evaluator directly through
`definition.program().lower().apply(&inputs)`. Application borrows the argument
slice and allocates nothing. It checks the complete declared arity, including
unused parameters, and returns a Boolean or `boolean::ArityError` with expected
and actual counts. No quotation, vector owner, or additional evidence object is
needed for this pure operation. Existing vector and record interfaces retain
their stronger ownership and dependency roles.

The production method is included in the pinned Charon/Aeneas extraction.
`Vav.Evaluation.apply_refusal` proves that wrong-length inputs return the exact
error before evaluating even an arbitrary generated term.
`apply_meaning` proves successful execution against the retained term's meaning,
including arity zero. `lower_apply_source` composes the actual generated lowering
and application functions to recover the admitted source's meaning. Two private
lemmas reuse the existing evaluator law and discharge the closed-term case;
there is no second interpreter or new semantic carrier.

The proof premise remains source/term scope, supplied by existing admission
invariants and lowering laws. These theorems do not prove the Rust parser,
Belle-to-Rust emission in general, or native compiler adequacy. A single Boolean
result is not an assertion of universal truth. An assertion frontend should
start with explicit definition parameters, lower once, and check at most 256
valuations, reporting an actual semantic counterexample. Scoped `term` captures
remain occurrence-indexed and must not be silently identified by spelling.

Focused verification passes 187 Rust tests/doctests, Clippy with warnings denied,
all 23 proof-hygiene tests, pinned production extraction, and the 1,705-job
`Vav.Evaluation` build with all six axiom guards. Slot-order tests cover every
valuation through arity eight; Belle's existing property test also compares the
new application with its independent expression model. The full Vav/Issy build
also passes all 2,071 jobs. Both extraction lanes, emitted artifact and mutation
controls, and the full pinned Isabelle export/native check/Lean replay pass.
Only input digests change in the transport receipts; exported bytes and
propositions are unchanged. Independent read-only audit found no actionable
issue. Review boundary:
`feat(vav): verify exact-arity Boolean application`.

For assertions about emitted Rust, a candidate next bridge is to generalize the
existing actual-caller extraction lane to each admitted definition and prove the
selected observation over its finite argument domain. The execution statement
must name that generated caller with its actual arity and slot order. This would
provide a per-program proof without requiring generic emitter adequacy first;
feasibility and artifact binding must be checked before exposing a proof command.
The evaluator can find counterexamples, but cannot replace that execution proof.


### Native finite assertions, 2026-09-22

`assert definition name (x :: bool) ... where body` retains a named `const fn`
and checks every Boolean assignment in an anonymous constant. This follows the
finite-assertion direction above but checks the actual emitted Rust directly.
It avoids treating Vav semantic evaluation as a substitute for emitter adequacy.
Existing definition/term admission and Rust capture behavior remain unchanged.
No runtime checks, proof objects, or external processes are added by expansion.

The admitted scope remains zero through eight explicit Boolean parameters;
zero parameters have one case, eight have 256, and unused parameters retain
slots. Diagnostics include the definition and actual assignment. Rust const
evaluation rejects false assertions even for functions never called at runtime.
The public addition is one macro grammar form and const-callable output for that
form. The implication kernel and transport protocols are unchanged.

The extraction lane retains the actual expanded `implication_reflexive` function.
`Issy.Emitted.assertion_return` states that it returns `ok true` for every pair of
Boolean inputs, independently of native assertion success. General correctness
of Belle parsing, finite case generation, and native compilation is still outside
that concrete theorem. This is not an effect assertion or a dCBPV+ construction.

Focused Rust tests, Clippy with warnings denied, and all 23 proof-hygiene tests
pass. Native compiler controls cover closed, raw/Unicode, repeated-binder uses,
first/last valuations, and the full eight-input boundary. Pinned caller extraction
and its axiom-free assertion theorem pass. All eight artifact controls and five
semantic mutations pass, including rejection of a false extracted assertion
result. Replay controls now read the candidate generated files during a writer
run, retaining committed fixtures for standalone controls; otherwise new
function declarations were tested against stale generated files. Full pinned
Isabelle replay and the full 2,071-job Vav/Issy build pass. Replay covers
both extraction lanes, actual export, native subject
checking, and model replay. Its packet and exported propositions are unchanged;
only source-input digests change. Independent read-only audit found no remaining
actionable finding. Review boundary:
`feat(issy): check finite Boolean assertions at compile time`.
Next: assess how to bind an arbitrary asserted definition's actual extracted
caller to a generated finite Lean theorem without manual fixture transcription.


### Generated per-definition caller proofs, 2026-09-22

The next step is a reusable `check-assertion.py SOURCE NEW_OUTPUT_DIRECTORY`
runner. It preserves an ordinary admitted Belle definition, invokes the actual
`assert definition` macro, and adds one fresh, qualified Rust wrapper. Pinned
Charon/Aeneas extraction supplies the caller model; a generated finite-case Lean
theorem proves its result is `ok true` for every Boolean input. This removes the
need to write a new fixture and theorem by hand for each definition. Runtime and
public library APIs are unchanged.

A raw-name probe exposed an existing backend limitation: `r#match` became an
unescaped Lean keyword. The runner now retains original LLBC and sets only the
backend's function rename metadata and local display-name fields in a separate
copy. A whole-model comparison after erasing those fields rejects changes to
identities, types, calls, and bodies. The named copy and original are retained
for review; generated Lean bodies are untouched. The naming adapter remains in
the translation trust boundary, rather than being presented as a new adequacy
theorem or silently excluding admitted raw/Unicode identifiers.

Focused Rust tests, Clippy, all 23 proof-hygiene checks, six adapter tests, and
the full 2,071-job Vav/Issy build pass. The integration matrix passed closed,
raw, Unicode, wrapper-name collision, argument-shadowing, and every arity up to
eight (256 inputs). False assertions and source/model changes published nothing;
a false extracted model independently failed its generated theorem. Fixed
emission replay and the full pinned Isabelle round trip pass, including artifact,
mismatch, cancellation, native subject, and model replay controls. Generated
fixed-subject definitions and exported propositions are unchanged; their input
digests are renewed. Helen's workspace formatting, Clippy, tests, and read-only
review pass with no actionable findings.

The read-only audit found no semantic defect. Its resource/provenance findings
led to isolated Cargo output from the first caller build, recorded and rechecked
translator commits/toolchain, and one source contact per function. The empty
Types module correctly has no contacts. Partial output directories are retained
on publication failure and carry no completed result; publication does not
overwrite existing files. This documented failure behavior does not require an
atomic directory transaction. The runner reuses existing pins, lock checks,
bounded subprocess cleanup, and source snapshots; no dependency or manifest is
added.
Review boundary: `feat(issy): generate proofs for Boolean assertion callers`.
Next: assess whether this artifact boundary can name useful observations of an
existing extracted effectful caller without claiming a general effect analyzer.

### Belle selection into an actual cell update, 2026-09-22

The maintained Cargo caller now computes a value using a scoped Belle term and
executes the existing Vav/Vave cell replacement against one borrowed pair field.
Its contract includes old/current observations, final stored value, and an
arbitrary preserved frame. Disabled selection retains the old value but still
performs one replacement. No macro grammar or production API is changed.

`Issy.Emitted.replacement_return` and `replacement_agrees` compile in the maintained build,
with axiom-free guards. The latter compares the complete observation with the
existing `Vav.Cell` model. Charon transparently includes only the two production
cell modules; opaque external templates are refused. A pure nongeneric helper
avoids the pinned backend's failure to infer an erased frame parameter on a
closure nested in a generic caller. Generated Lean bodies are never rewritten.

The fixed consumer adds existing Vav/Vave dependencies; per-definition assertion
consumers remain macro-only. Both dependency profiles are checked against the
lockfile, and source snapshots now include the new local dependency closure.
A unit test also resolves its temporary path before source-contact comparison,
so the assertion tests work under macOS's default symlinked temporary root.

Verification: all eight native Boolean cases preserve the frame allocation;
nine artifact tests and eight semantic rejection controls pass. The new controls
reject wrong selection, wrong previous value, and stale final state independently.
Six assertion-runner unit tests, eleven Isabelle-runner tests, and twenty-three
proof-hygiene tests pass. The 2,071-job Vav/Issy Lean build and full pinned Isabelle
export/native/model replay pass. A separate four-input assertion run retains its
macro-only dependencies. The read-only audit found no actionable issues.

Helen identified a missing explicit build dependency for `Vav.Cell.Proofs` in
the emitted replay. The runner now builds it before invoking Lean, so the
comparison cannot rely on preexisting cell artifacts. A replay with all task-local
cell artifacts moved aside rebuilt Types, Funs, and Proofs and passed every
artifact and semantic control.

This establishes one compiled effectful caller under the existing translation
assumptions, not effect inference or dCBPV+. The theorems observe values and final
state, not pointer identity, destructor behavior, or physical store instructions.
Review boundary: `feat(issy): verify compiled cell replacement`.
Next: choose a compact postcondition notation that can refer to actual input/output
observations without hand-built witnesses.

### Process readiness before interaction extraction, 2026-09-22

 is pending. The user's next direction is to develop the existing process
calculus as an interaction model for Issy. `ScopedSource` already provides
finite synchronous prefixes, scoped name passing, restriction, and parallel
composition. Its decreasing rank excludes infinite reductions but does not
exclude a blocked terminal state.

`ScopedSourceOffers` now computes an exact current-offer view and distinguishes
finished, enabled, and blocked states. The equivalence with the existing `Step`
relation holds for arbitrary states. Set deduplication preserves this existential
readiness question; it does not preserve multiplicity or reconstruct successors.
The parallel law accounts for local readiness and matches across components.
Existing rank and completion results yield a bounded path to either finished or
blocked, with no deadlock-freedom claim.

The examples cover guarded partners, distinct channel origins sharing a binder
index, individually blocked components enabling each other, duplicate offers,
and equal current offers followed by different readiness outcomes. No Rust API,
macro grammar, runtime evidence object, or process-extraction claim is added.
The 716-job focused build, all 18 new exact axiom guards, the 2,941-job
MinervaOrder build with dependency/axiom-provider checks, and all 23
proof-hygiene checks pass. The read-only audit found no material issues.
The full pinned Isabelle export/native/model replay also passes; its input
digest is renewed for the new mathematical sources. Runtime artifacts and
exported propositions are unchanged.

Review boundary: `feat(proofs): classify scoped process readiness`.
Next: identify one supported Rust communication primitive and justify its
interaction summary against its actual blocking behavior. A source-to-process
bridge must preserve enabledness and distinguish successful completion from
blockage; ordinary step simulation alone is not that contract. should
inform the analysis choice, and the compiler/proof interface.

Update, 2026-09-28: the first supported primitive is a local `static`
`std::sync::Mutex` in straight-line entry functions, under profile
`static-mutex-straight-line-v1`. Its interaction summary is the sequence of
`lock` calls and guard releases that horatio reads from the pinned ULLBC. The
test adapter `minerva/src/kripke_fixtures/locks.rs` lowers that sequence to the lock
model, where an acquire is enabled only while its lock is free and a finished
thread is distinct from a blocked one. The adapter maps each verdict back to
source sites. A re-acquire by the holder does not return, so the adapter ends
the thread there. No proof supports the reading; `minerva/src/deadlock/mod.adoc` states
the premises.

### Process module ownership, 2026-09-22

The scoped process calculus now lives under `Minerva.Process.Scoped` in the
independently built `MinervaProcess` library. Its six modules own syntax/reduction,
support, guards, local concurrency, readiness, and examples. `Minerva.Process` exports
the laws without importing examples; the default `MinervaProcess` target still
builds every process module. The legacy `MinervaOrder` umbrella no longer exports
this family. Import paths and declaration names deliberately change; no runtime
API, reduction rule, theorem premise, or axiom set changes.

The import gate restricts process semantics to its own subject, Lean, Mathlib,
and four named legacy transition foundations. It checks those foundations under
a stricter rule that forbids importing process syntax or other legacy subjects.
This closes indirect dependencies despite Lean reporting only direct source
imports. Guard counts move with the proofs, and proof hygiene checks all public
process theorems. The process README records ownership, limits, and migration;
`proofs/AGENTS.md` carries the placement rules into subsequent proof work.

The focused 720-job build and 25 proof-hygiene tests pass. A normalized comparison
confirms the six proof files change only imports, name qualification, and axiom
message whitespace. The read-only audit found no material issues. The 3,501-job
MinervaProcess/MinervaOrder/Minerva verification passes, including import and
axiom-provider checks. Upstream Aeneas warnings are unchanged. Replay exposed
the cost of invoking Lake separately for every dependency query. The verifier
now resolves the pinned workspace's source path once, then invokes the pinned
Lean directly for each source. Four measured queries produced identical output;
the full import audit, including rejection fixtures, passed in 41 seconds in the
scratch comparison. No source, dependency rule, or package check is skipped.
The original replay timeouts and cancellation rules remain unchanged.

The full extraction check passed all eight semantic rejection controls, then
correctly rejected the stale emitted-source receipt after the verification input
changes. Regeneration and the final pinned Isabelle export/native/model replay
pass. Both input digests are renewed; generated bodies, exported propositions,
and runtime artifacts are unchanged. The optimized verifier also passes the
3,501-job build with import and axiom-provider checks. Read-only review found no
loss of dependency coverage from reusing the source search path.

Helen's first run stopped in the verifier-stream regression harness before
review. Its fake toolchain now models the process fixtures and direct Lean
invocation. The focused test passes, including a new partial-output failure from
source-path resolution; checked producer failures still propagate unchanged.

The second run stopped before review on 45 stale anchors in the Lake manifest
and shared hygiene test. The sanctioned reconciliation tool appends 28 renewals
(3390-3417), retaining claim scope, assumptions, evidence grades, and the prior
checkpoint. All 117 active Marcellus tests pass; eight maintenance controls remain
ignored. The refreshed Isabelle input receipt passes the full pinned extraction,
export, native-subject, mismatch/cancellation, and local-model replay. A separate
read-only audit found no claim or history changes beyond these renewals.

Review boundary: `refactor(proofs): isolate scoped process semantics`.
Next: migrate the generic transition foundation and its declaration consumers
as a separate mechanical slice, then remove the four legacy exceptions. The
four-file core has 21 direct importers and 28 additional namespace-extending
files; its declaration migration must update these consistently. The wider
`Spine` family has domain-specific dependencies and must not be moved wholesale. Further process development should use this owning namespace.


### Sequential compiled cell observations, 2026-09-22

The process migration passed Helen and was integrated as `9f7621b0`, preserving
the main checkout's pre-existing patches. A scratch Mutex probe then confirmed
that Charon retains precise guard destruction while the pinned Aeneas value
model erases implicit release. Native release controls pass. Concurrency
observations therefore need an interpretation before that erasure; no mutex
admission or deadlock-freedom claim follows from those generated value models.

The next maintained slice extends the actual Belle/Vav/Vave caller lane.
`replace_twice` feeds the first returned previous value and resulting state into
the second call. `try_replace_selected` can return a named Rust error after
mutation. Both Lean contracts observe the complete generated result and final
state, retaining an arbitrary frame. Both reuse `replacement_return` and record
exact `[propext, Quot.sound]` guards. No production API, runtime witness carrier,
macro grammar, primitive model, or general contract-attachment claim is added.
The generated declaration/source allowlists include both callers and the error
enum. Three new negative controls re-extract source mutations for the wrong
second input, stale intermediate state, and rollback on rejection.

Regeneration passes the 1,936-job dependency build, four native tests, nine
artifact controls, and all eleven semantic rejection controls. All 25
proof-hygiene tests pass. Self-review tightened the rejection diagnostic range
to end at the theorem's namespace boundary, excluding later axiom guards;
regeneration with that adjustment also passes. The pinned Isabelle replay passes
re-extraction, current dependency builds, artifact/mismatch/cancellation controls,
the actual Isabelle export, native subject control, and local model replay.
Independent read-only review and Helen passed without actionable findings;
the slice was committed as `42046fef`.
Review boundary: `feat(issy): verify sequential compiled cell effects`.
Next: attach independently specified observations to compiler-resolved Rust
function identities. The Boolean-only assertion runner does not yet provide
that typed binding, and concurrency requires a separate effect-preserving view.

The intended authoring direction is an invariant beside ordinary Rust, with
the proof context derived from its compiled declaration. The macro collects the
property; compiler output resolves its subject and types; verification proves
the relationship. Source annotations alone do not establish invariants. Entry
and final values must be distinct logical observations, without requiring native
clones. A successful postcondition may refine the actual return for Vav's
dependent interpretation; failure, divergence, and termination obligations keep
their existing meanings. Existing certification erasure laws consume established
evidence, rather than discovering it. Users should not reconstruct a Vav program
or carry runtime proof objects to connect these steps.

### Compiler-linked postcondition contexts, 2026-09-22

The sequential/error caller slice passed Helen and was integrated as `42046fef`.
The user clarified Horatio's intended role as the compiler-facing interpretation
of LLBC for Vav and prover backends; reviewed repairs are one existing application.
Issy owns source authoring and diagnostics. Aeneas retains its existing role in
functionalizing supported borrowing and computation.

Pinned Charon already links nested postconditions to their enclosing functions
using reciprocal declaration IDs and specification-source metadata. A scratch
Rust/Charon/Aeneas/Lean experiment verified one borrowed mutation and rejected a
false predicate and incorrect write. Native controls passed; the successful
theorem had no axioms. Its argument mapping was handwritten.

The next slice moves that mapping into Horatio's explicit `boolean-cell-v1`
interpretation: entry arguments in source order, normal return, final mutable
cell. It checks the signature and parameter identities, then retains the exact
document with source/predicate IDs and observation roles. This is compiler
context, not proof of a contract or admission of arbitrary effects. The maintained
integration control generates its Lean obligation from the report, including a
case with the mutable argument moved to the first position. Both variants prove
without axioms; a false predicate and changed write fail at the intended proof.
The fixture checks the complete entry/return/final argument order. Its 1 MiB
artifact limit is intentional and narrower than Horatio's general input limit.

Verification: all 116 Horatio tests, Clippy, and the pinned contract integration
passed. The ledger renewal updates three shared entry-point anchors for two
existing claims; assumptions, claim scope, and prior history remain unchanged.
Ledger tests passed (117 active, eight ignored). Existing emitted extraction
replayed with its nine artifact controls and eleven semantic rejection controls;
the focused Lean build passed (1,936 jobs). Full pinned Isabelle replay passed,
including artifact, mismatch, cancellation, theorem export, and Lean replay
checks. Helen passed without actionable findings; committed as `b3c2bf22`.
Review boundary: `feat(horatio): derive compiler-linked contract contexts`.

Next: use this compiler-linked context to elaborate a property beside ordinary
Rust through Issy, retaining the complete generated return when extending beyond
Boolean cells. In particular, `(RustResult Value Error, FinalState)` must retain
its final state on both Rust outcomes. No new dCBPV rule is assumed by this work.

### Source-authored postconditions, 2026-09-22

The public `issy::post` attribute elaborates `|returned| predicate`
beside an ordinary Rust function. Parameters name entry observations, except the
single mutable Boolean parameter, which names the final cell; `old(parameter)`
selects entry state. The initial signature and expression grammar match the
existing Boolean-cell verification profile. Parsing is bounded before recursion.

Expansion preserves the body and places the generated Charon predicate in an
isolated verification-only block. Native execution adds no checks, snapshots, or
proof objects. Authoring binds names to the signature; Horatio resolves the actual
compiled declarations and types. Normal compilation does not prove the property.
The shared `syn` dependency now explicitly requests its already-used `full` feature;
no dependency version changed. Consumers declare the `issy_verify` configuration.

The integration control now compiles the actual procedural macro separately under
native Rust and Charon's pinned nightly, using locked dependency versions and
separate target directories. It generates Lean obligations from Horatio's report.
Positive controls exercise mutable-input positions and generated-name collisions;
false predicates and wrong writes must fail at the intended proof. Translation
adequacy remains trusted. No runtime invariant inference or concurrency claim is
introduced.

Verification: all 59 focused Issy/macro tests and doctests, strict Clippy, three
positive native/Charon/Aeneas/Lean controls, and both negative proof controls
passed. Existing emitted extraction passed its 1,936-job Lean build, nine artifact
checks, and eleven semantic rejection controls without generated-code drift.
The complete pinned Isabelle export and Lean replay also passed. Independent
review led to absolute qualified Boolean paths and explicit compiled hygiene
coverage; no in-scope finding remains unresolved. Helen's result is recorded
with the slice's review artifacts.
Review boundary: `feat(issy): author compiler-linked Rust postconditions`.
Next: turn the fixture path into an explicit per-source verification command,
reusing `check-assertion.py`'s publication and source-identity discipline. Keep
source capture, observation elaboration, and backend proof checking distinct;
then extend complete generated returns beyond Boolean cells without losing state.

### Submitted Rust postcondition runner, 2026-09-22

The per-source runner accepts an annotated standalone Rust function, freezes its
source and locked consumer, and compiles it natively and through pinned Charon.
Horatio's new `compare_native` operation checks the subject before and after
verification configuration, retaining executable structure, types, source text,
target information, and extraction options. The narrower comparison admits one
nonrecursive subject and its linked predicate. It normalizes only the documented
compiler metadata and checks the declaration grouping explicitly. No Rust runtime
API or dCBPV rule changes; the new Horatio method and CLI are public additions.

The compiler-derived context generates an obligation about the complete return
and final cell. Declaration display paths and local names are canonicalized in a
separate LLBC artifact, with full comparison modulo that metadata. This handles
nested predicates under raw and Unicode names without editing generated Lean.
A successful run publishes source, configuration, both extractions, context,
models, theorem, exact axiom guard, and report only after input rechecks.

The first negation probe exposed `propext` in Aeneas's proposition-to-Boolean
coercion. The runner now admits only an empty axiom set or exactly `[propext]`,
records the actual set, and checks it again in the published `Axioms.lean`.
This preserves generated definitions and names the logical dependency separately
from compiler/translation adequacy. It does not establish arbitrary build
configuration equivalence or concurrency guarantees.

Review assessment: the proposed call-closure gap was invalid for this admission
boundary. Inspection of pinned Charon confirmed that ordinary reachable callees,
including opaque declarations and function-pointer targets, occupy declaration
slots and are excluded by the count/group checks. A cfg-dependent helper is an
actual negative control. Non-specification attributes now remain compared after
removing only the linked postcondition. Extraction modes use separate build
directories. Exact control-key recognition is intentionally conservative under
the pinned schema: unknown fields are retained, not erased by a broad heuristic.

Verification so far: all 120 Horatio tests, strict Clippy, eleven runner/adapter
unit tests, six actual positive proofs, four intended rejection controls, and
source/model mutation publication refusals pass. The eight-input program checks
all 256 assignments. The CLI change requires two existing ledger anchor renewals;
claim scope and assumptions remain unchanged. All 117 active ledger tests pass.
The full pinned extraction and Isabelle export/replay, including existing
artifact, semantic-mutation, mismatch, and cancellation controls, also pass.
Independent review found no remaining P1/P2 issues. Helen's final result is kept
with the corresponding review artifacts.
Review boundary: `feat(issy): verify submitted Rust postconditions`.
Next: extend the source-attached path to complete generated Rust result carriers,
retaining final state on error, and keep logical contract assumptions distinct
from compiler-derived bindings as Isar-style proof contexts grow. supplies
the external review brief for interpretation and observation correspondence.

### Complete return observations, 2026-09-22

`post` replaces the public `postcondition` attribute and `expand_post` replaces
`expand_postcondition`. Charon's specification metadata retains its compiler
spelling. This is an intentional public API break with no compatibility alias.
The existing Boolean profile remains; a second closed profile admits the standard
`Result<bool, bool>` return and exhaustive `Ok`/`Err` payload observations.
Payload binders cannot shadow observations or escape an arm. No caller assembles
an evidence object.

Horatio resolves the actual standard enum, its generic arguments, discriminants,
and payload positions. Native comparison retains its declaration alongside the
function. The runner proves the predicate over the complete generated return and
final cell, including mutation before Rust `Err`. Outer Aeneas failure remains a
separate outcome and cannot satisfy the theorem. The first actual compiled probe
passes all eight input cases without changing generated Lean definitions.

Verification: all eight positive generated proofs, seven semantic rejection
controls, both publication mutation controls, and a separate shadowed-Result
rejection pass. Horatio's full test suite and focused strict Clippy pass. Review
confirmed that broader context inspection intentionally differs from standalone
execution admission; a nonzero type-slot control protects that boundary. Rust
name resolution is deliberately deferred to compiler inspection. Neither finding
was a soundness gap. Complete pinned extraction and Isabelle export/replay pass,
including artifact, mismatch, cancellation, and local-model controls. Independent
review found no remaining P1/P2 issues. The two renewed ledger anchors retain
their claims and assumptions; all 117 active ledger tests pass.
Review boundary: `feat(issy): verify fallible Rust postconditions`.
The following slice migrates the macro and library package names; generated
runtime refinement remains an explicit future capability, not a guarantee of `post`.

### intake: observation boundaries, 2026-09-22

Retain Aeneas for supported value and borrowed-state interpretation. Concurrency
properties additionally need an operational view preserving guard destruction,
blocking, and exceptional exits. Safety trace inclusion alone does not establish
progress: an abstraction must not invent a step from a concretely blocked state.
No universal process IR or new caller-facing evidence hierarchy is implied.

A fresh probe compiled the report's Rust examples with Rust 1.98 and extracted
its early/late-release pair with pinned Charon `--ullbc --precise-drops`.
The first wrapper drops its guard before `recv`; the second drops after it.
Unwind edges are retained. Mutex acquisition, receive, and guard destructor
bodies remain opaque. This establishes accessible compiler observations, not
primitive semantics, scheduler progress, or deadlock freedom. The report's
Python models and illustrative prover snippets do not supply those proofs.

The next concurrency experiment should establish the bounded safety property
that no admitted blocking call occurs while a tracked mutex guard is held,
with actual early/late-release rejection controls and explicit primitive models.
Call summaries must retain the caller's incoming held resources; an empty entry
set requires justification, rather than becoming an implicit default. Poisoned
mutex errors can contain an acquired guard; model that carrier or justify the
initial unpoisoned state and panic-free environment premise.
Use the existing extraction flags first; require a custom paired-capture hook
only if a demonstrated cross-view correspondence gap needs it. Keep final values
and effects correlated when combining views. The report's no-monitor baseline
is not a language-wide restriction: generated runtime support must be verified
as part of the elaborated executable, never supplied only under verification cfg.

### Macro and library package ownership, 2026-09-22

The preceding fallible-postcondition slice passed Helen without actionable
findings. The public procedural-macro package is now `issy`; the ordinary library
is `belle`. Frontend implementation and its optional feature are both named
`frontend`, yielding `belle::frontend`. Consumers use `issy::issy!` and
`issy::post`; extraction and checking tools use the ordinary library directly.
These are intentional package, module, and feature API breaks without aliases.
Lean namespaces, extracted crate identities, admitted syntax, runtime behavior,
and refusal contracts are retained. Focused verification passes 61 Rust tests
and doctests, strict Clippy/rustdoc, the default dependency-free library build,
31 Python boundary tests, and 45 local documentation links. Core and certificate
regeneration change source comments only. Emitted-caller regeneration passes
all eleven semantic rejection controls. Four shared manifest/lockfile anchors
were renewed for two unchanged claims; all 109 selected ledger tests pass.
The initial Lean replay encountered a full build volume; the repeated check
passed after disposable task build artifacts were removed. Scoped constructor
and substitution correspondence pass. Submitted-source verification passes eight
positive proofs, eight semantic rejection controls, and both publication-mutation
controls through `issy::post`. Full pinned Isabelle export and local-model
replay pass, including extraction, artifact, mismatch, and cancellation controls.
Independent package review found no actionable issues. Generated Lean changes
are confined to source-location comments; the emitted Rust and Agda subject
hashes are unchanged. Helen's result is recorded with the review artifacts.
Review boundary: `refactor(issy): separate macro interface from Belle logic`.
Next: pursue the bounded guard-release observation experiment against the
existing precise-drop ULLBC output, with modeled primitive effects and explicit
refusal for unsupported calls.


### Compiler control observations, 2026-09-22

Horatio now exposes a read-only precise-drop ULLBC control view for Issy's next
concurrency profile. It retains complete source blocks and concrete callee IDs,
with separate normal and unwind successors. Bounded parsing refuses indirect
calls, missing/dangling successors, conditional drops, inline assembly, and
unsupported terminators. Cycles are retained without path enumeration.
This is source topology only: no statement-effect interpretation, primitive
classification, shared-type validation, or concurrency theorem is implied.

The pinned compile-only probe distinguishes early and late guard destruction
and retains an incoming guard case. It also checks refusal of actual indirect
calls and a removed unwind successor. Its output pairs the unchanged ULLBC with
source/control reports and hashes. Fixture declaration selectors are regression
checks, not a primitive-effect resolver. The existing Aeneas value interpretation
and generated Lean namespaces remain unchanged.

Independent review tightened the fixture selectors to the particular guard place
and receiver argument, with an unrelated-destructor negative control. The shared
CLI reader now rejects leaf symlinks, special files, and oversized files before
reading; its nonblocking open prevents waiting on a FIFO. This intentionally
narrows all CLI input commands to regular files on the already supported
Apple/Android/Linux filesystem boundary. Compact report output is capped at
64 MiB. The probe records current source hashes; it does not claim historical
fixture identity, so no separate expected-source hash is needed for this test.

Next: interpret guard-bearing Rust values and moves in one admitted profile,
including incoming guards and poisoned Result carriers. Establish primitive
identities and effects before claiming no held guard at a blocking call. Keep
that safety result distinct from deadlock freedom and from source adequacy.
Verification: all 136 Horatio tests pass (one historical rustdoc is ignored),
including ten control tests and three bounded CLI-input tests. Strict Clippy and
rustdoc pass. The pinned extraction probe passes all ordering, incoming-guard,
indirect-call, missing-unwind, and wrong-destructor-place controls. Its successful
receipt matches the final inspector and fixture sources. Three shared entry-point
anchors were renewed for two unchanged claims, appending reviews 3426-3427;
32 focused ledger tests pass. Pinned Isabelle export, native-subject controls,
and Lean replay pass. Only the receipt's input digest changes; generated models
and theorem artifacts remain identical. The first Helen run stopped during workspace Clippy because its
private target on the primary disk ran out of space; review had not started.
The next run correctly rejected the stale entry-point anchors, which are now
renewed. The subsequent gate outcome is retained in Helen's review artifacts.
Review boundary: `feat(horatio): retain precise ULLBC control observations`.

### Compiler-derived field carriers, 2026-09-22

Derive proof context from the compiler subject before introducing annotations.
The precise ULLBC storage view substitutes concrete type arguments through
transparent fields and variants. Its graph retains opaque nominal nodes,
reference targets, all Result alternatives, and incoming argument roles.
Regions and trait evidence are deliberately absent from shape equality; the
original document remains necessary for Rust typing and lifetime claims.

Pinned Charon can expose `PoisonError<T>`'s actual private `data: T` field with
one targeted include. The probe compares default opacity with that transparent
capture, including incoming LockResult and returned poison carriers. No
handwritten poison-wrapper model or caller-supplied resource certificate is
needed to recover that field structure. Raw ULLBC uses Bound(0,i) declaration
variables; `--unbind-item-vars` changes them to Free(i). The view follows the
recorded option and rejects binder crossings. This is separate from the older
Aeneas-oriented Result<bool,bool> contract, whose input uses unbound variables.

Sharing is retained with bounded substitution caches. Unknown fields remain
unknown, including parameterless opaque types; generic arguments alone never
become ownership evidence. Recursive carriers and unsupported type constructors
are refused rather than approximated as empty. No existing Aeneas lowering or
Lean model is replaced by this descriptive graph.

Next: interpret moves, variant selection, and precise drops over these carriers
for the scoped guard-held-at-blocking restriction. Its primitive semantics and
initial resource interpretation remain obligations. A successful shape report
is not a liveness result, and the future restriction is not deadlock freedom.
Verification: 151 Horatio tests pass, including generic-position properties,
shared-substitution, opacity, binder, signature, recursive-shape, and resource
bound controls. Strict Clippy, rustdoc, formatting, and the pinned compiler probe
pass. Two shared CLI anchors were renewed with unchanged claims and assumptions;
32 focused ledger checks pass. Pinned Isabelle export, native-subject controls,
and local Lean model replay pass; only the receipt input digest changes.
Independent review found no correctness blocker. Its scope-label correction and
mixed-variant/builtin/recursive-reference regression suggestions are applied.
Unchecked erased evidence is intentional, not a Rust typing assertion; CLI
serialization retains the existing 64 MiB bound, while this smaller shape graph
has its own stricter size bounds.
Committed as `1ae8c97f` after Helen review and authorized risk acceptance.
Review boundary: `feat(horatio): derive compiler field carrier shapes`.

### Parametric generated guard transfers, 2026-09-22

Use Aeneas's existing value interpretation before introducing a separate move
interpreter. The actual Rust poison-error move, guard swap, and lock-result relay
translate without external function models. The pinned external guard type is
abstracted into an explicit arbitrary type family; generated bodies are retained.
Six axiom-free Lean laws preserve complete returned values, tuple positions, and
the guard inside an error. This introduces proof-local modules only; Rust public
APIs, macro expansion, and admitted Issy syntax are unchanged.

The checker captures precise-drop ULLBC and Aeneas-oriented LLBC from the same
source. It retains both, their compiler-derived control/storage views, raw and
prepared models, hashes, and proof logs. A fresh Rust mutation reversing tuple
order compiles but must fail the named swap theorem. A compiled-declaration audit
requires all six axiom-free laws, including when a removed law and its local
guard remain as comments. Evidence is saved before models are adopted. Independent
review identified these inventory and publication-order gaps; both are fixed.

These are value laws, not native ownership or lock semantics. The adapter and
translation remain explicit trust boundaries; matching captures do not prove
operational equivalence. No caller constructs a guard certificate. Next: connect
compiler-observed moves and precise drops to a scoped held-resource analysis,
with justified primitive effects and caller entry state, then reject the real
held-guard-at-blocking example. That safety restriction remains distinct from
deadlock freedom. Review boundary:
`feat(issy): verify parametric guard carrier transfers`.

Verification: fresh pinned extraction reproduces the models and rejects the
changed Rust swap. The 1,969-job Issy correspondence build, 25 proof-hygiene
tests, six adapter/inventory/publication tests, 17 existing assertion/process boundary
tests, and the precise-drop compiler probe pass. All 109 active ledger tests
pass after 28 guard-sentry renewals; prior claims and assumptions are retained.
The full pinned Isabelle/extraction replay passes, including artifact, mismatch,
and cancellation controls. Only its input digest changes; theorem and certificate
bytes are unchanged. Helen's workspace checks and read-only review passed with
no actionable findings. The final gate outcome is retained in its review artifacts.

### Conditional guard flow, 2026-09-22

Interpret the compiler-derived storage/control views at actual blocking sites.
The first profile follows owned `MutexGuard<bool>` leaves through tuples,
transparent poison errors, Result variants, moves, and precise drops. A bounded
worklist unions possible holds at joins; discriminants narrow only their named
carrier and are invalidated by relevant writes/moves. Storage death never
releases a guard. Normal destructor return removes the dropped leaves; unwind
retains them conservatively. Primitive identities resolve through external
nominal owners and trait implementations, not leaf spelling or fixed slots.

The real early/late-release examples now differ at `recv`. Incoming lock results
retain both their success and poison payload possibilities. Reports require an
explicit ambient-caller analysis even when their local sets are empty. Unknown
calls, hidden owned carriers, copies, and overwrites refuse; analysis bounds
never truncate a resource set. No caller assembles evidence and no Issy syntax,
macro expansion, or production execution changes.

This remains a conditional inspection profile, not a soundness theorem or a
native blocking/deadlock guarantee. Well-typed pinned compiler input and the
modeled primitive contracts are explicit assumptions. The existing parametric
Aeneas carrier laws remain value laws, not a correspondence proof for this
interpreter. Next: prove the held-resource transfer invariant and connect the
inferred entry requirement to caller composition before exposing an Issy claim.

Verification: all 168 Horatio tests pass, including 17 guard-flow regressions and
move-chain properties. Fresh pinned Charon captures reproduce early/late release,
incoming carriers, and transfer roots; storage-death, unwind-to-wait, opacity,
and wrong-owner controls pass. Strict Clippy, rustdoc, formatting, and all 109
active ledger checks pass. Independent review found eager successor cloning
before the work-budget check; propagation now streams and charges each edge
before cloning, with a wide-switch regression. No other actionable finding
remains. Two shared CLI anchors are renewed without changing their claims.
Pinned Isabelle export, extraction, native controls, and model replay pass;
only the receipt input digest changes. Review boundary:
`feat(horatio): track owned guards at blocking calls`.

### Extractable production guard state, 2026-09-22

Extract the actual state operations before proving a separate approximation.
Pinned Charon's inherent-method selectors can emit no functions, while mutable
iterator combinations and Aeneas's `Cloned` trait translation fail on the first
join implementation. Private free roots, indexed discriminant loops, and direct
ordered-set insertion let both production operations translate together without
editing LLBC or generated Lean bodies. Equal-domain join and removal invariants
receive property tests; unequal-vector prefix behavior remains unchanged.
No public API, Issy syntax, report schema, or analyzed-program behavior changes.

`horatio/tests/probe-guard-state.py` retains a fresh production Cargo extraction,
raw Aeneas output, source/tool identities, and the unresolved external inventory
outside the checkout. It checks actual root bodies and declarations, rejecting
empty, opaque, duplicated, commented, or differently namespaced roots.
This establishes translation availability only. No external template is adopted
as a Lean axiom, and no analysis-soundness or deadlock theorem is claimed.

The capture requires two collection types and thirteen external functions.
Existing Epoch and Station models cover several, but importing both function
modules collides on a generated VersionVector declaration. Next: isolate the
reusable library models from those domain-generated imports, then prove the
generated join/removal laws including discriminator provenance. The proof must
state the equal-local-domain invariant; arbitrary unequal vectors do not form
the intended join semilattice. The full worklist invariant and caller entry
composition remain required before exposing an Issy safety assertion.

Review boundary: `refactor(horatio): make guard state operations extractable`.

Verification: all 171 Horatio tests pass, including three state-algebra tests;
strict Clippy and formatting pass. Fresh production Charon/Aeneas extraction
emits both real roots and the required helper bodies. Nine audit-control tests
reject missing, opaque, duplicated, commented, and unchecked captures. The
existing fresh compiler guard-flow probe passes its ordering, transfer, poison,
storage-death, unwind, and refusal controls. No generated Lean model is adopted
by this slice; compiling an external template is deliberately not reported as
a proof. Helen identified an assumption that the untracked Cargo config exists;
the snapshot now records absent optional configs and tests creation/removal,
while still refusing missing required inputs. The final review outcome is
retained in Helen's artifacts.

### Shared extraction primitives, 2026-09-22

The production guard-state slice passed Helen and committed as `a9c6a5c4`.
Its next proof step exposed an import collision: generic collection operations
were coupled to independently generated application types. Importing the Epoch
and Station external modules together therefore redeclared a generated type.

`CollectionModel` now owns the existing set/iterator carriers and identical
insertion, equality, clone, length, construction, and iteration definitions.
Stateful list retention moves unchanged; Option shared observation and
short-circuiting move to `OptionModel`. Existing consumers import these leaves.
The `insertSet` and `listEq` helper ownership moves to
`MinervaExtract.CollectionModel`, with proof references updated and no aliases.
Rust bindings, generated bodies, theorem contracts, and axiom guards are unchanged.

The two set-membership models are deliberately retained: one stops below the
query and the other scans all entries, so merging them would change behavior on
noncanonical carriers. The shared list representation does not enforce sortedness
or uniqueness, and the existing clone is a value model, not a native clone-effect
proof. Each consumer retains its own interpretation obligations.

Verification: the 1,904-job focused build and full 5,124-job Lean verification
passed, including existing import checks and axiom guards. All 117 active ledger
tests pass; 35 append-only renewals preserve prior review rows and semantic claim
fields, with 28 claims gaining explicit shared-model coverage. Pinned extraction
and Isabelle export/native/model replay pass; generated bodies and exported
propositions are unchanged. Independent code and ledger audits found no remaining
actionable findings. Helen review is the remaining commit gate. A scratch generated guard-state import uses the shared
leaves; adoption still needs four missing primitive bindings and their laws.
No guard-analysis soundness or native synchronization guarantee is claimed.
A separate scratch proof over the generated state model establishes successful
removal as exact filtering by local/field-prefix containment, including its
membership law. It uses exploratory bindings for the missing primitives; it is
not adopted and does not yet prove the invalidation loop total.

Review boundary: `refactor(proofs): share collection primitives across extracted models`.

Next: close those primitive obligations, then prove production removal and join
against the ownership-state invariant. For Isar, the useful next authoring boundary
is one compiler-linked `post` exposed as a resolved proof context, retaining its
assumptions and observation roles. The existing fixed Boolean Isabelle contact
is not yet that general context bridge.

A read-only Isar audit identifies a bounded first contact: use the existing
compiler-linked Boolean-cell postcondition and observation slots, keep the Lean
proof of source behavior, and let Isar check a property against those exact
observations. The context currently records identities and slots but has no
backend-neutral predicate representation. The fixed `Exact_Subject.thy` does not
consume it. An experiment should reject a false predicate, a changed Rust write,
and a swapped final-state slot. Finite observation replay would validate this
connection, not transport arbitrary Lean theorems into Isabelle or establish a
general source-to-HOL translation.


### Guard-state primitive closure, 2026-09-22

The shared library models now supply the four missing guard-state bindings:
Option ordering, length-first slice prefix comparison, lexicographic vector
ordering, and set retention. Existing definitions and production Rust are
unchanged. Pinned Rust source exposed a scratch-model error: an overlong prefix
must return false before invoking element equality. The maintained model and
negative controls preserve that behavior and the needle-as-left operand.

`Minerva.Verification.CollectionModels` proves exact prefix recognition under
an explicit equality interpretation, lexicographic short-circuiting and common
prefix cancellation, exact filtering, and the sublist invariant for successful
stateful retention. Exact axiom guards cover all eight theorems. Predicate-state
threading, comparison direction, and skipped/failing comparisons have checked
examples. These are laws of library models. Ascending set order still requires
canonical entries; allocation, destructor effects, and unwind state are not
represented by the normal-return retain model.

An unchanged generated guard-state capture compiles using only these shared
bindings. Its scratch removal proof checks exact filtering and membership with
no `sorryAx`. A further checked proof uses Aeneas's decreasing-loop rule to
establish invalidation-loop totality and combines it with exact filtering:
modeled removal returns a state with exactly the retained held places and the
same discriminant-vector length. Both scratch modules compile with warnings
as errors. This is evidence for adoption, not yet a maintained Rust-to-Lean
contact. The next slice should adopt these actual generated bodies and proofs
with replay and source-mutation controls before advancing to join and worklist
soundness. The checked experiment is retained outside the repository in a local
`issy-guard-proof/primitive-contact/` build directory. No user-authored certificate,
new Issy syntax, or native deadlock guarantee is introduced.

Review boundary: `feat(proofs): model guard analysis collection primitives`.
Verification: all 5,125 Lean build jobs pass, including the eight exact axiom
guards and existing dependency checks. All 109 selected ledger tests pass
(8 policy emitters ignored). The 33 renewal rows preserve every prior row and
semantic claim field. Pinned emitted-subject replay passes all mutation controls;
Isabelle export, artifact/mismatch/cancellation controls, native subject, and
local-model replay pass. The emitted receipt and generated bodies are unchanged. Isabelle's input
digest is refreshed; its exported propositions and other receipt fields are
unchanged. A fresh production state extraction also matches the compiled scratch
bodies byte-for-byte. Independent primitive and ledger review found no actionable
findings. Helen's first checks and review passed; the final candidate also includes
the refreshed Isabelle input digest.

### Production guard removal, 2026-09-22

Adopted the unchanged production GuardFlow translation with shared external
models. `Minerva.Verification.Issy.GuardState` proves containment, exact held-place
filtering, and total removal with pointwise discriminant invalidation. The loop
invariant records the already processed prefix, so the conclusion preserves
unrelated entries as well as vector length. Nine exact axiom guards use only the
existing `propext`, `Classical.choice`, and `Quot.sound` profile. This adds no
caller obligations, Issy syntax, or production Rust behavior.

`check-guard-state.py` replays pinned extraction in a copied workspace with a
separate Cargo target and pinned sibling sources. Fresh model/proof compilation
passes. Actual Rust mutations of retention and overlap recognition each fail
the intended lemma; removing the final theorem fails the compiled audit. The
nine existing capture-audit controls also pass. All 5,130 Lean build jobs pass, including exact axiom guards and import
boundaries. Pinned emitted/certificate extraction, Isabelle export, native/model
replay, and mismatch/cancellation controls pass. Only Isabelle's input digest
changes; its exported propositions are unchanged. Independent review found and
closed an adoption issue: only generated bodies may be published, leaving the
handwritten external imports untouched. The corrected write replay passes.

Review boundary: `feat(issy): verify generated guard removal semantics`.
Next: characterize production join for equal local domains, then connect the
transfer/worklist invariant to its actual LLBC subjects. Native lock adequacy,
aliasing, caller-held resources, and deadlock freedom remain separate obligations.
For Isar, retain the bounded compiler-linked Boolean `post` contact recorded
above; is already awaiting external review.


### Production guard branch joining, 2026-09-22

`Minerva.Verification.Issy.GuardJoin` characterizes the actual generated join:
held-place membership is union, cached origins retain only pointwise agreement,
and the returned flag detects changes to stored contents. Equal cache lengths
are explicit. The shared collection module now supplies equality, clone,
comparison, insertion-membership, and indexed-prefix laws; removal and join use
the same prefix invariant. Aeneas `step` rules compose the two operations in a
checked example. Production Rust and generated bodies are unchanged.

Membership union needs no sortedness premise. Interpreting stored-list equality
as native set equality still requires canonical entries and model adequacy.
Pointwise agreement is associative, commutative, and idempotent; no whole-state
semilattice, worklist soundness, or native lock guarantee is claimed. No caller
assembles new evidence objects.

The replay checks twenty exact guards and five actual Rust mutations. Each
mutation must first fail inside its named semantic lemma after generated dependencies
compile; removing `join_spec` must fail the compiled inventory. The natural next
proof boundary is canonical held entries and preservation of the function-local
domain, then transfer/worklist soundness for the admitted LLBC profile. The
compiler-linked Isar `post` contact remains the separate authoring milestone.

Review boundary: `feat(issy): verify generated guard branch joins`.

Verification: all 5,170 Lean jobs and nine capture-audit controls pass. Read-only
review confirmed the theorem scope and identified an input-integrity gap: the
replay now rechecks every copied model and proof input, including handwritten
external bindings and collection laws. The union mutation preserves the generated
helper signature; a prior structural failure is refused as a semantic control.
The final replay passes all five semantic controls and the missing-rule audit.
A real post-compilation scratch-model edit is refused before evidence publication.
Pinned certificate/emitted extraction, Isabelle export, native/model replay, and
artifact/mismatch/cancellation controls pass. The independent Petri integration
advanced the base to `4ef5f30f`; the reviewed proof slice reapplies without source
overlap. Checked regeneration refreshes the emitted consumer-lock/input hashes
and Isabelle input digest. Exported propositions and generated bodies are unchanged.
Full Lean and guard-state replay pass again on the integrated base. Final read-only
review found no remaining actionable issues.


### Bounded Isar source lexing, 2026-09-22

`belle::isar` adds a text boundary independent of Rust tokenization. Tokens retain
original UTF-8 ranges and spelling, with decoded bytes kept separately. The fixed
profile covers ASCII names/symbols, a small explicit keyword table, quoted text,
nested informal comments, and encoded cartouches. It neither resolves Rust names
nor interprets commands. The macro API and proposition kernel are unchanged.
There are no new dependencies, runtime proof objects, or extraction assumptions.

The pinned Isabelle2025-2 comparison checks kinds, content, and byte ranges on
403 inputs, including every decimal escape. It caught a real CR/CRLF difference:
content now follows Isabelle normalization while source ranges remain lossless.
Symbol boundaries precede escape processing; embedded symbol spelling is not
validated as inner syntax. Control tests distinguish malformed tokens from valid
Isabelle outside the profile and reject changed kinds, content, ranges, or result
inventories. Source, token, and nesting caps bound the iterative lexer.

Independent review found no admitted-profile mismatch. Its test-driver finding
is fixed: oversized input is refused before UTF-8 decoding, including a truncated
multibyte character. Belle's all-feature tests, property tests, strict Clippy, and
four comparison-control tests pass. Pinned extraction, all emitted-subject mutation
controls, Isabelle export, native/model replay, and artifact/mismatch/cancellation
controls pass. Generated bodies and exported propositions are unchanged; only the
emitted and Isabelle input digests are refreshed. Initial Helen checks and review
passed with no actionable findings; the API/path risk was accepted using the
standing authorization. Independent Petri and process commits advanced `dev` to
`659958e0`; this slice reapplies without source overlap. Pinned extraction,
Isabelle export, native/model replay, and all mutation controls pass again on the
integrated base. The final Helen review covers that complete candidate.

Review boundary: `feat(belle): preserve bounded Isar source tokens`.
Next: use this source boundary for one explicitly supported property command over
compiler-resolved observations. Keep Isar context semantics in Isabelle, and prove
the observation wiring against the generated execution. The lexical tests establish
no parser, general Isar compatibility, source-to-HOL translation, or deadlock claim.


### Named Isar statement headers, 2026-09-22

`belle::isar::parse_statement` admits one named `lemma`/`theorem` obligation with
opaque quoted or cartouche content. Source spelling, decoded bytes, and component
ranges remain distinct. Construction is private; callers cannot assemble a parsed
header from unvalidated components. Full lexical admission precedes parsing, and
all proper trailing tokens are refused. Existing macro syntax, proposition kernel,
compiler-derived observations, and generated Rust execution are unchanged.

The lexer intentionally has a small keyword table. The statement boundary also
reserves the actual pinned Pure identifier keywords; otherwise names such as
`assumes` or `proof` would be admitted despite Isabelle tokenizing them as syntax.
The differential harness compares 282 statement inputs against the actual
short-statement parser, including every decimal escape, and tests the exported
Pure keyword inventory. This is a fixed Pure profile, not support for arbitrary
imported keyword tables or inner syntax. No new dependencies or runtime evidence
objects are introduced. Belle remains one crate; syntax and kernel responsibilities
stay separated by modules until a concrete dependency boundary warrants a split.

Review boundary: `feat(belle): parse bounded Isar statement headers`.
Belle's all-feature tests, six Python comparison controls, strict Clippy, and the
pinned lexical/parser comparison pass. Independent read-only review found no
admitted-profile widening and prompted explicit raw Unicode proposition cases.
Pinned extraction and its semantic mutation controls pass without generated-body
changes. The full Isabelle round trip, native/model replay, and artifact, mismatch,
and cancellation controls pass. Only the two input digests changed; exported
propositions, proof packet, and generated bodies are unchanged. Initial Helen
workspace checks and read-only review passed with no actionable findings. The
independent Petri proof commit advanced the base to `2fc930fa`; the candidate
reapplies with the exact same diff. Pinned extraction, Isabelle export, native/model
replay, and all mutation controls pass again on that base. The final Helen gate
reviews the complete integrated candidate.
Next: connect an elaborated property to compiler observations, keeping entry,
returned carrier, and final mutable value distinct.
The existing postcondition runner uses Horatio's validated context; a future
independent observation consumer must check those roles against that context
rather than infer them from source spelling. Parsing alone proves no property.

### Compiler-linked Isar properties, 2026-09-22

The submitted Boolean-cell checker gains an optional named Isar obligation.
Horatio still binds the selected compiler subject and observation roles. Entry
parameters, returned carrier, and final mutable cell remain separate. Belle
parses the header; pinned Isabelle/HOL elaborates and proves the proposition.
Belle remains one crate, and submitted Rust gains no runtime proof machinery.

Generated execution supplies a candidate finite table. A universal Lean equality
then checks every row against the actual Aeneas function, independently of the
enumerator. Isabelle checks the property on the same complete table. Rust Result
tags, payloads, and final state are retained. The cross-logic codec and existing
translation assumptions remain trusted; an exported proposition is not a portable
proof object. This bounded contact supports at most eight Boolean inputs and named
ASCII parameters. The existing Rust/Lean checker retains Unicode support.

Review boundary: `feat(issy): check Isar properties against generated execution`.
Actual Boolean and Result source pipelines pass. Controls reject false properties,
unbound observations, incorrect types, changed return tags/payloads/final states,
and modified Isabelle session inputs. The complete 256-input case passes.
All eight Python unit controls and the complete integration suite pass. Pinned
certificate/emitted extraction, semantic mutations, Isabelle export, native/model
replay, and artifact/mismatch/cancellation controls pass. Only the Isabelle input
digest changes; existing generated bodies and exported propositions are unchanged.
Read-only review found no actionable correctness gaps. The final Helen gate
reviews this complete candidate. The next boundary is richer compiler observations
or proof methods, justified by a concrete caller rather than a new crate split.

### Isar annotations beside Rust, 2026-09-22

`#[issy::post("lemma ...")]` carries a parsed header beside the selected source
function. Its decoded UTF-8 text travels as bounded hexadecimal metadata on the
existing compiler-linked predicate. A pinned probe established that Charon
preserves this opaque three-component attribute and Aeneas accepts it unchanged.
Horatio validates its role, version, uniqueness, and encoding. The verifier requires
the inline obligation and refuses simultaneous `--isar` input. Native comparison
does not discard additional metadata; runtime behavior and closure predicates keep
their existing contracts. Belle remains one crate, with borrowed observation
context during expansion and no new dependencies.

Review boundary: `feat(issy): carry inline Isar obligations through compiler metadata`.
Focused Rust tests, strict Clippy, extraction replay, and the complete Isar
integration suite pass. Boolean and Result callers work with inline or external
statements; false inline claims, attempted overrides, changed observations, and
unbound names are refused. The pinned Isabelle export and native/model replay
pass. The integrated-tree receipt and final Helen gate close this slice.
Helen's initial workspace Clippy run exposed a large parser enum variant under
workspace feature unification. Boxing the owned closure AST fixes it; full
workspace Clippy and focused tests pass without changing generated bodies.
The next gate found two whole-file Horatio CLI ledger anchors. Their anchored
erasure and producer operations are byte-identical; two reviewed renewals preserve
the claims and assumptions while recording the changed context renderer.

The source profile remains a named statement header and opaque HOL proposition,
not structured Isar proof authoring. Isabelle owns proposition elaboration and
proof checking; the compiler owns observation identity. The existing table codec
remains a trusted cross-logic boundary. The next slice should exercise a useful
structured proof over these observations through Isabelle's context machinery,
without expanding the admitted Rust fragment merely to demonstrate transport.

### Native structured Isar proofs, 2026-09-23

The obligation envelope retains an optional native proof body without interpreting
it. Header-only parsing stays strict. Isabelle owns proof scope, methods, and
theorem construction; Belle remains one crate. The admitted Rust fragment and
runtime behavior are unchanged.

The compiler-derived observation relation becomes the named premise `execution`.
A proof must export exactly that premise and the requested conclusion. The checker
then instantiates the complete table and discharges each premise before publication.
Commands and method syntax are admitted before any transition executes. Unknown
methods, embedded ML, attributes, skipped proofs, and extra hypotheses are refused.
The helper and proof text are retained in the hashed artifacts. Translation and
the observation codec remain the existing trust boundary.

Review boundary: `feat(issy): check structured Isar proofs against generated observations`.
Focused Rust tests and native Isar scope, closure, and non-execution controls pass.
Read-only review found that the method AST bound did not bound parser recursion
through redundant parentheses. A token-level grouping check now runs before method
parsing. A positive test at depth 32 exhausted the native session timeout;
the supported grouping depth is eight, with accepted/refused boundary controls.
The actual structured Rust caller and all existing Boolean/Result callers pass
through compiler metadata, native LLBC comparison, Lean table correspondence,
and Isabelle. False structured proofs cannot publish success. Focused Rust tests,
strict workspace Clippy, pinned lexical/header differential checks, artifact and
cancellation controls, extraction mutations, and full Isabelle/native/model replay
pass. Emitted bodies and exported propositions are unchanged; provenance digests
include the new sources. The ledger reports no drift. Helen's full workspace checks
and read-only review passed with no actionable findings.
Next: use the reviewed context mechanism for a concrete additional observation,
with extraction correspondence, rather than add parallel proof-language semantics.

### Native proof source positions, 2026-09-23

Structured proof bodies now retain a native `Input.source` through admission and
execution. The origin is computed by Isabelle from the exact declaration prefix;
Python does not approximate Isabelle symbol offsets. A mismatched proof/source
suffix is refused. The complete source joins the frozen, hashed session artifacts.
Diagnostics identify the decoded Isar declaration; mapping through Rust literal
escapes remains a separate boundary. The proof profile and theorem checks do not
change, and no runtime Rust behavior changes.

Source audit: the existing Boolean selectors have no mutable cell, but their
generated models also contain closure/trait declarations. Supporting those actual
callers requires a coherent extension of declaration admission and native/model
comparison as well as their entry/return observations. An optional cell alone
would not establish that capability. Keep that extension separate from diagnostics.

Review boundary: `fix(issy): preserve native Isar proof source positions`.
Native Isabelle controls pass for positioned admission and execution failures,
UTF-8 and CRLF prefixes, unfinished proofs, and source drift. The complete caller
suite passes, including exact source retention, false-proof positions, and native
and Lean observation mutations. Python unit controls and the pinned extraction,
Isabelle export, model replay, artifact, mismatch, and cancellation checks pass.
Generated bodies and exported propositions are unchanged; the input digest records
the new sources. Next: extend compiler-derived observations only alongside the
required declaration admission and generated-execution correspondence.

### Direct helper execution correspondence, 2026-09-23

The Boolean-cell caller path now compares complete executable declaration sets,
including up to 63 local monomorphic Boolean helpers. Root/predicate slots remain
0/1. Only the predicate insertion changes canonical function IDs; direct references
in calls and function-item values receive the same mapping. Helpers precede callers
in a complete, duplicate-free declaration order. Every helper body, name, signature,
and source text remains compared. Executables cannot refer to the specification.
The naming adapter preserves actual annotated IDs when submitting all declarations
to Aeneas. No implementation body is rewritten and no runtime checks are added.

This supports composition with Belle's existing generated `second` definition.
It does not yet admit the closure/trait structure of `scoped_second` or `selected`.
Those callers still require a resolved trait-dispatch boundary and a pure observation
profile. Additional helper contracts and recursive groups also remain unsupported.

Review boundary: `feat(issy): verify direct helper execution dependencies`.
The independent audit corrected a collision between Charon's runtime and constant
`Call` variants; both now preserve direct callee identity. Twenty-one contract tests,
Python controls, complete postcondition and Isar pipelines, assertion replay through
256 inputs, extraction replay, Isabelle export, and the ledger checks pass. Helper
configuration divergence and source/model drift refuse publication. Generated bodies
and exported propositions remain unchanged; the Isabelle input digest is renewed.
Paired native/annotated mutations separately check admission of unsafe or generic
helpers, extra specifications, cycles, dynamic calls, and trait dispatch.
Next: resolve closure/trait dependencies before widening to the existing pure selectors.

### Generated closure execution correspondence, 2026-09-23

The admission profile preserves the actual empty-environment `Fn` closures
emitted by Boolean `term` macros. Charon already resolves their live calls to
concrete functions. No second dispatch interpreter or hand-written execution
model is needed. Boolean values passed to the macro remain explicit tuple arguments.

Sparse LLBC tables retain auxiliary `FnMut`, `FnOnce`, and synthesized drop-glue
methods that are absent from execution order. Native comparison retains their
bodies and all closure/trait links; live dependency checks use the ordered functions
and reject edges to those auxiliaries. Builtin identities, method signatures,
supertraits, generic arguments, and implementation binders are checked explicitly.
Aeneas receives the original annotated IDs with reversible display-only aliases.
Generated modules must contain exactly the expected live functions and closure types.

Review boundary: `feat(issy): verify generated Boolean closure calls`.
Twenty-one Rust contract tests, Python controls, complete postcondition and
structured Isar integrations, assertion replay through 256 inputs, and pinned
Isabelle extraction/export/replay pass. The maintained generated selector covers
all eight inputs, with eleven compiler-output mutation controls rejecting invalid
closure admission or changed bodies. A separate two-closure composition passes;
reversed macro branches fail in Isabelle without publishing an artifact. The
independent closure-admission audit found no remaining correctness findings.
No runtime behavior, annotation syntax, or observation schema changes. Captured
environments, mutable/consuming closure calls, indirect dispatch, and recursion
remain outside this profile. Next: expose entry/return observations for the existing
pure Boolean selectors, reusing this dependency admission and proof context.


### Pure entry/return observations, 2026-09-23

Postconditions now admit Boolean source functions with zero or one mutable input,
within the existing one-to-eight parameter bound. Pure predicates receive entry
values and the complete return carrier; cell predicates also receive final state.
The four observation profiles preserve Boolean versus Result returns independently
of state. No synthetic mutable cell, runtime snapshot, or new proof syntax is added.

Horatio's public `BooleanCell`/`boolean_cell` API is renamed to
`BooleanContract`/`boolean_contract`. This intentional API change matches the
expanded scope; CLI commands and existing cell profiles remain unchanged. Profile
inspection alone establishes no purity, termination, or contract-truth theorem.
Native/annotated comparison and actual Aeneas execution remain the proof subject.

Charon's root selector also selects declarations nested under the chosen function.
Directly nested term macros therefore retain ordered trait implementations and
auxiliary methods. Comparison preserves their order separately from live functions;
live edges to auxiliaries still fail. The generated inventory includes the selected
Fn/FnMut/FnOnce definitions and accounts for Aeneas eliminating unused drop glue.

Review boundary: `feat(issy): verify pure Boolean postconditions`.
Focused Rust and Python controls, complete postcondition and structured Isar
integrations, native proof-scope controls, and pure table/property negative checks
pass. The direct selector is verified on all eight inputs without a final-state
observation. Independent review found no remaining correctness issue. Pinned
extraction and Isabelle export/replay pass with renewed source provenance receipts;
generated Rust, quotations, Lean definitions, and exported propositions are unchanged.
Next: expose the exact Isabelle proof context as a readable artifact. Rust source
diagnostics need compiler provenance for literal escapes, not text matching.
Broader observations require their own execution model; the dCBPV bridge remains
a separate obligation.

Helen's first run stopped before review at two whole-file Horatio CLI anchors.
The sanctioned renewal appends reviews 4321 and 4322 for the inspector call rename;
erasure and producer commands, claim scopes, evidence statuses, and prior reviews
are unchanged. The history commitment advances to 4323 rows against the same
pinned checkpoint; all 109 active ledger checks pass.

### Inspectable Isar contexts, 2026-09-23

The observation checker exports `context.txt` from the actual Isabelle terms:
fixed observation names/types, the requested goal, the structured proof's sole
execution premise, and the final closed proposition. Automatic checks explicitly
have no assumptions. Printed types and propositions must parse back to the same
objects in the same context. Isabelle's native Isar annotation pass supplies
necessary type constraints before printing. The existing artifact hashing covers
this export.
Proof errors include an unverified context preview bounded to 4 KiB at Isabelle
symbol boundaries. Interrupts are rethrown unchanged; automatic failures include
the failing observation instance. Isabelle's default 40-line build-log tail is
disabled because it hid the original error behind large contexts. The runner's
existing byte limits remain in force. Native error positions are retained.

No source syntax, runtime code, Aeneas lowering, or dCBPV judgment changes.
Review boundary: `feat(issy): expose checked Isar proof contexts`.
Helen found a valid P2: the ordinary term printer loses the unused summand's type
in closed `Inl`/`Inr` equalities. The native annotation pass fixes this; all four
single-summand regressions pass across automatic and structured proof modes.
After the fix, 13 focused Python tests, the full native Isar suite, Rust-to-Isar
integration, and pinned extraction/export/model replay pass. Controls also cover
all four observation profiles, changed execution premises, missing exports, false
proofs, native error positions, UTF-8 truncation, and interruption. A 256-row
single-summand probe with maximum-length parameter names exports 588,688 bytes
within the existing limits. Only the replay's input-provenance receipt changes.
Next: carry compiler provenance for Rust annotation locations before attempting
to map decoded Isar errors through literal escapes.

### Rust locations for native Isar diagnostics, 2026-09-23

The annotation predicate retains the literal's compiler span and spelling.
Private `isar_v2` metadata adds compiler-normalized byte offsets; `0:0` explicitly
means unavailable. This replaces v1 metadata and requires regeneration of old
LLBC. The existing proc-macro2 dependency enables `span-locations`; no dependency
version or public annotation syntax changes. Horatio exposes the optional range
without treating it as proof evidence.

The runner binds that range to the predicate's compiler file, the complete frozen
Rust source, and the exact decoded statement. Native Isabelle position markup
selects locations inside the declaration. Mapping handles raw strings, escapes,
Unicode and CRLF while retaining original Rust bytes. Successful artifacts hash
the complete map. Missing provenance retains native diagnostics; missing native
positions use the validated annotation location. Mapping must never obscure the
original failure or change proof admission. Runtime execution and dCBPV judgments
remain unchanged.

Review boundary: `feat(issy): map Isar diagnostics to Rust annotations`.
Focused Rust/Python checks, strict Clippy and the native Isar suite pass. Read-only
review identified a valid reporting gap: bounded diagnostic reads could obscure an
existing proof refusal. The fix preserves that refusal on unavailable, malformed,
oversized, symlinked or stale reporting inputs; regression controls pass. The
proposed closing-delimiter finding is invalid: literal bounds and decoded EOF are
distinct, and complete raw-token bounds are checked directly. Native controls also
reject foreign-file positions and keep interrupts free of diagnostic side effects.
All source cases and semantic mutation controls passed, but the first full run's
final check exposed a test variable shadowing the expected installation pin. That
test bug is fixed, and the corrected full source suite passes, including raw and
escaped failure locations, all four observation profiles, the 256-row bound,
source drift and generated-observation mutation controls.
Emission regeneration preserves generated Rust, Agda and Lean bytes, changing
only its input receipt. Two shared CLI anchors are renewed without changing claim
scope; all 117 active ledger checks pass.
Pinned Isabelle export, native subject controls and generated-model replay pass;
only the replay's input receipt changes. The complete Belle and Horatio suites,
strict Clippy, and 14 focused Python tests pass.
Next: retain native source positions during proposition elaboration too; the
current exact mapping covers recorded proof-checking failures after elaboration.

### Symbolic function contexts and helper equations, 2026-09-23

The current slice replaces the finite observation table for admitted Boolean
Result/cell Isar functions with a compiler-derived typed expression. It reuses
Vav's Boolean terms and adds result/state observations and named call binders.
Lean proves the expression equal to actual Aeneas execution; Isabelle checks the
property against its own interpretation. The Python/ML interpretation adapter
remains explicitly trusted. Annotation syntax and executable behavior are
unchanged. Internal observation schemas distinguish direct expressions, pure
helper bundles, and bundles containing mutable helpers.

Each helper has a separate checked equation. Callers keep helper implementations
and summary definitions locally irreducible. An abstract interpretation lemma
and its specialization prevent kernel conversion from expanding a chain of
concrete summaries. Concrete product types at the equation boundary also avoid
low-transparency rewriting through Vav's recursive environment type. The proof
driver reduces generated pattern matches and permits tail-call rewrites that
introduce no monadic bind.

Mutable admission is restricted to one Boolean reference, Boolean value inputs,
and the standard Boolean Result carrier. Explicit signature roles distinguish
subject, predicate, and helper metadata. A cell call binds payload and final state
on both alternatives. Refusal does not imply rollback. General aliases and
unsupported mutable-helper bodies are refused. The programmer supplies neither
the helper summaries nor the compiler-to-observation plumbing.

The context philosophy is recorded in `issy/README.md`: explicit hygienic term
occurrences and compiler-linked function observations are distinct mechanisms;
compiler identities establish correspondence, while names present it. Ownership,
arbitrary heaps, dCBPV judgments, and concurrency remain separate proof obligations.

Note, 2026-12-05: `issy/README.md` no longer carries that text, and no other file
does; the paragraph above is now its only record.

Pure and mutable helper chains of 1, 2, 4 and 8 pass with enumeration disabled.
Removing a callee equation or changing call arguments, summaries, interpretation
lemmas, payloads or intermediate state fails in Lean. Actual Rust mutations to
returns, writes, branches, second-call arguments and rollback fail in Isabelle.
Mixed pure/mutable helpers pass. The mutable root stays at 3,092 Lean bytes and
checks in 1.6–2.2 seconds across those chain lengths; total generated Lean grows
from 7,577 to 33,002 bytes. The artifact JSON and checker timings are recorded by
the integration harness. Arbitrary proof-time scalability is not claimed.

Horatio/Issy tests, strict Clippy, 30 Python unit controls, and the Issy Lean
umbrella pass. Helen's formatting, Clippy and full workspace tests pass. The
legacy Isar suite passes all ten positive profiles, negative property/observation
controls, source diagnostics, and the maximum Boolean domain. A concurrent source
edit in the first new integration run correctly prevented artifact publication;
the frozen rerun passed.

Helen identified a valid P2: the symbolic classifier confused reference-taking
closure methods with mutable cell helpers, suppressing the existing fallback.
The classifier now selects top-level helpers with actual mutable Boolean inputs.
Shared and mutable closure-receiver unit controls pass. An actual Result/cell
function using an existing pure closure helper again verifies through the table
path, and the two-replacement symbolic pipeline passes after the fix. A directly
nested Result/cell closure probe remains outside the native comparator's existing
declaration-group profile; this slice does not broaden that profile. Helen's second
read-only review passes with no actionable findings. A commit awaits human
acceptance of Helen's API/security risk flags. This final documentation update
records the completed checks and review outcome.

Review subject: `feat(issy): compose symbolic stateful function summaries`.
Next after the reviewed Boolean boundary: `u32` replacement without arithmetic,
preserving the same result/state equation and named-summary discipline.

### Typed scalar contexts and U32 summaries, 2026-09-23

This slice carries Bool/U32 types across the existing postcondition boundary.
An Isar annotation may observe one `&mut u32`, Bool/U32 value inputs, and a
`Result<u32,u32>`. Syntax and executable behavior are unchanged. Closure-style
Rust predicates retain their Boolean profile. Unsupported U32 bodies are refused;
U32 verification never falls back to the Boolean table.

The intentional public API change renames Horatio's `BooleanContract` and
`boolean_contract` to `ScalarContract` and `scalar_contract`, together with the
`inspect-scalar-contract` and `compare-scalar-contract` commands. Compiler context
JSON requires ordered `entry_types`. Symbolic schema v4 carries those types and
the payload type; named helper signatures use typed inputs. Old symbolic artifacts
must be regenerated. No dependency was added.

Lean's context-indexed slots and helper arguments prevent scalar mismatches.
Values denote Aeneas U32 directly; guards reuse Vav over a Boolean projection.
That projection is computed in Lean from a full-context Boolean slot, with
lookup preservation and inverse index/slot laws. Generated guards use this typed
conversion instead of counting Boolean parameters in Python. The conversion
also covers contexts extended by helper results and retained cell state.
The abstract interpretation proof normalizes typed environments and splits only
program conditions and helper Result alternatives. Callers retain opaque helper
implementations and summaries and apply their separately checked equations.
Isabelle interprets words as `32 word` using the pinned Word library with the
existing time limits. The Python/ML cross-logic adapter remains trusted.
The pinned Aeneas U32 literal constructor uses Lean's standard choice and quotient
axioms. A profile-specific audit admits exactly its observed
`[propext, Classical.choice, Quot.sound]` list alongside the existing cases and
records actual dependencies. Boolean audits are unchanged; custom axioms,
`sorryAx`, and unexpected output remain rejected.
Unused input binders exposed a compact Isabelle rendering failure. Rendering now
falls back to explicit types, requiring exact reparsing on both paths. The closed
theorem and universal input quantification are unchanged.

Actual Rust U32 replacement and two-call composition pass native/annotated
comparison, Lean execution correspondence, and closed Isabelle properties with
the table enumerator disabled. Removing the callee equation or changing the
intermediate state fails in Lean. Incorrect Rust returns, writes, branch conditions,
and write sequencing fail in Isabelle, as does an incorrect rollback property.
Focused Rust and Python controls pass, including the no_std consumer. The two
whole-file Horatio CLI ledger anchors were renewed through the sanctioned candidate
workflow; claim semantics, evidence scope, and historical rows are unchanged.

Formatting, strict workspace Clippy, full workspace tests, and all 117 active
ledger checks pass. The tracked U32 regression mode exercises Boolean direct and
helper paths, closure fallback, zero/max word literals, mixed helpers, and chains of
1, 2, 4 and 8 named summaries, recording sizes and checking times. Final integration
measurements and Helen outcomes are retained in
`.helen/issy-u32-readiness/progress.md` and the gate artifacts.
The U32 chain run passes at all four lengths. Total generated Lean grows from
8,388 to 35,752 bytes and observation JSON from 2,142 to 12,747 bytes. The root
equation remains 3,462 bytes. Root checks take 1.7–10.6 seconds and Isabelle checks
16.6–19.4 seconds; these measurements establish bounded examples, not constant
checking cost or arbitrary scalability.
Review subject: `feat(issy): verify symbolic u32 stateful summaries`.
Next: inspect an actual captured shared scalar closure in the pinned compiler
lowering before widening closure admission or changing authoring syntax.

### Typed pure summaries before captured closure contexts

The shared-capture probes expose a necessary intermediate boundary: a pure helper
must be able to return a U32 value before its compiler-generated closure environment
can be admitted. U32 Result/cell subjects now admit pure Bool/U32 signatures,
including mixed arguments and zero parameters. Boolean root profiles keep their
existing helper signatures. No annotation syntax or executable instrumentation is
added.

Pure summaries carry a scalar result type, and call continuations bind exactly
that scalar in both interpreters. The symbolic v5 schema requires `result` for
pure helpers or `mutable` for cell helpers, never both. Validation follows the
root profile; a helper cannot introduce words into a Boolean profile or change
its modeled cell payload. Older symbolic artifacts require regeneration.

The caller proof still applies named callee equations with both the implementation
and summary locally irreducible. The new scalar integration controls cover nested
selectors, a Boolean guard receiving a word argument, scalar calls inside mutable
helpers, and a zero-argument word helper, with enumeration disabled. Missing callee
equations and substituted U32 arguments are negative correspondence controls.

A zero-argument helper exposed Isabelle's default eta contraction during context
printing. The observation renderer disables only that printer option, retaining
the original theorem and exact syntax round-trip checks on both rendering paths.
This does not weaken the proof judgment or the trusted-adapter boundary.

The actual closure probes retain shared Bool/U32 field references, capture lifetime
parameters and receiver outlives relations in Charon; Aeneas represents their
values as scalar products. Admission of that environment is the next separate
boundary. It must preserve field identity, lifetime relationships, call-trait
identity and native/annotated correspondence, without regenerating user closures
or guessing captures from identifier spellings. Mutable captures, general heap
models and dCBPV effects remain subsequent semantic obligations.

Verification results and review outcomes are recorded in
`.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): preserve scalar types across helper summaries`.

### Shared scalar closure contexts

Shared Bool/U32 captures are collected from Charon's closure fields, generic
regions, outlives constraints and Fn implementation identity. The compiler decides
what is captured. Issy does not rebuild closure environments from token names.
The admitted fragment retains shared scalar fields only, with at most eight
captured values and explicit scalar arguments combined. U32 closures require the
U32 Result/cell root profile; Boolean profiles retain Boolean-only environments.
Auxiliary FnMut/FnOnce methods and drop glue remain compared compiler artifacts,
not dependencies of live calls.

The symbolic v6 source adapter records the closure type, implementation and
capture count. A named summary takes captured values followed by explicit
arguments. Its Lean equation applies the actual generated Fn method using
Aeneas's Unit/scalar/product packing. Callers use that equation with both callee
implementation and summary locally irreducible. Typed temporary environments in
the candidate producer preserve capture values across intervening call binders.
The semantic interpreter continues to use the existing typed scalar call rule.
Older symbolic artifacts require regeneration; user syntax and target execution
are unchanged.

Lifetime admission is contextual: a shared compiler node is checked in every
function that uses it, so a valid region in one caller cannot authorize the same
region number in another. Source comparisons retain fields, lifetime constraints,
trait links and auxiliary bodies. The existing bounds on artifacts, traversal,
function inventories and symbolic expressions remain in force.

This is value correspondence for the selected extracted fragment. Shared Rust
references become values in Aeneas; no native pointer-identity, general heap,
authority-consumption or dCBPV effect theorem follows. The Lean/Isabelle
interpretation adapter remains trusted. Mutation tests and Python harness checks
are regression evidence; generated `helper<ID>_exact` and `observations_exact`
theorems are checked by Lean, and the Isar property is checked by Isabelle.

Four actual compiler/Lean/Isabelle cases pass with enumeration disabled: repeated
U32 closure calls with an explicit argument, captured Boolean fields, an empty
environment emitted by `issy!`, and a closure inside the two-replacement helper.
Lean rejects missing equations, changed captured conditions and wrong helper
returns. Matching native/annotated metadata mutations are refused. All 28 focused
Rust contract checks and 79 Python controls pass, as does the Boolean fallback
regression for unsupported negation. Verification and review outcomes are retained
in `.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): derive shared closure contexts from compiler metadata`.

Review found that nested tuple temporaries could expand shared trees during
context shifts before the final wire-size check. Tuple temporaries now admit at
most eight scalar fields, matching closure arguments, and refuse nesting before
any shift. A doubling-tree regression and an oversized-tuple control cover that
resource boundary. The retained compiler cases must produce the same candidates
and byte-identical Lean equations after this restriction.

### Binding identity through local shadowing

`proofs/Issy/contract/try_replace_shadowed_u32.rs` destructures the entry values
before closure creation, then shadows both U32 names with another flat tuple
inside the closure. The compiler-derived environment orders the two words before
the permission flag. Its caller passes values by their resolved identities,
independently of the reused names. This stays within the bounded scalar tuple and
shared capture profile; it adds no local observation syntax or ownership model.

The closure integration checks this fixture through native/annotated comparison,
Lean equations and its Isar postcondition with enumeration disabled. A negative
control swaps only the two same-typed captures at the root call and requires the
generated Lean execution equation to fail. The altered summary would retain the
old cell value on success, so this control checks an observable identity error.
All five closure integration cases and their negative controls pass, as do the
79 standalone Python checks. The shadowing root equation is 2,617 bytes and its
observation is 1,475 bytes; checking took 1.711 seconds in Lean and 17.82 seconds
in Isabelle in this run. These timings are measured examples. The Issy and Horatio
READMEs now reflect the same Bool/U32 and shared capture boundary as the proof
guide, including symbolic execution premises and the trusted interpretation adapter.
Review subject: `test(issy): preserve closure context through shadowed bindings`.

### Compiler places through precise captures and local writes

The next context boundary is a place, including its projections. The actual
Charon probe for `try_replace_projected_u32` gives its closure three shared fields
for `context.0`, `.1` and `.2`; the caller can still assign `context.3`. Native and
annotated extraction agree. Collapsing those places to the name `context` would
lose the distinction needed to explain this program's borrowing and value flow.

The symbolic producer now handles direct writes into initialized flat scalar
tuples, including pure-call destinations. It replaces a tuple value rather than
mutating shared representation, so copies, branch states and captured values keep
their own meanings. Reads and writes share projection admission: tuple arity or
ADT/variant identity and the numeric field index must match. Writes cannot grow
the tuple, introduce nested state or install a reference in a scalar field.
The existing eight-field bound and symbolic traversal limits remain unchanged.

These tuple values stay inside candidate derivation. The wire observation and its
typed Lean interpreter still contain scalar parameters, branches, outcomes and
named calls. The actual generated Rust equation must validate the proposed value
flow; accepting compiler metadata alone supplies no execution fact. User syntax,
target execution and the v6 artifact schema are unchanged. The Lean/Isabelle
interpretation adapter remains explicitly trusted.

`Symbolic.Env` and typed `Arguments` already supply the context interface needed
here. Pure calls extend it with a scalar result; cell calls extend it with the
returned payload and final modeled state in both Result branches. No new summary
record or effect trait is needed for this extension. A future dCBPV interpretation
must separately relate these rules to its chosen model and laws, including the
actual monad multiplication and admissible substitution squares. The evaluator's
fixed result type and bounded scalar observations do not establish dependent
extension, resource authority or a native ownership theorem. Paused dCBPV research
is unchanged.

Verification and gate outcomes are recorded in
`.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): preserve projected closure contexts through tuple writes`.

Four actual compiler/Lean/Isabelle cases pass with enumeration disabled: direct
assignment, a call result assigned into a field, a conditional write, and the
Boolean instance. Lean rejects exchanged captured fields; Isabelle rejects an
incorrect field value in Rust; Rust rejects mutation of a still-borrowed captured
field. All 84 Python controls pass. Five earlier closure artifacts reproduce
identical candidates and checked Lean sources. The direct case's observation is
1,475 bytes and its root equation is 2,617 bytes; the conditional case grows to
2,464 and 3,288 bytes respectively. These are measured examples, not a complexity
bound. The source-level call assignment lowers through a temporary in this probe;
the direct projected LLBC call destination is covered by a separate unit control.

### Owned scalar records in compiler-derived contexts

A named Rust context struct lowers to its own Aeneas structure; a closure that
reads selected fields has a separate environment containing shared scalar
references. Admission now distinguishes these declarations. Local records contain
one through eight owned profile-compatible Bool/U32 fields, with no generics,
nesting, reference fields or extra trait implementations. Root and helper
interfaces retain their scalar/cell limits. Full-record captures remain outside
the shared scalar closure profile.

Native comparison retains type IDs, ordered fields and layout. The display
adapter names records independently of closures and checks complete restoration
of the original model. Candidate derivation preserves record identity through
construction, field projection, immutable replacement and call-context extension.
Record values never enter the observation wire grammar, so the existing typed
Lean interpreter and symbolic Isar execution fact suffice. Actual generated
execution equations remain mandatory, including the record-based helper reused
by a two-call caller. No target runtime machinery or annotation syntax is added.

This is context collection through the existing compiler lowering. It does not
establish Rust ownership semantics or a dCBPV effect interpretation. Verification
and review evidence is recorded in `.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): derive bounded scalar record contexts`.

Five actual Rust/Lean/Isabelle cases pass with enumeration disabled, including
the composed caller. Lean rejects swapped captures and a missing helper equation;
native comparison rejects changed record fields/layout and unsupported Drop or
aggregate captures; Isabelle rejects an incorrect Rust write. A direct-record
proof uses only `propext` and `Quot.sound`, so the U32 audit additionally recognizes
that exact subset of its existing standard axioms. Boolean axiom limits remain
unchanged. Record-context observations are 1,475 bytes for one call and 2,963 for
the two-call composition in this run; these are measurements, not growth bounds.

### Sharing across record-based helper layers

The existing stateful growth regression now has a record/closure leaf variant.
It checks 1, 2, 4 and 8 named cell-helper layers. Every wrapper calls its predecessor
twice after success while retaining the first prior value; the outer caller has
separate first/second permissions. Successful leaf executions double per layer,
but the symbolic bundle contains one closure summary, one cell summary per layer,
and exactly `2 * layers + 1` named call nodes across all bodies.

The regression measures generated Lean and observation bytes plus helper, root
and Isabelle checking times. It also rejects typed equations that replace the
second refusal's intermediate state or payload with the entry cell, and a proof
missing its callee equation. Existing extraction, property syntax, wire schema
and interpreters are unchanged. Results and review outcomes are recorded in
`.helen/issy-u32-readiness/progress.md`.

All four compiler/Lean/Isabelle cases pass with enumeration disabled, as do the
two-layer negative equations. Generated Lean grows from 11,595 to 38,996 bytes,
while the root stays at 3,462 bytes. Checking time is not constant: the eight-layer
root takes about ten seconds, reproduced separately, versus under two seconds
at four layers. Lean profiling attributes most of this increase to elaboration;
imports and tactic execution remain similar. Preserved source sharing therefore
does not establish a checker complexity bound. Diagnosing that elaboration cost
is the next scaling task before widening aggregate admission.
Review subject: `test(issy): measure record summary composition growth`.

### Opaque callees during interpretation specialization

The growth profile isolated the eight-layer elaboration cost to specializing the
abstract interpretation theorem with concrete helper summaries. The existing
local irreducibility attribute followed that specialization, so the elaborator
could open summaries before the execution proof's boundary took effect.

The generator now applies the same attribute before the concrete interpretation
equation. The abstract theorem still proves the observation interpreter's meaning
with arbitrary helpers; both its specialization and the execution correspondence
retain named callees. Propositions, proof scripts, axiom audits, symbolic schema and
Rust behavior are unchanged. A generated-source regression checks the ordering
for roots and helper chains. Full compiler/prover replays and measured outcomes
are recorded in `.helen/issy-u32-readiness/progress.md`.
The full record growth replay reduces the eight-layer root check from 10.020 to
1.510 seconds. All 23 helper/root modules across the four lengths differ only in
attribute placement, and their observations are identical. Pure chains, mixed
scalar helpers and a Boolean stateful caller also pass the full compiler/prover
pipeline. These are bounded measurements, with concurrent checker load, rather
than a general complexity claim.
Review subject: `perf(issy): preserve opaque summaries during specialization`.

### Record declarations and applications

A pinned Charon/Aeneas probe with a local `Context<T>` retains one declaration
and separate `Context<u32>` and `Context<bool>` applications. Its field type
variables are scoped to that declaration. Aeneas simplifies the local records
into scalar values in this example; handwritten Lean equations check the generated
closure and caller, with the caller using an opaque callee's equation. These are
lowering probes, not admitted Issy verification artifacts or Isabelle results.

Supporting this family requires keeping declaration identity and concrete type
arguments together, substituting field types under the correct binder, and
preserving that interpretation through constructors and projections. A registry
indexed only by declaration ID and field count cannot represent both instances.
No general metadata graph or generic-record admission is introduced here.

The probe exposed a narrower current admission gap: matching native and annotated
models could both supply a type argument to a nongeneric record. Record admission
now validates applications across the already bounded document, including shared
type definitions and constructors. Applications must agree with the declaration's
empty region, type, constant and trait parameters. Native comparison remains a
separate requirement; agreement between inputs does not establish their validity.
Synthetic regressions cover malformed and nonempty arguments independently in
local types and constructors. The actual compiler integration retains the matching
type-argument mutation as a refusal control. User syntax, observation schema and
target runtime behavior are unchanged.
Review subject: `fix(issy): validate record applications against declarations`.

### Instantiated scalar record contexts

The next profile extends the record boundary to direct scalar type parameters.
Horatio represents declaration fields as scalars or scoped parameter indices.
Applications supply the exact argument count, with no lifetime, constant or trait
arguments. Every parameter occurs as a direct owned field; substitution must yield
only scalars admitted by the root profile. Generic constraints, nested aggregates,
record interfaces, whole-record captures and custom Drop remain unsupported.

Candidate derivation distinguishes a record declaration from an immutable concrete
instance carrying its identity, arguments and substituted field types. Constructors
and typed places are checked against that instance. Field reads and writes check
the projected type, and helper-call shifts retain the complete instance. The
existing native comparison and naming adapter already preserve the arguments.
This is a concrete bounded metadata interpretation, not a general type graph.

The new Rust fixture uses three applications of one `Context<T, U>` declaration:
`Context<u32, bool>`, `Context<bool, u32>` and `Context<bool, bool>`. A closure
captures selected scalar fields while the root writes a disjoint field. The
integration covers this root and its composed caller, with exact generated Lean
equations and the existing Isar execution fact. No user syntax, wire schema or
target runtime machinery is added. Record admission is deliberately widened;
the application-refusal diagnostic now refers to its declaration without calling
it nongeneric. Verification results and review outcomes are recorded in
`.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): interpret scalar record instantiations`.

### Generic record composition growth

The generic leaf now uses the existing 1/2/4/8-layer growth regression. It retains
one scalar closure summary and one stateful summary per layer. The two permission
branches in the mixed-instance leaf each contain a named closure call, giving
`2 * layers + 2` call nodes across the bundle. The existing nongeneric matrix and
its `2 * layers + 1` count are unchanged.

Both variants measure generated source, observations and checking time, enforce
the existing artifact-growth bound, and reject lost intermediate state/payload
or a missing callee equation. The generic integration also retains the previously
executed one-sided field-type-variable mutation as a native comparison control.
This adds regression coverage without changing admission, derivation, wire
semantics or runtime behavior. Verification measurements and review outcomes are
recorded in `.helen/issy-u32-readiness/progress.md`.
Review subject: `test(issy): measure instantiated record composition growth`.

### Literal branches in generated execution facts

Generic field selection can leave literal Boolean guards in symbolic observations.
The rendering normal form now removes those branches after validation of the
complete candidate. Source admission, original observation trees, typed Lean
computations and helper dependencies remain intact. The generated interpretation
equation checks the simplified form against the original typed computation before
it is used for execution correspondence. Callee bodies remain opaque.

The Isabelle adapter renders the same simplified candidate without changing its
explicit trust status. This improves the inspectable execution fact without
widening admitted Rust types, adding observations or generating runtime machinery.
Controls retain rejection of malformed, unsupported and over-budget discarded
branches, preserve continuation slots, and require Lean to reject an incorrect
fold independently of the final execution theorem. Full pipeline results and
review outcomes are recorded in `.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): simplify literal branches in execution facts`.

### Bounded nested record contexts

Pinned Charon/Aeneas probes retain nested owned struct declarations, scoped field
applications and precise scalar closure captures. Admission now decodes local
record headers before their fields, supporting forward references without
expanding the type graph. Fields distinguish scalar arguments from record
applications. A declaration graph must be acyclic, with at most eight record
levels and eight expanded scalar leaves; shared branches count toward the bound
at each occurrence. Generic arguments remain scalars, with no regions, constants
or trait evidence. Every declared parameter must occur directly or through a
nested field argument.

Shared applications are checked under each binder arity and must be closed at
executable uses. This is sufficient for the admitted unconstrained scalar
parameters; it is not a contextual cache for arbitrary Rust types. Complete native
comparison still retains fields, arguments, layout and declaration identities.
The candidate producer memoizes concrete record instances, validates each typed
projection and rebuilds ancestors during nested replacement. Copies and branch
states remain independent, including assignments of helper-call results.

The nested fixture contains a five-leaf `Values<T, U>` inside `Context<T, U>`.
Its closure captures selected scalars, with a disjoint nested write before the
call and a nested call destination. The integration checks direct, closed-outer,
Boolean and composed variants, plus native, Lean, Isabelle and borrow-checker
refusals. Property observations, wire schema and target runtime remain unchanged.
Admission deliberately widens to nested owned records; the record-shape refusal
diagnostic now describes owned fields and scalar parameters. Record interfaces,
whole-value captures, references, custom Drop and trait semantics remain separate.
Verification results and review outcomes are recorded in
`.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): interpret bounded nested record contexts`.

### Kernel-checked HOL term construction

The symbolic Isar path now reifies the original candidate into a small HOL
language before using the generated execution term. A kernel-defined partial
interpreter distinguishes failed interpretation from Rust refusal with retained
state. Each helper and root receives an equation against the exact normalized
term used for its definition or execution fact. Literal guards are simplified
inside Isabelle; discarded branches remain in the reified candidate.

Replay excludes generated helper definitions from its simplifier and derives
callee signatures from resolved HOL constants. Each environment contains only
direct dependencies. Caller validation therefore checks call construction with
abstract callees, preserving named summary sharing. Interpretation proposition
exports and their sources join the existing artifact manifest and byte metrics.

The new controls ask the user property `True` while deliberately corrupting term
construction. They distinguish local semantic checking from merely proving a
property that happens to hold for a mistranslated program. This is not a proved
Lean/HOL correspondence: reification, primitive serialization and the relation
between the two interpretations remain explicit assumptions. Aeneas's generated
execution equation and native/annotated comparison are unchanged. No macro syntax,
symbolic wire schema or target runtime mechanism is added. Verification and review
outcomes are recorded in `.helen/issy-u32-readiness/progress.md`.

### Typed post observation profile

`issy::post` now classifies the annotated signature in one place. A Boolean
profile has Boolean inputs, an optional `&mut bool` cell and a `bool` or
`Result<bool, bool>` carrier. A Word profile has one `&mut u32` cell and
`Result<u32, u32>`. The closure form lowers only a Boolean profile, so a closure
over a Word profile has no lowering value. A second cell has no representation.
Observations are entry, returned and final values. A final observation needs a
cell, which only a cell profile supplies. One renderer produces the checker
spellings `entry_<p>`, `returned` and `final_<m>`; Horatio keeps its own copy.

The Isar form now scans the proposition and proof body with the lexer's
identifier rule; `\<...>` symbols are boundaries. It refuses `returned` and
identifiers that start with `entry_` or `final_` when the target does not offer
them. The diagnostic gives the byte offset and the offered names, not the text.
The lemma name is not a reference. The scan only refuses: letter symbols,
subscripts and qualified names can make it refuse text that Isabelle would parse,
and passing it grants nothing. Isabelle still owns inner syntax.

Exact expansion pins, taken before the change, show byte-identical output for
seven accepted closure and Isar inputs. A span view of the generated statement
pins its source-derived tokens. The final cell's parameter separators now share
the statement span, as the other parameters already did. The `isar_v2` encoding,
predicate argument order and native execution are unchanged. Proptests check
that rendering is injective and that the scan refuses exactly the reserved names
that the target does not offer. Verification and review outcomes are recorded in
`.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(belle): type the post observation profile`.

### Result-alternative guards

A guarded Isar property can now condition a claim on the Rust result tag:
`isl returned \<longrightarrow> C` holds `C` on `Ok`, and
`\<not> isl returned \<longrightarrow> C` holds it on `Err`. The tag binds no payload,
so `Ok saved => saved = initial` becomes
`isl returned \<longrightarrow> returned = Inl entry_target`. This states the
relational helper contracts that the rollback example needed as handwritten Lean.

The ML reader tests an implication's condition before it reads an entry guard.
Only `isl returned` and its single negation select the new node; every other
condition stays an entry guard, so a tag inside a conjunction, a double negation,
a projection or a `case` is refused by the existing value reader. HOL evaluates
the tag with `isl (fst outcome) = flag`, and the interpretation proof uses
`isl_map_sum` across the payload embedding. Lean adds `.alternative`,
`Outcome.succeeded`, and one axiom-free lemma, `embedReturned_isLeft`, that links
the typed tag to the raw `Sum.isLeft`. Wire tag 24 carries a flag atom and the
claim; both kernels extend their injectivity proofs.

A tag claim always takes the exact-summary route, because the state route
quantifies over every Rust result. The envelope atom stays `1`, so v1 artifacts
keep their bytes; two pinned digests check this. The report names
`guarded-observation-v2` only when tag 24 occurs, because a v1 decoder cannot read
it. Receipt readers select a decoder from the label and compare the label with the
decoded tags. Rust syntax, the observation schema and `contract.bin` are unchanged.
Review subject: `feat(issy): guard reconstructed predicates on the result alternative`.

### Inert linked helper postconditions

An `#[issy::post]` on a helper no longer blocks a caller's extraction. Before this
change, Horatio refused the helper's predicate slot, its link and its Isar
metadata. Now `scalar_contract` admits a helper postcondition as inert when four
facts hold: the helper is top-level; its `HasPostcondition`, the predicate's
`IsPostcondition` and the predicate's specification source agree uniquely; no
precondition role names either side; no retained function, trait method or
shared node refers to the predicate. One indexing pass reads every specification
link, and at most 32 helper postconditions are admitted, so admission work stays
linear in the document. `helper_postconditions()` lists the pairs.

Native comparison generalizes the subject-predicate rule. Every dropped annotated
slot shifts later identities by one, and a linked pair must form one two-member
declaration group. The CLI prints `helper_postconditions` only when a pair
exists, so existing contexts stay byte-identical. `derive` maps each pair's group
to its helper and removes exactly the listed predicates from its inventory
equation; a `src: Spec` label alone admits nothing. The caller receipt repeats the
links with `"checked": false`: the run proves the caller from derived helper
summaries and neither checks nor uses a helper annotation.

`contract/rollback_contracts.rs` carries the composed-update body with
result-alternative contracts on `stage`, `commit_or_restore` and `update`. The
maintained example stays unannotated. Horatio's CLI is a whole-file ledger
touchpoint, so its two claims receive renewal rows with unchanged scope.
Review subject: `feat(issy): admit inert linked helper postconditions`.

### Helper contracts consumed by a caller

A checked helper annotation is now the interface a caller proof consumes. Each
root is checked in its own run on one source; no multi-root inventory is needed.
`helper-contracts.py` reads the retained packages, checks every receipt digest,
keeps the verified bytes for compilation, decodes each provider's `property.bin`,
and attributes a provider to a root callee
by Rust name, checked signature and source digest. Attribution grants nothing.

In a copy of the caller package the consumer generates four modules. The contract
predicate is bound to the provider bytes by `⟨by decide, rfl⟩`. The contract is
re-proved about the caller package's own helper through the identity parameter of
`lean_predicate_sources`; root output stays byte-identical, pinned by four digests.
`caller_of_contracts` quantifies over the helpers, so no body or summary is
reachable, and the runner checks its import list exactly. `contract_shape`
identifies the generated root with the skeleton; `contract_property` follows. A
runner-owned module checks each theorem's type against the generated function and
the decoded bytes; labels and wrapper names are not evidence.

Controls change only the `stage` annotation: a false payload, a weakened claim and
a state-only claim. The false one fails in its provider run and again when its
bytes are re-proved in the caller package; the other two hold for the helper but
fail the caller proof. The state-only contract proves a target at the `stage` call
site instead of an `update` claim, because every caller branch depends on the
staged payload. This slice admits cell calls and observation leaves at the root.
Review subject: `feat(issy): consume annotated helper contracts in callers`.

### Lint-clean generated helper drivers

The maintained record fixture failed Lean compilation on
`linter.unnecessarySeqFocus`, which `-DwarningAsError=true` makes fatal. Commit
f62ff179 changed the helper-equation step `split <;> simp_all only [bind_tc_ok] <;>
try dsimp! only` to `split <;> try simp_all ...`. `try` takes a tactic sequence,
so the new text parses as `split <;> try (simp_all only [bind_tc_ok] <;> try dsimp!
only)`. The linter reports a `<;>` when each run of its left tactic leaves one
goal. On the record fixture's branch-only closure helper, `simp_all` substitutes
the condition and leaves one goal on each branch. Bodies where `simp_all` closes a
branch passed, and the record lanes did not run after that commit. The Lean
toolchain (v4.31.0) and the shared lake did not change in that interval.

Generated drivers now use `;` with `all_goals` and emit no `<;>`. Interpretation
and state proofs use `(split; all_goals try simp_all only)`; helper equations use
`(split; all_goals try (simp_all only [bind_tc_ok]; all_goals try dsimp! only))`.
Each step runs on one goal under `repeat'`, so the removed `focus` had no effect
and each tactic acts on the same goals as before. Theorem statements and axioms
stay the same. The text of each generated equation and state module changes, and
so do its receipt digests; no pin holds those bytes, and the four root-source
digests of `test-helper-contracts.py` stay equal. The interpretation and state
steps had the same latent defect, because `split` on a one-arm match gives one
goal. A rendering test refuses `<;>` in each generated equation and state module
and pins the `dsimp!` scope.
Review subject: `fix(issy): keep generated helper drivers lint-clean`.

### Terminating generic record interpretation

The generic record lane failed on its `direct` case: the interpretation step
stopped with `maximum recursion depth has been reached`, and `observations_exact`
depended on `sorryAx`. The `single` and `mixed` cases passed. Commit 2f3afe67 put
`repeat' split` before the step and changed `simp only` to `simp_all only`, so a
split hypothesis such as `p2 = true` now rewrites a branch condition to `True` or
`False`. `simp only` and `simp_all only` load no default simprocs, so `reduceIte`
does not run, and `ite_congr` enters both arms. The context `¬True` of the dead
arm becomes the rewrite `True ↦ False`. In `direct`, the inlined closure branches
on `allowed` again inside that arm. That condition rewrites to `False` and gives
its own arm the rewrite `False ↦ True`, and a literal branch below it then
rewrites without end. In `single` and `mixed`, the closure stays a helper call. A
dead arm there holds only a literal branch over leaves, so no second rewrite
forms. The step before 2f3afe67 compiles on today's `direct` module, because no
split hypothesis turns a condition into a literal there.

The interpretation `simp_all only` set now names the pre-order `↓reduceIte`. It
simplifies a condition first and, when the result is `True` or `False`, enters
only the live arm. Theorem statements and axioms stay the same; for `direct`,
`observations_exact` depends on `propext` and `Quot.sound`. The text of each
generated root and helper equation module changes, and so do its receipt
digests. No pin holds those bytes, and the `IDENTITY_ZERO` and v1 digests stay
equal. A rendering test pins the simproc in root and helper equations. The
`split_ifs <;>` loop steps of the property drivers stay. Before each pass, the
contextual `simp_all` removes each `if` that a hypothesis decides, so `split_ifs`
there always makes two goals and the linter cannot fire.
Review subject: `fix(issy): terminate generic record interpretation`.

### Public scoped proof terms

The scoped probe is now the public `belle::term` module. The open comparison
between the checked slot representation and a scope-branded boundary is closed:
the public API uses slot indices. Lean already proves constructor and
substitution correspondence for the slot representation, and closure-scoped
brands fall outside the Aeneas shape.

`Term` keeps the probe's private tree over de Bruijn slots and the bodies of its
four constructors: `variable`, `introduce`, `eliminate` and `instantiate`.
`scope()` and `conclusion()` read the checked state. Manual `Clone` and
`PartialEq` keep the Aeneas shape; equality compares scopes and slot structure,
so it is alpha-equivalence. `Error` keeps its variants and order. It is now a
`Copy` enum with `Display` and `core::error::Error`; `TypeLimit` returns its
`FormulaLimit` from `source()`, and no message holds user text.

`erase` replays the tree with `Theorem::assume`, `Theorem::introduce` and
`Theorem::eliminate`. `Theorem` keeps its three-rule boundary, and `formula.rs`
and `kernel.rs` stay byte-identical. The replay cannot be refused. Construction
already checked each premise, discharge and formula budget that the replay
applies. For the hypothesis limit, every constructor keeps one invariant: in
each subtree, the used outer binders plus the root scope are at most
`MAX_SCOPE`. `instantiate` can place an argument under body binders, so an inner
context can hold more than 32 slots, but the argument does not use those
binders. A const assertion keeps `MAX_SCOPE <= MAX_HYPOTHESES`. The erased
hypotheses are formulas of used slots. Equal formulas merge and introduction
discharges all of them, so erasure is one-way.

`proofs/Issy/probes/root.rs` now includes `belle/src/term.rs` as module
`scoped`, and `kernel.rs` for the erasure types, so generated names stay
`scoped.*`. The probe path in the 2026-09-14 entry now lives at
`belle/src/term.rs`. `probe-scoped.sh` passes before and after the move: eleven
native tests, all twelve handwritten Lean modules unchanged, 1,776 source hashes
and 39 artifacts. The generated `Types.lean`, `Funs.lean` and primitive template
hold the same declarations; only their order and source comments change.
`erase`, `Clone` and `PartialEq` are not extraction roots, so the Lean
correspondence does not cover them.

`tests/term.rs` checks the public API: distinct occurrences of equal formulas
under use, substitution of slot zero only, typed refusals with unchanged inputs,
the node, depth and formula budgets, a full 32-slot scope that erases to 32
hypotheses, and an inner context of 46 slots after instantiation. A property
test builds random terms with a type-directed operand search and tracks used
slots on its own. Each erasure keeps the conclusion, uses only formulas of used
slots, and holds under all Boolean valuations. `tests/term_representation.rs`
is the ported probe test; it keeps its eleven tests and adds one erasure check.
The new source changes only `inputs_sha256` in `proofs/Issy/emitted/emission.json`;
the emitted lane's Rust, Agda and Lean models stay byte-identical.
Review subject: `feat(belle): promote scoped proof terms to a public term api`.

### Loan identities for lifecycle restoration

`LifecycleOrigins` proves where the accessor's returned reference points. It does
not say which loan the reference holds, whether the parent stays suspended, or
which call may restore the owner. An equal-valued sibling or a continuation from
another call can satisfy an origin claim. This slice adds a restricted loan
interpretation of the same emitted bodies and binds restoration to loan IDs.

`BorrowLoans` is adopted from the stopped 2026-09-25 draft: `LoanId`, the
reserved, shared, loan, mutable and bottom values, activation, borrow creation,
`StorageDead` into dummies, frame return, execution and ID-directed give-back.
The draft did not compile, because `execute` used `(← ...)` outside a `do` block.
The non-final cases now form one `step` function, and `execute` calls it. This
fixes the error, and the erasure law needs a single transition per instruction.
Its semantics are unchanged. `run` executes a prefix without a return. The
erasure section adds `site`, `anchor`, `locate`, `erase`, an origin step that
mirrors `BorrowOrigins.execute`, `Commutes` and `simulation`. General laws: step
commutation gives run commutation; `StorageDead` moves a value that is not a loan
into a dummy and keeps every context value up to order; a reserved borrow cannot
be returned. The mirrored Aeneas rules are listed in
[`proofs/Issy/README.md`](../proofs/Issy/README.md); they were inspected, not imported.

`LifecycleLoans` states six laws over the tracked `borrowed` and `retiring`
bodies. The client context has explicit contents: owner in root 0, cell in root 1,
receiver borrow 0 and cell borrow 1. Erasure: both traces commute with `erase` at
each step. `borrowed_origin`, `retiring_origin` and `other_resource_rejected`
follow at this receiver and resource; `helper_origin` and `write_observation` are
not derived again. The
outer call step uses the inner commutation, not the origin helper theorem.
Identity: the returned child `6` reborrows through `5`, `4` and `3` to the field
borrow `1`, whose loan is the cell. The release field holds the loan `2` of the
suspended parent, and root 0 holds the loan `0`. Activation of `2` is a separate
lemma and keeps the erased frame. Storage death: after all intermediate reference
locals die, the chain is intact. Restoration: ending `6, 5, 4, 3, 2, 0` after a
client write `w` gives `owner i s (mutable 1 w) c b`, not the pre-borrow value.
Refusal: after the call every ID except `6` fails, including the callee's returned
borrow `4`; a consumed continuation fails; the second call's continuation cannot
rebuild the first owner. Falsifier: two owners and cells with one atom `a` give
children `mutable 8 a` and `mutable 13 a`, and the sibling's child still cannot
rebuild the first owner. The atom type has no equality instance.

The start context and client operations are premises, not derived facts. The
projection forgets IDs and other frames, so it is not an embedding. Commutation is
proved along these two traces, not for arbitrary contexts. `lifecycle-origins.py`
gains the new laws, exact axiom inventories, and four controls that the origin
laws accept and the loan laws reject: a two-phase returned reborrow in the LLBC
fixture, and three interpreter edits (a relabeled returned child, a return into
the outermost frame, a `StorageDead` that discards its value). Its new focused
mode checks the tracked projection without a fresh extraction. Verification and
review outcomes are recorded in `.helen/issy-u32-readiness/progress.md`.
Review subject: `feat(issy): bind lifecycle restoration to loan identities`.

### Lifecycle outcome predicate kernels

Profile `lifecycle-outcome-v1` admits one Isar statement about the returned
`Decision` of the generated `protocol::dispatch`. This slice defines the claim
language in both kernels; no runner, annotation or checker profile uses it yet.
The grammar has returned-decision equations, conjunction and entry guards. Guards
use Boolean entries, negation, conjunction and equalities of `Slot` or
`Option<u32>` terms. Decisions admit branches. Words are entries or literals.

The Lean kinds denote the generated `protocol.Slot` and `protocol.Decision`, so
Lean needs no second carrier; the module derives `DecidableEq` for both types.
HOL declares fixed images of the two types with the Rust variant order, and hides
the short constructor names. A qualified name is therefore the only spelling that
reads as a constructor; a short name is a free variable, and the reader refuses
it. The ML reader reuses the budget, the closure check and `publish` from
`Property_Observation.ML`, so this lane shares the byte export and its controls
with the guarded lane. It anchors and interprets the claim, then exports bytes. It
does not prove the claim.

The wire keeps tags 2 to 5 and 20 to 22, and adds tags 25 to 28 for constructors
and sorted equality. Tag 29 is a new versioned contract, so a guarded-lane decoder
cannot read a lifecycle claim, and the reverse. Negation and conjunction reuse the
branch tag; the decoder admits only those two Boolean branch shapes. The Lean
exhibit pins the bytes of the `dispatch` claim. Python recomputes them, and the
HOL controls export them from the source statement.
Review subject: `feat(issy): define the lifecycle outcome predicate in both kernels`.

### Lifecycle outcome targets in the post frontend

`Profile::Outcome` admits the signature class of profile `lifecycle-outcome-v1`:
one to eight inputs of type `bool`, `u32`, `Option<u32>` or a one-identifier named
type, no `&mut` input, and a one-identifier named return. Only an Isar statement
observes it. This change provides frontend admission only. No checker verifies an
outcome annotation yet: `check-postcondition.py` uses the scalar contract reader,
which refuses `Slot`, `Option<u32>` and `Decision`. The intended route is a
Horatio reader that binds the named types to exact declarations, and a Lean proof
of the statement for the generated function. A closure predicate and a statement
with a proof body are refused, because that route checks no HOL proof.

The linked predicate copies each named type token from the signature, with its
span. The frontend does not resolve names. The predicate is nested in the function body, so an item declared
in the body (`type`, `struct`, `use`) could shadow a copied name. The expansion
therefore moves the original statements into their own block, after the
predicate's block. The copied names then resolve where the signature's names
resolve. A stable compile test strips the verification attributes and checks the
predicate against shadowing body items; its control fails with E0107. Captures of
the wrapped and the plain `dispatch` give the same generated Lean body. `Option<u32>` is written
as `::core::option::Option<::core::primitive::u32>`. The profile offers entry
values and `returned` only, so `final_*` and every other reserved name stay
refused by the existing scan; the refusal lists the offered observations.
Primitive names, `Self`, multi-segment paths and generic arguments are not named
types. A named or `Option<u32>` input in any other profile now receives one
refusal message that names the three requirements.

`Target` keeps the parsed return, so the predicate's return type comes from a total
match and no profile needs a placeholder. The Boolean and Word classifications
are unchanged: they now also require that no input is named or optional. The
exact expansion of the annotated `dispatch` is pinned, and the six earlier pins
are unchanged. The emitted-definition inputs digest moves because `belle/src`
changed; the generated subject and Lean model keep their bytes.
Review subject: `feat(belle): admit lifecycle outcome targets in the post frontend`.

### Lifecycle outcome contract inspection

`horatio::contracts::lifecycle::outcome_contract` admits a Charon capture of the
annotated lifecycle function for profile `lifecycle-outcome-v1`. The capture
holds exactly the subject and its linked predicate, with `def_id` equal to the
slot, and no global, trait or implementation. The type inventory is exactly
`issy_lifecycle::protocol::Slot`, `issy_lifecycle::protocol::Decision` and
`core::option::Option`. Each is resolved by exact name and checked in the style
of the standard `Result` check: variant names, ids, `Isize` discriminants and
payloads for the two local enums, and the foreign declaration's items, generics
and `None`/`Some` payload for `Option`. A reordered `Slot`, a `u64` payload, a
changed discriminant or a local `Option` is refused.

The reciprocal link checks and the function-kind checks move out of
`scalar_contract` into `linked_predicate` and `function_kind`, unchanged, so both
profiles apply one implementation. The lifecycle signature reader resolves every
input and the return to `bool`, `u32`, `Slot`, `Option<u32>` or `Decision`,
refuses references and lifetimes, and compares body argument locals with the
signature. `inspect-lifecycle-outcome` prints the context. No runner consumes it
yet; the lifecycle runner is a later slice. Admission is not native comparison,
and it grants no execution, refinement or ownership fact.

The shared profile table gains the `lifecycle-outcome-v1` row. Horatio reads it
through a synthetic outcome document and `outcome_contract`; Python reads it
through `lifecycle-property.py`; belle reads its spellings as before. The CLI
file is the whole-file touchpoint of `erasure-cli` and `bridge-cli`; review rows
4407 and 4408 renew both, and the history commitment moves to 4409 rows.
Review subject: `feat(horatio): inspect lifecycle outcome contracts`.

### Two-cell exchange

Profile `u32-result-two-cell-v1` admits a root function with two `&mut u32` cells,
Bool or u32 entries and `Result<u32, u32>`. Only an Isar statement observes it. The
id has a fixed arity: every layer keys the outcome type `(returned, first, second)`,
not a cell count. The pinned Aeneas returns both given-back values inside the result
tuple, right-nested in source order. `test-two-cell-shape.py` pins this shape and
Charon's region numbering: one signature region per reference, in parameter order.

belle offers `final_<first>` and `final_<second>` in parameter order. The first cell
keeps the hygienic binding `__issy_final`, and the second uses
`__issy_final_<index>`, so every one-cell expansion stays byte-identical. A free
function widens a word profile by the second cell; other profiles refuse it. Horatio
admits a second cell only with the Isar Result/u32 contract, checks one region per
reference and refuses cell helpers under this profile. The Boolean profiles still
refuse a second cell.

Both kernels define the outcome and the claim language. Tag 30 encodes a two-cell
observation and tag 31 an equation about one final cell by position. Tag 32 opens a
two-cell claim contract; without it, a claim with only `returned` atoms would have
the bytes of a one-cell claim. The summary module keeps tags 18, 17 and 16 with tag
30 leaves, and a Lean theorem proves that no one-cell module has the same tree. The
derivation gives each reference its own cell key and refuses a call that passes a
cell. The state theorem compares both finals with `.2.1` and `.2.2`.

The exchange fixture passes in both modes: the Isar statement against the symbolic
summary, and the guarded claim reconstructed in Lean. Controls refuse position 2 in
both decoders, unordered or equal finals, swapped state components, a derivation
that writes the wrong cell and a statement with swapped finals. A direct
`final_left = final_right` in the replayed guarded lane needs a final-valued atom;
it is deferred. A second fixture calls a pure `u32` helper twice from the two-cell
root and passes in both modes; a cell helper stays refused under this profile.
Review subject: `feat(issy): check the two-cell exchange end to end`.

### Lifecycle dispatch annotation checked in Lean

`protocol::dispatch` now carries the lifecycle outcome statement under
`cfg_attr(issy_verify, ...)`. Plain `rustc`, the mutant replays and belle's
`lifecycle_probe` never expand the proc macro; belle declares the `issy_verify`
check-cfg because the probe includes the annotated source. The attribute shifts the
`Source:` comments of later `protocol.rs` declarations in the tracked
`Issy/Lifecycle/{Types,Funs}.lean`. A regeneration with the recorded source-built
compiler showed that no other line changes, so the comments were adopted by hand;
`--source-built` cannot adopt a model, and `--write` needs the binary pins.

`lifecycle-property.py` gains the runner. It captures `dispatch` from a scratch
cargo package twice, with and without `issy_verify`, and admits the annotated
capture through `inspect-lifecycle-outcome`. Both generated `protocol.dispatch`
definitions must equal a reference, source comments excluded, so the reference
`Lifecycle` contracts are contracts of this run's function. The standalone runner
uses the tracked model. `check-lifecycle.py` uses its positive run's fresh model
and compiled contracts, and compiles `LifecyclePredicate` beside them: a first
review round found that a tracked reference would stop `--write` from adopting a
semantics-preserving change to `dispatch`. Lean resolves each top-level module
prefix in one directory, so the lake objects of the kernel's other `Minerva`
imports (`SymbolicWire`, `SymbolicRaw`) are linked beside the fresh model. A
linked module that imports the lifecycle model is refused. Isabelle only quotes;
Python binds the quotation to canonical bytes. Lean proves three stages. The
execution proof keeps `dispatch` irreducible and uses `dispatch_live` and
`dispatch_stale` only: one case split on `slot = .Active notification`, one
rewrite, then simplification. Each stage has a fixed import list, an exact axiom
guard and a type guard; the claim-dependent proof text is the only generated part.

A false claim fails at `execution_property` with unsolved goals, after the anchor,
quotation and first two stages pass. A `final_slot` projection fails at the
annotated capture, where belle lists the offered observations. `check-lifecycle.py`
runs the stage after the origin checks and requires `ISABELLE_ROOT` before any
work. The result is a property of the generated function, not a refinement of
the native controller.
Review subject: `feat(issy): check the dispatch annotation through lifecycle contracts`.

### Dispatch annotation consumed by the take caller

A caller now uses the `dispatch` annotation as its only knowledge of `dispatch`.
`LifecycleDispatchConsumer.takeWith` is the generated `take` body over a decision
function variable, and `take_shape` identifies it with the generated `take` by
`rfl`. `take_stale_of` quantifies that function and its predicate, so the caller
proof cannot reach the helper body or the tracked `dispatch_*` contracts. It needs
one fact of the predicate: off the active slot, the result is `Stale`.

The runner's fourth stage instantiates `take_stale_of` with the run's
`execution_property` and proves the requirement from `propertyPredicate` alone.
The positive annotation yields `take_stale`, which `LifecycleQueue` already proves
from `dispatch_stale`; here it follows from the annotation instead. The weakened
control is true and passes its own stages. It constrains only `Exhausted`, so the
caller obligation stays open for every other stale slot, such as `Retiring n`. The
native capture also starts from `take`, whose generated body must equal the
reference. `check-lifecycle.py` compiles the consumer module beside its fresh
model, after `LifecyclePredicate`.
Review subject: `feat(issy): consume the dispatch annotation in the take caller`.

### Named sequents interpreted in Intuit models, 2026-10-10

The opt-in `belle/intuit` feature adds `belle::interpretation` beside the existing
kernel. A borrowed `Vocabulary` validates unique ordered Belle atom names. A
named `Model` binds those names to Intuit's checked persistent valuation; query
binding rejects even equal-size vocabulary reorderings. Source formulas lower
directly from their immutable trees through private cfg-gated lowering/count
methods appended after the existing formula implementation. The default feature
path and selected extraction-root line locations are preserved.

`Subject::Formula` and `Subject::Theorem` retain the exact immutable source.
Theorem interpretation lowers every undischarged hypothesis in kernel order,
followed by the conclusion, into one caller-owned node prefix. Interpretation
validates that complete DAG once. A returned `Query` retains the interpretation,
named model and world. Its `Judgement` contains the complete conclusion and every
hypothesis classification, and borrows no scratch. `Premises::Empty`, `Satisfied`
and `Unmet` state whether the selected context has no hypotheses, all hypotheses
are forced, or at least one is not forced. The conclusion is evaluated in every
case; interpretation manufactures neither a theorem nor a capability.

Vocabulary admission, complete lowering/admission, model validation, query binding
and evaluation each have separate explicit allowances. Lowering applies one node
bound and one work allowance across the complete subject. Evaluation applies one
work allowance to Intuit's complete DAG/conclusion evaluation and then every
hypothesis inspection and required future scan; a late refusal cannot publish a
partial sequent. Bridge rejection, Intuit structural rejection and resource refusal
have distinct typed branches. Model meaning and answers remain relative to the
supplied finite table, with no external identity or coverage assertion.

The actual Issy consumer uses macro-generated `acquired` and `lost` definitions
as atomic valuation functions. The monotone `[false, true]` model is admitted;
the nonmonotone `[true, false]` model is rejected. Native tests cover named
vocabulary, exact subject binding, ordered open contexts, delayed truth versus
forced negation, nested implications over transitive futures and cycles, scratch
reuse, exact and insufficient storage, and aggregate work refusal. An independent
recursive forcing oracle challenges randomly generated small persistent preorders.

Rust 1.98 all-feature Belle/Issy tests and default-feature Belle tests pass,
including nine new bridge tests and two actual Issy consumer tests. Strict
all-target/all-feature Clippy, bridge-only doctests, documentation, workspace
formatting and whitespace checks pass. Both new README Rust snippets pass as
doctests in an isolated consumer outside the checkout. The runnable Issy example reports
`Neither`, `Forced` identity and the expected persistence rejection. The normal
Issy dependency tree excludes Intuit; its dev dependency enables this consumer.
The lock change adds only Belle's existing workspace Intuit dependency. No new
Lean or extraction claim is made. A future slice can prove the source-to-DAG interpretation
and connect it to the existing abstract `Minerva.Integration.IssyIntuit.sound`;
native/compiler adequacy and external transition coverage remain separate work.
Review subject: `feat(belle): interpret named sequents in Intuit models`.

### Named formula compiler correspondence, 2026-10-10

The pinned Charon/Aeneas lane now captures production `Subject::Formula` lowering
through an actual Belle dependency. Private source adaptation separates scalar
compiler state from node storage and uses bounded, ordered lookup and hypothesis
traversal. Both subject branches retain their error priority, complete payloads,
partial storage writes and work accounting. Added administrative recursion requires
adequate native stack; it adds no semantic work charge.

`Minerva.Verification.Belle` derives the successful generated compiler's exact
postorder layout, root meaning, work and untouched storage from source-cache
validity and occurrence-local name resolution. Its two-column specialization
discharges the existing observer's formula-contact premise and composes with
actual generated observation and returned-owner followup equations. The generated
Belle carriers remain nominally separate from the older Issy capture, with explicit
representation maps and checked structural laws.

The semantic theorem covers formula subjects. Whole-theorem correspondence,
native compiler and borrow adequacy, allocation success and primitive fidelity
remain separate obligations. Native adaptation controls and source review provide
preservation evidence, not a universal equivalence proof. See the
[owning proof boundary](../proofs/Minerva/Minerva/Verification/Belle/README.md) and
[regeneration contract](../proofs/MinervaExtract/README.md#belle-named-formula-capture).
Review subject: `feat(belle): prove named formula lowering correspondence`.
