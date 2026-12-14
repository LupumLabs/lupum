# Description interpreter

`Frame.lean` proves frame commutation for the generated store. Two accepted
commands on distinct owned claims commute: run with run, run with close, close
with close, and advance with each. Both orders return the same results,
including renewed handles. The final stores agree on identity, resources and
leases. The two appended trace blocks keep their order of execution. A run
refused at startup, for its environment or for an exhausted generation, leaves
the store unchanged in either order. The hypotheses are explicit: one `Owns`
context for both claims, current live handles, lease room, prefix room and
joint trace room. The control `shared_order_differs` runs two constant writes
on one resource in both orders, and the final prefixes differ. Each law has a
concrete pin on a two-cell store. Thirty-four exact axiom guards cover the
module. These are Lean theorems over the generated definitions; native
adequacy is not claimed.

`FrameSchedule.lean` relates schedules of store commands on distinct claims. A
schedule addresses run, close, advance, suspend, force and discard to claims,
and threads the renewed handle or suspension of each claim. Its keyed log is a
ghost with one block per command: the slot of the claim and the events that
the command appended. The flat store trace has no per-resource projection,
because four event kinds carry no key. `equiv_iff_project` proves that
exchange equivalence of keyed lists is equality of all per-key projections.
Each generated command is local at the slot of its holding: an accepted call
edits only that slot and appends events, and a well-formed store that agrees
at the slot and has trace room gives the same reply and edit. `exec_equiv` proves that schedules related by exchanges
of adjacent commands on distinct claims are accepted together. Final holdings,
identity, resources and leases agree, and replies and logs are equivalent.
`trace_eq_flatten` identifies the appended trace with the flattened log, and
`step_comm` states the pairwise law for every command kind. The law needs a
well-formed store and injective claim slots; `keys_injective` derives the
second from one `Owns` context. Allocation is outside the law, because it
commutes only up to a slot permutation. A pin runs a concrete suspend, close
and force schedule and its exchange. Ninety-seven exact axiom guards cover the
module. These are Lean theorems over the generated definitions; native
adequacy is not claimed.

`Vave/Frame.lean` lifts the frame law to vave runs. A prepared vave run and a
prepared continuation run are local at the slot of their owner, because the
second store call uses the renewed handle of the first. Two runs on owners
with distinct slots therefore commute: the exchanged order is accepted with
the same executions, identity, resources and leases agree, and the two keyed
blocks are exchanged. Under the shipped readiness premises, `ready_comm` and
`continuation_ready_comm` obtain the first order with a generated derivation
for each run. One pin runs two prepared values built by `vave::Prepared::new`
on the two-cell fixture. Another runs two continuations refused for allowance:
their flat traces are equal, and their keyed logs differ by one exchange.
Thirty-six exact axiom guards cover the module. These are Lean theorems over
the generated definitions; native adequacy is not claimed.

`Vave/FiniteObservation.lean` connects the bounded write/stop schema used by the
[Rzk diagonal experiment](../../../issy/tests/rzk/README.md#owned-effects-on-the-diagonal)
to generated calls. `realizes` proves actual source admission, fresh allocation,
preparation, and execution for two Boolean parameters, first append, all three
tail operations, and allowances zero through two. `classifies` identifies the
projected terminal stage and full ordered trace for every matching call, and
proves the private stored prefix equals the written bits, including after fault.
The five observation constructors enforce the stop's write count.

Actual pure-argument exchange realizes the reversed observation. On the diagonal,
the complete run results agree on the same supplied store and handle, without
requiring fresh allocation or a successful result. Exhausted off-diagonal runs
provide a generated counterexample to recovering retained receipts from the
projection. Nineteen exact axiom guards cover the public interface. The proof
uses the existing evaluator provenance and store laws; it adds no extraction
axiom, native allocation claim, Rzk interpretation, or retained Squier cell.
An interpretation of this operational protocol into the phase/profile model
remains separate.

`Types.lean` and `Funs.lean` come from the pinned Charon/Aeneas translation of
`affectio::desc`, followed by checked discriminant-instance qualification.
Regenerate them with `extract-desc.sh --write`; do not edit them.
The script checks source commits, clean translator checkouts,
binary hashes, and Charon's compiler pin. It rejects unexpected support files.
Before Aeneas translation, Horatio audits the complete LLBC bodies for the bank
event take, reservation-result mapping, cumulative helper, and scalar append.
The reviewed structural snapshot retains type/trait context, source operands,
place projections, moves, branches, conditional drops, and unwind paths. It
normalizes source locations, comment metadata, control-node numbers, and hash-cons
IDs; the four selected source-text strings remain exact.
This is a source-structure drift gate; actual owner and native primitive
realization remain separate premises. See [the audit boundary](../../../horatio/README.md#prepared-native-operation-contact).

`affectio::desc::prepared` prepares one complete transition with fallible
reservations, then commits using moves while retaining displaced buffers.
Nine private roots extract the actual factory, commit, both borrowed receipt
getters, bank reservation constructor/underlying factory, and bank commit,
cancellation, and retirement into the
canonical model. The factory is parameterized by a private
reservation capability with a provider-specific error. Heap-backed construction uses
`TryReserveError`, the default parameter of `PrepareError<E>`. No external
support or allocator axiom is added.
`check-prepared-extraction.py` checks the exact prepared-function inventory and
reviewed qualified references before adoption or comparison. Eight mutation
controls reject missing, duplicate, or additional prepared functions and
unexpected references. Factory bodies may reserve through the capability and
construct buffers; bank providers may only move existing buffers and advance
their state; protected handoff bodies may neither allocate nor release.
Retirement bodies may invoke only the three declared clearing/detachment primitives. The
checker recognizes both single-line and multiline generated declarations.

`Prepared.lean` separates index safety from logical materialization. `Bounds`
suffices for exact generated commit, including the displaced state and trace.
`Ready` additionally binds the original live handle, next generation, actual
source evaluation, committed endpoint or fault replay, and cumulative trace.
Its correspondence theorem identifies the entire generated `Store::run` result.
It needs no further worst-case capacity bound: the already materialized trace
and endpoint supply the exact logical bounds. The handoff theorem joins that
call with both generated getters and the retained buffers. Existing ownership
judgments transfer under their stated capacity premises. Controls reject mere
index safety, missing trace, and mismatched returned state, and show that a later
commit does not restore authority through a retained receipt.
The concrete fault-after-write fixture starts from generated source evaluation
and checks private state, owner absence, generation, old buffers, and stale
origin in the same handoff. Thirty-two exact axiom guards cover this boundary.

The translated commit's second `Prepared` value is Aeneas's store-borrow
writeback. It is not a reusable native token. The proof's `observe` projection
does not execute `Receipt::into_parts` or release storage. The pinned tools emit
external axiom templates for `Vec::try_reserve_exact`, `TryReserveError`, and
explicit `core::mem::drop`; none is imported or replaced with an infallible model.
The native `Heap` implementation, ordinary drop, and physical storage
backing remain outside this extraction. `Prepared.realizable` remains a logical
existence result. `PreparedFactory.lean` instead follows the actual factory.
Its `ReservationContents` premise requires successful reservations to return
empty vectors while permitting errors to change the provider's state.
`materialize_success` derives the actual selected argument, exact endpoint,
complete outcome, and cumulative trace. `factory_ready` establishes every
`Ready` field from successful construction; `factory_correspondence` and
`factory_handoff` join that result to commit and its exclusive-borrow writeback.
Every returned factory error writes back the original store for all backward
arguments and preserves the provider state actually returned by the factory.

`SingleStep.lean` supplies exact returned and stopped interpreter equations.
An initial refusal needs no unused prefix capacity. Factory controls reject
nonempty reservation contents, preserve an attempted-denial counter, and join
the actual faulting factory with private replay, receipt projections, retained
buffers, and consumed-handle staleness. Forty-seven exact axiom guards cover the
factory declarations, correspondence, singleton equations, and controls.

`PreparedFill.lean` proves the actual generated scalar-copy loop. Each active
iteration has spare capacity under its suffix bound, pushes the selected value,
advances its index safely, and preserves that bound. A decreasing suffix length
proves termination and exact appended contents under the admitted logical bound.
Nine exact guards cover the loop, contents lemmas, and generated definitions.
Boolean prefix copies and both cumulative-trace fills use this same helper.
`append_copy_contents` and `append_copy_success` replace the former bulk-extension
lemmas; `push_success` keeps its name in this module.

The native helper uses `Copy` and scalar `Vec::push`, whose
[capacity guarantee](https://doc.rust-lang.org/std/vec/struct.Vec.html#guarantees)
excludes reallocation with sufficient spare capacity. Bulk extension no longer
belongs to the prepared extraction allowlist. Property tests check actual
allocation identity, capacity, complete contents, and zero heap activity for
Boolean and event fills, including nonempty destinations and excess backing.
The Lean vector model still erases physical capacity. Relating an actual native
allocation to the bound remains an interpretation premise; these fill proofs
do not establish provider acceptance or total factory completion.

`PreparedNativeFill.lean` adds a conditional all-execution bridge to the emitted
scalar loop. Its native boundary fixes an ownership predicate, actual capacity,
stable source/retained frame, running states, and normal returns. Every native
step must decrease a bounded administrative rank, follow the actual generated
body, or realize its return. Progress excludes stuck states. `MustReturn`
provides a uniform path bound, accessibility, a normal return, and the correct
postcondition at every terminal state. A self-loop is excluded, and every
reachable prefix retains the ownership and frame predicates. Seventeen exact
guards cover the definitions and exported results.

`PreparedCumulative.lean` names the production `fill_cumulative` helper: one
actual cumulative bank take followed by the two existing scalar fills. The
generated take fixes the returned field and exact provider successor; fill
completion derives both cumulative contents without a successful-run premise.
Denial preserves the actual returned provider state. The native composition
threads the first returned vector into the second segment under the same
capacity, ownership, and frame predicates, and identifies the generated helper's
result. Six exact guards cover these boundaries and the generated helper.

`PreparedNativeScalar.lean` derives those scalar laws from guard, read, push,
increment, and return contracts. `PreparedNativeCumulative.lean` joins the take,
both fills, their handoff, and final return on one supplied execution relation.
Both fills share the same owner and exact remaining-bank frame. Every permitted
execution returns within `4 * (before.length + extra.length) + 9` supplied
operation transitions. `PreparedNativeExamples.lean` rejects inconsistent reads,
early return, lost ownership, self-loops, repeated empty takes, exhausted
readiness, and the incompatible counted-pool policy. Thirty-one exact guards
cover these three modules.

Actual native configurations, source borrows, owner realization, and local
primitive correspondence remain premises. The step bound is relative to that
semantics; compiled costs and whole-constructor native completion remain separate.
A native property test runs the actual take and two fills with a retained receipt,
checking exact contents, pointer/capacity, provider successor, untouched fields
and source owners, and zero heap activity.

`PreparedPlaces.lean` interprets finite event-vector places at the cumulative
transfer cuts. Live descriptors retain identity, backing, contents, and a
capacity bound; a moved-out place has no descriptor. Immutable source loans bind
the exact descriptor identity, backing, and contents. Admitted consuming moves
require a vacant destination and unborrowed source and destination. They preserve
layout, exclusive descriptors, disjoint backing, source loans, and separation
from the supplied external frame. Replacement additionally installs a fresh live
allocation-free vector in the bank field.

`PreparedCumulativePlaces.lean` ties that replacement to the generated cumulative
take and its exact `Done` successor, retaining the other five bank descriptors,
including unused fault-path backing. The first-return-to-second-argument handoff
moves the entire descriptor while preserving both source places. A grounded
`extra` loan supplies the second generated append's actual source values; the
first generated append equation connects the result to `fill_cumulative`.
Thirty-five exact guards cover both modules, including rejection of duplicated
descriptors, shared allocated backing, pinned movement, substituted source
contents/backing, and a wrong selected owner. Empty handoff still consumes its
source descriptor.

These are descriptor-transfer laws, not an instantiation of the supplied native
execution relation. Native ownership and payload addressability, initial frame
realization, loan scopes, LLBC site/control correspondence, conditional drops and
unwind coverage, scalar primitive return, and costs remain obligations. The
first-call equation is a premise here; it must come from native scalar completion
in the eventual adapter. No runtime identity registry or public API is introduced.

`PreparedPayload.lean` interprets initialized event contents through a supplied
byte decoder. An in-place append supplies the newly decoded element and its
payload-byte footprint. The proofs derive preservation of the old prefix, every
other owner and grounded source loan, and all retained buffer bytes regardless
of element type. `Places.update_valid` preserves descriptor and loan invariants
when an unborrowed vector changes contents with the same identity and backing.

A read from a grounded source identifies the actual generated indexing result.
Together with spare capacity and the append footprint, `iteration` derives one
generated scalar-loop successor, its next index, remaining suffix capacity,
updated stored heap, and unchanged frame. Twenty-seven exact guards cover the
module. Negative controls reject an undecodable initialized element, a changed
disjoint byte, a push retaining empty backing, and growth through a whole-vector
immutable loan.

The memory view observes allocation payloads; descriptor and control effects
need separate interpretation. Faithful native decoding, actual memory access,
the returning write footprint, native successor/control correspondence, and
progress remain premises. This supplies local payload preservation for a future
native adapter; it does not instantiate the native execution relation or prove
whole-loop native completion.

`PreparedObserved.lean` connects those logical heaps to descriptor-and-byte
snapshots. A descriptor carries stable owner identity, backing, an initialized
`Usize` length, and its capacity bound. Snapshots carry no logical vector
contents. `Matches.unique` proves that the same snapshot cannot describe two
different initialized heaps. Stored contents survive descriptor moves and
empty replacement.

A returned push supplies descriptor identity/backing preservation, a length
increment, and its element write footprint. The after-descriptor's bound implies
spare capacity before the write; appended logical contents and the actual
observed successor's interpretation follow. Take and handoff reuse the generated
bank-successor and consuming-transfer proofs. Separate scalar snapshots retain
the push-return world with its old cursor and bind the generated body to the
observed cursor after the separate increment. Thirty exact guards cover these
definitions and six rejection controls, including reuse of a stale pre-push heap.

Faithful native snapshot projection, owner-identity assignment, read/write/move
effects, control coverage, and progress remain required. The normal split does
not classify or realize the retained LLBC unwind successors. This is an
operation-observation adapter; it does not yet instantiate
`NativeScalar.Primitives` or supply a native execution relation. Snapshots cover
event-vector metadata and payloads; the native bank protocol state must still
be related to the named generated provider successor separately.

`PreparedObservedFill.lean` instantiates the existing relational `NativeFill`
boundary directly on supplied execution states and their phase, descriptor,
payload, and cursor observations. Local effects constrain raw successors;
successor ownership and protected bytes follow from the observation proofs.
The invariant retains the fixed owner identity/backing, grounded source loans,
vacant return place, complete stored contents, and baseline bytes for every
source loan and external frame buffer. Logical progress synchronizes at push
return; the later observed cursor increment is a silent logical transition.
Return moves the descriptor into the vacant, unborrowed output and consumes
the input place.

The adapter derives all-path completion and prefix ownership, with complete
appended contents and a `4 * source.length + 3` bound on declared cut edges.
Its segment relation filters only the current active phase. Every actual
successor remains visible; an unexpected exit cannot disappear through a
successor-side invariant test. `reach` transports segment completion to reaching
the same return on the enclosing execution relation. Twenty-seven exact guards
cover the module, including controls rejecting unexpected exits, stalled cuts,
and lost returned descriptors.

No execution evaluator is introduced. Faithful native observations, primitive
effects/progress, and coverage between cuts remain bridge premises. Exceptional
successors must be excluded under the invariant before these normal effects can
hold; this module supplies no exceptional exit contract. The edge bound is not
an instruction or cleanup-cost bound. Native bank-state correspondence and
connecting both observed fills to cumulative execution remain separate obligations.

`PreparedAcceptance.lean` supplies constructive generated completion. Successful
admission and actual accepting `Calls` for `Lengths.requests` suffice to construct
`materialize`'s successful return at the same provider endpoint. The proof derives
the exact fill lengths, bounded trace construction, safe epoch/allowance updates,
and selected fault branch. It covers initial refusals without requiring room for
an unused write. No whole-constructor success premise is assumed.
`factory_of_materialize` connects that return to the generated factory and its
writeback. `factory` derives `Ready`; `handoff` carries the actual commit, full
source result, both receipt views, retired buffers, and stale original handle.
Six exact guards cover these entry points, including the invariant-indexed
materialization and factory variants.

`PreparedAcceptanceExamples.lean` uses a logical provider that consumes exactly
the next typed request. Its call-chain proof is independent of the constructor
and instantiates actual factory completion for every admitted request plan.
Wrong species or length leaves the plan intact; zero-length calls consume their
request; an empty provider satisfies the contents law but makes the factory fail.
Seven exact guards cover this fixture. It owns no native buffers and supplies no
physical acceptance evidence. The concrete bank below supplies its own actual
call premises; a contents law alone still cannot do so.

`PreparedBank.lean` connects the concrete native reservation provider to generated
completion. The raw extracted state does not encode checked emptiness in its type.
`ReservationInvariant` therefore states empty successful returns and preservation
of a supplied provider predicate. `ReservationContents` remains the unrestricted
special case. The generic materialization/readiness implementations thread the
predicate; their original global entry points are derived specializations.
Five additional guards in `PreparedFactory` cover this shared boundary.

Ten bank guards establish checked logical entry, actual accepting calls for every
admitted three- or six-buffer plan, factory completion, the complete erased
source/commit handoff, exact prefix-field transfer, and unchanged provider state on each typed
denial. An occupied-prefix control rejects a false global emptiness law. The bank
factory proof assumes successful protocol admission and the logical erasure of
checked empty buffers, not success of the whole factory or an accepting schedule.
Public bank checkout, vacancy ownership, `capacity()` validation, and drop
remain native boundaries. They are not established by these
roots or a Lean allocator axiom.

The additive `affectio::desc::prepared::bank` API owns six typed buffers and
borrows one exclusive return slot through preparation and receipt retention.
Consuming cancellation discards a complete private candidate. Consuming retirement
relinquishes receipt data, detaches its packet child, and returns the displaced
store buffers and other compatible empty backing. Installed buffers stay with
the store; capacity is rechecked on reuse. A retained first receipt requires a
separate bank for a second call. Dropping releases backing and leaves that bank
unavailable; forgetting is not a return. Compile-fail examples protect exclusive
checkout and consuming retirement. No partial-prefix payload promise is added.

Nine native tests, including a property test, check exact source results,
allocation/capacity conservation, zero heap activity, unused fault backing,
refusal precedence, every role's insufficient capacity, occupied unused slots,
request mismatch at every prefix, retained receipt frames, and capacity exchange.
The additional observer delegates to the actual native clearing/detachment
primitives. It checks their ordered inputs, pointer/capacity preservation, child
metadata, and zero heap activity for cancellation and retirement on every branch.

`PreparedRetirement.lean` follows the shared Rust return algorithm through a
private primitive capability, instantiated natively with concrete `Vec::clear`
and `Vec::pop`. Local `Primitives` contracts require returning empty contents,
detaching the actual optional packet, and retaining the next valid primitive
state. From them, the proof derives the actual generated cancellation and
retirement returns, including their ordered `Calls` and the reached post-state.
`factory_single` derives the at-most-one packet and matching resource presence
from bank admission and construction. General `Ready` alone does not imply this
shape. The actual bank commit callback composes with retirement to restore the
bank slot while leaving the committed store and stale original handle intact.

Sixteen exact guards cover this boundary. Logical unused fields are preserved;
remaining empty contents return empty. A divergent first primitive makes the
generated return diverge. The plan contains at most six primitive invocations.
An explicit `Charges` law on the actual calls yields summed nonrefundable work;
this does not instantiate native charges or fund any interruption. `NativeRetirement`
has no work account, and the invocation count is not a native execution cost.

The native primitive interpretation still must preserve the exact allocations,
not just their empty erased contents. It must also establish vacant overwritten
slots, an unbacked absent history, and an exclusively borrowed vacant home.
An empty vector can own backing, so the erased model proves none of these
physical facts. Rust construction and tests support this bridge; `clear` and
`pop` remain outside the pinned vector model. Neither arbitrary partial exits
nor native retirement totality follow without the local interpretation.

The local Clippy expectations preserve source forms required by the pinned
translator: `Option` residuals lack a model, and `?` on the factory's returned
borrow produces an invalid residual translation. The bank keeps explicit empty
replacement in the extracted vocabulary. Canonical regeneration and
Lean compilation continue to check these boundaries.

Native tests still compare the complete outcome and store with `Store::run`,
including fault writes and lease changes, inject each reservation failure,
and instrument the commit for allocation and deallocation. Logical reservation
contents do not establish capacity, allocator acceptance, or bounded reporting
work. The protected Vave continuation below composes those returning factory
results. Its next boundary is an external resource profile tied to the emitted
schedule and a separate native backing contract.

`Client/` checks calls through an actual Cargo dependency. Its standalone Rust
harness reaches allocation, view, advance, run, and close, constructs a
one-step program, and reads the cursor of a successful outcome. Charon keeps
the six external function bodies opaque while exposing public data shapes.
`TypesExternal.lean` and `FunsExternal.lean` import the canonical generated
definitions above: they add no axioms, replacement implementations, or duplicate
types. `Client/Proofs.lean` proves exact function equality for all five calls,
transfers the owned run judgment, and retains the unchanged store on generation
exhaustion. The Rust constructor returns the exact admitted `Source.primitive`.
Cursor inspection is total, agrees with the actual dependent result's terminal
cursor, and returns none on protocol stops or absent resources. Inspection
grants no authority. Fourteen exact guards permit only the reported standard axioms.

Run `AENEAS_ROOT=/path/to/aeneas ./extract-desc-client.sh` from
`proofs/MinervaExtract`; use `--write` to adopt intentional client changes.
The script requires each external module to contain only its canonical import,
then reproduces the canonical Desc model with its existing pin checks. It checks
the client output, public-type snapshot, and both external-interface templates.
The templates are stored as `.txt` snapshots and are never compiled; their
placeholder axioms supply no proof assumptions. Compiled external references
resolve through the canonical imports. The type template also lists an unused
`MaybeUninit` declaration reached by the vector macro. Repository prefixes
in dependency source-comment paths and final newlines are normalized. Function
bodies and interface declarations are unchanged.

`share-desc-client-types.py` compares all twelve reachable public declarations
with `Desc/Types.lean` before removing their complete blocks. It checks exact
constructor and field order and payload types. It qualifies canonical type
references to the expected Cargo namespace and compares the unchanged client
body, rejecting alternate spellings. Only the specified source metadata and
pinned attributes may differ.
Qualified canonical names remain distinct, and nested prepared types do not
enlarge the client's twelve-type boundary. The canonical `Desc.Discriminant`
reader generator supplies enum support.
Unknown attributes, missing or duplicate declarations, and unexpected module
contents are rejected. `TypesShared.txt` retains the generated public shapes
for drift review; it is not compiled. The eleven focused Python tests run
against fresh output during regeneration and against the saved snapshot when
invoked without arguments.

This boundary avoids a pinned dependency-MIR limitation: transparent external
`Store::run` contains post-move discriminant reads that Aeneas rejects, although
the local-crate extraction succeeds. Moving the enum matches into terminal
helpers did not resolve it and was not retained. The client lane establishes
canonical call and public-representation linkage. The Vave lane supplies the
two-call Rust dispatcher. The process-wide identity mint remains unverified.

`Source.lean` connects Vav's extracted finite source admission to two generated
store calls. `SourceDependent.lean` passes the producer's actual cursor to its
continuation and derives the matching owned tail. Its erasure theorem retains
the complete execution; its return theorem retains the dependent cursor,
resource identity, frame, and ordered writes. `SourceCapacity.lean` discharges
both calls' capacity premises from finite initial bounds. `SourceExamples.lean`
inhabits those premises through allocation and checks source binding controls.
`SourceSubstitution.lean` connects the actual generated Vav reindex operation
to both calls and the enriched dependent result. Its continuation square
uses the same actual returned state; constants and diagonals change only the
Cartesian inputs. It transports `Ready` separately and compares complete
outcomes without assuming successful execution or adequate capacity. The
terminal cursor reconstruction is specific to that result family.
The source contract (`docs/owned-source-fragment.adoc`, archived) connects this
Lean interpreter to the production Vave dispatcher.

`Vave/Types.lean` and `Vave/Funs.lean` translate the production `vave` crate.
The two external `.lean` modules import canonical Desc and Vav definitions.
`extract-vave.sh` first reproduces both dependencies, then compares fifteen Desc
and five Vav public declarations before sharing their canonical types. The three
prepared declarations include every limit, error payload, and receipt field.
Twelve tampering tests cover both dependencies and the twenty-two retained Vave
declarations. Local payloads stay verbatim; the sharing pass validates their
inventory, paths, and declaration forms without replacing their types. Sharing
does not rewrite generated function bodies. The three `.txt` snapshots record
the public-type input and unused external templates.
The additional Vav declarations are `record.Error` and `owned.continuation.Error`;
record and owned-continuation owners, borrowed records, quotations, constructors,
and their methods use canonical aliases through the existing external imports.
Payload, namespace, and source-metadata drift are rejected, including nested
continuation errors. The separate owned-client boundary remains three enums.

The thirty-two handwritten Vave modules have 347 exact axiom guards:

| Module | Contract | Guards |
| --- | --- | --- |
| `Vave/Preparation.lean` | Exact input validation, preparation, actual-support selection, and Cartesian pullback | 14 |
| `Vave/Result.lean` | Complete store-result classification and raw erasure | 13 |
| `Vave/Execution.lean` | Both generated calls and their run judgments; execution erasure | 7 |
| `Vave/Ownership.lean` | Authority at each stop, with exact retained state and trace on interruption | 6 |
| `Vave/Dependent.lean` | Runtime cursor, dependent selection, erasure, and full successful package | 7 |
| `Vave/Support.lean` | Fixed dependent pair indexed by the actual first endpoint and selector; both generated invocations, resource identity, and supported startup interruption | 4 |
| `Vave/Examples.lean` | A valid near-limit store commits one write before continuation exhaustion; equal erased executions do not identify attached Boolean data | 6 |
| `Vave/Readout.lean` | Actual cursor parity and its naturality for the immutable constant snapshot carrier | 4 |
| `Vave/Record.lean` | Constructive actual endpoint binding, complete native interpretation, actual producer/tail calls, retained record, framed authority and protocol stops | 16 |
| `Vave/RecordSubstitution.lean` | Readiness transport and complete continuation equality under capture precomposition | 3 |
| `Vave/Continuation.lean` | Actual owned preparation and execution, canonical binding, and all producer/tail outcomes under explicit resource premises | 10 |
| `Vave/ContinuationResult.lean` | Public result views, complete retained record interpretation, actual dependent continuation, framed authority, and ordered traces | 10 |
| `Vave/ContinuationSubstitution.lean` | Whole-source substitution, complete retained data, readiness and full execution preservation; prepared-producer specialization | 7 |
| `Vave/ContinuationExamples.lean` | A successful producer retains its record and committed write when lease exhaustion rejects tail startup | 1 |
| `Vave/ContinuationCuts.lean` | Actual call reachability, phase data, current authority, ordered traces, and completed public result correspondence | 32 |
| `Vave/ContinuationNesting.lean` | Two checked sites share their selected middle call; both histories survive every inner outcome, including a final fault | 18 |
| `Vave/Protected.lean` | Generated protected dispatcher and borrowed projections, complete receipt-backed binding, and retained producer across all tail outcomes | 48 |
| `Vave/ProtectedFactory.lean` | Actual factory receipt validity, invocation correspondence, returned-error atomicity, and protected dispatch to source cuts, authority frames, and ordered traces | 7 |
| `Vave/ProtectedSchedule.lean` | Actual factory and dispatcher request transcripts, outcome-specific call bounds, producer/tail accounting, and joint source-cut correspondence | 16 |
| `Vave/FiniteObservation.lean` | Finite runtime observations, distinguishing contexts, and Cartesian substitution | 19 |
| `Vave/ProtectedDemand.lean` | Selected protected calls at actual provider worlds, with explicit provider postconditions | 20 |
| `Vave/ProtectedDemandExamples.lean` | Admitted and exhausted banks, and counted denial | 7 |
| `Vave/RecordSigma.lean` | Actual endpoint binding as a complete dependent record | 2 |
| `Vave/RecordAggregate.lean` | Full motives and retained records across every tail outcome | 10 |
| `Vave/RecordWorld.lean` | World substitution of the retained record and its aggregate motive | 3 |
| `Vave/RecordReturnWitness.lean` | Constructed signed return evidence for the complete retained record | 9 |
| `Vave/RecordReturnPasting.lean` | Return pasting with preserved record observations | 7 |
| `Vave/RecordReturnSubstitution.lean` | Accepted and budgeted source substitution preserve signed retained returns | 2 |
| `Vave/RecordRead.lean` | Signed indexed reads of the actual retained record | 6 |
| `Vave/RecordConsumer.lean` | Constructor-derived checking, signed consumer selection, and substitution | 10 |
| `Vave/Caller.lean` | Complete constructor–capture–prepare–execute caller, atomic admission refusals, derived checking, execution and admitted substitution | 12 |
| `Vave/Compositional.lean` | Whole-caller equality to retained sequencing over extracted primitives on every result branch, without readiness assumptions | 11 |

The private extraction fixture in `vave/src/continuation/caller.rs` uses only
public constructors and execution methods. Caller-owned `Option<Prepared>`
storage makes the returned execution's source borrow explicit. All three
admission refusals preserve the previous slot and store; successful construction
replaces the slot before execution. Runtime refusal and fault remain execution
outcomes. The Rust controls cover 54 operation/capture/allowance combinations,
dependent lengths zero and three, the actual retained endpoint, and all three
admission errors against an occupied slot.

`Caller.Inputs.construct` derives `Formation`, including `Checked`, from input
provenance and actual constructor results. `Inputs.run` derives the producer bit
and connects the complete generated caller to existing derivation, framed
authority, exact trace, outcome, and signed retained-record laws under independent
`Ready` premises. `Formation.substitute_of_returned` reconstructs formation for
the inputs described by an accepted source substitution and compares both whole
caller results. It preserves the runtime state/store, complete semantic record,
and consumer witness. This is a generated-model theorem; it neither adds a Rust
substitution wrapper nor identifies whole effectful execution with a future-evidence
denotation. The canonical aliases have nine additional exact axiom guards.

`Compositional.inputs_realize` derives formation and the producer bit from the
same input provenance, then identifies the complete caller with `State.retain`.
The mathematical record selector chooses the tail at the actual first endpoint
and returned store. The primitive interface is explicit and instantiated by
`vave.invoke`; its implementation is not hidden in the sequencing operation.
Equality covers returned stops, outer failure, and divergence without `Ready`.
It therefore separates compositional correctness from totality and ownership,
which continue to use the existing independent readiness contract.

`ExecutionDerivation` retains the complete calls and their postconditions.
`run_interrupted` establishes the first endpoint's state transition, exact trace,
and framed ownership. `run_dependent_return` identifies the full successful
cursor package, using uniqueness only for this terminal-cursor family.
`run_supported_return` gives a dependent pair of `Supported` endpoints, each
carrying its source `RunState`. It retains both actual invocation equations,
the raw-to-dependent selector equality, both ownership/resource-identity facts,
the ordered trace, and the exact final dependent return.
`run_supported_interrupted` retains the first supported endpoint, selected
request, actual second startup refusal, ownership, identity, and trace.
The pair is relational evidence, not a decoder
of the first endpoint from the final runtime result. The erasure counterexample
protects the separate rule-compatibility requirement for data-bearing families.
The malformed raw-result panic branches are excluded under the existing store
judgment. Capacity assumptions concern representation bounds, not allocation
success. Extraction adequacy and the canonical external models remain premises.

`Record.Checked.bind` constructs the actual endpoint binding and finite
selector result from the checked source and matching immutable captures.
`binding_interprets` fixes the selected bit, internal label, actual witness, length, and every
entry, including out-of-range reads. `binding_snapshot` connects these to the
native record using `snapshotReadout`. This is a deliberately restricted
constant endpoint functor: transport preserves the completed snapshot. No
naturality claim identifies that snapshot with a later growing store state.

`Record.execute` retains `Binding × Computation` so the first bound record
survives every second-call outcome. Its erasure is the actual selected
`Store.run`; `execute_invocation` identifies the existing extracted `invoke`.
`continue_actual_return` starts from the actual successful producer call and
constructs the supported endpoint, binding, and readiness for the tail,
preserving the combined trace and frame. Success preserves the renewed claim
and resource identity; startup and protocol stops retain their existing
postconditions. Finite prefix/trace bounds imply modeled totality.
`RecordSubstitution.substitute` follows the extracted record substitution,
preserves the internal label, retained witness, machine length, every entry and selected bit,
and equates the entire later computation, including stops.

The production `vave::continuation::Prepared` implements the retained-record
form with an owned execution state and borrowed public views. The original
`vave::Prepared` remains the separate final-endpoint interface. Neither form
claims that retained historical handles still confer current authority.

`ContinuationCuts` models entry, an already returned producer stop, raw successful
return, completed record selection, and an already returned tail. A raw cut has
no selected argument or record. Reached edges carry the actual generated call
and its ownership judgment. Completion recovers the existing full execution,
store, and public retained-record getter. Determinism equates both executions
and stores for completed cuts from the same input. First-call provenance
includes startup rejection, refusal, and fault as well as successful production. The explicit producer bit
must also satisfy `first_captured_record` to identify an admitted prepared source;
`prepared_runs` and the readiness-based construction carry that requirement.

`ContinuationNesting` splices two existing checked sites at the outer site's
selected tail call. Both producer issuing equations and exact primitive identity
are required. The second producer uses the argument selected from the actual
first record. Its complete execution retains the first history outside every
inner outcome; after a second successful producer and final fault, both public
record views remain available, the trace includes all three calls, and only
the unaffected authority frame remains. Inner readiness constructs such a
completed nested result under the existing bounds. This is composition of
actual call equations, not sequentially running both overlapping two-call plans.
A single `Completion` receipt joins both preparations and runs at the same middle
store/call with the complete retained getters, authority, and ordered trace.
Immediate inner stops also recover the corresponding outer prepared execution.

These are logical cut and composition contracts over extracted operations.
They introduce no runtime grammar, allocation policy, or resource-stop API.
In particular, a completed cut can describe the source state at a future
reporting failure, but does not reserve storage for reporting it. Native return
handoff, reporting work, and the growing/cloned buffers inside `Store::run`
still need their own backing and failure contract. The supplied readout relation
and extraction adequacy remain explicit premises.

`Protected` proves the actual receipt-backed binding and borrowed result roots.
`ProtectedFactory` instantiates the private invocation capability with the
generated reservation factory, commit, and exclusive-borrow writeback. Valid
receipt classification follows from successful materialization. Under the
existing checked-source readiness premises, each returning dispatch corresponds
to a reached cut with its actual authority frame and ordered trace. Preparation
denial remains at entry or the selected tail's ready cut; it does not invent a
protocol refusal. The native adapter and heap provider remain outside extraction.
The contents law does not establish physical backing, cleanup cost, or eventual
return, and no resumption capability is introduced.

`PreparedSchedule` follows every returning branch of the generated materializer.
Its transcript records each typed reservation request and its success or denial,
including zero-length requests. Admission rejection adds no request; a storage
denial adds exactly the successful prefix and the denied request. Early denial
is a prefix of an admitted request shape; it does not predict an unexecuted
branch. Successful paths have three calls on fault and six otherwise. Boolean,
event, and packet demands remain separate; copied-prefix requests use the actual
constructed prefix length. Twenty-nine exact guards cover these definitions
and theorems. The materializer now returns a chain of actual primitive-call
equalities indexed by initial, intermediate, and final provider states. Transcript
laws are projections of that chain. This intentionally changes `materialize_path`
and replaces `copy_state_trace` with `copy_state_call`; both downstream transcript
consumers use `Calls.trace`. A ghost provider wrapper inhabits the transcript law;
it is not native instrumentation.

`ProtectedSchedule` joins the same factory and commit to these transcripts.
Every returning dispatch has at most twelve reservation calls; a first fault
has three and a tail fault has nine. Its joint contract retains the construction,
readiness, and contents premises of `ProtectedFactory`, adding the transcript
law. The successful producer's six requests remain in cumulative accounting
beside every tail outcome. This identifies acquired requests, including the
partial buffers native error cleanup must release. It does not prove a live
capacity bound or charge that cleanup. Native tests record actual requests and
capacities, compare request sizes with interpreter results, check each denial's
cleanup, and relate successful capacities to measured allocation counts/bytes.
Provider-private storage, failed-attempt work, physical backing, deallocation
work, stack use, cancellation, and reporting remain separate obligations. The
profile covers outer `ok` returns only; evaluator failure/divergence and implicit
vector growth under a provider lacking backing are outside its claim. Native
denials are injected before the requested reservation, not genuine allocator
exhaustion. The capacity measurements do not include allocator overhead.

`PreparedLengths` exposes the actual admission result from the factory proof and
derives exact prefix, local-event, and cumulative-trace fill lengths. Admission
determines the successful request plan before the provider is called. A
successful construction under the contents law realizes that plan; it does not
establish that the provider accepts it. The strengthened `materialize_success`
conclusion is a Lean API change, applied to both existing callers.

`PreparedBuffers` connects that plan to the complete logical buffer inventory,
including the unreserved empty packet descriptor on fault. Commit conserves the
inventory across the store and retained receipt, including nested snapshots and
displaced state/trace buffers. The generated commit root, an unchanged logical
frame, and two commits with both receipts retained have corresponding laws.
Twenty-eight exact guards cover these two modules. Multiplicity is preserved;
logical shapes do not establish native allocation identity or capacity.

Native tests separately check pointer, length, capacity, and byte-count
conservation through two commits with both receipts alive. Incoming prefix and
trace capacities deliberately exceed their lengths, and an unrelated resource
remains framed. Releasing the first receipt frees exactly its displaced buffers,
while its returned outcome and every other inventoried allocation remain. This
finite evidence excludes allocator overhead and work, provider-private storage,
stack storage, and process nonreturn. A physical backing relation and charged
failure/cleanup/reporting contracts remain prerequisites for a resource bound.

`PreparedBacking` separates requested length, actual capacity, element layout,
and a provider's upper-capacity policy. Its inventory relation requires aligned,
bounded, nonoverlapping allocation spans and an externally supplied native
ownership predicate. Numerical spans alone do not establish addressability,
initialized contents, pointer provenance, or a provider transition. Empty
descriptors carry zero capacity; zero-length values may also retain allocated
buffers. The module covers the five nonzero-sized element species used by the
inventory, not arbitrary Rust types.

Factory and generated commit results admit reassignment of compatible supplied
buffers with the same total payload bytes, including an explicitly retained
frame. These are existential capacity assignments, not identities of actual
native field allocations. The successful factory call remains a premise. A
separate theorem bounds bytes for the requested buffers under per-request
capacity upper bounds, retaining incoming capacity as an explicit summand.
It does not bound provider-private storage or unrequested allocations; in
particular, the fault's unrequested packet descriptor must be realized empty
before treating the request bound as a bound for the whole new inventory.
Thirty-four exact guards include rejection of positive lengths in empty storage,
duplicate allocations, oversized layouts, and capacities above the provider
policy, plus positive retained capacity at zero logical length.

Native tests acquire a typed finite pool before preparation, then check no new
allocation during preparation and no heap activity through commit. Every
reservation denial releases exactly the supplied prefix and leaves the unused
suffix owned by the provider. Cancellation releases all supplied buffers while
preserving the store and the first receipt. Success transfers the exact original
frame and pool allocations into the store and both receipts. Address alignment,
nonoverlap, capacity bytes, zero-length requests, and excess capacities are
checked on the native target. Pool acquisition can still fail; the tests supply
finite evidence after successful acquisition, not allocator adequacy or a work
bound. No production API, reservation policy, or extraction artifact changes.

`PreparedPool` interprets those actual call chains under a conditional law for
the preacquired typed pool. Slots bind a request to compatible backing. Accepted
calls remove one slot; every returning call advances attempts, and denial keeps
the available slots and supplied count. The law includes the existing empty-vector
contract and a native backing relation indexed by the actual vector and both
provider states. Equal extracted vectors alone cannot identify an allocation.
Thirty-two exact guards cover primitive transitions, chained transfers, exact
denial counts, factory success/error, and cleanup, including exhausted-pool and
zero-length controls.

A transfer partitions the initial pool into supplied buffers and the actual
returned provider remainder. The world separates supplied construction buffers,
remaining pool slots, and an arbitrary retained frame. Future acceptance requires
additional native evidence; the pool law permits returning denial. Descriptor cleanup removes
only construction buffers and is idempotent, preserving the provider state and
frame with an exact payload-byte equation. `cleanup_native` additionally requires
an actual returning native release transition and its frame/retirement law; it
then preserves valid disjoint residual owners in that actual post-world and
withdraws modeled ownership of retired allocated storage. Allocator deallocation
remains a native obligation. This law is not a verified allocator implementation.

Factory errors join this accounting to the same generated call and original
store writeback. Success supplies the corresponding pool partition for later
cancellation or commit accounting. This tracks reservation-supplied buffers;
identifying every native materialized field, preserving its backing during
initialization, and accounting for the fault's unreserved empty descriptor still
require the existing native interpretation obligations. Neither a diagnostic
error nor this inventory supplies a resumable computation. Heap providers that
consume resources on failure need their own transition law.

Native tests now also repeat each denial, acquire the retained suffix through
the typed reservation methods, and release it exactly once. Attempts retain both
denials; supplied counts never rewind. Wrong-species and wrong-length requests
preserve the provider inventory, whose eventual destruction releases precisely
its remaining allocations. Store and earlier receipt inventories survive these
operations. These are finite native checks, not a proof of allocator acceptance,
charged cleanup/reporting, provider-private storage, or nonreturn behavior.

The twenty roots select term evaluation and substitution, program admission
and sequencing, evaluation, resource allocation/view/advance/run/close, and
suspension creation/entry/discard, plus prepared construction, commit, and
receipt inspection and the bank reservation constructor/underlying factory. `Store::new` and its process-wide atomic
identity mint are outside the extraction boundary. Native Rust tests cover
identity uniqueness and permanent exhaustion; no Lean theorem verifies atomics.

The pinned backend creates anonymous discriminant instances at global scope,
so independently translated enums with the same name can collide on import.
`native-replay.sh qualify` changes only the discriminant attribute names
and adds the `Desc.Discriminant` import. It rejects unrecognized output and
repeated qualification before publishing either generated file. Every Desc
enum receives the same treatment, not just `Refusal`.

`Discriminant.lean` reuses the pinned generator's reader and instance bodies.
The reader retains its original qualified name; the instance is elaborated
under the enum's full name. Rust names, enum definitions, discriminant values,
and generated function bodies remain unchanged. This keeps the description
library independent of Intuit's Rust and prospective Reservoir package names.
`native-replay.sh test-qualify` runs the native controls for the normalization
boundary; the launcher compiles the std-only authority with the pinned
`nightly-2026-06-01` compiler in a private temporary directory. The remaining
`qualify-desc-discriminants.py` API delegates to that same authority for its
Python importers. Lean controls cover instance
names, explicit/default values, and generic payloads. `Minerva.Verification`
also builds with both actual generated models imported together.

`Store.lean` proves store and suspension contracts under explicit shape,
current-handle, live-state, generation, and vector-capacity premises. Its 46
theorems have exact axiom guards permitting only the reported subsets of
`propext`, `Classical.choice`, and `Quot.sound`. In particular:

- `suspend_moves` invalidates the input handle and preserves store shape.
- `force_once` rules out repeated entry or discard after a successful entry.
- `discard_excludes_force` closes the resource without entering the body.
- Refused view, advance, run, close, and suspension operations retain the
  modeled store as stated by their individual contracts.

`Allocation.lean` proves that generated allocation appends one fresh live
state and its zero-generation lease, preserving store identity and trace.
With room for one slot, it preserves `Wf` and existing current handles, returns
a fresh current handle, and preserves every view at a previously allocated key,
including stale and closed refusals. This does not describe the process-wide identity mint or host
allocation failure.

`Admission.lean` proves that the generated `Program::new` returns and that
every accepted program has in-range axis reads. `Evaluation.lean` proves that
the generated evaluator returns under explicit vector bounds: the initial
prefix length plus the step count fits `Usize`, and twice the step count fits
the trace capacity. These sufficient bounds cover every possible append and
terminal event; they are not necessary conditions for an early refusal.
The result preserves the distinction between a startup error, a completed
success, a current-state refusal, and the prototype's recorded fault. Every
success/refusal outcome has a resource; every fault outcome has none.
`admitted_evaluate_total` connects actual successful admission to that result.
`run_admitted_bounded` also bounds the complete outcome trace by twice the step
count and its writes by the step count. `PrimitiveBound` and `run_loop_total`
have strengthened Lean contracts carrying these bounds; the existing
`run_admitted_total` interface remains available.

`Substitution.lean` characterizes generated substitution validation and the
exact program built by `Program::reindex`. Accepted replacements are constants
or in-range source axes, with one replacement per target coordinate. Step
order, primitives, and witness tags are preserved. For an input returned by
successful `Program::new`, the output passes generated admission again,
including the restriction on an initial dependent read.

`SubstitutionEvaluation.lean` constructs the substituted environment from the
admitted coordinates and proves exact commutation with public term evaluation,
the resource evaluator, and the complete `Store::run` call. The equality
retains packet histories, returned resources, ordered traces, lease changes,
and private state after faults. Missing-prior and stale-view refusals remain
intact for public term reads. `admitted_reindex_evaluate` and
`admitted_reindex_store` start from actual successful admission and return an
actual successful generated reindexing call with the evaluation law.

These equalities require a source environment of the admitted length. They
retain closed-state refusal but do not identify a wrong-length environment
with its image. The equalities compare the whole generated result, including
outer failures and divergence, and need no capacity premise. They do not prove
termination by themselves; `reindex_room` and `reindex_store_room` transport
the evaluator and store bounds. Named controls in `SubstitutionExamples.lean`
cover diagonals, zero-dimensional endpoint substitutions, short raw term mappings,
invalid substitutions, and environment-error precedence over a closed state.
Forty-nine exact axiom guards cover the new definitions, laws, and controls,
allowing only the reported subsets of `propext`, `Classical.choice`, and
`Quot.sound`.

`Trace.lean` proves that generated fault replay appends exactly the written
bits in order, preserves key and live status, and applies the actual saturating
epoch and allowance updates. It needs room only for writes. This is an exact
description of the replay function, not an admission rule for arbitrary legal
protocol traces or a returned-resource guarantee.

`StoreEvaluation.lean` discharges the evaluator, aggregate-trace, and replay
premises for the complete generated store caller. For step count `n`,
`StoreRunRoom` requires `prefix_length + n ≤ Usize.max` and
`store_trace_length + 2*n ≤ Usize.max`. These sufficient input bounds cover
all branches, including a fault after writes. `run_live_spec` records the
exact committed state and trace. `store_run_total` preserves `Wf`, leaves the
store unchanged on startup refusal, and invalidates the old handle on accepted
execution. `force_total` returns the saved suspension on startup refusal;
after an accepted entry, both repeated entry and discard are stale refusals.

Thirty-five additional exact axiom guards cover allocation, replay, caller
closure, the strengthened bounds, and their controls. `StoreExamples.lean`
checks two allocations, saturating replay with ignored nonwrite events, an
empty run with a full aggregate trace, store-specific error precedence, and
lease exhaustion returning the suspension. Slice F3a of O42 adds three
construction separators. A pre-construction copy of a `Copy` handle is `Stale`
through `view` after `suspend` and `Ok` without it (`copy_stale_separates`);
through `close` it is `Stale` with an unchanged trace against `Ok` with one
`Close` event (`copy_close_event_separates`). At lease `U64.max - 1` a
suspension's `force` returns `Exhausted` with the suspension while the direct
run enters (`bound_entry_separates`). `StoreExamples.lean` has fourteen exact
axiom guards.

`StoreInvariant.lean` combines the existing shape-only `Wf` with a key-slot
invariant: each stored state's key equals its resource-vector index, including
closed slots. It holds for empty modeled stores with a supplied identity and is preserved by generated
allocation, advance, run, close, suspend, force, and discard under the stated
scope and capacity premises. `StateFrame` carries key and live-status preservation
through evaluation and private fault commitment. Close deliberately changes
live status to false. `run_live_returns` proves that a renewed handle views the
exact state returned with it, including accepted domain refusal.

The Lean contracts of `PrimitiveBound`, `run_loop_total`, `run_admitted_bounded`,
and `run_live_spec` are intentionally strengthened; their callers are updated.
The weaker evaluator/store totality interfaces remain available. Controls show
that matching vector lengths alone allow a misplaced key and that allocation,
close, then allocation preserves slot identity and the old handle's staleness.
Twenty additional exact axiom guards permit only the reported standard axioms.

`Ownership.lean` interprets selected handle/state claims against one store.
`Owns` requires the store invariant, distinct `(store identity, slot)` pairs,
and an exact successful view for every claim. Leases distinguish generations
of the same resource. Its context laws give exchange, disjoint combination,
cardinality, and rejection of duplicate resource claims. Updating one slot
preserves all other handle views, including their exact stored state.

`OwnershipEvaluation.lean` closes this relation over generated allocation,
advance, run, close, suspend, force, and discard under the stated premises.
Allocation adds one distinct claim. Accepted run returns the actual state and
a renewed handle for the same resource, including domain refusal; a recorded
fault supplies no active returned claim and preserves the caller's frame.
Close/discard success removes the active claim, records the actual close
event, and makes any current handle for that slot observe `Closed`. Startup
refusal preserves the input store, and refused force/discard
returns the original suspension. `Owns.reindex_run` connects actual admission
and pure-coordinate substitution to the same ownership and complete-outcome
contract. No injectivity restriction is imposed on pure substitution.

Thirty-four additional exact axiom guards cover these definitions, laws, and
controls for allocation, generation aliases, domain refusal, and fault framing.

`Provenance.lean` relates execution to an ordered prefix of the actual source
steps. `PrimitiveTrace` binds the bit read from the actual environment, prior
packet, and current state; receipts retain the source tag and both epochs.
`AppendTransition` records exact prefix extension, epoch advancement, allowance
consumption, and unchanged resource identity/liveness. Pre-action refusals
return an unchanged-state receipt. Domain refusal retains the appended-state
receipt; a fault retains its write and supplies no receipt for that step.
`ExecutionPrefix` accumulates those packets and events in source order and
has no transition out of a stopped prefix. `RunProvenance` requires either
all source steps or the first stopped step, retaining its actual disposition.
The prefix's state and prior packet are generated loop variables. A running
prefix's prior view equals its current state; a stopped outcome carries its
terminal state separately. `RunState` identifies that terminal state, including
private fault state, with the state actually committed by `run_live_spec`.
Replay composition and uniqueness connect each step's transition to all
ordered writes in the complete trace, without returning authority after fault.

The bounded evaluator, accepted store call, and owned run/force contracts now
carry that relation. Pure-coordinate reindexing transports the source-prefix
derivation as well as preserving the complete generated result. These Lean
contracts are intentionally strengthened, with all callers migrated; Rust
APIs and generated definitions are unchanged. Thirty-eight new exact axiom
guards cover the relation, transport, and controls rejecting foreign writes,
fabricated packet bits, and implicit close, plus actual receipt and failure
observations and terminal-state replay. The relation uses the generated pure
`read` operation; it is not an independent dCBPV+ term interpretation or native
source adequacy proof.

`Judgment.lean` interprets a concrete owned execution judgment over the actual
generated return. `Request` carries generated `Program::new` acceptance and a
fitting environment. `RunPost` retains framed ownership, outcome shape, the
ordered trace, stale origin, and source provenance. `Returned` binds immutable
state and handle metadata to the same actual outcome; its ownership theorem
provides the matching claim against the returned store.

`Owns.sequence` selects an admitted continuation description using the actual
outcome and returned immutable state. Capacity is required at that return.
The continuation runs with its matching renewed handle. Startup refusal,
protocol refusal, and recorded fault stop sequencing with their exact result
and store. The raw dispatcher also propagates outer failure/divergence and
rejects malformed success pairs. These dispatchers compose existing generated
calls in Lean; they do not add Rust runtime entry points.

`RunSequence` retains both actual calls. `SequencePath` joins the producer's
terminal-state derivation to the next source's provenance, preserving each
source's own environment and prior-packet scope. Accepted sequences retain
the same resource identity, framed claims, and concatenated traces. Returned
states replay the concatenated writes. This is separate execution of two
descriptions, not a theorem equating it with `Program::then`, whose internal
prior-packet scope differs. Controls cover an admitted receipt-dependent append
description, refusal/fault suppression, malformed-pair rejection, the actual
returned state index, and combined write replay.

`Result.lean` classifies protocol success into a state/handle-indexed `Success`.
Startup refusal and protocol stops retain distinct tags, the entire original
payload, and the returned store. Outer failure/divergence propagate. Success
without state/handle metadata is rejected; `RunJudgment` proves that admitted
execution excludes such malformed pairs. Normalization and restoration are
inverse on the judged calls. Classification alone does not validate ownership.

`Dependent.lean` connects that carrier to `ResultModel.State.extendTail`.
A `Rule` constructs Type-valued result data from the actual source/state
derivation. `interpret` attaches that data; its erasure recovers every raw
branch, and `interpret_owns` recovers the joint framed claim at the returned
store. A dependent continuation's tail and result type can use the complete
preceding return. Its erasure theorem requires correspondence to the next
actual generated call. Pure-coordinate reindexing preserves the enriched
result when the data-bearing rules agree; equal raw results alone do not
identify different witnesses.

The concrete example returns the exact writes and a cursor bounded by their
length. That cursor selects the next admitted append description and indexes
its dependent output. The continuation requires ownership and capacity at
the actual intermediate store. Its correspondence premise is discharged from
the generated-call judgment. Controls retain different witness and tail data,
reject missing success handles, preserve all stopped branches, and transport
the complete enriched result through a noninjective coordinate diagonal.
The ordinary Lean pairs and ownership proofs do not implement affine source
variables, capture admission, or a thunk modality.

The separate `Minerva.Process.Packet` family supplies finite lexical value
formation and actual-return substitution with stable data and affine resource
contexts. Its resource families depend only on stable data expressions.
Recursive occurrence multisets account for owners inside packets and one-shot
owned value constructions; source variables cannot introduce owners from data.

`Minerva.Verification.DescPacket` connects that boundary to actual generated
returns. A source view records the returned resource key, nominal lineage and
immutable prefix length beside the complete certified return packet. The
adapter's `Represents` relation checks current native claims and an unordered
owner inventory; `ResourceCode.Matches` separately checks the witness-dependent
payload. Actual-return substitution preserves both and moves the complete
caller inventory. The returned lease is current and the preceding lease is
stale. Stops, outer failure and divergence acquire no successful packet view.
`DescPacketExamples` checks a formed repack against the actual return relation.
These are value formation and returned-state contracts, not native prefix
custody, general closure execution or disposal semantics for affine weakening.

`Minerva.Verification.DescPacketResidual` describes actual protocol stops
without changing their classification. Refusal supplies the exact renewed
claim packet and caller frame; fault supplies only the preserved frame.
Both views check ordered resource-family fields and current native inventory.
The contracts retain the complete stop payload, actual post-state, earlier
writes and source replay. The preceding lease is stale. Startup refusal
instead retains the pre-state. Ordinary packet binding runs only on actual
success, so refusal, fault, startup refusal, outer failure and divergence
create no successful binding. Source-sequence adapters preserve the complete
combined event path. These are residual observations, not recovery, disposal
or custody-transfer operations.
`DescPacketResidualExamples` exercises actual generated after-write refusal
and fault calls with two framed owners. A checked dependent two-call fixture
preserves both ordered writes before either stop. Controls also reject a
reversed frame whose unordered inventory is unchanged, reject stale origin
claims and distinguish startup exhaustion from a protocol stop.

`Preparation.lean` stages pure checking after the actual `Sigma P` return.
The callback receives the packet, including its returned immutable state and
receipt history, while the adapter retains the store. Both ready data and stop
reasons are indexed by that packet. A preparation stop carries the completed
producer success separately from the original startup/protocol stop variants.
Existing producer stops, outer failure, and divergence bypass checking unchanged.

`producerResult` projects the completed producer observation from either
preparation branch. Its exact identity theorem and `interpret_erases` recover
the original generated call. This is a proof projection: it drops preparation
observations and supplies no recovery or execution rule. `ready_post` and
`stopped_post` preserve the producer judgment. `stopped_owned` retains its
returned claim and frame, resource identity, full receipt trace, stale old
handle, and replay of prefix, epoch, and allowance. Metadata alone does not
establish authority. Eighteen exact guards cover this module.

`PreparationFinite.lean` binds supported leaves and current-emptiness evidence
to a supplied finite support function at the packet. A total decision with
those result types must reject exactly on empty support. The empty case connects
to the inert model's canonical preparation tag while retaining the producer
packet and store. The eight guards certify a contract for a supplied denotation;
there is no source enumerator, budget policy, or complete-tail-zero test.
Store capacity and commit-time lease validation remain outside packet-only
preparation.

Six exact guards in `PreparationExamples.lean` cover receipt-sensitive
stop reasons and fault suppression. Given a successful actual generated
one-step append, the empty-preparation control retains its returned lease,
receipt trace, replayed state, and one-write cursor, and proves the trace and
state differ from their initial values. This is conditional on that successful
call; it does not prove every admitted append succeeds or add a Rust dispatcher.
See the preparation contract (`docs/zero-aware-preparation.adoc`, archived).

These are relational contracts for selected resource claims, not a source
ownership checker or a complete authority inventory. Projecting a frame fact
does not authorize a source-level discard. The concrete footprint identities
are not semantic world atoms. The new judgment supplies one extracted-call
contact for the developing dCBPV+ language. The finite source checker and
two-invocation interpretation described above add an explicit admission
boundary. A general source ownership checker, general source-result interpreter,
and native source adequacy remain
separate. The store invariant does
not characterize every reachable store. The empty-store theorem does not
verify the process-wide identity mint.
The capacity premises are not necessary for early refusal, and none of these
results proves physical memory availability or a foreign call's return.
These contracts are for the generated fixed append protocol, not the generic
 realization. Translation adequacy, native allocation failure, and
Rust-to-binary preservation are outside the claim. There is no governed
`claims.json` row for this lane yet.

From the repository root, with `AENEAS_ROOT` pointing to the pinned checkout:

```sh
cargo +1.98.0 test -p affectio --locked
./proofs/MinervaExtract/extract-desc.sh
./proofs/MinervaExtract/extract-vave.sh
./proofs/verify-lean.sh Desc
```

`Desc` is also a default Lake target. Its Rust regeneration remains a separate
check from the historical `MinervaExtract/verify.sh` gate. Independent translator
builds can use `extract-desc.sh --source-built`, which checks output identity
without requiring the recorded binary hashes.
