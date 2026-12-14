# Lupum proofs

The Lupum Lake package contains reusable mathematics, causal structure, order
foundations, intuitionistic logic, effect semantics, and implementation
correspondence. It uses the toolchain in `lean-toolchain` and the dependency
revisions in `lake-manifest.json`. The Rust workspace has its own build.

`import Lupum` loads the [curated mathematics library](Lupum/README.md), whose
only external proof dependencies are Lean core and Mathlib. The Minerva
semantics and implementation correspondence have their own module roots.

```lean
import Minerva.Affect.Indexed
import Minerva.Intuit.Semantics
```

`import Minerva` loads the curated semantic surface. Implementation proofs are
available separately through `import Minerva.Verification`; this does not change
the semantic definitions or their assumptions.

| Import | Responsibility |
| --- | --- |
| `Minerva.Order` | Finite support, order residual/reindexing, first-crossing foundations, and partial-assignment compatibility |
| `Minerva.Process` | Scoped synchronous processes, local concurrency, readiness, and deadlock freedom |
| `Minerva.Transition` | Recorded trajectories, prefix-preserving matching, closed selector composition, productive infinite lifting, productivity from global empty-step descent, open languages, exactness under contexts, and the adapter model |
| `Minerva.Petri` | Additive token synchronization, joint reservations, marking equations, semiflows and continuous relaxation |
| `Minerva.Affect` | Indexed evidence computations and admitted dependent sequencing |
| `Minerva.Intuit` | Abstract intuitionistic semantics, typed finite programs, and resource-sensitive observers |
| `Minerva.Issy` | Position-indexed derivations and data-preserving substitution for Issy's implicational fragment |
| `Minerva.Integration` | Interpretations between semantic subjects, including bisimulation against open languages |
| `Minerva.Verification` | Selected correspondence proofs for extracted implementations |
| `Minerva.Experiments` | Checked research branches whose operational role remains unresolved |

[Issy bisimulation certificates](Issy/README.md#bisimulation-certificates) cover
finite-round agreement, shared certificates, and the extracted Issy checker.

The [intuitionistic subject](Minerva/Minerva/Intuit/README.md) includes a weighted
finite observer whose worlds retain membership and continuation thresholds.
Its exactness theorem follows complete returned owners under explicit policy,
uniform realization and classified descent premises. Native correspondence is
a separate obligation.

The [dense case-production correspondence](Minerva/Minerva/Verification/Intuit/DenseProduction/README.md)
proves total generated outcomes, exact shared work and refusal recovery, and
composes actual saturation construction with universal coverage or a finite
compatible countercompletion. Native translation adequacy remains explicit.

The [symbolic constructor/query correspondence](Minerva/Minerva/Verification/Intuit/SymbolicForcing/README.md)
proves total captured constructor outcomes for valid nonempty formulas and total
query outcomes under the constructor's shape and presentation facts. Construction
succeeds exactly when independent `Ready` holds, including all evaluated finite
intermediates fitting `usize`, and reports exact work. Successful artifacts retain
the original demand menu and phase and satisfy mathematical
`Accepted`. Successful scoped queries agree with forcing or nonforcing under the
execution's `GlobalMenu` and `Uniform` laws and matching source membership and credit.
Native translation and Rust borrow adequacy remain explicit; the family supplies
no certificate producer or execution authority.

The [native boundary formula correspondence](Minerva/Minerva/Verification/Intuit/BoundaryFormula/README.md)
proves all nine captured sizing, writing, certification and getter roots.
Its composition assumes valid presentations, nonempty valid formula DAGs and
successful upstream query and source returns; subsequent writer and certifier
outcomes are total. Successful writes decode to the exact
boundary circuit and preserve storage tails; ordered refusals preserve all
incoming storage. Certification retains typed stage outcomes and scratch tails,
and successful replay proves the selected claim in every compatible completion
using sound source exclusions without a completeness premise. Plain writing
needs no dense assignment count. Writer work is the reported formula-writing admission
threshold; certification work is the actual assumption, CNF and RUP accounting.
Formula and conclusion retain the record count, not the source table. Exact
leaf, public guard and direct import inventories cover the full local closure,
and both example leaves are built outside public aggregates. Translation and
native Rust borrow adequacy remain explicit.

The [bounded probe-selection correspondence](Minerva/Minerva/Verification/Intuitif/README.md)
owns the new `intuitif` capture and its catalog, consuming search steps and
owned refusal/retry runtime contracts. `Catalog::new` bounds the complete header
scan and checks each exact-width range in separate immutable Boolean storage.
`Catalog::search` starts a non-Copy `Search`; `Search::step` checks at most one
entry in caller order and returns `Continue`, `Selected`, local `NoMatch`, or a
typed error. Every attempted entry reserves `check_limits.work + 1`, including
no-witness results and checker errors; reserved work is distinct from actual
Intuit work. Selection retains the exact catalog entry and checked witness.
`NoMatch` gives no universal answer or observation-exhaustion claim. The pure
runtime example consumes owned state, returns it on capacity refusal and checks
the actual successor receipt and valuation. A proposal supplies no execution
authority. Existing Intuit sources and models remain canonical, with captured
reuse checked before substitution.
`RetryExamples` builds outside the public Contract and Runtime exports.
Translation and native borrow, allocation and execution adequacy remain separate.

`Minerva.Verification.Intuitif.Applicability` derives complete canonical query
equality after an eligible actual false observation and transports the origin's
finite classification to the current constructed query. The actual old evaluator
contact, work and history remain bound to their origin; current policy, admission
and selection stay separate. Its constructor-only current contact needs no second
evaluation. `ApplicabilityExamples` builds outside public and core imports, with
fresh current Replica selection and refusal/policy/input-change controls. The
ordinary native adapter continues to prepare fresh evidence. The opt-in
`NativeApplicability` route packages an actual settled owner, origin history and
receipt, then constructs a current Replica query under seven bounded transport
groups without evaluating its classification again during preparation. Fresh
admission and witness checking retain their own work, including the checker's
internal evaluator. Current preparation, probe, observation and consuming
recoveries retain exact usage and buffer effects.
Current preparation theorems establish returned phase/call-result equations,
`evaluation_work=None` and no evaluator refusal. Frozen source/generated call-graph
inspection separately establishes classification evaluator absence during
preparation; the theorems do not construct an operational invocation trace.
`NativeApplicabilityChecks` and `NativeApplicabilityPreparation` establish the
complete query checks and reached-phase source correspondence; the separate
`NativeApplicabilityExamples` proves actual generated reuse/refusal/retry traces.
The Rust adapter retains both borrowed storage lifetimes; the pinned capture
records separate subject values and actual outputs.
Origin charge remains historical; transport and retained storage prevent deriving
a runtime speedup from the seven classification-evaluation work units avoided
during current preparation.

The [Belle named-formula, kernel-history and scoped-term correspondence](Minerva/Minerva/Verification/Belle/README.md)
connects actual captured assume, introduce and eliminate results to canonical
Issy rules, preserving caches, ordered contexts, typed errors, failure and
divergence. Successful selected-call histories yield exact canonical sequent
validity and supply the existing theorem interpretation forcing proof. Its
implication-chain example checks actual rule returns, ordered roots, exact work
and a refusal followed by success on the returned buffer. Successful actual
`Term::erase` additionally yields that history, the advertised conclusion and
hypotheses contained in the supplied scope under exact formula, slot and cache
admission. Starting from admitted scopes and typed inputs, successful captured
variable, introduce, eliminate and instantiate returns preserve structural typing
and scope admission. Shifting and replacement cover arbitrary binder prefixes,
including unused heads. The concrete scoped-instantiation example derives its
admission from eight actual constructor calls before composing erasure with
theorem interpretation. Four example leaves remain outside public umbrellas.
Erasure totality, native invocation discovery, translation, allocation, borrow
and stack adequacy remain explicit.

The [research directory](Minerva/Minerva/Experiments/README.md) now owns fifty future-evidence
representation and synthesis modules. Their proof bodies and declaration names
are unchanged; their imports move from `MinervaOrder.<module>` to
`Minerva.Experiments.FutureEvidence.<module>`. `MinervaOrder` no longer re-exports
them. This deliberate import break keeps research out of foundational dependency
closures. Challenges remain in [their existing directory](challenges/README.md).
The rest of the legacy library is only partly classified, not a declaration that
all remaining mathematics is essential to causal concurrency.

Potentia’s [word-substitution correspondence](Minerva/Minerva/Verification/Potentia/README.md)
is available through `Minerva.Verification.Potentia`. It connects its actual
extracted constructors, exact word expansion and receiver-bound path mapping to
proof-refined returns over the existing dependent Result carrier. The [articulation work](../potentia/ASSURANCE.md#goal-and-measurable-next-step)
records the explicit source-quiver premise, remaining carrier correspondence,
map composition, Vav interpretation and future dCBPV obligations.

The optional [bounded finite-code correspondence](Minerva/Minerva/Verification/VavFinite/README.md)
connects actual generated Fin/sum/product construction, supplied-value ranking
and decoding to chosen constructive normalizers. Recursive validity retains
exact caches, all-subcode machine-width fit and node/depth caps, including below
empty products. Rust domain refusals remain distinct from outer Aeneas effects;
physical allocation and native compiler adequacy remain explicit. The pure
unbounded algebra lives separately in `Minerva.Affect.DependentCode.FiniteNormalizers`.
Neither owner is re-exported by a public aggregate.

The optional [source-bound finite sequence families](Minerva/Minerva/Verification/VavSequenceFamily/README.md)
derive complete selector rows and compatibility from the actual generated
constructor. Five Vav-only leaves retain the exact captured source, code operands,
profile-entry precedence, count-selected normalization and same-count decoding.
Three receipt adapter leaves separately connect the same source to the existing
readout and descent decision and identify actual successful receipt snapshots
through execution and paused residuals. Their count is the resource-prefix
length, with membership, success tags and endpoint premises retained. The 82
exact guards leave the old sequence/readout/descent censuses unchanged. The
Rust example supplies ordinary payload data; these proofs add no Vave caller,
cross-count transport, runtime authority or native adequacy claim.

The optional `Minerva.Verification.VavTelescopeCharging` pair relates the actual
generated native-private literal-entry charger to the existing Vav Telescope
spending invariant. It proves total exact checked returns, success precisely
when the full Nat occurrence cost fits the allowance, and the first refusal's
field, required entries and prefix remainder. These two leaves retain nineteen
guards and the four existing extraction roots.

`Minerva.Verification.VavTelescopeChargingSuccessExecution` adds a scoped,
helper-specific success graph over the generated raw term slice and machine
allowance. An edge requires the actual generated helper return
`ok (.Ok residual)`; the sole operation preserves the exact slice. Constructive
records use supplied actual residuals and return equations, preserving each
occurrence and the intermediate allowance across two repeated calls on the same
slice. Its core and examples add thirty-three guards, for fifty-two across four
leaves. Both groups build through the existing Minerva glob and Vav verifier,
without entering a public umbrella. The explicit scope does not set a default
operation policy for all term slices.

The separate `Minerva.Verification.VavTelescopeComposeChargeContract` pair
relates actual generated substitution-composition and literal-entry charging
returns. Its scoped success relation keeps the complete before/after maps and
generator, requires composition to return the actual output, then charges that
output's terms with the same original allowance. Under admitted input maps and
matching contexts, it derives the complete composition result and exact cost
conservation. Two-step records retain the actual intermediate map and residual.
The core and examples add thirty-five guards in a separate family; the existing
charging/helper family remains four leaves and fifty-two guards. The new pair
also stays outside public umbrellas. It records a bounded generated-value
contract, not a joined Rust caller or the complete `Telescope::interpret` fold.

The helper graph still does not establish discovery of native invocations or
source formation. Its refusal contributes no success edge; it is not a zero-cost
transition. The joint contract adds only value-level composition-to-charge
linkage: native owner/borrow fidelity, adapter call placement, formation,
drop/authority behavior, arbitrary whole-path allowance threading, and the full
fold remain separate obligations. Neither family claims source-to-generated
adequacy or a metric/resource interpretation.
See the [Vav guide](Vav/mod.adoc) for the numeric and execution boundaries.

`Minerva.Verification.VavTelescopeOwnedComposition` relates the actual generated
owned helper to the existing composition root in every return channel. Success
retains the actual next map; typed refusal retains the complete original map and
error. Erasing that retained map recovers the original return exactly, including
outer failure and divergence. Admitted success and supplied actual charging
returns construct the existing one- and two-step records with the same original
allowance. The core and examples have twenty plus six exact guards and remain
outside public umbrellas.

The native interpreter uses that owned helper through a private iteration seam.
`Minerva.Verification.VavTelescopeIteration` relates the actual generated
`advance_telescope_substitution` return to both callees. Composition preflight
and charging use the same entry allowance. Every normal return retains the
complete current map and either the actual residual or the full contextual
error, including position and arrow. Outer failure and divergence return no map.
Under admitted matching maps, successful composition excludes a later typed
charging refusal. One actual iteration return supplies the existing success
record; two returns retain the actual middle map and residual. Its core and
constructor-fed examples have twenty plus eight exact guards and stay outside
public umbrellas.

The caller installs the complete returned map before propagating typed refusal
or updating the allowance. Charging and error wrapping now occur in the helper
frame before that installation. Public value contracts are preserved; native
frame, cleanup and unwind equivalence remain separate. The optional
`Vav.NativeContact` family checks source origins and terminal bindings in the
actual caller, iteration and owned-composition cut. Its calls denote expression
origins, not callee executions. Trusted source/compiler attachment and decoding,
opaque Result-adapter fidelity, owner/frame realization and the complete fold
remain explicit boundaries. Pinned extraction retains its existing Drop
interpretation; neither family establishes destructor or unwind equivalence.

The [ordered prefix contract](Minerva/Minerva/Verification/VavTelescopeCommittedPrefix.lean)
retains the actual Vav map and balance across two admitted generated
advances. With matching contexts, a budget refusal identifies the first
unaffordable field and keeps the preceding checkpoint. Context mismatch has
its own refusal. The
[resume contract](Minerva/Minerva/Verification/ReceiptIndexedResume.lean)
starts at a furnished Vave cut with an entered receipt and a pending tail.
Its context retry preserves that receipt. The driver supplies one authoritative
state independently of the grant and threads the successor on each return. A
checked credit at the current generation can fund the pending context operation.
When that step succeeds, `prepare` publishes spent custody, the actual returned
map, the remaining balance and the selected limits before the native call. The
native result stays separate from custody. An outer native error supplies no
returned cut and leaves the spent state in force.
A replay rejects against the incremented generation after refusal or against
spent custody after dispatch. The driver initializes custody once per protected
occurrence, serializes updates and prevents rollback. The completion theorem
uses an actual resume return. Controls distinguish equal receipt and budget
views with different pending calls, and separate pause from completion when
the release limits depend on the attempt.

The [retry hiding comparison](Minerva/Minerva/Verification/ReceiptRetryHiding.lean)
requires agreement on every declared handle in a fixed public protocol at
one shared typed cut.
The comparison retains the exact publication, worker result and related
authoritative successors. Independent submissions use the published owner.
A client waiting for a reply follows its continuation only on a return.
A finite private prefix threads the actual refusal successors and requires
an input-exclusion premise at each hidden step. The
[controls](Minerva/Minerva/Verification/ReceiptRetryHidingExamples.lean)
test a stable release, a retained grant that becomes stale, and a release
that changes pause into completion. The comparison covers the declared typed
grants. Native token resolution and protection of the private phase belong
to the caller.

The [issued-cut forecast](Minerva/Minerva/Verification/ReceiptIndexedForecast.lean)
combines the receipt-selected copy plan with the current ledger. It checks
generation and funded allowance before forecasting the pending operation at
its entry balance. A refusal retains the map and advances the ledger
generation. An affordable forecast predicts the committed map and remainder.
Dispatch consumes custody and passes the issued residual, store and provider
to the generated native worker. The
[controls](Minerva/Minerva/Verification/ReceiptIndexedForecastExamples.lean)
follow a refusal and refill, then distinguish a native pause from completion
under equal forecasts. A paused worker resumes using the returned residual,
store and provider. The host supplies occurrence registration and serialized,
rollback-protected custody.

The [symbolic cost proof](Minerva/Minerva/Verification/VavTelescopeSymbolicCost.lean)
checks absolute thresholds for a supplied allowance-independent route of
validated operations. At every natural cap its pure query agrees with the
ordered scan, including zero-debit commits, the exact failed field and
forecast, and the retained map and entry balance. A reached suffix can use
its entry balance and retain the prior commit trace.
The [native contact](Minerva/Minerva/Verification/VavTelescopeSymbolicCostNative.lean)
derives constant and reached-slot charges from the generated terms. It
matches the actual Vav introduction and duplication return for every
representable cap and uses the journaled receipt to instantiate the copy
recipe. The [arithmetic controls](Minerva/Minerva/Verification/VavTelescopeSymbolicCostExamples.lean)
include equal thresholds with different checkpoints and wraparound in a
modular prefix sum.

The [finite alignment checker](Minerva/Minerva/Verification/FiniteReceiptAlignment.lean)
checks forward preservation and the supplied common source triple for every
qualified target row of the declared image experiment. The caller index stays
fixed through dependent transport. Runtime adequacy of the finite tables is
a premise of the correspondence.

The [selected receipt link](Minerva/Minerva/Verification/SelectedReceiptLink.lean)
checks heterogeneous transports between independently declared middle tables.
Each stored downstream selection must lift to one eligible left row and
map back to the selected right row. The certificate retains the full path
through the two outer alignments and preserves its protected caller.
The core's `Selectors.run_append_assoc` proves fixed-chain reassociation.
The [finite controls](Minerva/Minerva/Verification/SelectedReceiptLinkExamples.lean)
distinguish endpoint coverage from selected replay and show that parallel
links can choose different source rows. The
[Issy control](Minerva/Minerva/Verification/Issy/SelectedReceiptLinkExamples.lean)
relates two typed views of the extracted continuing refusal and its exact
followup request and owner flow. Its caller positions are declared; runtime
registration, coverage of other outcomes and live possession remain premises.

The [Issy extraction contact](Issy/README.md) exposes its first formula and
assumption correspondence proofs through `Minerva.Verification.Issy`. It is
separate from the independent semantic `Minerva.Issy` imports.

Its protected Bounds example ties separate reads to a whole-resource borrow,
then ends that loan, updates and renews the observation. Membership persists
under interval expansion. A two-world observer has exact future coverage for
one selected membership atom under the unbudgeted generated expansion relation.
`Minerva.Verification.Issy.BoundsObserverCaller` connects the actual generated
observation caller to concrete Intuit constructors and evaluation. It retains
every typed outcome, scratch state, returned owner and restoration function;
successful truth transfer uses the existing finite observer. Shared captured
callee bodies have individual kernel equality and axiom guards. Native loans,
scope/owner association and compiler adequacy retain their explicit boundaries.

`BoundsObserverConsumer` uses local compatibility lemmas to consume the actual
successful judgement as a forcing/negation pair, retaining refusal payloads and
the call-world interpretation. Its no-update countermodel rejects transporting an
old answer solely from unchanged membership. `BoundsIndependentOwners` proves
complete-return interchange and exact componentwise futures for independently
updated owner coordinates. Shared-owner controls separate final-state equality
from receipt equality. Both are handwritten composition over existing generated
contracts, with native independence and compiler adequacy reported separately.

The [Helly assignment contact](Minerva/Minerva/Verification/Helly/README.md)
keeps indexed partial assignments and exact joint extensions in
`Minerva.Order.PartialAssignment`. Its nine guarded mathematical laws are
independent of generated code. `Minerva.Verification.Helly.Checker`, `Array` and
`Dot` interpret actual generated reports under explicit total equality-method
laws. Native certificates require lawful equality stable during the subject
borrow; the allowance counts pair inspections rather than equality-method cost.

The Alma immutable-binding contact adds 55 guarded laws under
`Minerva.Verification.Helly.Alma`. It replays the accepted caller and inventory
helpers against Alma's reviewed sibling dependency, reuses canonical carriers,
and checks exact commitment transcripts, refusal chronology, and cursor support.
Its remaining text stage and native/cryptographic adequacy are explicit premises.

The [declared response-domain contact](Minerva/Minerva/Verification/ResultTransport/README.md)
constructs an exact schedule bijection from local producer and child response
equivalences over the pinned Result carriers. Child domains retain the producer
occurrence and its actual value and state. Retained execution transport preserves
refusals, outer failures and divergence; external completeness, causal strategies
and native progress require separate evidence.

The [dependent-payload contact](Minerva/Minerva/Verification/DependentPayload/README.md)
also forms a stable dependent child from the actual generated continuation
return. Its logical parent retains the complete collection, selected payload
and numeric slot; success establishes their association and exact child and
work observations. Refusal retains its existing prefix without a child.
Logical substitution uses the explicit stable free-algebra comparison.
Native authority, completion and recursive source formation remain separate.

The [thin-profile comparison](Minerva/Minerva/Experiments/README.md#future-evidence-representations)
builds the partial-element monad and concrete classifier over the existing
complete profiles. Ordered release/cleanup truth is a full subalgebra with
cleanup included in release and genuine projection maps. Its terminal carrier
has three elements; the finite-powerset comparison proving nonfreeness requires
a greatest world of a poset.

The [restoration observation](Minerva/Minerva/Verification/DependentPayload/README.md)
uses an actual accepted generated release and separately admitted reference
cleanup to supply that ordered truth. Complete packet/name association, scalar,
callbacks, allowance and generated returns remain in the retained certificates.
False current truth at cut two is distinct from bottom because a later release
remains. Refusal, outer failure and divergence admit no accepted observation.
All six leaves use the existing research/verification globs and direct imports,
with 110 exact guards. Parent cleanup remains reference-only; cosieves supply no
runtime authority or executable selection.

The [fixed-action extension criterion](Minerva/Minerva/Experiments/README.md#future-evidence-representations)
keeps the original thin action, carrier and transports. With finite outgoing
arrows, cut compatibility, least transport lifts and the complete common-square
law characterize full extensions with prescribed natural bounded joins. A
separate equivalence quantifies over join choices. The six direct leaves retain
139 exact public-root guards; opt-in controls distinguish the swapping-action
obstruction, empty parallel squares, unstable least bounds and multiplication
failure. The ordered-truth example reconstructs an existing full algebra.
There is no general infinite-future criterion, executable selection or new native
interpretation, and generated/runtime contracts are unchanged.

The selected-cofinal extension leaves replace finite outgoing-arrow types with
finite factorization value images and finitely many selected actual arrows.
Order-reflecting continuations detect every future upper bound; selected
adjoints and square equations then derive a stable evaluator for the fixed thin
action and joins. Chosen-join existence and uniform-cover corollaries remain
separate, and the downstream finite adapter identifies the existing actual
action. An independently constructed trivial ℤ action on `(ℕ, max, 0)` has
infinite outgoing arrows and no ascending-chain termination premise. The five
direct leaves retain 106 exact guards; controls pin the reflection, empty-square
and multiplication limits. This supplies no executable enumeration or new native
interpretation.

The [protected request contact](Minerva/Minerva/Verification/Vave/README.md)
derives the whole admitted source and captured first argument from a caller
request, then relates an actual protected model return to the same source,
custody cut, ordered trace and provider request bound. Readiness, provider laws,
tracking and the returned-call equation remain explicit premises. The existing
plain caller entry point remains distinct from the protected dispatcher.

The [receipt-indexed let and join](Minerva/Minerva/Verification/ReceiptLetJoin.lean)
uses one issued reply for both read-only arms and checks their joint
qualification. When both source arms and their qualification are pulled back
from the same target query along a pure substitution, every qualified match
of the transported source arms has a common source witness. This holds when
the substitution identifies duplicable inputs. The
[controls](Minerva/Minerva/Verification/ReceiptLetJoinExamples.lean)
show how independent arm images can admit a target match with no common source.
Equal complete replies remain distinct at different positions in the issued
frame. The Issy contact retains the generated response, including the owner
returned on domain refusal. Linking actual occurrences to the modeled frame
requires injective registration. The Vav contact reads the record witness and
ordered fields at a supplied Vave pause. Reads of earlier receipts recover
the record from the starting journal. Reads of new receipts identify the call
entered in this resume. A control specializes the Vav record using the parity
of Issy's canonical returned word and checks the append selected by that read.

The [signed Issy receipt let](Minerva/Minerva/Verification/Issy/SignedReceiptLet.lean)
instantiates the signed dependent membership extension for
`SharedBounds.invoke_with_followup`. Its body selects the exact second request
from the first reply and invokes it on the returned owner, including after a
domain refusal. Pure context substitution reindexes the section and preserves
the receipt index, request, and owner threading. The
[controls](Minerva/Minerva/Verification/Issy/SignedReceiptLetExamples.lean)
contract duplicable input and distinguish two refusal payloads with equal second
canonical results. The correspondence uses the extracted caller equations and
retains the existing premise for physical occurrence registration.

The [Issy joint receipt table](Minerva/Minerva/Verification/Issy/JointReceiptTable.lean)
evaluates that two-call caller over a declared finite list of distinct names,
in input order. Each row retains the registered occurrence and certifies the
actual first reply, second request, and owner transition. A legal join uses
both projections of one derived row. The
[controls](Minerva/Minerva/Verification/Issy/JointReceiptTableExamples.lean)
show that distinct registered occurrences admit their own pairings and reject
crossed pairings even when the complete raw returns agree. The exactness theorem
is relative to the declared domain. An injective `Registration` supplies the
link to physical occurrences.

The [finite residual sequence contact](Minerva/Minerva/Verification/Vave/README.md#finite-residual-sequences)
uses the canonical First plus ordered Tail source and consuming Vave residual.
All-tail admission and exact capture retention are separate from current Store
authority. Six leaves prove source admission, compilation/journal provenance,
local factory cases, bidirectional emitted-loop correspondence, assembled caller
contracts and opt-in controls. Source, stored plan, installed receipts, final
progress, frame, trace and request bound use the same actual caller run.
Historical cut evidence supplies no current liveness; each resume's frame law
requires fresh ownership and logical room. Trace append starts at that resume's
actual Store baseline, so earlier interleaving is retained.

This family has 197 exact named-root guards: 177 in the six correspondence
leaves, including selected generated declarations, and 20 canonical Cargo
aliases. At most `6 * (N - k)` provider requests occur in one returning resume
from cut `k`; upfront storage and repeated retries are separate. Conditional
termination requires local calls to return. Native Heap/Invoker attachment,
physical backing/custody and compiler adequacy remain explicit boundaries.
The legacy two-call interfaces and their guards remain in place.

The [preparation-denial custody contact](Minerva/Minerva/Verification/Desc/README.md#returning-preparation-denial)
retains exact initialized locals and actual reservation responses through every
returning generated preparation failure. It reuses allocation-birth custody and
the counted preacquired-pool transfer law, then proves ordered cleanup prefix
preservation, complete debt consumption and exact selected work from local laws.
The bound 11 counts tail reservation attempts and reservation-supplied field
backing retirements with zero potential. The
[protected tail return](Minerva/Minerva/Verification/Vave/README.md#tail-denial-custody-and-actual-cleanup)
retains the actual first Receipt and middle Store through a supplied completed
cleanup. Same-world native initialized-field attachment, helper continuity,
release realization and the existing error-owned footprint remain explicit.
The optional typed source descriptor checks phase paths and conditional drop
operands; neither it nor pure capacity arithmetic establishes native cleanup.

The [resource-transition realization contact](Minerva/Minerva/Verification/Desc/ResourceRealization/README.md)
interprets generated schedule holdings through the existing `Owns` assertion.
Live status retains the exact current endpoint and disjoint frame; consumed
status requires an actual terminal transition. Startup refusal preserves the
incoming owner and the exact saved suspension, while an accepted fault retains
committed writes and ordered events and returns no owner. The core and
eight controls have 37 exact axiom guards and an explicit inherited schedule
cone. Both leaves use the existing build glob and direct imports outside public
aggregates. Finite-capacity premises and native translation/custody limits remain
explicit.

Its finite `ResourceRealization.Sequence` adapter reuses the existing one-owner
schedule runner. Structural admission derives actual per-call baselines, saved
refusal returns, ordered traces and status/frame preservation. A selected tail
uses the complete actual prefix result; its Lean-level selector need not be
publicly implementable. Different-key advance uses an actual generated step and
renewed frame, including after consumption. The sequence and its nine controls
add 21 exact guards and remain direct imports. Recursive clients, unrestricted
retry progress and suspension eta remain separate obligations.

`ResourceRealization.Forwarding` retains a single captured native suspension
inside finite unary reference shells. Every completed attempt invokes the actual
generated selector once, preserves complete returns and restores the saved
outer offer on refusal. Accepted entry spends that offer while its public return
may still realize a live owner. Finite retry histories transport through the
existing runner with exact holdings, status, store and ordered trace. The pair
adds 81 guarded roots, for 139 across six direct leaves with the same 18-provider
cone. Its decreasing rank bounds reference steps; it supplies no physical
headroom, allocating native wrapper, recursive-client or contextual eta theorem.

This is the first stage of a gradual module migration. These entry points import
existing proofs rather than copying definitions. Declaration names remain
`MinervaOrder.*` and `Intuit.*`; importing `Minerva.Intuit` does not rename a theorem
to that namespace. New semantic definitions should use their owning `Minerva.*`
namespace. Changes to declaration names require a separate migration decision.
The research separation above changes module paths only; forwarding modules
would defeat its dependency boundary. The process migration changes both module
paths and declarations to `Minerva.Process.Scoped`; its six former
`MinervaOrder.ScopedSource*` modules have no forwarding aliases.

The curated roots do not promise to re-export every legacy theorem. Import a
specific legacy module when it has not yet acquired a public entry point. The
legacy `Intuit` target includes generated Rust models and their correctness
proofs; it is distinct from the abstract semantics in `Minerva.Intuit`.

The [process library](Minerva/Minerva/Process/README.md) has its own Lake target,
`MinervaProcess`, and physically owns its definitions. It is opt-in through
`import Minerva.Process`, rather than implicitly loaded by `import Minerva`.

## Dependency discipline

[Actual DotFun causal merge](Minerva/Minerva/Verification/dot-fun-causal-merge-README.md)
has source-derived generic and u8 Result equality, canonical normal returns and
exact payload lookup laws. Four verification leaves carry 75 exact axiom guards
and reuse canonical collection carriers. Its separate closed capture recipe
preserves actual method bodies and records trusted metadata repairs explicitly;
native realization and generic DotMap correspondence remain independent.

[Peer-relative causal summaries](Minerva/Minerva/Verification/peer-relative-admission-README.md)
give an equality criterion for successful extracted DotFun merges and a
one-effect projection of the extracted payload and context returns. A trace
theorem characterizes first-offer dependencies. A scoped experiment checks
when threshold admission can reuse a predecessor summary.

[Identity-bound inference support across a merge](Minerva/Minerva/Verification/inference-support-merge-README.md)
composes the actual DotFun payload law and Belle's checked kernel history and
interpretation. Its closed controls distinguish support retention from validity
under the merged premises.

- Semantic modules may use Lean, Mathlib, other semantic modules, and the legacy
  `MinervaOrder` foundations. They may not import Aeneas, extracted carriers, or
  `Minerva.Verification`, including through another local semantic module.
- Implementation correspondence imports both the semantics and generated models.
  Generator-owned paths and namespaces remain unchanged.
- Interpretations belong in `Minerva.Integration`, above their ingredients.
  Implementation-specific interpretations belong in `Minerva.Verification`.
- Internal imports should name the smallest relevant module, not an umbrella.
  Every shared definition has one owner; do not introduce parallel carriers just
  to populate a new namespace.
- Process semantics has a narrower boundary: Lean, Mathlib, its own modules, `Minerva.Transition`,
  and four explicitly checked legacy transition foundations. Those foundations
  cannot import the process calculus or other legacy subjects. This temporary
  exception is removed when their `Minerva.Transition` migration is complete.
  The new constructive matching subject already uses the canonical legacy LTS;
  those foundations cannot depend on the new subject or on process syntax.
- Research may use foundational mathematics, but foundational modules may not
  import `Minerva.Experiments`. Research shares the semantic prohibition on
  extracted models and verification adapters.

- [Petri composition](Minerva/Minerva/Petri/README.md) permits Lean, Mathlib, its
  own modules and the canonical legacy `MinervaOrder.PetriNet` foundation only.
  `boundary-policy.toml` (checked by `merci lean` / `merci verify run hygiene`)
  enforces that foundation boundary against the same import graph.
  boundary, which forbids it to import the new composition layer. `MinervaPetri` builds examples as well as the
  public modules; examples remain outside the public umbrella.

`Minerva.Affect.Geometry` owns full-algebra phase gluing, the ordinary
closed-unit obstruction, and contextual phase logic. Contextual phases reuse
`Tope` over the context elements, with subobject pullback and both quantifier
adjoints. Its `Cube` module interprets finite endpoint/axis maps as substitutions
on coordinates carried alongside a context, with product laws and full-algebra
face gluing. `Minerva.Verification.Cube` supplies the separate extracted-operation
adapter. `FiniteBoundary` gives the exact-image filler criterion.
`BoundaryErasure` reflects exact fillers through commuting observation lifts
when the prescribed face sets are saturated under erasure. Its finite witness
construction obeys identity and composition; noninjective erasure is allowed.
This is not a profile-monad or effectful-substitution lifting theorem. `OpenBox`
formalizes the matching-edge obstruction from the Boolean Rust regression.
`CutCoherence` compares two adjacent-swap pastings of full phase-cut maps. Its
final three-cell is equality between proofs in `Prop`, not retained witness data.

`Minerva.Affect.Geometry.VertexDescent` reconstructs rooted, labelled
dependent sections on all nonempty simplex reindexings from compatible vertex
records.
Its single-witness schemes carry the base map and a dependent action over its
image. `DuplicationDescent` checks both projections of a two-cube duplication,
including the actual selected payload and restriction through either path.

`RepeatedDuplication` uses one commutative unital multiplication in every
arity. Both splits and all one-copy returns hold. The labelled triple
comparison fails, and the four-copy balanced and comb outputs have different
dependent values under every permutation of the copies.
`RootedChartGraph` propagates the fixed root along supplied occurrence-tagged
paths. Its exact existence test checks every active edge of the propagated
family. Dropping an occurrence can make the retained family nonunique at its
same root. `FrameAction` uses a single semantic token when the crossings and
checked transfers respect the frames. An explicit rebase compares moved roots.
No literal equivariant root can be selected from a table fixed by a nontrivial
output relabelling.

In `Minerva.Verification.CubeRouteContact`, two admitted factorizations of a
returned cube table give the same Boolean inputs and the same owned execution
result, including the dependent cursor on an admitted run. The generated
reindexing consumes its actual intermediate program. The controls retain the
first refusal with a renewed handle and the later cursor-dependent fault.
The owned program and the Vave sequence readout still require a correspondence
on requests, returns and pause points.

In `Minerva.Verification.ReceiptJoinReplay`, two source reads that select the
same invocation-and-slot anchor share the dependent record in a common
extending journal exactly when their histories are prefix comparable. Agreement
on ordered fields alone does not suffice: reads at distinct slots of one journal
can return different records. Given a paired live cut at the common journal,
each terminal observation that agrees with its source record yields the same
installed native receipt, so the two terminal views agree.
These leaves build through the existing `Minerva` glob and are opt-in imports.

`Minerva.Affect.OrderedAggregate` gives ordered representation for a supplied
aggregate. These use the existing evidence model and its original premises;
native Rust execution adequacy and a general cubical effect model remain open.
`Minerva.Affect.OrdinarySequencing` removes the canonical unit coordinates from
the existing dependent extension's empty-tail, constant-free-algebra instance.
It proves equality with the chosen monad's multiplication at every future
endpoint. The dependent-sequencing public root imports it, and the dCBPV-plus
challenge checks the independent ordinary-agreement contract.
`Minerva.Affect.SectionExtension` owns the implementation-independent section
extension and substitution contracts, formerly in the dCBPV-plus specification.
It proves identity and composition for substitution and preservation of selected
extensions under pullback. The challenge checks the existing base comparisons
and effectful-composition law without identifying isomorphic motives by fiat.
`Minerva.Affect.Formation` supplies an indexed grammar of admitted tails, values,
computations and structural substitutions. Interpretation constructs restriction
and transport from the codes, then derives extension, its unit and algebraicity,
uniqueness among algebraic sections, and substitution identity/composition.
Witness-dependent records retain their actual witness and indexed payload.
The selection tail adds a field bounded by its preceding assignment; its bound
and selected-value projections, zero selection and full selection are admitted
substitutions. An oversized selection is uninhabited.
Descriptor-indexed value codes read through an admitted substitution into a
constant tail and derive the child maps from a pure family. They add values over
the existing tail; dependent joint-tail syntax remains a separate boundary.
`ValuePullback` derives positive value families along admitted context maps,
including signed identity and composition comparisons with both inverses.
`FormationSubstitution` supplies uniform value substitution. Its smart step
normalizes constants, members and stable descriptor composition; dependent
records retain residual substitution. Interpretation agrees with structural
reindexing. Free computations compare at an explicit algebra isomorphism,
preserving both conversions, full action, signed transport and eligible
extension at the mapped boundary body.
`FormationExamples` checks weakening, reordering, bounded selections and stopped records; it builds
without entering the public umbrella. The grammar concerns reusable logical
contexts. Native affine use, source elaboration and full model coherence remain
separate obligations. Coordinatewise computation products do not preserve joint
correlations. `FormationSubstitutionExamples` checks every value case and
noninjective maps on non-pure future behaviors. Exact formation and value
pullback guard inventories reject unenrolled leaves and unguarded public
theorems. These leaves import the specific semantic modules and build through
the existing Affect library glob; examples stay outside public aggregates.

`Minerva.Affect.OwnedOnce` models the owned one-shot suspension
`Once(M;C) = U₁(M & C)` in the indexed Day continuation model. Owned
families are footprint-indexed presheaves on `∫Γ`; the tensor is Day
convolution on footprints, and the internal hom holds maps at the end of each
arrow out of the world, natural in the coslice. Owned maps into `Once R M N` are
pairs of commands (`up6`). Force and discard beta hold by `rfl` at the command
level. Additive eta follows from the definition of `Once` alone; in Lean it is
a propositional equality, and it is not operational eta. A relabeling that
identifies two owners has a direct image that is not strong monoidal (CE2), and
the mate of a finite non-pullback square is not surjective. The monad of
`F₁ ⊣ U₁` is not the profile monad, and the model does not enforce linearity.
`OwnedOnceSubstitution` adds pure substitution and the dependent form
`OnceDep`, that is `U₁((Π_p (Q ⊸ M)) & C)` with discard outside the dependent
product. Owned maps into it are a command over the extended context with input
`p*E ⊗ (Q ⊗ M)` and a discard command (`up6Dep`). Reindexing commutes with the
dependent sum by `rfl` (`bc_sigmaP`) and with the internal hom
(`ihom_reindex`). `bcOnce` is the canonical Beck-Chevalley isomorphism for
every pure substitution, non-injective ones included; it sends the force and
discard parts to their reindexings. This is Σ-Beck-Chevalley, since
`Πᶜ = (Σp)^op`; it says nothing about the right Kan product of dCBPV±.
`OwnedOnce` imports only Mathlib, and `OwnedOnceSubstitution` adds
`MinervaOrder.FunctorToTypesSigma`. Both build through the Affect library glob
outside the public aggregate and have an exact guard inventory.

`Minerva.Affect.Trajectory` mechanizes the trajectory answer `T`. A
signature gives each action a live support and disjoint consumed and
transferred parts. A path is a word that the step rule runs from one live set to
another. An element of `T S P Y H` is a normal exit, a refusal, a fault or a
divergence. The fault policy `P` says which labels a fault strands: `returns`
strands none, and `strands` strands a chosen subset of the live set. The monad
laws hold for every policy. The frame is exact when the policy is frame stable:
`strands` is, and a policy that strands every live label is not
(`strandsAll_not_frameStable`). For a frame-stable policy the frame also has
the strength unit and associativity laws: a frame by the empty footprint is the
identity after the right unitor (`frame_empty`), and two frames compose to one
frame after the associator (`frame_frame`). `T.accounting` partitions the footprint of every
element into held, stranded, transferred and consumed labels. With closed
output and no transfer, every normal exit consumes each label of its footprint
(`closed_consumes`), and every normal element at `{r}` disposes `r`
(`no_silent_normal`). `audit_counts` checks the bound-3 audit counts by
`decide`. `TO` is `T` at each world of a pure context, and `up6`, `force_beta`,
`discard_beta` and `additive_eta` of `OwnedOnce` accept it as the answer object.
`Minerva.Affect.TrajectoryMint` adds minting with a seen set. The start and the
minted labels together partition into held, transferred and consumed labels
(`mint_partition`). A frame lifts a minting run when the frame is unseen and the
run mints no frame label (`mrun_frame`), and `mint_frame_fails` shows that this
side condition is necessary. There is no execution theorem, and the signature
is constant over worlds. `Minerva.Affect.TrajectoryDefinability` records the
 decision at one world with closed Boolean output. A one-port command owns
`r` and receives a suspension with two tail-only branches, force and discard.
Four separate laws hold for it: `Sealed`, `OneEntry`, `Causal` and
`UniformChoice`. A map is the denotation of a one-port program if and only if it
meets the four laws, for every fault policy (`onePort_iff_laws`). The maps `j1`
to `j5` each break chosen laws, and the four laws are independent
(`laws_independent`). Precomposition of `j0` with a value map gives `j2`, so the
lawful maps are not closed under precomposition with value maps
(`laws_not_closed`). Two ports, returned payloads and an execution theorem are
outside the module. `Minerva.Affect.TrajectorySupply` puts the name supply into
the grade: a grade has owners and a counter per namespace, and an allocation
mints the label at the counter and moves the counter. Compatibility of two
grades is the disjointness of their exposures, owners together with the tail
at or above each counter (`compat_iff_disjoint`). No label is minted twice
along a path (`srun_mint_once`), and no compatible frame owns a minted label
(`srun_minted_frame`). Under validity no minted label is a start owner, and the
start with the minted labels partitions into held, transferred and consumed
labels at every prefix (`srun_partition`, `srun_prefix_partition`). A compatible frame
lifts every run with the same word and no side condition (`srun_frame`). There
is no answer object over supply grades.
`Minerva.Affect.TrajectoryRouting` records T1, T2 and T4 for one-port
commands. A value map keeps the four laws of every lawful command if and only
if, at each footprint without the owned label `r`, it agrees with one of four
uniform routings: identity, swap, force into both ports and discard into both
ports (`routing_iff`, `route_cases`). Precomposition does not read the map at
footprints that contain `r`. The routings compose contravariantly,
`H ρ ∘ H σ = H (σ ∘ ρ)` (`H_comp`). A selector keeps every relation between two footprints if and only
if it is one uniform projection (`rel_projection_iff`); relations at one
footprint admit the selector of `j4` (`perFootprint_admits_j4`). A lifted
relational test is equivalent to the four laws (`laws_iff_lifted`), and a
refusal and divergence probe gives uniform choice (`uniform_of_probe`). In the
tail profile a map meets the four laws if and only if it is the forgetful image
of an admitted tail strategy (`tail_profile_iff_laws`).
`Minerva.Affect.TrajectoryTwoPort` is a finite model of the two-entry corner
with empty captures. A view tree's play does not change when an unrequested
answer changes (`unselected_invariant`). The W family is realized run by run
but by no tree (`bad_pointwise`, `bad_not_uniform`), and the entry orders `i`
then `j` and `j` then `i` agree on all-true replies and differ on 192 of 400
interpretations (`order_pin`, `order_count`).
`Minerva.Affect.TrajectoryTwoPortFaithful` proves that the public family identifies
the tree: two probe rows separate the 25 trees under `forget` (`forget_injective`),
and five rows under `conj ∘ forget` (`conj_injective`). The two entry orders
differ on 224 rows under `forget` (`order_forget_count`).
`Minerva.Affect.TrajectoryTwoPortRelation` states the table test C1 to C6 on
families `Interp → Exit` without trees (`RelTest`). Every tree family passes
(`relTest_sound`). The W family and the collapsed-unit family fail
(`bad_fails`, `collapsed_fails`). Every two rows of the collapsed-unit family have a
common realizing tree (`collapsed_pairwise`), and three rows have none
(`collapsed_three_rows`). So no test on two rows is complete.
`Minerva.Affect.TrajectoryTwoPortRelationComplete` proves the converse: a family that
passes the test is the family of one tree (`relTest_complete`, `relTest_iff`).
Its slice lemma needs only C1 to C4 (`slice_split_core` over `CoreLaws`).
`Minerva.Affect.TrajectoryTwoPortCut` states the probe order, normal
completions and stopping cut, and proves the cut lemma: at every row and
completion the cut of a tree family's probe order is the tree's request list
(`cut_requested`), and so for every family that passes the test
(`cut_of_relTest`). `Minerva.Affect.TrajectoryTwoPortChosen` proves
Theorem 2 at two return values: a family with two bit atoms passes C1 to C5 if
and only if one bit tree realizes it (`chosen_iff`); the cylinder condition
follows (`pcc_of_core`). The collapsed-unit family with a chosen bit and the
exclusive or of both replies are admitted; a family that reads both
coordinates of one identity fails C5 and is not admitted.
`Minerva.Affect.TrajectoryTwoPortCode` states the owner-code experiments
and the predicate LP1 to LP5 at the corner, and proves Theorem 1 there for
every family: a family passes LP1 to LP5 if and only if one tree realizes it
(`legalProbe_corner_iff`), so LP1 to LP5 and C1 to C6 select the same families
(`legalProbe_iff_relTest`). At the corner LP4 follows from LP2 and LP5
(`legalProbe_weak_iff`), and LP5 is necessary (`lp5_needed`).
`Minerva.Affect.TrajectoryTwoPortParity` runs LP1 to LP5 on the 720-row parity
fixture over three valuations, with LP4 across valuations. Each raw family passes
LP1, LP2, LP3 and LP5 (`legalProbe_run`); a raw candidate passes if and only if
it has the family of an admitted source (`legalProbe_raw_iff`); 97 of the 745
pass (`accepted_count`). The zero-only mutant fails LP4, the abnormal-prefix
erasure fails LP5, and a family that changes its first request between
valuations fails only the cross-valuation head equation (`cross_needed`).
`Minerva.Affect.TrajectoryTwoPortCapture` gives the corner arbitrary finite
disjoint captures. Bodies are elements of `T`, and `evalν` gives
the literal answer of each of the 25 control shapes in `T`: the words in execution
order, the exact residual, and the packet with the replies, the bundles and the
unentered suspensions. The corner exit of that answer is the corner answer of the
shadow interpretation (`shadow`), and the concatenation of two paths on disjoint
footprints is a path that keeps a framed fault admitted (`disjoint_concat`
Lemma 1).
`Minerva.Affect.TrajectoryTwoPortSymbols` makes the owner-code predicate
parametric in a code pair and a separate order pair of abnormal tags (
slice N1b). For each choice the test holds if and only if one tree realizes the
family (`legalProbeS_corner_iff`; refusal/fault: `rq_corner_iff`). With refusal
alone, `i.D; j.D` and `j.D; i.D` have one family, and 24 of the 25 families stay
distinct (`oneTag_collapse`, `oneTag_distinct_count`). The completion-free
relation CF selects the tree families at the bound 13 and, with visible
reply-list lengths, at the bound 8 (`cf_corner_iff`, `cf_lit_corner_iff`).
The least bound is 3: on each finite sample the relation is
realizability (`rel_real`), two anchor rows fix the tree, and CF at the bound 3
selects the tree families (`cf_three_corner_iff`). The two peek families
`collapsed` and `collapsedJ` meet CF at the bound 2, and no tree realizes them
(`cf_two_admits_peek`, `cf_exact_arity`). Six rows with five refusals and one
fault have no realizer, and each five-row deletion has one (`corner_core6`), so
a row-local law complete on these rows reads at least six of them
(`core6_arity_five`). CF reads the bare `Exit`; the arity 2 for an answer that
keeps the prefix is not mechanized. The bound 8 holds on each row list
(`rel_witness_lit_on`), so each core at the corner has at most 8 rows
(`core_length_le_eight`). The leaf has 87 axiom guards.
`Minerva.Affect.TrajectoryRowLocal` states row-local arity for an arbitrary
finite answer matrix `ev: T → X → Ans`. A local and sound law
accepts each realizable sample (`real_implies_law`), and a local, sound law
complete at `k` exists if and only if each `k`-wise realizable family is a
column (`complete_iff_kwise`). The arity `a` is the least such `k`; it is at
most `|T|` (`kwise_card_T`). A core is an unrealizable sample whose one-row
deletions are realizable; its deletion realizers form an identity submatrix
(`core_identity`), so a core has at most `|T|` rows (`core_card_le`). A sample
refutes a family if and only if it meets each discrepancy set
(`not_real_iff_transversal`), and the cores are the minimal transversals
(`core_minTransversal`, `minTransversal_core`). The hereditary number `H` is the
largest core and the largest arity of a restriction to a row subdomain
(`H_eq_sup_restrict`); on a core `Y` the restriction has arity `|Y|`
(`arity_restrict_core`). So `a ≤ H ≤ min(|X|, |R_X|) ≤ |T|`. The leaf names the
consistency dimension (Balcázar, Castro, Guijarro, Simon) and the
decomposability degree (Jeavons, Cohen, Cooper) as sources. It has 39 axiom
guards.
`Minerva.Affect.TrajectoryTwoPortArity` instantiates the generic leaf at the
corner with the bare exit as the answer. CF at the bound `k` is `k`-wise
realizability (`cf_iff_kwise`), the arity is 3 (`corner_arity`), the six-row
core gives `6 ≤ H` (`corner_core6_isCore`, `corner_H_lower`), and the cap 8 gives
`H ≤ 8` (`corner_H_upper`). `H = 6` stays the finite trace. The leaf has 12
axiom guards.
`Minerva.Affect.TrajectoryTwoPortLegalProbe` and
`Minerva.Affect.TrajectoryTwoPortLegalProbeComplete` prove Theorem 1 in
general, in the symbol-parametric form (slice N3): arbitrary
captures, request arguments, a delivered datum that can forget hidden support
data, correlated legal domains and a finite alphabet with a separate order pair.
Marker bodies can have any word and any admitted stranded set. Under normal
completion, legal marker rows and legal order rows, a family meets LP1 to LP5
if and only if one source of the two-entry grammar realizes it
(`legalProbe_iff`). With first-view coverage in place of completion, TP-view is a
second characterization (`viewCovered_iff`), and its LP4 follows from TP5-view
(`lp4_of_lp2_lp5_view`). In the completion form LP4 is necessary (`lp4_needed`),
and without completion a constant fault passes (`comp_needed`). The evaluator
gives the corner exit of `evalν` on the 25 control shapes (`corner_agrees`).
Coverage is the provider obligation of TP-view (register Q165): normal
completion gives coverage for the selection of all normal bases
(`coverage_of_hcomp`, `viewCovered_iff_of_hcomp`), and on the product domain of
the pin interface, which has normal completion, one reference without the datum
of a hole row admits a family that meets TP1 to TP5-view and has no source
(`coverage_needed`). The completeness leaf has 40 axiom guards.
`Minerva.Affect.TrajectoryRenewal` pins the obstructions for one owner that
each accepted append renews, with the declared parity as the delivered datum
(slice R1, with the two pins). D1: stage 1 permits success only, so two
controllers agree on every legal stop and the normal base separates them
(`d1_no_later_stop`, `d1_marker_basis_fails`). D2: one stage-1 mode for all
arguments, so no finite list of legal providers gives an injective code column
(`d2_no_coded_frontier`). D3: for each finite set of lengths, `C_N` with `N`
outside it agrees with the two-request family on the set, and the delivered
histories at `N` and `N + 2` are equal (`d3_diagonal`); thus no acceptance
predicate that reads only those lengths selects the realizable families
(`d3_no_finite_suite`). One two-state graph with a hidden initializer realizes
each `C_N` (`hiddenInit_realizes_CN`); no table and no machine with a fixed
initial state realizes it (`delivered_only_excludes_CN`, `fixedRoot_excludes_CN`).
D8: on the isolated chain, each history table has an equal table on stage and
latest parity, at every bound (`d8_immediate_memory`); the earlier-parity reader
is a positive control (`earlier_parity_positive_control`). The models are those of
the reports, not the production store, where the committing stops are controller
operations.
`Minerva.Affect.TrajectoryRenewalMembership` states Theorem C for one owner at
K = 2 with the hidden length in {0..3} (slice R2), with the store semantics: the
controller selects append, refuse-after-append or fault-after-append; the provider
stops are the allowance refusal, which refuses every operation alike, and the epoch
refusal at one exceptional cursor, which never fires here; each entry advances the
lease. The represented language has 7224 candidates (`cand_count`): the 103
delivered-only sources (`adm_count`), readers of the hidden length at the root and
after the first append, and the two-state hidden initializer. The suite has the four
all-normal slots and the allowance refusal at the first request. The suite accepts a
candidate if and only if one source agrees with it on every legal provider
(`membership_iff`); 110 candidates pass (`accepted_count`). The `famC N` reader and
the hidden initializer fail (`hidden_reader_rejected`, `initializer_rejected`). The
stop slot changes nothing (`stop_slot_inert`), and each normal slot is necessary
(`normal_slots_needed`, `membership_zero_false`). Committing stops keep their factor
(`committing_stop_in_word`), and a refusal advances the lease as a success does
(`lease_counts_entries`).
`Trajectory` imports only `OwnedOnce`; `TrajectoryMint`, `TrajectoryDefinability`,
`TrajectoryTwoPort` and `TrajectoryRenewal` import only `Trajectory`; `TrajectoryRouting` imports
only `TrajectoryDefinability`; `TrajectorySupply` imports only `TrajectoryMint`;
`TrajectoryTwoPortFaithful`, `TrajectoryTwoPortRelation` and
`TrajectoryTwoPortCapture` import only `TrajectoryTwoPort`;
`TrajectoryTwoPortRelationComplete` imports only `TrajectoryTwoPortRelation`;
`TrajectoryTwoPortCut` and `TrajectoryTwoPortChosen`
import only `TrajectoryTwoPortRelationComplete`; `TrajectoryTwoPortCode` imports only
`TrajectoryTwoPortCut`; `TrajectoryTwoPortParity` and `TrajectoryTwoPortSymbols`
import only `TrajectoryTwoPortCode`; `TrajectoryTwoPortLegalProbe` imports only
`TrajectoryTwoPortCapture`; `TrajectoryTwoPortLegalProbeComplete` imports only
`TrajectoryTwoPortLegalProbe`; `TrajectoryRenewalMembership` imports only
`TrajectoryRenewal`; `TrajectoryRowLocal` imports only `Trajectory`; and
`TrajectoryTwoPortArity` imports only `TrajectoryTwoPortSymbols` and
`TrajectoryRowLocal`.
All twenty-one build through the Affect library glob
outside the public aggregate and have an exact guard inventory.

`Minerva.Affect.ExtensionTransport` states Theorem R1. A section map
that satisfies the restriction square commutes with the chosen extensions if
and only if it maps the algebraic class into the algebraic class
(`restriction_image_iff`); both directions use no axioms. At the landed class
this gives the converse of `extend_map_of_algebraic` (`algebraic_of_extend_map`)
and of the dictionary transfer (`DictionaryMap.algebraic_of_transfer`). Signed
conjugation moves every positive family along an algebra isomorphism
(`conjugate`), and the isomorphism carries each extension to the extension of
the mapped body (`conjugate_extend`, D4). `Minerva.Affect.ExtensionTransportExamples`
is the positive control: three lawful families S0, S1 and S_bot on one algebra
give pairwise distinct extensions of one body (`extensions_differ_positive`).
The identity is not a positive map from S0 to S1 (`identity_not_signed_map`),
and no positive map between S0 and S_bot has a left inverse in either direction
(`bottom_not_conjugate`, `bottom_not_conjugate_back`). The examples use a
constant carrier on `Bool × Bool`, not the typed carriers of the oracle,
because the landed constant family exists only for a constant motive.
`ExtensionTransport` imports only `FutureEvidenceDictionaryMap`; the examples
import it and `FutureEvidenceRightUnitPin`. Both build through the Affect
library glob outside the public aggregate and have an exact guard inventory.
`Minerva.Affect.ExtensionTransportConjugacy` states the conjugacy criterion. An algebra
isomorphism is a positive map from `F` to `G` if and only if `G = conjugate F h`
(`conjugate_iff`). Conjugation is an action of the isomorphism groupoid, so conjugacy is an
orbit relation (`conjugate_iff_isIso`, `Conjugate.refl/symm/trans`). It imports only
`ExtensionTransport`. `Minerva.Affect.ExtensionTransportConjugacyExamples` shows that S1 is in
the orbit of S0 and S_bot is not (`twisted_conjugate`, `bottom_not_conjugate_orbit`). On the
two-profile one-world model with chain carriers, conjugacy is literal equality, and the
injective join maps `C₂ → C₃` with `1 ↦ m` and `1 ↦ ⊤` are not conjugate
(`middle_not_conjugate_top`), with equal algebraic classes and extensions (`extension_blind`).
The examples import the conjugacy leaf and `ExtensionTransportExamples`.

`Minerva.Affect.OnceEta` is slice E2. It gives a deterministic reference
machine for one-shot suspensions: an ordinary heap with two ports and static
guards, a private heap of `Forward` cells, recoverable pre-entry refusal as an
`inr` value with the unentered survivor, absorbing refusal and fault, the three
fault policies (`Policy.strand`, admitted by the `Trajectory` policies:
`strand_admits`) and an explicit loop. A register that holds an owner moves on
use. `qerase` drops the cells and the forwarding frames, sends each owner to its
root and replaces the marked construction `fwd x` by `ret x`. On well-formed
configurations of a reference variant, `qerase` with the rank
`2 * depth + forwarding frames` is a `RankedProjection.Ranked` projection
(`ranked`). Theorem T1 follows (`eta_obs`): for every program, every
frame heap whose captured environments hold no cell owner (`hF`), every policy
and register discipline, finite runs, termination and eventually quiet
infinite runs of `K` and of `K.erase` correspond with the same visible word and
the erased endpoint. The flat grammar is a special case; the proof does not use
it. `Minerva.Affect.OnceEtaExamples` is slice E4. Each variant breaks one
premise, and a pinned context separates it by `decide`: with aliased registers
the early-commit wrapper (`early_alias_separates`), while the late-commit
wrapper agrees (`late_alias_agrees`); a rollback wrapper under `returns` by
`force [-]` (`rollback_flat_returns`) and under all three policies by the
nested witness (`rollback_nested`); a cached generation after a re-key
(`cached_separates`); and a generation-advancing wrapper by a generation read,
with the trilemma G1 (`bump_separates`, `g1_bump`). Forcing a wrapper of a
looping suspension diverges silently (`loop_diverges`). Slice E4b
pins each nested-capture class as a program from the cell-free frame that
`eta_obs` covers: inner force and discard, move, return, recapture, rewrap,
outer fault after inner acceptance and a hole in a branch
(`nested_<class>_agrees`). It also separates the literal two-closure ordinary
wrapper from `ret 0` for the full interface: by the event word of the close
witness, a generation read, a later label, `strandsAll` and a spent entry that
keeps its captured owner (`wrapper_<channel>_separates`). Slice F3a of O42
 pins the used construction: a `make` whose suspension is then forced
differs from its inlined body by a later label (`used_make_label_separates`)
and by `lit k; close` on the allocated label
(`used_make_fabrication_separates`). Bodies with different internal
allocation counts agree on the label-free ground observation and separate by
`lit k; close` (`allocation_count_separates`); with equal counts the pinned
contexts agree (`allocation_count_agrees`). A ground tree for F2 must thus
record allocation counts or carry labels in replies. Four more pins read the
heap view at an end: an allocation made before a refusal is unobservable
(`absorbing_hides_count`), under `returns` the open set is never read while
under `strands` a fault reads it (`open_set_dead_under_returns`), and the end
control shows owner labels (`owner_label_observed`) and the label base
(`label_base_matters`). The machine is a
reference model under `Minerva.Affect`. It is not the generated `desc::Once`:
there `suspend` advances the lease and the environment holds no suspension
(P22). There is no typing, no birth-rank forest and no N2 to N6 lemma (slice
E3). `OnceEta` imports only `Trajectory` and `RankedProjection`, and defines
the fuelled run `Examples.runT`; the examples import only `OnceEta`.

`Minerva.Affect.OnceRootEntry` proves the root-entry law (register
Q281) on the same machine. An entry counts when a request at an ordinary root
finds a live entry and a passing guard: one step consumes the permission and
starts the body, also if the body later faults or diverges (`accepted_enters`).
For every variant (three policies, both register disciplines, six modes), every
configuration and every run prefix, each root has at most one accepted entry,
force and discard together (`acceptedEntries_le_one`); every prefix of an
infinite run too (`infRun_acceptedEntries_le_one`), and every path of the
concrete system of `eta_obs` from a well-formed start
(`path_acceptedEntries_le_one`). The proof is an induction on
the prefix with a permission potential that an absorbing control sets to zero.
The `rollback` cell revives a root only while an absorbing outcome unwinds, so
the count stays at most one, but conservation of the permission
(`acceptedEntries_add_permitH`) holds for `rollback` only on runs that do not
end in an absorbing outcome (pin `rollback_revives_after_entry`). From a held
permission the count is one iff the permission is spent at the end, on every
prefix outside `rollback` (`exactly_once_iff_spent`; `Spent` is a premise, not
a `NoAbandon` theory). A refusal changes only the control (`refusal_step`,
`guard_refusal_keeps_permission`). Along a dispatch run that ends in a refusal,
the survivor erases to the root of the requested owner and the heap is kept; if
the mode is not `early`, `late` or `cached`, the survivor is the root and the
reason is the root's (`survivor_erases_to_root`). Pins by `decide`: two aliases
of one root and force then discard (one entry for every policy and mode), the
early cell's used refusal (no entry, the root live, the cell spent), a faulting
body and a diverging body on an infinite run. The law says nothing about
reference uniqueness, and no theorem extends eta to the `late` cell (Q283). The leaf imports only `OnceEta`.

`Minerva.Affect.OnceTree` proves four facts about runs of the same machine.
From an absorbing outcome, as many steps as the stack is deep keep the
outcome, emit nothing and halt (`runT_done`). Under `returns` a step commutes
with opening every label, so open bits are never read (`step_allOpen`). If
entry `k` exists and a step does not accept it at port `p`, the step commutes
with replacing the `p`-body of `k` (`step_setBody`). If on a run every
acceptance of `k` at port `q` follows an acceptance of `k`, replacing the
`q`-body of `k` changes the run only in that body (`port_decomposition`): the
root-entry permission rules out a second acceptance, also under `rollback`.
Every variant unless stated. The full abstraction theorem for this machine is
not proved, and the closing-program form of the port decomposition is not
stated. The leaf imports `OnceEta` and `OnceRootEntry`.

`Minerva.Affect.OnceRun` defines finite runs of the same machine with their
word of public events (`Steps`), halting (`Stops`) and divergence (`Spins`).
The halting observation `Halts V K o` holds when some fuel stops the fuelled
run of `K` from the empty heap with erased end control and events `o`; no step
bound enters it, and `halts_iff` restates it through `Stops`. Contextual
equivalence `CtxEquiv V e₁ e₂` asks for equal halting observations of
`seq e₁ K` and `seq e₂ K` under every continuation `K`. A step does not read
the frames below its stack (`step_under`), and an absorbing outcome drains
silently (`drain`). In reference mode, `Minerva.Affect.OncePatch` proves that
a step reads an entry beyond its open bit only through an owner of it
(`step_patch`, `Cfg.touches`) and classifies its heap effect (`step_act`);
`Minerva.Affect.OnceClean` proves that owners are not forged (`clean_step`)
and that a step that reads no cell commutes with replacing the cells
(`step_withPriv`). For every variant a step keeps a configuration whose
code has no `fwd` (`fwdFree_step`). `Minerva.Affect.OnceErase` reads the
landed `eta_obs` through `Halts`: in reference mode a closing program and its
erasure have the same halting observations (`halts_erase`), so two programs
are contextually equivalent exactly when their erasures are
(`ctxEquiv_erase`).

`Minerva.Affect.OnceView` defines the view tree of a program (register Q357):
its traces in a deterministic game that the machine plays against itself. A
game state is a heap, the labels the context allocated and the labels whose
owners the context holds. A move (allocate a dummy, close a label, request,
read or advance a held entry) runs as a small configuration on the game heap
in the empty context; its answer is the halting outcome: a returned value with
its events, the heap length and the open labels (none under `returns`), an
absorbing outcome with its events, or divergence. `viewTree V e` starts with
the outcome of `e` on the empty heap. `Minerva.Affect.OnceViewSeg` proves that
a request of a value entry in a context configuration runs as one move of the
game (`req_seg`), and the first answer likewise (`start_seg`);
`Minerva.Affect.OnceViewCtx` proves that a context step keeps two related
sides related (`ctx_step`). `Minerva.Affect.OnceViewSound` proves soundness in
reference mode, for every policy and both register disciplines: two programs
without `fwd` with equal view trees are contextually equivalent
(`view_sound`), and every two programs whose erasures have equal view trees
are contextually equivalent (`view_sound_all`, through `ctxEquiv_erase`). The
proof is an induction on the length of the given halting run.
`Minerva.Affect.OnceViewProbe` proves completeness in reference mode with
sharing registers (`V.share = true`): contextually equivalent programs without
`fwd` have equal view trees (`view_complete`), so such programs are
contextually equivalent exactly when their view trees are equal
(`view_full_abstraction`), and every two programs are contextually equivalent
exactly when the view trees of their erasures are equal
(`view_full_abstraction_all`). The proof is by contraposition: at a first
difference of two trees, a continuation (`probe`) plays the common trace and
the last move and tests the two answers (`viewTest`). Completeness without
sharing registers is not proved; the module records only a finite check.
`OnceRun` imports `OnceEta` and `OnceTree`, `OncePatch` imports `OnceEta`,
`OnceClean` imports `OncePatch`, `OnceErase` and `OnceView` import `OnceRun`
and `OnceClean`, `OnceViewSeg` imports `OnceView`, `OnceViewCtx` imports
`OnceViewSeg`, `OnceViewSound` imports `OnceErase` and `OnceViewCtx`, and
`OnceViewProbe` imports `OnceViewSound`. The thirteen leaves build through the
Affect library glob outside the public aggregate and have an exact guard
inventory.

`Minerva.Affect.StableAppend` derives a dependent negative comprehension from
an admitted readout into a fixed descriptor type and a pure family over that
descriptor. Equality transport supplies the child maps while the joint carrier
retains its actual parent. Its vector specialization exposes coordinate casts
and dependent element conversion. Stable descriptors agree on parents merged
by restriction; retained historical metadata and current profile membership
therefore have distinct contracts. Inverse descriptor casts derive positive
value transport, and the existing free construction supplies full algebra
transport with separate signed laws. Motives can depend on the actual joint
child. Section extension recovers the boundary and is unique among eligible
algebraic sections; admitted pullback retains its explicit reindexing. Direct
descriptor formation after an admitted substitution agrees with structural
value reindexing; the free algebra uses its explicit canonical comparison,
preserving full action, signed transport and extension at the mapped body.
Formation has a descriptor-indexed value case; joint-tail codes and native
realization remain separate boundaries. The subject's examples build outside its public
aggregate.

The [schedule-bank subject](Minerva/Minerva/Affect/ScheduleBank/README.md)
provides finite ordered occurrences with absolute natural-number release times.
Queries preserve order and duplicates; a separate interpretation takes support
in the existing future profiles on the unbounded thin chain. Max-based
flattening agrees with current-inner join, and predicate observations have exact
coverage over every future arrow from an arbitrary anchor. Its executable core
needs neither equality on values nor a finite-carrier assumption. Its closed
Boolean source fragment has independently defined ordered-query semantics,
exact compilation and source-bound structural certificate replay. The checker
does not import the compiler; producer completeness covers every admitted
source. This instance keeps its domain explicit. Its separate dependent-code
adapter constructs whole-packet scheduled summaries; recursive higher-profile
elaboration, signed dependent extension and native execution remain separate.

`Minerva.Verification.DependentPayload.Sequential.ClosedContinuation` binds a
captured finite source table to the advanced child of an actual generated
successful prefix. Independently accepted Boolean summaries acquire their
complete packet annotation from that prefix. Ordered all-endpoint queries and
the separate host-support equation preserve the selected source and retained
packet, including the chosen slot, completion and allowance handoffs. This is
one fixed producer return, not coverage of all future producer packets or native
execution of a continuation. Its regression examples build separately.

The [dependent-code subject](Minerva/Minerva/Affect/DependentCode/README.md)
owns raw trees with absolute field levels, complete metadata scope checks,
finite simultaneous substitution and raw-indexed formation. Its public aggregate
remains independent of interpretation. Prefix context formation and individual
typing derivations have separate contracts.
Opt-in executable admission checks the entire fixed signature and every context
prefix, returning exact raw-indexed evidence or structured child-path diagnostics.
Success and refusal characterize the existing formation judgments, with no
interpretation or compiler dependency.
Typed substitutions retain the finite scoped table and certify both prefix
contexts, the root read and each image's family and transformed origin.
Structural application preserves raw-indexed derivations; identity, composition
and append lifting retain the underlying table laws and absolute levels.
The opt-in fixed-signature
interpretation evaluates whole packets before imposing field-origin laws, then
derives coherence, origin soundness and exact fibre reconstruction. Its examples
retain different actual payloads over the same descriptor and reject scoped
sort and declaration mismatches. Canonical lawful snapshots store the logical
root and one whole packet per declaration. Supplied-packet append and prefix
restriction preserve earlier data and evaluation; weakening agreement needs
no field-origin laws. These pure constructors do not provide execution evidence.
The opt-in substitution adapter evaluates the
stored images to pull back bare environments, proves whole-packet commutation,
then derives target origin laws from the source laws. Explicit fibre casts and
pointwise semantic identity/composition retain actual payloads and complete raw
indices. The opt-in scheduled leaves add expression emissions, ordered choice,
gates and captured children, with direct ordered queries, exact bank compilation
and independent source-bound replay. Every admitted program has a synthesized
certificate. Typed substitution preserves direct queries and complete banks,
including duplicate occurrences when child syntax becomes equal. Their examples
exercise dependent widths, source metadata and complete-payload corruptions.
Scheduled admission retains the supplied raw tree and validates every occurrence,
including delayed or repeated children. It connects raw source to certificate
synthesis and remains complete after typed substitution.

`Minerva.Verification.DependentPayload.Sequential.PacketContinuation` binds that
typed language to the complete actual advanced ordinal of a successful producer
return. Its environment laws, packet origin, vector width and formed-joint
agreement follow from the retained prefix. Ordered summaries retain the original
return packet alongside their new dependent bit values.
`Program.admit` and `admitSummary` construct that workflow directly from
raw source, preserving exact refusal diagnostics and the original return packet.
`CompletedPacketContext` builds a canonical snapshot from that same actual return
and extends it with a supplied certified pure bits answer, preserving the
original tagged answer and prior prefix. This remains one fixed
capture; a general context decoder, stable-joint context fold, effectful dependent
bind and native partial-effect correspondence remain separate obligations.

`Minerva.Verification.PetriCallFrameFormation` interprets checked reflected
observations as sections of constant value codes in that grammar. Its context
maps evaluate typed result substitutions over complete generated values;
identity, composition and exact return lifting are proved in
`PetriCallFrameEvaluation`. This is the pure observation fragment, with immutable
captured environments. It does not interpret affine authority or generated
effects as computation codes. Its regression examples build separately from
the verification umbrella.

`Minerva.Verification.PetriAttempt` relates actual generated preparation and
application returns through their actual restoration callback. Selection refusal,
provider refusal and publication remain distinct; outer failure and divergence
cannot produce returned-owner edges. The reusable
`Minerva.Process.Scoped.CoordinationGraph.Interpretation` interprets finite graph
vertices by states of an existing LTS and edges by witnessed steps. Petri examples
instantiate it with complete executions and these call witnesses. Lifecycle
verification instantiates it with the actual generated loop body, complete input
state and returned runtime/restoration callback. A final returning body is part
of every returned path; retry exhaustion can return an owner that remains reserved.
Every emitted process path projects to the corresponding semantic path, and every
admitted graph path has a process realization with the exact endpoints. A final
graph vertex alone does not establish generated return. These results require the
supplied graph interpretation; caller extraction, native effect authentication
and environment completeness remain separate obligations.

`Minerva.Verification.PetriScratchUniformity` proves that valid-width old scratch
does not affect the generated dense preparation's typed outcome. Successful
preparation overwrites the complete candidate; refusal can retain different
scratch values. `PetriPreparationUniformity` carries this through the actual
returned preparation callback and owned `handoff.execute` calls. Its observation
retains the immutable net, complete marking, actual affine content and remaining
allowance. Each returned owner still contains its own scratch.

Shape closure and `Minerva.Transition.Calibration.paths_agree` extend this result
to legal generated histories with equal action and pure `Decision` sequences.
The decision fixes the replacement reply; arbitrary provider effects are outside
this interface. Separate examples witness distinct Disabled owners and the
observable difference between allowance zero and one. These results establish
neither a native state quotient nor a finite state count. Serialized LLBC
admission, native ownership correspondence and full public caller extraction
remain separate obligations.

`Minerva.Verification.DependentPayload.WriterHandoff` binds a complete actual
generated writer packet to the name passed by the closed
`Process.Scoped.AcknowledgedHandoff` protocol. Successful production receipts retain
the actual owner and restoration callback. Complete step/path classification
preserves received-name acknowledgement, and metadata decoding refuses unknown
occurrences or associations before projecting the write/release history. Each
modeled phase has a realization with bounded handoff administration; terminality
agrees at every represented stage. The actual phase calls and composed callbacks
restore the child numeral. These opt-in leaves prove a logical source encoding
of generated returns; native communication and authority require separate evidence.

`WriterCallRoute` checks the retained accessor-to-producer-to-write syntax,
including the refusal and cleanup branches, with the canonical opaque accessor
summary explicit. `WriterRetiringCaller` proves the actual generated caller's
normal returns and two distinct restorations for arbitrary outer `X`: the
original owner frame is preserved and the latest resource is restored. See the
[writer contract and trust boundaries](Minerva/Minerva/Verification/DependentPayload/README.md#actual-producer-to-writer-correspondence).
Native custody, unwind behavior and a general dCBPV interpretation remain separate.

The opt-in `WriterRestorationEvents` contact retains the actual producer receipt,
both complete generated phase returns and their backward functions. Returned
evidence starts at acknowledgement in the existing ordered protocol prefix and
agrees with the delayed and finite principal profiles. Its later reference-cleanup
evidence requires its own frame admission and successful restore equation.
The five cuts are annotations, not native steps, clocks or work charges. Controls
keep the latest scalar, whole packet/name association, every frame compartment,
ended child and suspended parents; actual generated refusal creates no returned
packet. Import this leaf directly, as described in the writer boundary above.

`Minerva.Verification.DependentPayload.Sequential.SequenceReturns` exposes the
actual generated first/second return equations on success, normal refusal,
outer failure and divergence. `Sequential.ActualReturn` keeps the exact chosen
numeric slot, intermediate packets and allowances through collection, guarded
selection and advancement. Its public return inversions derive dependent
formation and exact work costs; separately admitted wrapper equations retain
the validation allowance. The examples and exact sequential inventory protect
wrong-slot and refusal-prefix distinctions. These witnesses concern generated
calls and do not assert native partial-effect observation or progress.

Direct-import boundaries are declared in `boundary-policy.toml` and checked
without running Lean by `merci lean --workspace proofs` (and via
`merci verify run hygiene` using `proofs/verify.toml`). The policy checks every
semantic source, including modules omitted from an umbrella, refuses source
symlinks, and keeps research, Aeneas, extracted-carrier, and
verification-adapter imports out of mathematical foundations. The `Helly` target
builds the generated aggregate and Alma model closure; its handwritten
correspondence is built by the existing `Minerva` glob. The `Minerva` target
builds its owned subjects, including verification, while `import Minerva`
remains semantic only. `MinervaProcess` and `MinervaExperiments` build their
subjects separately. The default targets build the full proof suite, including
examples in each library.

## Placement of new work

New mathematical definitions belong under their owning `Minerva.*` subject,
not in the flat legacy `MinervaOrder` directory. Physically move a coherent
family when changing ownership; an import-only wrapper does not migrate it.
Module paths and new declaration namespaces should agree. Keep process syntax
separate from generic transition theory, and keep source correspondence above
both mathematical semantics and extracted models.

Each subject's reading map identifies its definitions, supported claims, and
allowed imports. Examples remain built but need not be re-exported. Migrate
legacy dependencies family by family, with explicit exceptions and a removal
step; do not pull an entire legacy umbrella into a new subject. Changes to
mathematics and mechanical ownership moves should remain separate slices.

## Build

From the repository root, use [MerCI](https://github.com/LupumLabs/merci) with
`proofs/verify.toml`:

```sh
merci verify run hygiene       # workspace hygiene + static Lean import boundaries
merci verify run rust          # hygiene + Lean boundaries + Cargo fmt/clippy/doc/test
merci verify run minerva       # build the Minerva Lean target
merci verify run default       # full Rust + Lean verification suite
```

Or invoke Lake directly from `proofs/`:

```sh
elan run "$(cat lean-toolchain)" lake exe cache get
elan run "$(cat lean-toolchain)" lake build Minerva
```

The package name is now `Minerva`; its Lake configuration remains in `proofs/`.
No Reservoir publication is performed by these commands. The package still
resolves the pinned Aeneas dependency even for semantic-only consumers; a future
separate verification package can remove that distribution dependency without
changing semantic module ownership.

See [the proof-lane guide](README.adoc) for extraction, axiom qualification,
and publication reproduction procedures.
