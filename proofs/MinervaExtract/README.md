# MinervaExtract: the Layer-2 translation assurance lane

Kernel-checked theorems about Aeneas models generated from
`minerva/src/metis/span.rs`, `minerva/src/metis/dot_set/wire/pure.rs`, the shipped
`DotSet::from_prefix_with_budget` adapter, the shipped HLC fold
and full stamp packer, and the shipped
primitive `VersionVector` constructor kernel, `VersionVector::merge`,
`VersionVector::meet`, `VersionVector::difference`, the
`VersionVector` prefix decoder and encoder with production-provenance
closure of the semantic codec premise and a mechanized client-session
boundary over the exported surface,
plus the owned by-value `Producer<Clock<ExtractionTimeSource>>` constructor,
observation, and production contacts under a checked atomic-clock boundary,
`DotFun::insert`,
the `Dot` raw-parts identity crossing, the `Scholia::anchor_dots` finite-image
read, and station-local absorption, point insertion,
run insertion, removal, merge, and intersection, plus whole-set removal, merge, and
intersection,
plus the shipped FIFO regions, durable Epoch address rehydration,
capability-bearing latching, public adoption pruning, and opaque `Adopted`
mint provenance, plus private candidate-registry construction, invariant
preservation across finite generated mutation histories, configuration-
checked snapshot installation plus typed decoder assembly, and the production
snapshot cursor's fixed-width and nested-suffix transitions, including the
production nested-vector admission core, plus bounded ranked numeric and Boolean
expression evaluation, and the shipped `kripke::check` bounded explorer. A separate pinned Titania lane stages
its typed RFC 9162 head, strict subproof generator, bounded proof import, and
typed range and invalid-size verification generated-model boundaries. Claim
`TITANIA-CONSISTENCY-GENERATED-MODEL` governs its consistency verifier. For the current contacts, Charon reads the shipped
source files directly. No copied or edited Rust shadow can drift from those
inputs.

The `DotSet` storage is ahead of its models. The station lanes (`Station`,
`StationSummary`, `HaveSetAdapter`, `DotFun/CausalMerge`, `StructuralAdmission`,
`EpochBasis`, `alma-replay` and what imports them) model the source as of
`ce8cfe73e`, where `StationDots` holds its exceptions in a `BTreeSet` of counters,
as in minerva 0.3.14.
It now holds runs (`minerva/src/metis/dot_set/run_set.rs`), so their theorems, and
the extraction checks pinned to those declarations, say nothing about the shipped
storage until these lanes are extracted and proved again. Until then it is only
tested, against sets of counters (`minerva/src/metis/tests/dot_set/oracle.rs`).

Transfer of the theorems to Rust source semantics remains
conditional on the trusted Charon/Aeneas translation, the recorded
post-generation patches, and the adequacy of every external model.
The handwritten guarded-release semantic modules are theorem-only and make no
Rust source claim.

`Retention` is a separate proof-local Rust prototype. Its generated diagnostic
initializer, effect classifier, and update refine the semantic monitor.
It supplies no production effect producer and is not a governed production-source
claim. Its Rust source is intentionally local to the proof lane.

`ExactHistory` is the proof-local/ exact record carrier. The generated kernel
validates physical endpoint/matching/prerequisite tables and bounded fact identities,
then compares full fact sets with explicit work accounting. Its handwritten
refinement constructs the semantic configuration from accepted tables and connects
represented complete runs to C1. Its contextual bridge fixes the source, idle
context, and executed-event set in record evidence, connecting generated
comparison to head equality through a proved physical indexing. Rust checks
the generative registry
façade separately; its HRTB brand is outside the pinned extractor's supported
surface. The bounded replay checker admits an immutable branded execution word;
its generated acceptance, exact work, and semantic physical replay are proved.
The bounded Rust observer now produces ledgers; its whole-ledger refinement and
a production caller remain separate. Local generated `append` proofs retain the
actual record witness and returned scratch state, with exact prefix and frame laws.

## Layout

> **Verification tooling note:** Historical `.sh` and `.py` extraction/replay
> script names referenced in the provenance rows below (such as
> `extract-*.sh`, `emit-prepared-locals.py`, and `build-tools.sh`) were
> retired under `forbid_scripts = true` in [`proofs/verify.toml`](../verify.toml)
> and superseded by declarative `merci verify` suites (for example
> `merci verify run hygiene --repo-root .` and
> `merci verify run default --repo-root .`).

The [Anna byte-prefix kernel](Anna/mod.adoc) covers integer completions,
frame budgets, literal and opaque fields, and four-way discrimination.
The [LupumKernel](LupumKernel/mod.adoc) proves the 37 guarded `lupum` kernel
theorems over exact settlement, budget, viewport, and evidence invariants.

| Path | Origin | Content |
| --- | --- | --- |
| `../../horatio/src/prepared_native.rs`, `../../horatio/source-snapshots/desc-native.json` | hand / recorded | Pre-erasure structural audit of the actual bank event take, reservation-result mapping, cumulative helper, and scalar append. Complete selected bodies retain their declaration/type/trait context, moves, branches, conditional drops, and unwind edges. `extract-desc.sh` requires this audit before translating the same LLBC. It supplies no native ownership or progress theorem. |
| `Desc/SingleStep.lean`, `Desc/PreparedFactory.lean`, `Desc/PreparedFactoryExamples.lean` | hand | Actual reservation-parameterized factory construction establishes complete one-step evaluation and `Ready`, joins commit and exclusive-borrow writeback, and preserves the store on returned preparation errors; forty-seven exact guards. Native allocator backing remains separate. See [the Desc boundary](Desc/README.md). |
| `Desc/PreparedFill.lean` | hand | Nine exact guards connect the generated scalar-copy loop to safe indexing, a decreasing suffix, exact contents, and spare capacity at every active step. Native Boolean and event fills use scalar pushes; physical backing and provider acceptance remain separate premises. |
| `Desc/PreparedNativeFill.lean`, `Desc/PreparedCumulative.lean` | hand | Twenty-three exact guards establish conditional all-path fill completion, bounded administration, realized prefixes, and sequential fills sharing the actual first result and the same ownership/frame predicates. The actual generated cumulative take, helper, and provider successor are identified. Native step/owner realization and segment handoff remain premises; no whole-native-constructor or machine-time theorem is claimed. |
| `Desc/PreparedNativeScalar.lean`, `PreparedNativeCumulative.lean`, `PreparedNativeExamples.lean` | hand | Thirty-one exact guards derive scalar loop laws from named native operation contracts and join take, both fills, handoffs, and return on one supplied execution relation. The result fixes complete contents, one backing descriptor, and the actual generated bank successor. Seven controls reject inconsistent reads, early return, lost ownership, self-loops, repeated empty takes, exhausted readiness, and counted-pool policy mismatch. Actual native site, owner, source-borrow, and take realization remain explicit premises. |
| `Desc/PreparedPlaces.lean`, `PreparedCumulativePlaces.lean` | hand | Thirty-five exact guards prove descriptor movement, empty replacement, and unborrowed content updates while preserving layout, distinct identities, disjoint backing, grounded source loans, and frame separation. The cumulative transfer fixes the actual generated bank successor and selected backing; the handoff connects a grounded second source and the first append equation to the generated helper. Native memory realization, control/site correspondence, loan scopes, and scalar primitive completion remain external obligations. |
| `Desc/PreparedPayload.lean` | hand | Twenty-seven exact guards derive generated reads and one scalar-loop iteration from grounded payload observations and a spare-capacity write footprint. The old prefix, other owners, loans, fixed backing, and all retained bytes survive. Stored contents are unique for fixed backing/length and survive descriptor moves and empty replacement. Four controls reject undecodable contents, changed disjoint bytes, growth with empty backing, and growth through an immutable loan. Faithful decoding, actual native memory/control effects, and return/progress remain explicit obligations. |
| `Desc/PreparedObserved.lean` | hand | Thirty exact guards connect descriptor/byte snapshots, without logical vector fields, to a unique stored heap. Returned push effects derive generated contents and the observed successor; cumulative take/handoff preserve that interpretation. Separate push-return and increment cuts retain the intermediate world and use the observed final cursor. Six controls reject substituted contents, incorrect length/backing, early or stalled increments, and a stale pre-push heap. Native projection fidelity, actual operation/control effects, exceptional coverage, and progress remain external. |
| `Desc/PreparedObservedFill.lean` | hand | Twenty-seven exact guards derive the existing all-path scalar contract from observed local effects on supplied execution states. Fixed ownership, stored contents, source-loan/frame bytes, and consuming return follow at actual successors. The segment relation retains every successor of an active cut; three controls reject unexpected exits, stalls, and lost returned descriptors. Completion uses a `4 * source.length + 3` cut-edge bound. Faithful native projections, effects/progress, exceptional exclusion, and coverage between cuts remain bridge premises. |
| `Desc/PreparedScalarLocals.lean`, `PreparedIncrement.lean` | hand | Thirty-five exact guards interpret typed local storage, checked addition, consuming movement, and guard handoff. The generated increment program completes within eight local transitions; arithmetic failure retains the four preceding cleanup effects after five. The existing running invariant derives nonoverflow and the observed increment effect; every prefix preserves the opaque resource frame. Entry-local facts, native projection, alias exclusion, and receiver-loan closure remain premises. Model faults do not interpret Rust exceptional execution. |
| `Desc/PreparedIncrementProgram.lean` | generated | The eight retained increment statements projected from the audited source snapshot, with one exact axiom guard. Regenerate with `extract-desc.sh`; do not edit. |
| `emit-prepared-locals.py`, `test-emit-prepared-locals.py` | hand | Bounded projection of increment instructions and push operand moves, with thirteen mutation/control tests. Both projections check the vector owner type; the call projection checks its callee signature, argument order, move modes, and unit destination. The extraction pipeline first admits the complete selected source through Horatio, then checks or adopts both generated programs. The standalone projector does not interpret predecessor operations or unwind. |
| `Desc/PreparedProjection.lean` | hand | Eleven exact guards transfer model all-path completion through a bounded projection of a supplied execution. Every active successor either advances the model or strictly decreases a bounded silent rank; progress is separate. The source bound is `modelBudget * (limit + 1) + initialRank`. Prefixes project to model prefixes. Handoff uses `MustReach` for enclosing execution; this is not native adequacy or a primitive-cost theorem. |
| `Desc/PreparedIncrementProjection.lean` | hand | Thirteen exact guards apply bounded transfer to the generated increment and actual cleanup-failure world. Observation agreement yields ownership/frame preservation at each prefix and at arithmetic failure. An increment-only cut adapter retains its actual path and transition bound and supplies progress/effect obligations at the existing observed boundary. Native entry, projection fidelity, loan closure, remaining cuts, and whole-loop raw execution remain open. |
| `Desc/PreparedProjectionExamples.lean` | hand | Eleven exact guards cover delayed increment/overflow, continued execution after guard/failure handoff, and rejected stalls, nondecreasing stutters, and unmatched exceptional successors. The fixtures exercise contracts, not a native evaluator. |
| `Desc/PreparedPushLocals.lean`, `PreparedPushEntry.lean` | hand | Sixteen exact guards retain moved receiver/argument values in a pending model call and derive increment entry from a supplied normal-return world and preserved caller locals. The entry theorem feeds existing completion, prefix, and failure laws; guard handoff uses the bounded projection. Controls reject dispatch with moved operands or dead destination and redispatch before fresh operands are installed. Native append, receiver-loan closure, alias exclusion, source-loan interpretation, and exceptional execution remain separate obligations. |
| `Desc/PreparedPushProgram.lean` | generated | The admitted push call's operand transition, with one exact axiom guard. An unavailable transition has no native error or rollback interpretation. Regenerate with `extract-desc.sh`; do not edit. |
| `Desc/PreparedAcceptance.lean`, `PreparedAcceptanceExamples.lean` | hand | Thirteen exact guards derive actual generated constructor/factory completion from admission and local accepting provider calls, retaining the same provider endpoint, complete source result, receipt views, and retired buffers. Both global and invariant-indexed provider laws are supported. A request-consuming logical fixture supplies the calls independently; native capacity and charged lifecycle behavior remain separate. |
| `Desc/PreparedBank.lean` | hand | Ten exact guards derive the bank reservation factory and complete erased commit from checked empty entry and protocol admission, prove typed denial preservation, and reject a false global contents law. Native tests exercise consuming cancellation and retirement with allocation conservation and zero heap activity; native capacity/retirement interpretation and funded exits remain separate. |
| `Desc/PreparedRetirement.lean` | hand | Sixteen exact guards connect the shared native cancellation/retirement algorithm to local clearing/detachment contracts, actual ordered primitive calls and post-state, singleton factory output, bank commit writeback, and preserved committed authority. Invocation bounds and conditional charge sums do not establish native costs, allocation identity, or funded partial exits. |
| `Desc/Vave/Types.lean`, `Desc/Vave/Funs.lean` | generated | Production Vave preparation, dispatch, endpoint inspection and finite sequencing: actual generic storage/startup, consuming resume and full caller bodies. Regenerate with `extract-vave.sh`; dependency types are shared after strict canonical comparison. Generic capability correspondence remains separate from native attachment and physical backing. |
| `Desc/Vave/Protected.lean`, `ProtectedFactory.lean` | hand | Fifty-five exact guards connect the extracted protected dispatcher and borrowed views to actual generated factory/commit results, complete retained records, reached source cuts, framed authority, and ordered traces. Native heap backing and adapter extraction remain separate. |
| `Desc/PreparedSchedule.lean`, `Desc/Vave/ProtectedSchedule.lean` | hand | Forty-seven exact guards connect actual reservation-call chains, accepted-call invariant preservation, typed transcripts and denial prefixes to the generated factory and dispatcher, outcome-specific request bounds, cumulative producer/tail demand, and the same reached source cut. Physical capacity and cleanup/reporting costs remain separate. |
| `Desc/Vave/ProtectedDemand.lean`, `ProtectedDemandExamples.lean` | hand | Twenty-seven exact guards connect finite exact demands to actual protected calls, selected tails, retained producer receipts, complete store observations, and actual provider endpoints. Local accepted calls derive receipt equality and source authority/frame judgments; denial validity remains explicit. Generated-bank and counted-denial examples distinguish readiness, exhaustion, and changed failure worlds. Native ownership realization and charged completion remain separate. |
| `Desc/PreparedLengths.lean`, `Desc/PreparedBuffers.lean` | hand | Twenty-eight exact guards connect actual admission to exact constructed lengths, a reservation plan fixed before allocation, and logical buffer inventories conserved through generated commit, frames, and two retained receipts. Native tests separately check pointer/capacity conservation and exact displaced-buffer release; allocator backing and operational costs remain separate. |
| `Desc/PreparedBacking.lean` | hand | Thirty-four exact guards specify layout/capacity compatibility with externally supplied native ownership, disjoint inventory reassignment through factory and commit, and payload-byte bounds under a separate provider upper-capacity policy. Native pool tests check already acquired storage through success, denial, and cancellation. Allocator acceptance and charged lifecycle behavior remain separate. |
| `Desc/PreparedPool.lean` | hand | Thirty-two exact guards connect actual calls to conditional typed-pool transitions, usable residual slots, exact denial counters, generated factory returns, and construction cleanup with a retained frame. Native release post-world/frame laws remain explicit premises; allocator acceptance and charged lifecycle behavior remain separate. |
| `Desc/Vave/TypesExternal.lean`, `Desc/Vave/FunsExternal.lean` | hand | Canonical Desc and Vav imports, without new axioms or replacement models. Three `.txt` snapshots retain the dependency declarations and external templates. Handwritten `Vav.Cargo` aliases share the canonical TailView and finite-sequence carriers/functions; regeneration checks emitted interfaces and does not generate these aliases. |
| `Desc/Vave/Preparation.lean`, `Result.lean`, `Execution.lean`, `Ownership.lean`, `Dependent.lean`, `Support.lean`, `Examples.lean`, `Readout.lean`, `Record.lean`, `RecordSubstitution.lean` | hand | Eighty exact guards cover source preparation, actual-return selection and binding, complete execution erasure, framed authority, dependent packages, capture substitution, and retained writes on continuation generation exhaustion. See [the Vave boundary](Desc/README.md). |
| `Desc/Vave/RecordAggregate.lean` | hand | Ten exact guards connect full algebraic motive sections to the actual extracted continuation run, complete labeled retained records, every classified tail outcome, framed authority, and ordered traces. Certified world restriction adds a witness in the restricted coupling over the same ambient record generator. First-stage stops produce no record certificate. Motive values remain noncomputable semantic evidence. |
| `Desc/Vave/RecordWorld.lean` | hand | Three exact guards identify the rebuilt world-level record generator and transport its complete retained-motive contract. The actual-run theorem retains derivation, framed authority, ordered trace, classified outcome, and both ambient and rebuilt certificates. First-stage stops retain the no-record contract. |
| `Desc/Vave/Continuation.lean`, `ContinuationResult.lean`, `ContinuationSubstitution.lean`, `ContinuationExamples.lean` | hand | Twenty-three exact guards connect owned compilation and issued result views to complete retained records, actual calls, framed authority, and ordered traces. Template substitution preserves the compiled tail after producer specialization; whole-source substitution remains separate. |
| `ResultModel/Dependent.lean`, `ResultModel/DependentExamples.lean` | hand | Dependent extension with arbitrary result-indexed tails over the pinned outer Aeneas Result and inner Rust Result, composition and tail substitution, Type-valued witness attachment, exact selected-return witnesses, and erasure; twenty-seven guards and two rejected fibre mismatches. Generated-model algebra only. |
| `ResultModel/StateChronological.lean` | hand | Dependent refusal histories on the pinned carriers, inverse retained-result adapters, three-stage association with invertible comparison maps, and ordinary producer reindexing. Twenty-one exact guards; existing retained-result conventions remain unchanged. |
| `ResultModel/State.lean` | hand | Lossless normalization of the generated mutable-state return, exact state threading on success and refusal, and reuse of dependent certification with full-return erasure; thirteen guards. |
| `ResultModel/StateDependent.lean`, `ResultModel/StateDependentExamples.lean` | hand | Dependent continuations indexed by the actual returned value and state, explicit chain-unit fibre transport, changing-family composition, arbitrary tail substitution, and conditional full-result erasure. Pure payload maps preserve composition and lift commuting observations over every result branch and state. Twenty-five guards include inclusion and changed-payload controls, with two rejected stale-state fibres. Pinned Result-model laws, without native-evidence DK or source-simulation claims. |
| `ResultModel/FiniteCollection.lean`, `ResultModel/FiniteCollectionExamples.lean` | hand | Thirty-eight exact guards cover vector set observation with complete result/state classification, bounded traversal using the pinned `Vec.push`, exact successful concatenation, overflow and nondivergence, state-preserving lifting, dependent exhaustive coverage and substitution, retained sequencing, and a same-set capacity counterexample. Generated-loop correspondence, concrete element encoding, native allocation, and application work budgets remain separate. |
| `ResultModel/StateRelation.lean` | hand | Eleven exact guards cover relations on actual successful and refusal post-worlds, decidability, transitivity, ordinary/dependent sequencing, payload maps, and charged-state handlers. Outer failure and divergence cannot establish returning correspondence. |
| `Minerva.Verification.ResultTransport` | implementation correspondence | Declared producer and occurrence/value/state-indexed child response equivalences construct a complete schedule bijection and retained execution transport over the existing Result carriers. Child payload encodings may differ; both refusals, actual poststates, outer failures and divergence are preserved. External domain completeness, causal strategies and native progress remain separate. See [the correspondence boundary](../Minerva/Minerva/Verification/ResultTransport/README.md). |
| `ResultModel/FiniteDemand.lean`, `ResultModel/FiniteDemandExamples.lean` | hand | Thirty-three exact guards cover a decidable exact-response world relation, separately compatible finite clients, checker soundness, conditional reflexivity, transitivity, actual-value dependent sequencing, and twenty examples. Both terminal refusals and recovery handlers preserve actual post-world obligations. Native realization, checking/reporting costs, ownership frames, and progress-mode observers remain separate. |
| `ResultModel/Poll.lean` | hand | Stable-classification polling over the pinned outer Result, exact state/status/label-trace resumption, conditional per-call totality, and separate well-founded successful exhaustion; thirteen guards. Primitive cost and source refinement remain obligations of each instance. |
| `ExactHistory/Sequencing.lean`, `ExactHistory/SequencingExamples.lean` | hand | Certified composition of generated physical validation and replay with one budget, exact tables and word, actual decoded events and semantic ledger indexed by the returned value, and exact erasure; twenty guards and rejected table/return/budget reuse. No new Rust extraction root. |
| `ExactHistory/exact_history.rs`, `ExactHistory/exact_history_tests.rs` | hand | Borrowed exact records, scoped comparison, typed validation and work refusal, and exhaustive regressions. |
| `ExactHistory/physical.rs`, `ExactHistory/physical_tests.rs` | hand | Immutable physical tables, bounded complementary one-use matching validation, and exhaustive independent-oracle regressions. |
| `ExactHistory/replay.rs`, `ExactHistory/replay_tests.rs` | hand | Borrowed physical execution words, bounded freshness/prerequisite/birth checks, and independent-oracle/retry regressions. |
| `ExactHistory/completion.rs`, `ExactHistory/completion_tests.rs`, `ExactHistory/Completion.lean` | hand | Generated cardinality check after legal replay, branded complete executions, exact acceptance/refusal, and construction of semantic complete runs on the validated indices. |
| `ExactHistory/CompleteSequencing.lean`, `ExactHistory/CompletionExamples.lean` | hand | Complete-run evidence indexed by the actual three-stage generated return; exact acceptance, unchanged replay work, refusal-preserving erasure, and rejected cross-return evidence reuse. |
| `ExactHistory/observation.rs`, `ExactHistory/observation_tests.rs` | hand | Atomic Pair/Site observation from complete executions into bounded caller storage; work/capacity refusals, reusable witnesses, independent oracle and restoration/retry regressions. |
| `ExactHistory/ObservationState.lean`, `ExactHistory/ObservationRefinement.lean` | hand | Total generated endpoint scans, exact activity and work, and actual returned endpoint state refined to the validated configuration. Whole-ledger producer refinement remains separate. |
| `ExactHistory/ObservationStorage.lean` | hand | Generated append equations and actual record evidence indexed by the returned buffer, exact prefix, capacity and frame laws, refusal-state preservation, and full-result erasure; fourteen guards and a rejected cross-buffer certificate reuse. |
| `ExactHistory/ObservationPairs.lean`, `ExactHistory/ObservationPairsExamples.lean` | hand | Exact generated pair-traversal traces for both returned Rust branches, prefix/capacity/frame/stopping laws, full-result erasure, and seven concrete controls including refusals after writes; eighteen guards. One output's traversal, not whole-ledger adequacy or a total cost theorem. |
| `ExactHistory/ObservationAllPairs.lean`, `ExactHistory/ObservationAllPairsExamples.lean` | hand | Composes the generated all-output loop with complete or refusing pair traces, exact one-unit outer precharges and charged-output sequences, returned buffers, prefix/frame/counter laws, and full-result erasure; thirty guards include ten controls. Pair-internal work, whole-ledger completeness, and finite-choice adequacy remain separate obligations. |
| `ExactHistory/BudgetScan.lean`, `ExactHistory/ReplayValidation.lean`, `ExactHistory/ReplayExecution.lean`, `ExactHistory/ReplayRefinement.lean`, `ExactHistory/ReplayExamples.lean` | hand | Shared charged scans, total generated replay acceptance and exact work, canonical event decoding, semantic replay, and named regressions; twenty-one theorem guards. |
| `ExactHistory/Types.lean`, `ExactHistory/Funs.lean` | generated | Unpatched pinned table/record/replay validation, completion, observation, comparison, and fact constructors; regenerate with `extract-exact-history.sh`. |
| `ExactHistory/Validation.lean`, `ExactHistory/Equality.lean`, `ExactHistory/Refinement.lean`, `ExactHistory/PhysicalValidation.lean`, `ExactHistory/PhysicalRefinement.lean`, `ExactHistory.lean` | hand | Total generated decisions, accepted-table configuration construction, unique full ledger interpretation, exact boundary facts, and conditional C1 comparison; fifty-three theorem guards and rejected cross-configuration reuse. See [the module boundary](ExactHistory/mod.adoc). |
| `ExactHistory/Contextual.lean`, `ExactHistory/ContextualExamples.lean` | hand | Source/table correspondence and event-support-indexed records; generated contextual constructors, validation, and comparison with eighteen theorem guards and rejected cross-source/support reuse. |
| `ExactHistory/OpenInteraction.lean` | hand | Injective state/occurrence embedding of the checked diagonal matching into a separately composed open race, with target and label correspondence and a competing occurrence outside its image; eight guards. This is one concrete selected branch, not source/binder adequacy. |
| `ExactHistory/Causality.lean`, `ExactHistory/CausalityExamples.lean` | hand | Physical cubes derived from accepted selected tables, injective generated boundary addresses, and exact comparison regressions separating physical independence from ledger equality; twenty theorem guards. This does not supply an open occurrence producer or Rust batch executor. |
| `EvidenceQuery/evidence_query.rs`, `EvidenceQuery/factory.rs`, `extract-evidence-query.sh` | hand | Proof-local complete predecessor admission, immutable resumable queries, caller-owned storage, exclusive completion views, and actual two-resume and arbitrary finite schedule clients; a separate closed factory with retained request tokens, charged preparation and retirement, selective children, and stable refusal. Fourteen Rust tests and eight rustdoc controls. Unchanged translator pins. |
| `EvidenceQuery/Types.lean`, `EvidenceQuery/Funs.lean` | generated | Unpatched admission, query execution, views, and both borrowing clients, including both kernels and their owned query handoffs for loop extraction; byte-exact pinned regeneration. |
| `EvidenceQuery/Validation.lean`, `EvidenceQuery/Execution.lean`, `EvidenceQuery/Session.lean`, `EvidenceQuery/Resume.lean`, `EvidenceQuery/Schedule.lean`, `EvidenceQuery/Examples.lean`, `EvidenceQuery/Composition.lean`, `EvidenceQuery/CompositionExamples.lean`, `EvidenceQuery.lean` | hand | Exact admission, occurrence presentations, total bounded invocation, prefix/suffix preservation, exact completion and charges, arbitrary finite schedules through whole backward-function equality, last-report projection of the ghost history, and positional dependent presentations bound to actual completed buffers; ninety-two guards. See [the proof-local boundary](EvidenceQuery/mod.adoc). |
| `EvidenceQuery/FactoryPoll.lean`, `EvidenceQuery/FactoryInvariant.lean`, `EvidenceQuery/FactorySchedule.lean` | hand | Exact generated factory-to-poll refinement including failure/divergence, request and pending-selection invariants, total bounded source invocations, stable zero-charge stops, split traces, and the complete lowered schedule return; thirty-one guards. `advance_total` also supplies the strict work decrease used by the completion proof. |
| `EvidenceQuery/FactoryWork.lean`, `EvidenceQuery/FactoryOutput.lean`, `EvidenceQuery/FactoryPresentation.lean`, `EvidenceQuery/FactoryCertified.lean`, `EvidenceQuery/FactoryProgress.lean`, `EvidenceQuery/FactoryExamples.lean` | hand | Exact ordered prefix and spare-storage frame through the actual generated caller; computational dependent answers indexed by original request position with `Origin`/`Unit`/`Empty` fibres; duplicate-preserving completed presentation with encoding/decoding round trips; a checked schedule retaining the actual full return and completion-gated presentation; whole-work successful exhaustion under sufficient capacity and arbitrary finite schedule partition agreement. Eighty-three guards bring EvidenceQuery to 206. Existential natural fuel is not a concrete machine-cost or one-batch-size certificate; recursive support requests remain next. |
| `Affectus.lean` | hand | Library entry point importing the guarded production cube-operation proofs. |
| `Affectus/Types.lean`, `Affectus/Funs.lean` | generated | Shared unpatched production CubeMap carrier and five public operations. |
| `Affectus/Admission.lean`, `Affectus/Model.lean`, `Affectus/Operations.lean` | hand | Exact admission, admitted-carrier representation, and total operation equations; geometric adapter in `Minerva.Verification.Cube`. |
| `Cubical/Types.lean`, `Cubical/Funs.lean` | generated | Unpatched pinned translation of the production `cubical` kernel (`cubical/src/table.rs`), one Charon root per public function. Regenerate with `extract-cubical.sh`; do not edit. See [the module boundary](Cubical/mod.adoc). |
| `Cubical/Model.lean`, `Cubical/Foundations*.lean`, `Cubical/Eliminate.lean`, `Cubical/Filling.lean`, `Cubical/Graph*.lean`, `Cubical/Count*.lean`, `Cubical/Certified.lean`, `Cubical/Complete.lean` | hand | The generated functions against the vector systems of `Minerva.Process.Cubes`: the certified table counts run classes, the four checks decide, a verdict `Ok false` refutes a hypothesis, no public function of `table.rs` panics; 228 guards. See [the proof map](Cubical/README.md). |
| `Cubical/ReachBack.lean`, `Cubical/ReachTable.lean`, `Cubical/ReachDead.lean`, `Cubical/ReachWitnessPure.lean`, `Cubical/ReachWitness.lean`, `Cubical/Reach.lean` | hand | The reach module against the same vector systems: the reach table marks exactly the reached vectors, `deadlock` finds the least reached dead vertex other than the top, `witness` returns only genuine runs, none of the four panics; 61 guards. |
| `Cubical/ForwardPure.lean`, `Cubical/Forward.lean` | hand | The forward certificate against the same vector systems: `forward` decides the forward cube axiom, the table of `forward_table` then counts run classes, a verdict `Ok false` leaves the table buffer as it was, neither panics; 24 guards. |
| `Cubical.lean` | hand | Library entry point importing the generated files and the proofs. |
| `NameWorld/Reindexing.lean`, `NameWorld/ReindexingExamples.lean` | hand | One permutation transports a validated generated table and every raw guard name, preserving constructor acceptance and exact evaluation for every budget, including typed refusals; twenty-eight theorem guards. This does not supply a Rust renamer or mobile support transport. |
| `DependentPayload/dependent_payload.rs`, `DependentPayload/dependent_payload_tests.rs`, `extract-dependent-payload.sh` | hand | Metered borrowed DNF payload packing with structural callable normalization, complete name validation, actual refusal state, and six Rust controls. |
| `DependentPayload/Types.lean`, `DependentPayload/Funs.lean` | generated | Unpatched pinned extraction of packing, bounded affine transformation, and finite dependent collection in one shared invocation; no additional external model. |
| `DependentPayload/Model.lean`, `DependentPayload/Evaluation.lean`, `DependentPayload/Admission.lean`, `DependentPayload/Native.lean`, `DependentPayload/Examples.lean`, `DependentPayload.lean` | hand | Total generated return/refusal correspondence, exact successful work, native completed-record decoding at the actual supplied future scope, and adequate-resource success/refusal theorems. See [the module boundary](DependentPayload/mod.adoc). |
| `DependentPayload/PrefixModel.lean`, `DependentPayload/Prefix.lean` | hand | Exact all-outcome charged-prefix normal form, independently characterized first-invalid and fully valid traces, full semantic-refusal work, and actual generated-return equivalence; thirty-two guards. |
| `DependentPayload/CappedWork.lean`, `DependentPayload/CappedModel.lean`, `DependentPayload/Capped.lean` | hand | Direct guarded capped counts, bounded allowances and remainders, complete exact-outcome refinement, independent validity and first-invalid facts, and actual generated-return equivalence; thirty guards. A Rust optimization and machine-operation refinement remain separate. |
| `DependentPayload/Materialization.lean`, `DependentPayload/MaterializationExamples.lean` | hand | DNF affine application under explicit vector-size bounds, preserved names and order, exact element counts, and whole-future agreement with native payload transformation. This specifies output representation; it does not implement the Rust transformation. |
| `DependentPayload/transform.rs`, `DependentPayload/transform_tests.rs` | hand | Allocation-free affine transformation from a packed source into caller-owned flat buffers; borrowed completed views, typed partial-write refusals, and eight additional Rust controls. |
| `DependentPayload/continuation.rs`, `Continuation.lean`, `ContinuationFormation.lean`, `ContinuationExamples.lean` | hand | Complete extracted collector/lookup/dependent-tail caller. Exact model, chronological composition and reassociation, selected-row indexed interpretation, constructor-derived prefix formation, and exact successful work. Two Rust tests and 43 exact Lean guards. Source rewrite confluence and native adequacy remain separate. |
| `ResultModel/SourceExecution.lean`, `DependentPayload/RetainedSource.lean`, `RetainedSourceCollection.lean`, `RetainedSourceExamples.lean` | hand | Typed first-order sequential interpretation preserves complete modeled outcomes under pure guard and sequencing reductions. Actual collected/selected histories index the dependent payload. Concrete generated caller, normalization, and earlier collector embedding correspondences preserve refusals and allowances. Boolean-context substitution only; no general dependent bind, effect exchange, or native AST admission. |
| `DependentPayload/collection.rs`, `DependentPayload/Collection.lean`, `DependentPayload/CollectionEncoding.lean`, `DependentPayload/CollectionSemantics.lean` | hand | Proof-local exhaustive one/five-result collector, bijective dependent payload encoding, generated-loop equality to the pinned vector traversal, exact capacity/work preflight refusals, retained input and allowance, and all-future substituted kernel coverage. Two Rust controls include 147 threshold combinations. Native allocation and general effectful enumeration remain outside this contract. |
| `DependentPayload/TransformModel.lean`, `DependentPayload/TransformEvaluation.lean`, `DependentPayload/TransformBuffers.lean`, `DependentPayload/TransformCompletion.lean`, `DependentPayload/TransformAccounting.lean` | hand | Total generated outcomes, exact successful buffer construction and work, and adequate-resource completion. |
| `DependentPayload/TransformOutput.lean`, `DependentPayload/TransformNative.lean`, `DependentPayload/TransformFrame.lean`, `DependentPayload/TransformClosure.lean`, `DependentPayload/TransformProgram.lean`, `DependentPayload/TransformExamples.lean` | hand | Actual flat-buffer decoding to native H from an actual packed source, bounds and suffix preservation on success/refusal, and dependent closure/program results bound to actual generated returns. Eleven Lean controls and 117 exact guards across the transformation and dependent-result bridges. |
| `DependentPayload/CollectionRewrite.lean`, `DependentPayload/CollectionRewriteExecution.lean` | hand | Typed pure-guard collector rewrites with constructive confluence, termination, substitution stability, target representation construction, and exact execution through generated guard/collector primitives. Charged-call erasure changes allowance or refusal. The dispatcher is proof-level, not a newly extracted Rust caller. |
| `DependentPayload/dispatcher.rs`, `extract-collection-dispatcher.sh` | hand | Complete borrowed constructor/execute fixture with bounded whole-tree scope admission and separate validation/collection budgets. Pinned extraction checks canonical type sharing and exact external aliases; six Rust tests. |
| `DependentPayload/sequential.rs`, `Sequential/*.lean`, `RetainedSourceNative.lean`, `extract-sequential.sh` | hand/generated | Complete finite sequential constructor/execute caller. Admission derives stage-indexed representation; sufficient depth/work bounds, exact full-outcome execution, unreachable stage faults, and represented rewrite targets connect to the retained dependent source calculus. The native pair derives its successor from the actual first advanced child and retains the first completion through second refusal. Twenty-four native tests cover the caller, dependencies, substitution and pair. Proof normalization, validation work, logical effect allowance and native adequacy remain distinct. |
| `check-sequential-roots.py`, `test-sequential-roots.py`, `share-sequential-types.py`, `test-share-sequential-types.py` | hand / replay controls | Required pair, helper and getter bodies must retain exact source provenance and remain transparent. Eight included carriers are shared only after exact source-span, declaration-kind, attribute and complete body-token checks against canonical types. Sharing preserves every nonshared byte and never rewrites generated functions. |
| `DependentPayload/occurrence.rs`, `occurrence_tests.rs`, `extract-occurrence.sh` | proof-local Rust / replay | Bidirectional selected-head reassociation of three captured-row vectors, checked flat addresses and indices, original borrowed whole records, explicit namespace/profile/path/capture/resource outcomes, and exact successful structural charges. Native controls retain actual `Completion` backing and distinguish equal-valued rows. Numeric namespace labels require an exact-source caller contract. |
| `DependentPayload/Occurrence/Types.lean`, `Funs.lean` | generated | Unpatched pinned transparent `parse`, `encode`, `row` and `execute` roots; no external type model or new native packet carrier. Root and input/output carrier provenance have ten mutation controls. The handwritten `Minerva.Verification.DependentPayload.Occurrence` bridge connects the supported 0/1 cuts to the actual supplied all-cut transport, including an empty continuation; deeper cuts and nested aliases remain outside execution coverage. |
| `DependentPayload/shared_seed.rs`, `occurrence_shared.rs`, `occurrence_shared_tests.rs` | proof-local Rust implementation | Owned finite shared-source admission, selected-path dependent packets and concrete routing, borrowed all-cut views, reversible head coordinates, committed-prefix scratch recovery and explicit structural work counters. Eleven standalone core tests cover finite branch/cut controls, invalid unused records, refusals, delayed/dead suffixes and depth 512. This source-only lane has no generated-correspondence or mathematical resource-bound claim. |
| `DependentPayload/occurrence_shared_seed_adapter.rs` | proof-local Rust native binding | The supplied checked source's seed must match the borrowed original Completion. Selection, restriction, head transport and typed refusal recovery retain that exact association. Eight adapter tests check whole backing/table/frame retention, mismatches, equal-seed distinct owners and scratch retries; four existing producer controls also run. Generated correspondence and existing captured-return packet linkage remain separate proof work. |
| `check-occurrence-shared-roots.py`, `test-occurrence-shared-roots.py`, `occurrence-shared-provenance.json` | hand | Explicit cumulative source/generated-shape contracts and mutation controls for supplied whole shared-occurrence artifacts. Translator invocation, adopted model identity and semantic correctness are separate obligations. |
| `Minerva.Verification.DependentPayload.Sequential.NativePacketPair`, `NativePacketPairExamples` | hand | Unconditional generated-pair equality to the existing actual-return composition, total child-index correspondence and universal fixed-successor admission with height four and charge eight. Whole packets, refusal prefixes and returned allowances remain attached to their actual calls. Successful call linkage does not imply original-root append agreement. Source allocation and drop inside the pair are outside logical effect work. |
| `DependentPayload/writer.rs`, `writer_tests.rs`, `native-replay.sh`, `native-writer-controls.rs`, `extract-dependent-writer.sh` | proof-local Rust / replay | An actual dependent producer feeds a consuming `WriteOnce` cell writer; `write_from_retiring` composes the canonical accessor with production and write. The Python-free replay checks the pinned providers, canonical bindings, native controls and rejected ownership uses. It checks the actual raw route and emitted Lean certificate before scoped marker preparation and translation. This remains a proof-lane caller, not a production API claim. |
| `DependentPayload/public_controller.rs`, `public_controller_tests.rs`, `extract-public-controller.sh` | proof-local Rust / replay | Concrete two-slot public observer, eight-code chooser and completed-response FIFO prediction. Five Rust controls include all 63 admitted rows and their 45 public descriptors. Only Use discloses current permission; selection receives no packets, archive or grants. |
| `DependentPayload/PublicController/Types.lean`, `Funs.lean` | generated | Unpatched ordinary pinned extraction of `control`, `observe`, `choose`, `before`, `request` and `next_control`. Exact domain, uniformity, observation hiding and FIFO/capacity proofs live in `Minerva.Verification.DependentPayload.PublicController`; native observation, acquisition and execution remain separate. |
| `DependentPayload/Writer/Types.lean`, `Funs.lean`, `TypesExternal_Template.txt`, `FunsExternal_Template.txt` | generated / checked sharing | Writer extraction requires `value`, `produce`, `write_from_retiring`, `Produced.write`, and `Written.release`. The std-only `native-replay.rs` compares template snapshots and shares included carriers only after source-span, declaration-kind, attribute, constructor/field, and body-token checks against canonical producer and Issy lifecycle declarations. It checks the standard marker alias separately. External bindings import canonical `Issy.Lifecycle.Runtime` and are hash-pinned; `native-replay-controls.rs` retains the mutation and provenance controls. |
| `Minerva.Verification.DependentPayload.WriterExecution`, `WriterCorrespondence` | hand | Generated-model equations retain the actual returned completion, requested numeric slot, remaining work, and backward resource views across producer success/refusal, write, and release. This covers modeled normal returns and uses the existing lifecycle restoration contract; it does not prove native effects or unwinding. |
| `Minerva.Verification.DependentPayload.WriterModel`, `WriterCoordination` | hand | A closed pending/write/release machine retains one complete packet and distinguishes the unfinished release obligation from final release. Its two ordered events are projected through a finite coordination graph. The graph models the phase discipline; it supplies no scheduler, fairness, native custody, or general affine-authority theorem. |
| `Minerva.Verification.DependentPayload.WriterCallRoute`, `WriterCallRouteExamples` | hand / retained syntax | Sealed complete-body LLBC validation and a Lean-checked coordinate certificate bind the accessor destination, producer store, `Result.Ok` payload and consuming write receiver. Exact nominal, argument, region and cleanup links are retained; the opaque accessor summary and native adequacy remain explicit. |
| `Minerva.Verification.DependentPayload.WriterRetiringCaller`, `WriterRetiringCallerExamples` | hand | Actual generated normal-return equations retain the whole packet or refusal prefix and two distinct owner restorations. Arbitrary outer `X` needs no `ReleaseResource` bound; original state and capability survive latest-resource restoration. See the [complete writer contract](../Minerva/Minerva/Verification/DependentPayload/README.md#actual-producer-to-writer-correspondence). |
| `DependentPayload/substitution.rs`, `Minerva.Verification.DependentPayload.Sequential.Substitution*` | hand / implementation correspondence | Bounded copying Boolean-context substitution through actual generated construction. Complete modeled outcomes and effect allowance agree; target admission remains separate. Four additional native controls and twenty-two exact guards cover replacement validation, charged construction, scope, stages and insertion depth. |
| `DependentPayload/Dispatcher/Types.lean`, `Funs.lean`, `TypesShared.txt`, `*_Template.txt` | generated / checked sharing | Generated recursive caller and admission functions. The sole type repair compares the full Boolean enum against canonical Vav, then uses its aliases. Raw type and external-interface snapshots are drift checked. |
| `DependentPayload/Dispatcher/TypesExternal.lean`, `FunsExternal.lean` | hand, pinned aliases | Exact canonical Vav/collection carriers, constructors, evaluator, and collector. No new primitive model or axiom; the extraction script checks both shim digests. |
| `DependentPayload/Dispatcher/Admission.lean`, `Bounds.lean`, `Execution.lean`, `Examples.lean` | hand | Total generated admission/caller models, constructor-derived scope, sufficient depth/work bounds with exact successful cost, retained dependent rows, and post-admission rewrite execution equality. Full caller equality can fail because validation cost changes. Sixty-eight exact guards include the aliases. |
| `Adapter/adapter.rs` | proof-local Rust | exact validation of one supplied finite adapter: located table defects, inputs only at quiescent states, the receptiveness check, and per-anchor marked open-language comparison with a shortest witness, within a search budget per anchor. The driver `reset::synthesize`, not extracted, enumerates operation-reset trees through `validate`. Unit tests translate the seven package diagnostics. No other synthesis, no accessor authority, and no production caller. |
| `Adapter/Types.lean`, `Adapter/Funs.lean` | generated | Unpatched pinned translation rooted at `validate`, under claim `ADAPTER-VALIDATOR-GENERATED-MODEL`. Regenerate with `extract-adapter.sh`; do not edit. See [the module boundary](Adapter/mod.adoc). |
| `Adapter.lean` | hand | Aggregate import of the generated pair for the build. |
| `Minerva.Verification.Adapter.Semantics` | hand | The meaning of one supplied instance over the generated types: product ids, steps, `Reach`, open and marked languages, the receptiveness rule, and `Static`. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Minerva.Verification.Adapter.Sets` | hand | Total specifications of the generated bitset helpers under `Static`. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Minerva.Verification.Adapter.Tables` | hand | `check_tables` returns `ok`, and `Ok` exactly when `Static` holds. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Minerva.Verification.Adapter.Search` | hand | What an `ok` result of the search means: visited pairs in breadth-first order within the budget, located shortest witnesses, `Exhausted` for a full search, and complete coverage. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Minerva.Verification.Adapter.Proofs` | hand | `validate_sound`, `validate_nonexact`, `validate_nonexact_shortest`, `validate_invalid`, `validate_exhausted`, `validate_complete`, `validate_total` (`validate` returns `ok` on every instance), and `validate_ne_div`. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Minerva.Verification.Adapter.Transfer` | hand | `validate_exact`: an `Exact` verdict gives `Exactness.Exact` at every anchor for the H monitor of that anchor. `validate_nonexact_not_exact`: a `NonExact` verdict refutes it at its anchor for every common monitor under which both sides are well formed. `adapterExact_of_validate`: an `Exact` verdict gives `AdapterExact` for the generic product of `Transition.Adapter`. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Minerva.Verification.Adapter.Examples` | hand | Five instances run through the generated `validate` with `#guard`. See [the subject README](../Minerva/Minerva/Verification/Adapter/README.md). |
| `Retention/retention.rs`, `Retention/retention_tests.rs` | hand | Standalone diagnostic kernel and finite exhaustive regressions; no production caller. |
| `Retention/Types.lean`, `Retention/Funs.lean` | generated | Unpatched pinned kernel translation. Regenerate with `extract-retention.sh`; do not edit. |
| `Retention/Refinement.lean`, `Retention.lean` | hand | Two-sided encoding, generated initialization and effect/update refinement, and reachable-history composition; seven exact axiom guards. See [the module boundary](Retention/mod.adoc). |
| `LoupCampaign/Types.lean`, `LoupCampaign/Funs.lean` | generated | Unpatched pinned translation of the production `loup::campaign` transitions. `extraction.sha256` binds them to the Rust source; do not edit. See [the module boundary](LoupCampaign/mod.adoc). |
| `LoupCampaign/Proofs.lean` | hand | Lock, latch, role, stall and debt laws of the governance transitions, with nineteen exact axiom guards. |
| `WolvesSpoor/Types.lean`, `WolvesSpoor/Funs.lean` | generated | Unpatched pinned translation of the production `wolves::spoor` kernel, through `WolvesSpoor/root.rs`. `extraction.sha256` binds them to the Rust sources; do not edit. See [the module boundary](WolvesSpoor/mod.adoc). |
| `WolvesSpoor/Proofs.lean` | hand | Flow order, join, clearance, attenuation-chain and trail-history laws of the information-flow kernel, with eight exact axiom guards. |
| `Span/Types.lean`, `Span/Funs.lean` | generated | The extracted span algebra. Regenerate with `extract.sh`; do not edit. |
| `Span/Model.lean` | hand | The `NonZeroModel` class the external signatures dispatch through. |
| `Span/TypesExternal.lean` | hand | `NonZeroU64Inner` as the subtype of nonzero words; the one model instance. |
| `Span/FunsExternal.lean` | hand | Definitions for every external a theorem reaches. Only the `Debug` and `Hash` sinks stay axioms. |
| `Span/Proofs.lean` | hand | External-model algebra, characterization equations, the interval-set denotation, and the span algebra. |
| `Span/Codec.lean` | hand | The generic algebra of a canonical resource-indexed prefix codec. |
| `Span/Grades.lean` | hand | Canonical-row resource grades, relational majorant transport, and exact support projections, with enforced axiom guards for every public theorem. |
| `Span/Consume.lean` | hand | The consuming extension: exact remainders of one shared allowance, and composition by remainder threading. Frame runs (`Run`) are the trace form, with the fold-onto-remainder trace law and the whole-conversation corollary over every lawful codec (R-170); `Pure/Prefix/Conversation.lean` supplies the shipped bounded-codec specialization. Every public theorem carries an enforced axiom guard. |
| `Span/ConsumeCountermodel.lean` | hand | Finite lawful codec separating existential round trip from caller-selected remainder completeness, with enforced axiom guards for both public theorems. |
| `Span/Orchestra.lean` | hand | The orchestration layer: minted and re-issued budgets as typed wiring, local accounting, amplification envelopes, and enforced axiom guards for every public theorem. |
| `Span/Rows.lean` | hand | Compact canonical-row invariants, extensional denotation, exact exceptional-cost algebra, constructive chain elimination, and enforced axiom guards for every public theorem. |
| `Span/Normalize.lean` | hand | Proof-carrying maximal-run normalization for ordered exceptional dots, preserving the symbolic compact prefix and exact denotation. |
| `Span/Extensionality.lean` | hand | Canonical row faithfulness: unique maximal-run decomposition for separated chains, denotation-determined floors and rows, uniqueness of the normalizer's output, plus the generic minimal-law equivalence and the retraction countermodel. |
| `Pure/Types.lean`, `Pure/Funs.lean` | generated | The extracted map-free have-set wire core, including the separate decoded value and remaining-budget success carrier. Regenerate with `extract.sh`; do not edit. |
| `Pure/FunsExternal.lean` | hand | Derive-only axioms and the executable shared-Vec iterator used by the generated encoder. The iterator specification has an exact build-enforced axiom footprint; decoder theorem guards prove the derive-only axioms are not reached. |
| `Pure/Proofs.lean` | hand | Totality, loop termination, cursor bounds, and capacity invariants for the generated decoder. |
| `Pure/Bytes.lean` | hand | Exact fixed-width byte observations for the generated decoder's manual big-endian word readers. |
| `Pure/BoundedCodec.lean` | hand | Consuming-prefix laws over type-bounded Rust slices and `u64` allowances, including the exact static-validity-and-cost characterization of admission, allowance-monotone and joint admission, canonical-slice prefix-freeness and injectivity, generic value-and-tail uniqueness with exact residual balance across allowances, and whole-input functionality. |
| `Pure/Format.lean` | hand | Accepted station-block canonicality, exact decoder budget conservation, and enforced axiom guards for every public theorem. |
| `Pure/Rows.lean` | hand | Constructive flat-block refinement into canonical typed station rows, with enforced axiom guards for every public theorem. |
| `Pure/Frame.lean` | hand | Ordered nonempty whole-frame accumulator, exact flat-vector erasures, and station-tagged denotation, with enforced axiom guards for every public theorem. |
| `Pure/Cost.lean` | hand | Exact exceptional cost of flat and canonical frames, the canonical-erasure cost bridge, exactness of the generated admission-cost loop on the bounded domain, and enforced axiom guards for every public theorem. |
| `Pure/Encoder.lean` | hand | Total canonical flat-frame spelling, generic all-different-zero and all-matching-prefix station-run algebra, exactness through the shared byte-vector append law of the generated station scan, run-count conversion, station and frame headers, run slices, and complete encoder, with enforced axiom guards for every public theorem. |
| `Pure/FrameSupport.lean` | hand | Branded whole-frame semantic support with station-local merge/intersection algebra, shared station-sum merge lifting, derived station/run/excess aggregates, exact cardinality exchange, and enforced axiom guards for every explicit and generated public theorem. |
| `Pure/Grades.lean` | hand | Station-indexed row grades, canonical-frame station-sum transport, exact semantic aggregate bridges, and the relational support-union classifier into the ordered additive codec grade, with enforced axiom guards for every explicit and generated public theorem. |
| `Pure/Amortization.lean` | hand | Canonical-row merge accounting and the station-indexed whole-frame merge/removal ledger. |
| `Pure/Prefix/Bytes.lean` | hand | Exact equivalence between the canonical V1 frame header and generated version/count observations, plus accepted-byte decomposition for run reads and counted station-run blocks. |
| `Pure/Prefix/WireState.lean` | hand | Ordered structural station blocks, exact flat-layout encoding through the shared station-run prefix algebra, v1 station/run count admissibility, and refusal-aware outer-loop wire state. |
| `Pure/Prefix/State.lean` | hand | Refusal-aware semantic state and its accepted-block transition. |
| `Pure/Prefix/Loop.lean` | hand | Generated outer-loop induction and accepted whole-frame soundness, with one exact header/run window transition for every accepted station. |
| `Pure/Prefix/Decoder.lean` | hand | Semantic and count-admissible wire meaning, exact V1 header reconstruction from generated observations, cursor and budget bounds, accepted-prefix decomposition, exact re-encoding, and the consuming-codec fit bridge. |
| `Pure/Prefix/Codec.lean` | hand | Type-bounded generated decoder adapter, exact generated-success bridge, and success-side canonicality, validity, and exact allowance laws. Static validity carries the structural v1 count domain. |
| `Pure/Prefix/Completeness.lean` | hand | Reverse acceptance for canonical runs, counted station blocks, complete outer frames, and the public V1 decoder, with one explicit accepted-station transition and shared V1 header observations plus exact cursor, allowance, refusal, capacity, and suffix conservation. Canonical run spelling derives the two word windows and delegates decoder execution to the local run-completeness theorem. |
| `Pure/Prefix/Laws.lean` | hand | Reverse acceptance before arbitrary bounded suffixes and the complete consuming-codec `Laws` witness. |
| `Pure/Prefix/Conversation.lean` | hand | The R-170 shipped-codec ledger: successful generated decodes thread bounded slices and `u64` allowances, frame costs plus the final remainder recover the initial allowance, and session work and release inherit the resulting bounds. |
| `Pure/CanonicalWire.lean` | hand | Sole typed construction of canonical machine words and decoder-side raw rows and frames, with exact headers, runs, exception cost, authoritative V1 bytes, and enforced axiom guards for every public theorem. Map materialization consumes this spelling; map-specific byte identity is proved in `Station/EncoderBytes.lean`. |
| `Pure/Prefix.lean` | hand | Stable aggregate import for the prefix proof modules. |
| `Pure/Reachability.lean` | hand | Production-origin evidence for successful generated decoder invocations, carrying the exact input and allowance into canonical-frame, cursor, suffix, conservation, and re-encoding consequences. |
| `HaveSetAdapter/Types.lean`, `HaveSetAdapter/Funs.lean` | generated | The source-selected public flat-to-map adapter. Regeneration reuses the canonical pure decoder and station collection declarations through fail-closed normalization; do not edit. |
| `HaveSetAdapter/TypesExternal.lean`, `HaveSetAdapter/FunsExternal.lean` | hand | Reuse of the concrete station map/set carriers, shared-vector iterator, shared result combinators, plus executable machine-word conversion. They do not prove Rust `core` or `alloc` correct. |
| `HaveSetAdapter/Proofs.lean` | hand | Typed relation from every returned generated adapter result to its exact decoder invocation, canonical flat frame, concrete generated collection fold, unused allowance, untouched suffix, and injective public error lift, with enforced axiom guards for every public theorem. It deliberately makes no public client or allocation claim. |
| `HaveSetAdapter/Materialize.lean` | hand | Termination and exact semantics for the generated inclusive-range, station-run, and outer station-map folds. It consumes the shared canonical machine-word and flat-row spelling plus station-run prefix algebra; decoder-bounded vectors materialize an ordered canonical map with the exact typed frame denotation. |
| `HaveSetAdapter/Reachability.lean` | hand | Closed decoder provenance for successful public map-backed adapter results, retaining the exact canonical flat frame, allowance, tail, concrete fold, decoder origin, and map-backed frame refinement. |
| `HaveSetAdapter/Wrappers.lean` | hand | Exact default-budget delegation, whole-frame tail and public-error behavior, and success-only decoder provenance for `from_prefix`, `from_bytes_with_budget`, and `from_bytes`. |
| `HaveSetAdapter/Completeness.lean` | hand | `SufficientBudget` binds a public allowance to one map's semantic cost bound. Every sufficient budget accepts checked canonical encoder frames through the prefix and whole-frame decoders and materializes to the originating map; the encoder-derived allowance is the exact specialization. |
| `HaveSetAdapter/Range.lean` | hand | Exact checked byte domain: whole-frame acceptance, checked encoder range membership, and equality with canonical V1 bytes coincide; equal canonical bytes or overlapping checked ranges identify one canonical admissible map. Successful whole-frame decoding is functional across arbitrary accepting caller budgets without checked-domain premises. |
| `HaveSetAdapter.lean` | hand | Stable aggregate import for the source-derived adapter relation and provenance. |
| `HaveSetSession/Reachability.lean` | hand | Value-level production provenance for the source-linked witnessed-cut embedding, empty/default, four decoders, clone, point insertion, finite-schedule restriction, merge, and intersection. A private ghost wrapper restores the nominal `Cut` capability erased by translation. |
| `HaveSetSession/Operational.lean` | hand | Operational held-value sessions with fresh unique handles, pre-state operand membership, in-place point insertion, explicit clone, and multiplicity-preserving drop/reorder. `HeldRef` gates exact observations, the admissibility-indexed codec round trip, canonical-byte equality, and cross-budget functionality of successful whole-frame decoding. External derived producers and store-role mutations remain outside this admitted surface. |
| `dot-set-producers.tsv`, `minerva/tests/marcellus.rs` | hand | Fail-closed classification of every direct production `DotSet` producer or mutation and owned wrapper return. Classification is a coverage gate, not proof admission. |
| `HaveSetSession.lean` | hand | Stable aggregate import for the admitted have-set client session. |
| `Hlc/Types.lean`, `Hlc/Funs.lean` | generated | The pure production HLC fold, plus its send path composed with the full `Kairos` packer through one private contact. Regenerate with `extract.sh`; do not edit. |
| `Hlc/RankCapacity.lean` | hand | Finite committed-rank types, translated canonical receive schedules, exact packed full-prefix and endpoint demands, common logical-zero reset necessity, least-reset headroom arithmetic, and enforced axiom guards for every public theorem. |
| `Hlc/Normalization.lean` | hand | Shared scalar zero normal forms, exact later-reading normalization to `(reading, 0, station, tag)`, full raw-stamp invariance across prior branch states, and enforced axiom guards. |
| `Hlc/StampWord.lean` | hand | Kernel-checked bit layout of the generated 128-bit stamp packer: totality with the exact closed-form word, and injectivity of the word in all four packed fields. No opaque Clock axiom is reachable. |
| `Hlc/SequentialTrace.lean` | hand | Exact-result source-fold traces, with strictly later fresh readings as a normalized specialization through the shared scalar laws. |
| `Hlc/MachineCapacity.lean` | hand | Type-safe bridge from machine HLC pairs to the finite committed-rank model, excluding the logical carry sentinel and reserved final level, with enforced axiom guards for every public theorem. |
| `Hlc/PackedTrace.lean` | hand | Exact generated steps refined by nonterminal safe-prefix evidence, low-reading rank derivation, explicit normalized seed calls, and enforced axiom guards for every public theorem. |
| `Hlc/FrontierFamily.lean` | hand | One generated vector/HLC receipt run per frontier, with typed packed admission, canonical maximum-frontier demand, normalized initialization, causal thresholds, fixed final identity, and enforced axiom guards for every public theorem. |
| `Hlc.lean` | hand | Stable aggregate import for the extracted HLC proof; all 75 public theorem declarations across the seven handwritten HLC modules have exact build-enforced axiom footprints. |
| `Reader/Types.lean`, `Reader/Funs.lean` | generated | The production snapshot cursor and count-preflight graph, including construction, fixed-width reads, `u64` saturation, nested-suffix retention, and finish. Regeneration deterministically reuses the canonical `VersionVector.Types` declaration for the shared decode error; do not edit. |
| `Reader/TypesExternal.lean`, `Reader/FunsExternal.lean` | hand | Concrete error payload types and the executable saturating-multiply model. The model does not prove Rust `core` correct. |
| `Reader/Proofs.lean` | hand | Exact split laws, cursor representation, count-preflight precedence and arithmetic, success/refusal, suffix decomposition, finish, deliberate-fault witnesses, and enforced axiom guards for every public theorem. |
| `Reader/VersionVector.lean` | hand | Functional canonical prefix representation composed with exact affine cursor advancement and byte-equal tail reconstruction, with an enforced axiom guard. |
| `Reader.lean` | hand | Stable aggregate import for the snapshot-reader proofs; all 26 public theorem declarations across the two handwritten Reader proof modules have exact build-enforced axiom footprints. |
| `ReaderComposition/BeforeTypes.lean`, `ReaderComposition/BeforeFuns.lean` | generated | The Reader graph before duplicate removal, isolated by the explicit name adapter. Both files regenerate from the shipped source. |
| `ReaderComposition/RawTypes.lean.in`, `ReaderComposition/RawFuns.lean.in` | generated | Exact raw Reader output, independently compiled and audited against the proof baseline by `../verify-reader-binding.sh`. No semantic status promotion. |
| `ReaderComposition/Proofs.lean` | hand | Target correspondence for all three selected Reader entry points, injective nominal maps, and discriminant preservation. Thirty-four exact axiom guards. Source and baseline naming correspondence remain assumed. |
| `DecodeVector/Types.lean`, `DecodeVector/Funs.lean` | generated | The production nested-vector admission core. Regeneration reuses byte-identical Reader and VersionVector declarations through fail-closed normalization; do not edit. |
| `DecodeVector/Proofs.lean` | hand | Admission precedence, layered refusal mapping, entry-budget enforcement, and canonical affine success for the production core. |
| `DecodeVector.lean` | hand | Stable aggregate import for the nested-vector decoder proofs. |
| `SliceModel.lean` | hand | Shared checked slice splits and length-first prefix comparison. Split length/decomposition laws retain their exact axiom guards; prefix laws are in `Minerva.Verification.CollectionModels`. They do not prove Rust `core::slice` correct. |
| `ByteVec.lean` | hand | Shared exact byte-vector extension within the modeled `usize` capacity, with clone, refusal, and divergence branches discharged once. |
| `WireWords.lean` | hand | Shared fixed-width big-endian injectivity, two-sided round trips, and numeric interpretations for `u32` and `u64` words, with enforced axiom guards for every public theorem. |
| `ScalarCasts.lean` | hand | Shared value preservation for supported-target `usize` to `u64` casts, with the target-width case split and axiom footprint discharged once. |
| `ScalarLiterals.lean` | hand | Explicit zero, one and maximum `u64` constructors for generated high water, the shared NonZero MIN model and the actual absorption body. Five exact public-value guards allow only `propext`; numeric values and runtime behavior are unchanged. |
| `Minerva.Verification.AeneasFiniteRun`, `Minerva.Verification.StationAbsorption` | implementation proof | Actual Result/ControlFlow finite-run soundness and terminal-inclusive bounded absorption on the generated Station body under the original Absorbable predicate. Exact scalar normalization and producer-derived whole-function compatibility preserve the model. Native adequacy and the broader legacy partial-loop footprint remain separate. See [the absorption boundary](../Minerva/Minerva/Verification/StationAbsorption/README.md). |
| `ScalarSaturation.lean` | hand | Shared supported-target `usize` and `u64` saturating-addition laws, including exact representable sums and the `u64` successor observation. |
| `CollectionModel.lean` | hand | Aeneas-only set/iterator carriers, ordered insertion, equality, value-level cloning, length, iteration, lexicographic vector comparison, and stateful set/list retention. Consumers establish canonicality and ascending callback order; native allocation, clone, destructor, and unwind effects remain separate assumptions. Generated program types are not dependencies. |
| `CollectionBounds.lean` | hand | Shared exact length observations for representable maps and sets over the canonical executable ordered-collection models. |
| `ListChain.lean` | hand | Shared structurally recursive transport and elimination for adjacent, mapped, dependent-mapped, and pairwise list invariants, including tail preservation and transitive head-to-tail reach. Its exact guards exclude the accidental `Classical.choice` dependency of the generic library conversions. |
| `OrderedEntries.lean` | hand | Shared canonical sparse storage over the Aeneas `u32`/`u64` carriers: positivity, strict key order, lookup, replacement, split, monotone observation, support, preservation, partial-lookup uniqueness, and zero-defaulting extensionality, with enforced axiom guards for every public theorem. |
| `VersionVector/Semantics.lean` | hand | Aeneas-only sparse maximum and minimum folds, their canonicality and pointwise-maximum laws, zero-defaulting list denotation, and pointwise entry order shared by independently generated VersionVector contacts. Canonical sparse storage and replacement mechanics come from `OrderedEntries.lean`; this module names no generated carrier or source operation and guards every public theorem plus the public order definition. |
| `VersionVector/Types.lean`, `VersionVector/Funs.lean` | generated | The source-selected call graph rooted at owned private wrappers for shipped `VersionVector::new`, `increment`, and `observe`, plus merge, meet, difference, prefix decoder, structural count inspection, and canonical encoder. Regenerate with `extract.sh`; do not edit. |
| `VersionVector/TypesExternal.lean`, `VersionVector/FunsExternal.lean` | hand | Executable list, length, saturating-multiply, result-default and consumed Entry operation models for the reached collection and scalar contracts. Vacant insertion retains its inserted row in the backward fragment; occupied insertion retains the old-value return and selected-row replacement. They do not prove the Rust standard library or native loan/resource lifecycle correct. |
| `VersionVector/Bounds.lean` | hand | Total first-excess traversal, exact witness prefix and station minimality, bounded successor, selector observations, and denotational no-excess equivalence; guarded source-generated proofs. |
| `VersionVector/Proofs.lean` | hand | Exact generated lookup and replacement refinement, iterator exhaustion, generated merge refinement, and exact generated meet and difference folds, with exact build-enforced axiom footprints for all twenty-two public theorem declarations. Pure fold canonicality and pointwise-maximum laws live in `Semantics.lean`. |
| `VersionVector/Denotation.lean` | hand | The denotational layer: a domain wrapper over neutral canonical-entry extensionality and the zero-defaulting pointwise causal order; pointwise-minimum denotation for the generated meet; one pointwise invariant for the generated difference step and its exact owed-set fold; station-residual denotation; direct transport of the `MinervaOrder.Repair` residual, repayment, and zero laws over generated results with the generated merge as the join; owed-span reconstruction; and enforced axiom-footprint guards for every public theorem and the public order definition. |
| `VersionVector/LatticeLaws.lean` | hand | The pointwise order is a partial order on canonical vectors; generated merge and meet return its canonical least upper and greatest lower bounds, with exact domination characterizations, both semilattice law families, absorption, and both distributive laws. Raw extracted vectors receive no global order instance; every equality theorem carries the canonical-storage premises it needs. |
| `VersionVector/WireRows.lean` | hand | Exact row decoding, canonical byte functionality through the shared fixed-width word laws, ordered map insertion, generated loop soundness, and enforced axiom guards for every public theorem. |
| `VersionVector/WireProofs.lean` | hand | Exact selector observation, generated prefix-acceptance membership in a functional canonical representation, accepted-prefix uniqueness, and enforced axiom guards for every public theorem. |
| `VersionVector/EncoderProofs.lean` | hand | Checked encoder planning, exact successful header and row emission through the shared byte-vector append law, canonical-representation membership, and enforced axiom guards for every public theorem. |
| `VersionVector/Preservation.lean` | hand | Complete encoder-invariant establishment and preservation for the generated primitive constructor kernel, merge, meet, and difference, with support-bound representability inheritance and axiom-footprint guards. |
| `VersionVector/Reachability.lean` | hand | The closed `ProductionReachable` provenance relation, schedule models for the generic `restrict` and `try_glue` loops built from exact generated steps, the first-disagreement glue contract, and the codec round trip over provenance, with enforced axiom guards for every public theorem. |
| `VersionVector/Inheritance.lean` | hand | Either-input meet capacity inheritance and finite-roster restriction support, capacity, admissibility, and codec round trips. Roster capacity is indexed by distinct keys, so duplicate schedule entries do not enlarge the bound. |
| `VersionVector/ClientBoundary.lean` | hand | The mechanized client model: `SessionReachable` quantifies over every finite interaction sequence with the exported surface, at arbitrary decode bytes and arbitrary yield sequences. Every held vector carries production provenance, satisfies the encoder invariant, and round-trips under the wire bound. Safe Rust clients enter only through the named encapsulation premise. |
| `VersionVector/CausalLabels.lean` | hand | Nonzero collision-free producer rosters, generated construction of every bounded cross frontier, canonical-storage and constructor-reachability evidence, enumeration-independent exact roster reads, the representation bridge to the pure common-probe lower bound, and enforced axiom guards for every public theorem. |
| `VersionVector.lean` | hand | Stable aggregate import for the extracted `VersionVector` proofs. |
| `Producer/Types.lean`, `Producer/Funs.lean` | generated | The source-derived owned-clock Producer constructor, observe, and produce graph. Shared HLC and VersionVector declarations are checked byte-for-byte and imported from their canonical modules. Regenerate with `extract.sh`; do not edit. |
| `Producer/TypesExternal.lean`, `Producer/FunsExternal.lean` | hand | Opaque Clock and error carriers plus the four exact Clock calls exposed by the checked view. These declarations are an explicit conformance boundary, not an atomic implementation model. |
| `Producer/Atomic.lean` | hand | The kernel-owned normal-return relation for the recognized load, fold, metrics, strong-CAS, retry, and backoff loop. Attempts, traces, minting, and receipt advancement carry explicit pre- and post-state indices; a finite trace exposes its committed final position. First-attempt success remains explicit, and enforced guards for every public theorem exclude opaque Clock axioms from this layer. |
| `Producer/Proofs.lean` | hand | Generated-source structural theorems for clock ownership, dependency snapshots, and exact receipt merges, plus separate typed mint and receipt transfers from the least Clock conformance each operation requires. Footprint guards keep the minting and receipt capabilities disjoint. |
| `Producer/Frontier.lean` | hand | Conditional composition of generated Producer contacts, state-indexed atomic transitions, and one exact `Hlc.FrontierFamily.JointRun`. Receipt endpoint alignment, opaque Clock conformance, event stamp positions, and final denotational stamp agreement remain explicit premises; enforced guards for every public theorem pin their transitive capability union. |
| `Producer/Exclusive.lean` | hand | The R-181 atomic-window layer: windowed runs with one environment primary-word write window per attempt over a diagnostic-quiet carrier; strict-rank no-ABA certification; bounded-interference absorption into a dominating sampled reading; the universal exclusive first-attempt theorem with ABA and reachable-retry countermodels; per-occurrence exclusive conformance bridges; and the derived frontier composition that constructs `BranchExecution` without alignment premises. Enforced guards for every public theorem keep receipt and mint bridges disjoint. |
| `Producer/Calculus.lean` | hand | The R-182 premise calculus over the exclusive bridges: content accounting that proves the mint bridge equivalent to its packed return link and the receive bridge constructible as derived routing; position-only snapshot transport licensing the R-181 bridge families; the kernel refutation of a reading-quantified mint capability against any successful return, beside the derivable receive twin; and stamp-position uniqueness. It admits no assumption and discharges no bridge. |
| `Producer.lean` | hand | Stable aggregate import for the extracted Producer proofs. |
| `DotFun/Types.lean`, `DotFun/Funs.lean` | generated | The generic call graph rooted at a private wrapper that delegates to the shipped `DotFun::insert`. Its independently emitted `Borrow` trait is byte-checked and normalized to `VersionVector.Types`. Regenerate with `extract.sh`; do not edit. |
| `DotFun/TypesExternal.lean`, `DotFun/FunsExternal.lean` | hand | Reuse of the NonZero and BTreeMap carriers, plus executable borrowed-lookup and insertion contracts. They do not prove `core` or `alloc` correct. |
| `DotFun/Proofs.lean` | hand | Exact generic insertion/refusal policy and axiom-footprint guards for the generated source touchpoint. |
| `DotFun.lean` | hand | Stable aggregate import for the extracted `DotFun` proofs. |
| `Scholia/Types.lean`, `Scholia/Funs.lean` | generated | The owned call graph rooted at the shipped borrowing `Scholia::anchor_dots` read. Shared Station declarations are checked byte-for-byte and imported from their canonical module. Regenerate with `extract.sh`; do not edit. |
| `Scholia/TypesExternal.lean`, `Scholia/FunsExternal.lean` | hand | Import the shared owned-array iterator model and provide Scholia's map-value iterator and reached conversion adapters. They do not establish native Rust `core`/`alloc` iterator or destructor/resource-lifecycle conformance. |
| `Scholia/Proofs.lean` | hand | Exact canonical anchor-set equality, derived membership, fixed-boundary and zero-counter omission, duplicate collapse, receiver preservation, the semantic twice-mark cardinality bound, and enforced axiom guards for every public theorem. |
| `Scholia.lean` | hand | Stable aggregate import for the extracted Scholia proof; all five public theorem declarations in the handwritten proof module have exact build-enforced axiom footprints. |
| `Dot/Types.lean`, `Dot/Funs.lean` | generated | The call graph composing shipped `Dot::from_parts` with shipped surrender to `RawDot`. Regenerate with `extract.sh`; do not edit. |
| `Dot/TypesExternal.lean`, `Dot/FunsExternal.lean` | hand | Reuse of the shared NonZeroU64 subtype model in the Cargo-selected `minerva` namespace. They do not prove Rust `core` correct. |
| `Dot/Proofs.lean` | hand | Exact zero-refusal and nonzero round-trip policy with axiom-footprint guards. |
| `Dot.lean` | hand | Stable aggregate import for the extracted `Dot` proofs. |
| `Influence/Types.lean`, `Influence/Funs.lean` | generated | The extracted influence relation over a fixed sixty-four-row array: identity, composition, completeness, the temporal product, the horizon, the masked relation, the word relation, the reach set of a station set, the static union of a declared set, and the strong-connectivity test, selected through nine private roots. No external model enters. Regenerate with `extract.sh`; do not edit. |
| `Influence/Proofs.lean` | hand | Well-formed relations denote reflexive graphs on `Fin n`; the generated composition denotes relation composition, the product the temporal product, the completeness check completeness, the horizon the least complete prefix, and the word the word relation; the bridge to `MinervaOrder.TemporalExchange` makes the horizon the exact agreement time for every join-semilattice with a strict pair. Uses the shared bit-row scalars and arrays and owns the influence fold specification. Enforced axiom guards for every public theorem. |
| `Influence/Declared.lean` | hand | The generated reach set denotes the image of the denoted graph, the generated static union denotes the union of a declared set with every self-loop, and the generated strong-connectivity test decides strong connectivity of the denoted graph; the bridge to `MinervaOrder.DeclaredSet` makes the decision on the union exactly primitivity of the set and the decision on every member exactly the uniform-horizon condition. Reuses the shared specifications from `Influence/Proofs.lean`. Enforced axiom guards for every public theorem. |
| `Influence/Exchange.lean` | hand | The same statements at canonical vectors under the generated `merge`: the shipped horizon is the exact worst-case agreement time of anti-entropy over the shipped merge for the declared sequence, and the shipped decisions on a declared set say exactly whether some schedule over the set agrees and whether every word does within one bound. |
| `Influence/Spine.lean` | hand | The generated `post` walker over a declared list is bisimilar to the semantic reach-set system of `MinervaOrder.Spine` under the station-set encoding, so paths, reachability, and every Hennessy–Milner formula transport; the generated `product` decides path existence reading the declared rounds; the shipped `horizon` of any declared word is a lower bound on the switching horizon when every member passes the shipped strong-connectivity decision. Theorem-only bridge: a `lean-theorem` touchpoint of the declared-set claim since review 1644, no new contact. Enforced axiom guards for every public theorem. |
| `Influence.lean` | hand | Stable aggregate import for the influence proofs. |
| `../Issy/Issy/Bisimulation/{Types,Funs}.lean` | generated | The negative certificate checker and packed relation constructors from the shipped Issy crate. Compare with `extract.sh --spoiler`. |
| `../Issy/Issy/Bisimulation/Writer/{Types,Funs}.lean` | generated | Or's planner, writer, query binding and evaluator, linked against Issy with rustup's `nightly-2026-06-01`. Compare with `extract.sh --spoiler`. |
| `../Issy/Issy/Bisimulation/Writer/FunsExternal.lean` | hand | Set-bit models for `u64::count_ones` and `u64::trailing_zeros`, plus the shared `OptionModel` for `ok_or`. Replay pins the generated template hash. |
| `../Issy/Issy/Bisimulation/Native.lean` | hand | Totality and acceptance soundness for the generated checker, with an axiom-footprint guard for each public theorem. |
| `FixedBitRows.lean` | hand | Shared Aeneas word and array specifications for fixed-width relation rows. |
| `Kripke/Types.lean`, `Kripke/Funs.lean` | generated | The bounded breadth-first explorer, Petri token/dense kernels, concrete permit-cycle callbacks, the lock-program model of `minerva/src/deadlock.rs`, the mixed mutex/join model of `minerva/src/deadlock/join.rs`, and generic view admission/occurrence-word interpretation selected in one invocation. Roots include the generic explorer, actual `check_cycle`, four lock-only roots, mixed constructor/check roots, the mixed resource-order checker, and actual `ClosedView::new`/`interpret_word`. Regenerate with `extract.sh`; do not edit. |
| `Kripke/TypesExternal.lean`, `Kripke/FunsExternal.lean` | hand | The opaque reservation error, list models of `try_reserve`, `try_reserve_exact`, and `swap_remove`, and shared executable `OptionModel.ok_or`/`ArrayIntoIterModel` imports for admission. |
| `Kripke/Semantics.lean` | hand | The enumerated system an instance presents, the totality and equality premises, trace certificates, and the closed-table reachability argument. |
| `Kripke/Search.lean` | hand | One lemma per generated operation and loop: frames, retention, trace extraction, row expansion and settlement, the root and row sweeps, and the search verdict. |
| `Kripke/Proofs.lean` | hand | Totality, complete closed-table witnesses, complete-run soundness, terminal acceptance, violation-trace and stuck-trace soundness, and their spine readings, for the search and extraction root. Seventy-four guards across Semantics, Search, and Proofs. |
| `Kripke/Exact.lean` | hand | Root and labelled-step adequacy indexed by the actual callback/model instance; complete-run and concrete-trace transfer with separate invariant interpretation; `Designated` transfer of terminal acceptance and stuck traces under an exact final designation. |
| `Kripke/Generator.lean` | hand | Finite enabled/disabled choice rows, addressable exhaustion, full equality, callback binding, and the shared exact table-checker enumerator. Authored at the extracted interface, not a translated Rust generator. |
| `Kripke/Certificate.lean` | hand | Independent single-root safety from accepted graph evidence and invariant rechecking. No exporter, parser, or work-budgeted verifier is asserted. |
| `Kripke/Examples.lean` | hand | Declarative-rule adequacy, refusal of omitted roots/transitions, first-end semantics, duplicate and disabled choices, full ledger equality, and graph acceptance without invariant safety. |
| `Kripke/Completion.lean` | hand | Read prefixes and certified end markers form admissible completions under intended-step agreement and persistent valuations. Complete runs supply closed cones and forcing equivalence. Eleven theorem guards and one finite-instance guard. |
| `Kripke/CompletionExamples.lean` | hand | Duplicate identities, disabled slots, first-end semantics, omitted futures, closed cycles, and rooted tables. Fourteen theorem guards. |
| `Kripke/Locks.lean` | hand | The generated lock-program model: exact state equality, callback totality, the root, one step per thread slot, finality, the held-set scan (`scan_along`), `Programs::new` (`new_spec`), and the order check (`check_order_spec`). Fifty-one theorem guards. `Minerva.Verification.KripkeLocks` reads these facts against `Locks.system` under claim `KRIPKE-LOCK-PROGRAM-GENERATED-MODEL`. |
| `Kripke/LocksDiagnosis.lean` | hand | The generated `diagnose`: it answers on every state; a returned cycle is a closed chain of wait edges and a returned leak names a finished holder (`diagnose_spec`); on a stalled state where every unfinished thread waits for a thread of the program set, it returns a diagnosis. Eleven theorem guards. |
| `Kripke/Join.lean` | hand | Generated mixed-script callbacks: exact three-field equality, runtime state validation, root/row exhaustion, atomic mutex/join updates, invariant preservation, final designation and unconditional callback totality. Forty exact theorem guards. |
| `Kripke/JoinAdmission.lean` | hand | Generated constructor and scans: unchanged accepted inputs, bounds and release ownership, exact first/least leak metadata, global consuming-occurrence uniqueness, first duplicate sites and refusal precedence. Eighteen exact theorem guards. |
| `Kripke/JoinOrder.lean` | hand | Actual mixed resource-order checker: total normal return, exact acceptance, dimension and recorded-policy precedence, first failed request and least failed held mutex. Nine exact theorem guards. |
| `Minerva.Verification.KripkeQuiver` | implementation correspondence | Actual generated word admission and rechecking retain the receiver value, source, full occurrence word and ordered callback actions, including parallel occurrences and cycles. Eleven exact guards cover success-only loop induction, admission, prefix reads, callback evidence, composition and dependent proof attachment; seven further guards cover concrete identities, parallel words, cycles and refusals. Fourteen conditional identity/guard theorem guards separate supplied native targeting from owner equality and compose the generated recheck core with a guarded wrapper specification; ten further guards cover model identities, scoped targets and poisoned core outcomes. Two collection theorem guards reconstruct the original observed array from the ordered actions and establish exact length; three further guards check empty/repeated words and first-unobserved refusal. Seventeen additional theorem guards establish numeric matching, observed row soundness, a default-inequality bridge, bounded first ends, constructor retention, derived row openness, exact enabled-slot coverage, enumerated terminality and admission-proof erasure; eight further guards check actual matching, equal-label construction and coverage, a step after end, an unlawful inequality model and zero-budget refusal. Actual constructor success supplies openness and complete enabled-step coverage for its supplied numeric rows; root admission, global state coverage and native execution remain separate. All four example leaves are built outside the public umbrella. |
| `Kripke.lean` | hand | Aggregate import for the explorer proof. |
| `Petri/Types.lean`, `Petri/Funs.lean` | generated facades | Import the canonical Kripke output without duplicate or renamed definitions. `extract.sh` checks both facades. |
| `Petri/Tokens.lean`, `Petri/Firing.lean`, `Petri/Dense.lean` | hand | Twenty-two guarded scalar/dense kernel theorems and conditional ordinary/coupled firing correspondence. |
| `Petri/Cycle.lean` | hand | The actual compiled cycle's callback totality, full-state equality, root/row exhaustion, invariant meaning, `NoTerminal` refusal, injective reachable-state decoding, constructed resource certificate, and concrete-root verdict transport, including the absence of reachable terminal markings on a complete run, in enumerated and net terms, and of stuck results. Twenty-four theorem guards and one certificate guard. |
| `Petri/Execution.lean`, `Petri/ExecutionHybrid.lean` | hand | Complete generated pure replacement caller under explicit shape premises, exact returned-state relation and reuse, and conditional action evidence indexed by the actual returned target. Twelve exact axiom guards including the reusable dense-preparation theorem. |
| `Petri/AffineExecution.lean` | hand | Complete generated affine caller, sealed checked replacement, refusal/cancellation frame, shape/content preservation, actual-target dependent acceptance with derived physical premises, and two-call raw duration correspondence. Fourteen exact guards; fixed token interpretation and erased numeric invariants remain explicit. |
| `Petri/AffineSupport.lean` | hand | Outcome-indexed records retaining actual generated calls, retired content, returned owners and one fixed token interpretation. Supported contact returns compose physical paths; interruption retains the committed prefix. The generated contact selector is admitted, successful continuation reaches one, and its only interruption is cancellation. Seventeen exact guards; no source-language bind, general world interpretation or native adequacy claim. |
| `Petri/AffineHistory.lean` | hand | Finite histories indexed by actual supported source and target owners, exact append/split inverses and reassociation, and completed or interrupted execution records preserving the typed stop and its returned owner. Physical paths retain every committed action/delay label. Eleven exact guards; commit counts are not firing budgets or driver work bounds. |
| `Petri/AffineResult.lean` | hand | Reversible mapping of generated affine returns into the existing mutable-state result carrier, retaining typed stops and preserving outer failure/divergence. Eight exact guards. |
| `Petri/AffineContact.lean` | hand | The committed-first contact caller projected to finite execution records while retaining its dependent selector. Exact generated selection/call and state-chain equations, intermediate-owner split, two represented attempts, and return/cancellation path contracts. Nine exact guards; no separately extracted driver or machine-work bound. |
| `Petri/AffineCaller.lean` | hand | Actual extracted bounded Rust caller, including first stops, zero-duration selection refusal at contact, and the dependent second call. Indexed witnesses retain internal owners and exact returned records. Ten guards cover totality, return correspondence, physical paths, and one or two represented affine calls. |
| `Petri/Fusion.lean` | hand | Typed generated dispatcher, exact owner/outcome classification, preserved state shape/content, refusal frame and firing accounting. Eight guards. |
| `Petri/FusionModel.lean` | hand | Generated fixed-table/net correspondence, initial post-allocation state, shared resource preservation and exact sacrum physical steps. Eight guards. |
| `Petri/FusionHistory.lean` | hand | Actual returned-owner witnesses and finite histories retaining all records, committed physical paths, component views and firing accounting. Nine guards. |
| `Petri.lean` | hand | Aggregate import for the Petri kernel and concrete application proofs. |
| `Helly/Types.lean`, `Helly/Funs.lean` | generated | The production generic assignment checker selected through a wiring-only root including actual `helly/src/assignment.rs`, with the scalar entry point. No external model is generated. Regenerate with `extract-helly.sh`; do not edit. |
| `Helly.lean` | aggregate | Generator-owned aggregate importing only `Helly.Funs`; included in the default Lake targets. Mathematics and correspondence remain in their owning `Minerva` modules. |
| `../Minerva/Minerva/Order/PartialAssignment.lean` | hand | Indexed partial-assignment compatibility, exact supported joint extensions, least/unique extension and the 2-Helly law, independent of generated code; nine exact guards. |
| `../Minerva/Minerva/Verification/Helly/Checker.lean`, `Array.lean`, `Dot.lean` | hand | Actual generated scan/caller soundness with exact subject retention, joint-extension agreement, positional conflict obstruction and zero-allowance exhaustion; explicit successful total equality-method laws and scalar, array-byte and canonical Dot specializations. Six/three/two exact guards. The native equality relation must remain lawful and stable during the borrow; the allowance bounds pair inspections, not equality-method cost. Consumer admission and effects retain their own contracts. |
| `Intuit/Types.lean`, `Intuit/Funs.lean` | generated | One hundred and eight roots for shipped row, frame, model, formula, query, reachability, presentation, completion, completion-query, and frontier-query construction, evaluation, refutation, cone checking, frontier witness checking, layout, candidate materialization, classical CNF layout/encoding, RUP admission/checking, frontier negation coordination, mapped-cover admission, covered-negation checking, dense certificate layout admission, bounded signature/assignment selection and layout/index getters, atomic/signature/assignment coordinate reads, and bounded signature decoding with all decoded-view getters, and complete certificate-table admission with all admitted-handle getters, and local-law validation with both local-receipt getters, ranked exclusion validation with both receipt getters, and assignment reconstruction with all row-view getters, and world-profile encoding, full dense case validation, claim mapping, all conclusion getters, and dense saturation with its layout, exclusion, count and work getters, and boundary formula sizing, writing, certification, and getters (nine roots; completed correspondence in the owning [BoundaryFormula family](../Minerva/Minerva/Verification/Intuit/BoundaryFormula/README.md), conditional on translation and native Rust borrow adequacy), plus complete-case production and its coverage/counterassignment getters (nine roots), and symbolic weighted-certificate checking, phase-scoped querying and all retained-artifact/answer getters (nineteen roots; constructor/query correspondence in the owning [SymbolicForcing family](../Minerva/Minerva/Verification/Intuit/SymbolicForcing/README.md)). The existing judgement-query getter is also captured for canonical reuse by the native Intuitif adapter. Six roots add static pointed-map classification transport and its retained-artifact accessors; correspondence belongs to [ClassificationTransport](../Minerva/Minerva/Verification/Intuit/ClassificationTransport/README.md). Regenerate with `extract-intuit.sh`; no external models or patches. |
| `Belle/NamedFormula/` | generated | Actual public Belle named-formula interpretation, three kernel rules, scoped constructors and erasure from two checked source captures sharing one carrier family; complete outcomes and returned storage, ten checked Intuit equalities, explicit Issy representation/roundtrip laws, and separate foreign-operation inventories. Regenerate with `extract-belle-named-formula.sh`; do not edit. |
| `Intuitif/`, `Intuitif.lean` | generated | Bounded catalog admission, consuming one-probe search steps, and actual-observation continuation over the shared owned runtime. Checked Intuit source and body reuse retains the existing nominal providers; `Shared.lean` records 136 guarded definitional agreements. Regenerate with `extract-intuitif.sh`; do not edit. |
| `Intuit/Cnf/` | hand | Generated bounded CNF dimensions, admission, writes, returned prefixes, atomic refusal, typed program correspondence, extension/projection, and table shape. |
| `Intuit/Frontier/Cnf.lean` | hand | Returned CNF base and original-atom assumptions agree with the exact frontier query. Sixty guards across these new encoder modules. |
| `Intuit/Frontier/Rup.lean` | hand | Exact pending baselines, semantic RUP refutations, and universal-negation composition tied to the generated encoder return. Four guards; universal source enumeration remains separate. |
| `Intuit/Rup/` | hand | Generated admission and public-return contracts, contextual soundness, strict replay conformance, all-return scratch frames, independent sufficient-work bounds, and a reachable public acceptance family. 111 exact guards across 27 modules. |
| `Intuit/Frontier/RuntimeRup.lean` | hand | The actual generated RUP return refutes one exact pending source through its retained encoding and full-vocabulary assumption slice. Three guards; no universal coverage is inferred. |
| `Intuit/Frontier/Negation/` | hand | Exact source profiles and selected evidence, actual source checking and ordered traversal, complete universal obligations or a sealed witness, public-return subject binding, bounded work, all-return scratch frames, and exact preflight preservation. Independent evidence and a uniform per-source reserve prove whole-query acceptance; a constructed pending `Bottom` case witnesses public universal success. 36 exact guards across thirteen modules. |
| `Intuit/Frontier/Cover.lean`, `RuntimeCover.lean`, `CoverExamples.lean` | hand | Checked representative eligibility and complete coverage under positive-assumption inclusion, exact finite reference admission, universal-obligation equivalence, and transfer from actual generated RUP returns. Persistence proves that a pending root covers all reachable pending sources. Valid strict-reduction and rejection controls distinguish logical refutation transfer from strict hint replay. 22 guards; the finite reference search has no runtime-work or cache claim. |
| `Intuit/Memory.lean` | hand | Bounded slice and matrix reads/writes, interval preservation and composition, checked products, and exact owned work decrement. |
| `Intuit/Validation.lean` | hand | Charged scans with exact work and structural-rejection predicates. |
| `Intuit/Formula.lean` | hand | Exact constructor acceptance and raw-node decoding into typed earlier-operand programs. |
| `Intuit/Frame.lean` | hand | Exact frame constructor acceptance and semantic preorder adapter. |
| `Intuit/Model.lean` | hand | Exact model constructor acceptance over a validated frame and persistent valuation adapter. |
| `Intuit/Rows.lean` | hand | Exact structural acceptance and finite row decoding, including raw-slot membership. |
| `Intuit/Query.lean` | hand | Checked subject binding with exact identity and scratch dimensions. |
| `Intuit/Implication.lean` | hand | Total generated implication scan, exact work/refusal, and forcing correspondence under correct operand rows. |
| `Intuit/Classification.lean` | hand | Total generated root classification, exact work/refusal, and formula/negation meanings under a correct root row. |
| `Intuit/Row.lean` | hand | Generated cell and row correspondence, exact work, and preservation outside the row on success and refusal. |
| `Intuit/Table.lean` | hand | Generated table execution agrees with the typed semantic program, with exact work and scratch suffix preservation. |
| `Intuit/Evaluation.lean` | hand | Total public evaluation over validated inputs, exact acceptance and consumed work, subject-bound forcing classification, and scratch suffix preservation. |
| `Intuit/Completion.lean` | hand | Generated judgement transfer over admissible completions, retaining the subject and storage guarantees. |
| `Intuit/Reachability.lean` | hand | Total generated cone scanning with exact work, dimensions, and selected-world identity. |
| `Intuit/Reachability/Closure.lean`, `Intuit/Reachability/Seed.lean`, `Intuit/Reachability/Initialization.lean` | hand | Generated clearing, seeding, and in-place closure with exact work and storage preservation. |
| `Intuit/Reachability/Construction.lean` | hand | Total public construction, exact acceptance, returned prefix and frame validity, finite presentation, and generated cone agreement. |
| `Intuit/Presentation.lean` | hand | Generated persistent valuation construction retains the exact recorded rows and reachability. |
| `Intuit/CompletionQuery.lean` | hand | Total generated query construction, exact acceptance, and retained observation/candidate binding. Six axiom guards. |
| `Intuit/Countercompletion.lean` | hand | Admissibility indexed by the retained completion, with its actual embedding and positional vocabulary. Seven axiom guards. |
| `Intuit/Countercompletion/Embedding.lean`, `Atoms.lean`, `Membership.lean`, `Recorded.lean`, `Closed.lean`, `Worlds.lean` | hand | Total generated validation with exact remaining work, including full membership scans, duplicate and disabled slots, and conditional closed-row checks. |
| `Intuit/Countercompletion/Semantic.lean`, `Construction.lean` | hand | Raw checks are equivalent to semantic admissibility; total generated construction accepts exactly valid retained inputs with sufficient limits and work. |
| `Intuit/Countercompletion/Examples.lean` | hand | Exact and short budgets, duplicate costs, open/closed immediate rows, error precedence, invalid embeddings, and substituted-return rejection. |
| `Intuit/Refutation.lean` | hand | Whole generated refutation correspondence and universal refutation composed from actual completion construction and query binding, with exact subject, claim, work, and returned scratch. Nineteen axiom guards. |
| `Intuit/RefutationExamples.lean` | hand | Claim polarity, nonidentity mapping, rejected query inputs, scratch refusal, work limits, and subject identity controls. Thirteen axiom guards and a negative elaboration control. |
| `Intuit/Frontier.lean` | hand | Classical frontier constraints over retained generated tables, universal-negation equivalence, the semantic `worlds + 1` countercompletion bound, and actual query-construction binding. Six axiom guards. The executable witness bridge is in `Frontier/`. |
| `Intuit/FrontierExamples.lean` | hand | Fixed atoms, pending profiles, terminal cycles, and two negative elaboration controls rejecting substituted subjects. Seven axiom guards. |
| `Intuit/Frontier/Query.lean` | hand | Exact observation, formula, root, and model binding for generated frontier-query construction. Three axiom guards. |
| `Intuit/Frontier/Scan.lean` | hand | Total atom and sealed-cone scans with exact cost and predicates, including all positional atoms and closed cycles. Six axiom guards. |
| `Intuit/Frontier/Classical.lean` | hand | Generated singleton evaluation, terminal classical correspondence, exact work for both truth values, and scratch preservation. Fourteen axiom guards. |
| `Intuit/Frontier/Capacity.lean` | hand | Exact generated preflight and singleton capacity derived from the validated observed subject. Three axiom guards. |
| `Intuit/Frontier/Profile.lean` | hand | Pending/sealed profile composition with exact success, rejection, and work refusal. Five axiom guards. |
| `Intuit/Frontier/Check.lean` | hand | Whole generated witness checking, exact acceptance and retained fields, total resource behavior, and scratch-content independence. Eight axiom guards. |
| `Intuit/Frontier/Soundness.lean` | hand | Universal-negation refutation from actual query construction and checking, with exact subject, work, scratch, and a semantic small countercompletion. Five axiom guards. |
| `Intuit/Frontier/Examples.lean` | hand | Retained profile, insufficient capacity, and six negative controls rejecting substituted subjects and evidence. Two axiom guards. |
| `Intuit/Frontier/Materialize/Subject.lean`, `Layout.lean`, `Admission.lean` | hand | Actual witness-check input bounds, exact machine layout/work representability, and all output/storage admission. |
| `Intuit/Frontier/Materialize/Copy.lean`, `Prefixes.lean`, `Entries.lean`, `Writes.lean`, `Rows.lean` | hand | Actual generated writes, exact prefixes and preserved tails, and structural validity of returned rows. |
| `Intuit/Frontier/Materialize/Construction.lean`, `Content.lean` | hand | Total generated materialization, exact acceptance and borrowed return, unchanged outputs on refusal, known values, sink profile, and identity embedding. |
| `Intuit/Frontier/Materialize/Soundness.lean`, `Examples.lean` | hand | Composition with actual successful validators and refutation, atomic refusal, and seven rejected input/output substitutions. Materialization has 42 exact axiom guards overall. |
| `Intuit/Frontier/Map/` | hand | Generated dense fixed-point map admission: exact capacity, totality, complete coverage, exact work, useful acceptance, subject retention, and composition with actual contextual RUP returns. Nineteen exact guards, including concrete public acceptance and negative controls. |
| `Intuit/BoundaryCoverage.lean` | hand | Exact generated query subject for semantic coverage and executable Lean dense-table checking; six guards prove soundness and completeness for universal forcing/nonforcing under table admission. Certificate existence supplies no Rust producer. |
| `Intuit/Dense/` | hand | Eighty modules with 375 exact guards for generated bounded sizing, exact acceptance and work, refusal precedence, subject retention, raw implication/pending positions and ordinals, finite-space cardinalities, bounded word selection, public layout/index getters, safe coordinate reads, their semantic numbering, and arbitrary-signature DAG reconstruction with exact scratch prefixes and work refusal. Actual query construction, layout admission, and word selection compose with the generated reads and decoding. Structural certificate admission additionally proves totality, exact shape, positive ranks, bounded coordinates, combined row work, retained tables, and semantic row representation from actual constructor returns. Full signature inclusion is scalar bitwise containment, composed with actual word selection/index getters and successful decoder views. Local validity and witness predicates are characterized by actual successful decoder values, with source/target words bound to one layout. Local-law validation now returns an immutable receipt, with generated totality, exact acceptance/rejection/refusal cutoffs, retained decoded identity, exact work, and equivalence to semantic Local after actual decoding. Ranked exclusion validation proves generated totality, acceptance and rejection against the semantic checker, sufficient work, scratch preservation, and an immutable receipt retaining the exact admitted tables. All source, target, decode and local-law visits share one budget; valid exclusions omit every realizable profile. Assignment reconstruction proves totality, exact work and acceptance, scratch preservation, bounded getters, and arbitrary BoundaryAssignment.rows equality through actual query/layout/assignment constructor returns. Its generated entry point returns exactly the first input, table-cell, storage or work refusal. World-profile encoding proves exact complete coordinates, first-refusal precedence, shared work and world selection. Actual constructor returns compose through semantic numbering and complete profile decode round trips without locality or realizability assumptions. The full case checker proves every reason, exhaustive assignment coverage, shared work, exact preflight refusals, both scratch frames, sufficient-resource acceptance, and universal root soundness through the actual constructor chain. Its immutable receipt retains the exact exclusions and requested forced/nonforced claim. Serial producer-state refinement proves that the next rank fits the admitted signature count and represented tables pass the generated exclusion checker under sufficient resources; raw local absence characterizes realizability only after saturation. Generated saturation proves exact affordable initialization, complete available-witness search, stored implication ordinals, valid serial insertion, terminating repeated sweeps, first-refusal precedence, both buffer frames and sufficient shared work. Its borrowed receipt retains the exact layout and exclusion prefix, characterizes realizable local survivors, preserves empty nonlocal slots, and assigns distinct consecutive positive ranks. Actual query and layout construction discharge its semantic premises; saturation alone grants no boundary-completion or selected-root claim. A typed complete-table adapter connects its actual receipt to deterministic semantic case production, universal acceptance and bounded countercompletion. The exhaustive generated case producer now has total correspondence in the owning [DenseProduction family](../Minerva/Minerva/Verification/Intuit/DenseProduction/README.md): exact preflight priority and buffer frames, independent shared cost and acceptance, retained complete coverage reasons, and a finite compatible countercompletion from actual saturated construction. That family replaces the retired flat `Minerva.Verification.IntuitDenseProduction` proof path; Rust APIs and generated functions are unchanged. Native translation adequacy remains a separate premise. Raw words and structurally admitted rows grant no logical certificate validity or realizability. |
| `../Minerva/Minerva/Verification/Intuit/BoundaryFormula/` | hand | [Correspondence for all nine captured boundary roots](../Minerva/Minerva/Verification/Intuit/BoundaryFormula/README.md): valid presentations, nonempty valid formula DAGs and successful upstream query and source returns supply the premises for total subsequent writer and certifier outcomes; selected claims follow on certification success. The actual written prefix decodes to the exact boundary circuit, including every physical DAG node and implication, disabled edge pairs and present source slots in physical order. Ordered layout, capacity and reported-work refusals preserve all incoming storage; successful writes preserve its length and excess tail. The plain path requires neither dense assignment-count nor signature-count admission. Writer work is the native formula-writing work threshold, not an executed scan count. Certification retains typed assumption/CNF/RUP stage outcomes and scratch tails; success requires false supplied assumptions, reports exact assumption scan plus CNF encoding plus RUP admission and replay work, and yields the universal selected claim from sound exclusions without requiring completeness. Formula and conclusion retain subject, claim and present record count, not the source exclusion table. The seventeen leaves have exact maintained import and public named-value guard coverage; both example leaves stay outside public aggregates. Translation and native Rust borrow adequacy remain separate premises. |
| `../Minerva/Minerva/Verification/Intuit/SymbolicForcing/` | hand | [Correspondence for the captured symbolic constructor/query definitions](../Minerva/Minerva/Verification/Intuit/SymbolicForcing/README.md): total constructor outcomes for valid nonempty formulas and total query outcomes under the constructor's shape and presentation facts; construction succeeds iff independent `Ready` holds, including every evaluated finite intermediate fitting `usize`, even for candidates that do not win a minimum; exact shared work through `Contract.closedWork`; retained original demand menu and phase; and mathematical `Accepted`. Successful query answers retain artifact and coordinates with `atoms + 1` work. Forcing/nonforcing corollaries require the execution's `GlobalMenu` and `Uniform` laws and matching source membership and credit within the retained phase. Native translation and Rust borrow adequacy remain separate; no certificate producer or execution authority is supplied. |
| `../Minerva/Minerva/Verification/Intuitif/` | hand | [Bounded catalog, consuming search-step and actual-observation correspondence](../Minerva/Minerva/Verification/Intuitif/README.md). Twenty-four leaves have 597 exact public declaration guards recorded in the subject inventory. Public core exports retain captured returns, current construction and classification transported through complete canonical query equality. All example leaves build outside public and core imports. The native opt-in route retains an actual settled owner/origin/receipt package, separate Rust storage lifetimes, no current-query classification evaluator call during preparation, all reached-phase resource refusals, fresh current admission/checking, actual Replica effects and consuming recovery. Reservation accounting, local offered-catalog exhaustion and actual returned receipts have separate meanings. Translation and native execution adequacy remain explicit. |
| `Intuit.lean` | hand | Aggregate import. 982 exact guards cover the hand proofs. |
| `Envelope/Types.lean`, `Envelope/Funs.lean` | generated | The shipped signed envelope over two fixed sixty-four-row arrays: the empty envelope, the two arc admissions, the two arc queries, the union, the inhibited and retaining masks, the admission decision, its refusal, and the monotone test, selected through eleven private roots. No external model. Regenerate with `extract.sh`; do not edit. |
| `Ranked/Types.lean`, `Ranked/Funs.lean` | generated | Production selection and completion call graphs, including private expression evaluation. No external model. Expression evaluation, demand refresh, and completion readouts carry correspondence theorems; selection remains separate. |
| `Ranked/Nodes.lean`, `Ranked/Forest.lean` | hand | Exact numeric/Boolean nodes, in-place prefix scans from arbitrary scratch, and decoded-tree correspondence. Seven axiom guards. |
| `Ranked/Examples.lean`, `Ranked.lean` | hand | Generated-loop regressions and aggregate import. Three example axiom guards. |
| `Ranked/Demand.lean`, `Ranked/Completion.lean` | hand | Exact generated demand clamping, snapshot refresh with retained state fields, and complete coordinate comparison under explicit evaluation, root, and dimension premises. Five axiom guards. |
| `Ranked/CompletionExamples.lean` | hand | Arbitrary stale scratch, last-coordinate deficit, maximum-width clamping, above-demand seeds, and empty-domain completion. Six axiom guards. |
| `Envelope/Proofs.lean` | hand | A well-formed envelope denotes a signed graph on `Fin n`; the generated queries decide its arcs, the generated masks denote the inhibited heads and the retaining stations, the generated `admits` decides their disjointness, the generated `refusal` returns a negative cross arc into a retaining head exactly when the decision refuses, the generated `union` denotes the union, and the generated `is_monotone` decides the absence of negative arcs. Every loop is discharged by an invariant and a decreasing measure. Enforced axiom guards for every public theorem. |
| `Envelope/Admission.lean` | hand | The bridge to `MinervaOrder.SignedEnvelope`: acceptance by the shipped `admits` means every inflationary network on any positive heights inside the denoted envelope is fork-free from every seed under unit updates and reaches its least fixed point on every fair schedule; the decision is exact on active stations; a refusal is realized by the inhibited-station carrier, which forks; acceptance by `is_monotone` extends the guarantee to the jump discipline. Enforced axiom guards for every public theorem. |
| `Envelope.lean` | hand | Aggregate import for the signed-envelope proofs. |
| `Envelope/Execution.lean` | hand | Indexed generated-evaluation/representation/action certificates, finite-word composition, observed fair-trace transfer, and distinct unit/whole-target admission interfaces. Six axiom guards. |
| `Envelope/BoxEncoding.lean` | hand | Full-box construction through generated constructor histories with injective keys and explicit machine bounds. Canonical storage and exact coordinate representation. Four axiom guards. |
| `Envelope/CausalAdvance.lean` | hand | Actual causal gate mutation, fixed-family advancement histories, synthesized envelopes, encoded finite executions, and exact canonical least endpoints after a covering word. Ten axiom guards. Source selection policy and source liveness are excluded. |
| `Envelope/Certified.lean` | hand | raw and operational certificate interfaces at the generated admission decision, and a fixed-input version-vector merge instance under an explicit full-box representation contract. Derived diagonal containment; separate unit and jump guarantees. Eight enforced axiom guards. The merge instance inherits the existing collection-model boundary. |
| `Station/Types.lean`, `Station/Funs.lean` | generated | The owned station-local graphs for shipped absorption, insertion, run insertion, removal, merge, intersection, membership, floor, high water, and encoding, plus whole-`DotSet` construction, defaulting, cloning, point insertion, removal, pure and in-place merge, and intersection. Regenerate with `extract.sh`; do not edit. |
| `Station/TypesExternal.lean`, `Station/FunsExternal.lean` | hand | Reuse of the shared NonZero and collection carriers plus executable finite-set and finite-map observations. MIN uses the explicit positive scalar constructor; its value and the saturating-add body remain shared with EpochBasis. They do not prove Rust `core` or `alloc` collections correct. |
| `Station/Proofs.lean` | hand | Exact station and whole-set point insertion, removal, merge, and intersection; ordered canonical-map preservation, non-selected-row identity, empty-row omission, absorption termination, insertion exactness, floor monotonicity, canonical-row refinement, semantic accounting, with exact build-enforced axiom footprints for all forty public theorem declarations. Generic constructive support comes from `Minerva.Order`; complete function equality with the original represented support and `WholeCanonical` is checked separately by `Minerva.Verification.StationSupportCompatibility`. |
| `Station/Grades.lean` | hand | Exact generated-state/canonical-frame representation, grade invariance across representatives, and conditional transport of the semantic codec bound through generated whole-set merge. |
| `Station/Normalize.lean` | hand | Total canonical row and whole-frame construction for generated canonical states, existential bounded-output classification for generated merge, and enforced axiom guards for every public theorem. |
| `Station/Observations.lean` | hand | Exact generated `contains`, `floor`, and `high_water` observations over canonical ordered maps, with owned-receiver preservation, missing-station zero, contiguous-prefix floor, represented-maximum consequences, and enforced axiom guards for every public theorem. Map-backed encoder and decoder reverse completeness remain separate. |
| `Station/Restriction.lean` | hand | Exact finite-schedule restriction, canonicality, fiber denotation, duplicate- and order-independent roster semantics, support algebra, station floor and high-water projections, and enforced axiom guards for every public theorem. |
| `Station/Encoder.lean` | hand | Exact agreement between the generated allocation-free maximal-run preflight and allocating run emitter over positive ordered exception carriers within the executable collection bound, including guarded ordered/positive head-tail eliminators, checked-word overflow, and vector-capacity obligations. |
| `Station/EncoderRuns.lean` | hand | Exact generated maximal-run content, canonical separation, refinement to bounded proof-side runs, equality with the unique machine-word spelling of `canonicalRow`, and enforced axiom guards for every public theorem. |
| `Station/EncoderPlan.lean` | hand | Exact successful whole-map encoder preflight: checked station and run counts, saturating byte arithmetic, and the exception budget retain their mathematical totals under one admissibility boundary. Enforced guards pin every public theorem's axiom footprint. |
| `Station/EncoderBytes.lean` | hand | Exact canonical V1 byte spelling through the shared byte-vector append law for the generated run loop, station-map loop, and `DotSet::encode_v1`, including equality with semantic-frame bytes, its decoder-side raw frame, final length assertion, planned decode budget, and enforced axiom guards for every public theorem. |
| `Station/Extensionality.lean` | hand | Canonical-map extensionality: tagged denotations determine inhabited canonical station rows, canonical frames, canonical `StationDots` values, and canonical whole states; a canonical state refines exactly one frame and at most one canonical state refines a given frame. The total frame-to-state construction and reverse decoder completeness remain separate. |
| `../Minerva/Minerva/Verification/DotSetInplace.lean`, `DotSetInplaceExamples.lean` | hand | [Actual generated in-place merge correspondence](../Minerva/Minerva/Verification/dot-set-inplace-README.md): exact complete Result equality with pure merge, canonical normal support-union returns, five primitive Entry laws and nine guarded controls, with nineteen exact guards. Native collection, loan/resource, translation and source-to-binary adequacy remain independent. |
| `DotFun/Agreement/{Types,Funs}.lean` | generated | [Generic DotAgreement scan](../Minerva/Minerva/Verification/DotAgreementExtract.lean) from four production method roots. Regenerate with `extract-causal-merge.sh`. Both files are unedited output. `TypesExternal.lean` and `FunsExternal.lean` supply the shared carriers and [primitive contracts](../Minerva/Minerva/Verification/dot-fun-causal-merge-README.md#direct-agreement-capture). |
| `DotFun/DeliveryU8/Funs.lean`, `DotFun/DeliveryBool/Funs.lean` | generated | [Concrete Dotted delivery](../Minerva/Minerva/Verification/effect-transport-README.md) from the same snapshot as the payload. Each `Types.lean` and `FunsExternal.lean` is a hand-written binding to the existing owners. Regenerate with `extract-causal-merge.sh`. |
| `DotFun/CausalMerge/Types.lean`, `DotFun/CausalMerge/Funs.lean` | generated | Actual production pure/in-place DotFun methods, callbacks, loops and consuming u8 contacts. Separate `extract-causal-merge.sh` snapshots the exact Rust/workspace closure, appends only the proof-local harness to a readonly lib copy, admits the whole parsed LLBC artifact and checks canonical sharing. Twelve emitted types and 34 functions become four new types and 17 functions; existing carriers retain their owners. |
| `DotFun/CausalMerge/TypesExternal.lean`, `DotFun/CausalMerge/FunsExternal.lean` | hand | Existing carrier reuse plus executable retain with source-ordered callback state and mutable-value writeback, and lazy Entry insertion with exact backward reconstruction. The five recorded trait-linkage metadata erasures remain trusted translation repairs; native primitive realization is independent. |
| `../Minerva/Minerva/Verification/DotFunCausalMerge*.lean` | hand | [Actual payload merge correspondence](../Minerva/Minerva/Verification/dot-fun-causal-merge-README.md): generic Result equality under normal value-preserving Clone, unconditional-u8 Clone discharge, canonical normal outputs and every-dot payload laws, with 75 exact guards across four leaves. Thirty-three closed-admission controls refuse body/interface/generic/unrelated-metadata drift and malformed/duplicate capture data. DotMap, native realization, arbitrary Clone effects, panic rollback and runtime complexity remain separate. |
| `../Minerva/Minerva/Verification/DotSetNextDot.lean`, `DotSetNextDotExamples.lean` | hand | [Actual generated next-dot read](../Minerva/Minerva/Verification/dot-set-next-dot-README.md): normal capped increment, retained context and station, canonical support freshness below MAX, supported reissuance at MAX, shared primitive laws and nine edge controls; twenty exact guards. Native collection/NonZero, translation/binary, historical issuance and caller/exhaustion boundaries remain separate. |
| `Station.lean` | hand | Stable aggregate import for the extracted station proofs. |
| `Fifo/Types.lean`, `Fifo/Funs.lean` | generated | The concrete graphs for shipped `Fifo::deliverable`, `Fifo::stale`, and owned `Fifo::advance`, reaching `VersionVector::get`, `VersionVector::observe`, and `BTreeMap::insert`. Regenerate with `extract.sh`; do not edit. |
| `Fifo/TypesExternal.lean`, `Fifo/FunsExternal.lean` | hand | Reuse of the list-backed finite-map carrier plus executable ordered lookup and replacement. They do not prove `alloc::BTreeMap` correct. |
| `Fifo/Semantics.lean` | hand | FIFO aliases and wrapper laws over the neutral ordered sparse-entry mechanics in `OrderedEntries.lean`. Split reconstruction and pointwise maximum retain FIFO names, with exact axiom-footprint guards. |
| `Fifo/Proofs.lean` | hand | Exact checked regions and owned update equality over the full scalar domain, connected to the shared transition semantics through the FIFO collection model. |
| `Fifo.lean` | hand | Stable aggregate import for the extracted FIFO proofs. |
| `GuardedRelease/Semantics.lean` | hand | Finite proof-keyed buffers, exact release labels, sticky refusal with exact suffix accounting, and associative ordered transformer composition. |
| `GuardedRelease/Counterexample.lean` | hand | Complete two-point baseline-law countermodel showing that entry-time positive admission cannot authorize the second scalar prefix. |
| `GuardedRelease/Scan.lean` | hand | A lawful infinite-progress rule with a constant-dimensional exact prefix summary, dynamic chooser reconstruction, and complete progress-labeled release decoding. |
| `GuardedRelease.lean` | hand | Stable aggregate import for the theorem-only guarded-release semantics. |
| `Epoch/Types.lean`, `Epoch/Funs.lean` | generated | The thirteen-contact graph for durable address and snapshot rehydration, typed decoder assembly, scalar latching, generic public adoption through pending pruning, candidate-registry construction and removal, real `Epochs::adopt` witness minting, and owned stability construction, reporting, and membership narrowing. Regenerate with `extract.sh`; do not edit. |
| `Epoch/TypesExternal.lean`, `Epoch/FunsExternal.lean` | hand | Concrete frame carriers, shared NonZero behavior, finite-map operations, ordered set lookup, exact retained-deque construction and newest read, and source-ordered normal-return `Vec::retain`. Shared set and Option primitives come from `CollectionModel` and `OptionModel`. They do not prove Rust `core`, `alloc`, destructor behavior, or arbitrary `Epochs` or `Stability` state reachability. |
| `Epoch/Proofs.lean` | hand | Exact address, latch, pruning, candidate-registry construction, fresh winner provenance, and opaque-witness mint policies, with enforced axiom guards for every public theorem. |
| `Epoch/VersionVectorOrder.lean` | hand | Exact refinement of the independently generated `VersionVector::get` and `VersionVector::is_at_most` contacts to the shared sparse-map observations and zero-defaulting entry order. Only the upper ordered-map observation is required by the order decision; the checked left schedule may contain duplicate or unordered entries. |
| `Epoch/VersionVectorPreservation.lean` | hand | Exact refinement of independently generated merge and meet loops to the shared sparse maximum and minimum folds; merge preserves an ordered accumulator for arbitrary update schedules, while meet rebuilds strictly ordered entries from empty. |
| `Epoch/CollectionInvariant.lean` | hand | Shared predicate-preserving generated map lookup, insertion, and removal, plus exact ordered `u32` set insertion and membership preservation. |
| `Epoch/StabilityOrder.lean` | hand | Ordered retained-report boundary and preservation through the generated watermark and witnessed-watermark loops, including abandoned skips and `none` refusal. |
| `Epoch/StabilityMembership.lean` | hand | Source-stated membership coherence requiring every attested departure to belong to an abandoned member. |
| `Epoch/StabilityReachability.lean` | hand | Generated concrete-vector construction, attributed reports, and bare and attested abandonment establish or preserve ordered retained reports and attestation membership, keep all refusal states exact, and close both invariants over finite histories. A Rust property checks that the concrete extraction constructor agrees with the public generic constructor. |
| `Epoch/StabilityProvenance.lean` | hand | Fresh-latch composition exposing the complete confirmation join, witnessed ordered watermark, exact pointwise coverage, and selected winner; the reachable-state corollary derives report order from lifecycle provenance. |
| `Epoch/Registry.lean` | hand | Key/declaration agreement over the generated registry carrier, preservation through generated insertion, removal, and adoption folds, and finite-history closure, with enforced axiom guards for every public theorem. |
| `Epoch/Snapshot.lean` | hand | Exact permanent-roster and active-family preservation plus candidate-registry preservation through generated typed decoder assembly and configuration-checked snapshot installation, with enforced axiom guards for every public theorem. |
| `ArrayIntoIterModel.lean` | hand | Shared executable owned-array iteration model with a list-backed remaining-value carrier. It does not establish native Rust `core`/`alloc` iterator or destructor/resource-lifecycle conformance. |
| `OptionModel.lean` | hand | Optional clone, map, fallback, equality, shared observation, and short-circuiting; supplied payload operations retain their own effects. |
| `EpochBasis/Types.lean`, `EpochBasis/Funs.lean` | generated | Actual coverage, materialization cursor/fold, basis constructor, rename-map decoder and encoder, selected through private roots. Exact shared declarations import Station/VersionVector/Hlc. Regenerate with `extract-epoch-basis.sh`. |
| `EpochBasis/TypesExternal.lean`, `EpochBasis/FunsExternal.lean` | hand | Canonical Station collection models, optional operations, vector pop, nonzero construction/comparisons/saturation, and a concrete passive nonzero slot carrier. |
| `EpochBasis.lean` | hand | Aggregate importing coverage, cursor/fold, and constructor definitions and guarded proofs; included in the default Lake targets and anchored by the claim ledger. |
| `EpochBasis/Protocol.lean` | hand | Total protocol collection and exact station-tagged support for the actual generated insertion loop; two guards. |
| `EpochBasis/Coverage.lean` | hand | Total indexed coverage decisions, unconditional ownership preservation, accepted bounds, missing-delivery and excessive-counter diagnostics; five guards. |
| `EpochBasis/Proofs.lean` | hand | Exact full-seal clone, retained constructor inputs and derived opening, canonical-context totality, and certified return erasure; four guards. Full consignment validation and store materialization remain outside this contact. |
| `EpochBasis/RefoundMap.lean` | hand | Actual compacted lookup, branch precedence, bounded affine translation, exact Dot-key insertion, and algebraic image/return correspondence; eighteen guards, including the reusable exact Dot comparison bridge. Strict key order supplies complete lookup; fresh insertion retains prior pairs. Compacted laws separate images from the affine window. Total translation retains the queried live/ceiling premise. |
| `EpochBasis/Placement.lean` | hand | Exact deterministic head rank and total chain successor, including logical rollover and physical saturation; two guards. |
| `EpochBasis/ConsignmentCursor.lean` | hand | Exact production cursor transition, bounded totality, retained state, and emitted image/placement/filtering; five guards. |
| `EpochBasis/SlotFold.lean` | hand | Exact source loop and root over finite actual slot traces; bounded totality, canonical visible outputs, initialization, buffered/exhausted reads, and empty-root execution; nine guards. Tree validity and finite traversal remain premises. |
| `EpochBasis/ConsignmentSupport.lean` | hand | Exact visible-image support, finite support witnesses, permutation invariance, and cardinality bounds for support and incremental materialization; seven guards. Repeated or omitted images need no injectivity premise. |
| `EpochBasis/ConstructedConsignment.lean` | hand | Generated constructor/materializer composition, exact Result preservation, bounded total support, contains observation, permutation support and certificate erasure; five guards. |
| `EpochBasis/RefoundDecode.lean` | hand | Accepted wire maps carry canonical positive ceiling/live rows, affine bounds, identity safety, ordered compacted tables, checked source bounds and exact live-image coverage. Fifteen guards; decoder totality and canonical re-encoding remain separate. |
| `EpochBasis/RefoundDomain.lean` | hand | Finite stored survivor witnesses are equivalent to live-prefix images indexed by the same certified map. Seven guards connect the correspondence and its unique inverse to actual translation; no runtime inverse or occurrence recovery is claimed. |
| `EpochBasis/RefoundImages.lean` | hand | Five guarded laws connect actual station collection to exact stored lookup membership and the sorted live prefix. Total success and exact count require the live count to fit `Usize.max`; no byte or native correspondence is inferred. |
| `EpochBasis/RefoundEncode.lean` | hand | Ten guards cover the actual encoder definitions and five row laws: contiguous-prefix acceptance, exact old-counter byte emission, row lengths and total station emission under explicit capacity. The existing buffer is preserved; RefoundFrame supplies frame composition, while encoder/decoder correspondence remains unproved. |
| `EpochBasis/RefoundFrame.lean` | hand | Six guarded laws prove actual row counting, exact byte and live-count folds, the canonical ceiling partition, and total V1 frame emission with exact length under final capacity. Decoder inversion and native adequacy remain separate. |
| `EpochBasis/MapRangeModel.lean`, `EpochBasis/PairModel.lean`, `EpochBasis/SliceSortModel.lean` | hand | Valid-bound ordered map ranges, lexicographic pair comparisons, and functional sorting carrying an input-permutation certificate. Three guarded laws prove permutation and exact insertion-sort return for total comparators; native collection/sort correspondence remains assumed. |
| `EpochBasis/SlotBuffers.lean` | hand | Exact bounded child, fragment, and leaf buffering; 512-slot bound under eight-fragment/64-slot premises and an excessive-shift failure theorem; five guards. |
| `EpochBasis/SlotTraversal.lean` | hand | Finite structural arena interpretation, exact source reads and finite traces, and consignment composition under static bounds; six guards. Source-constructor proofs supply these premises; arbitrary mutations and authoritative walk agreement remain separate. |
| `EpochBasis/ChunksModel.lean` | model/proof | Positive-width borrowed chunk state, exact partial-tail partition, strict progress, and zero-width refusal; three guards. |
| `EpochBasis/ArenaAllocation.lean` | hand | Exact fresh/recycled node allocation, sentinel refusal, structural interpretation preservation, and actual empty construction; seven guards. These laws support full constructor composition. |
| `EpochBasis/ArenaRefresh.lean` | hand | Exact bounded leaf/internal aggregate refresh, whole-thread update semantics, metadata retention, and structural preservation; four guards. |
| `EpochBasis/ArenaConstruction.lean` | hand | Exact base collection and index insertion, complete fresh-leaf source iteration, and structural interpretation/preservation; five guards. Leaf and builder proofs compose these laws. |
| `EpochBasis/ArenaLeaves.lean` | hand | Complete generated leaf pass and chunk initialization; exact leaf-effect chain, preserved arena prefix, ordered slot semantics, consecutive live IDs, and exact count/work with explicit capacity; ten guards. |
| `EpochBasis/ArenaParents.lean` | hand | Complete borrowed parent-update loop, exact selected-parent writes, unchanged kinds/counters and metadata, and structural preservation; four guards. |
| `EpochBasis/ArenaBranches.lean` | hand | Complete internal-node source body, exact old/new node fields, and structural preservation/composition; three guards. |
| `EpochBasis/ArenaMeasures.lean` | hand | Recursive cached-count refinement, measured leaf forests and branches, exact ordered child reads/sums, and a measured source-step theorem; nine guards. |
| `EpochBasis/ArenaLevels.lean` | hand | Complete internal levels and outer-loop progress, ordered partitions, exact counts/work and global node budgets; thirteen guards. |
| `EpochBasis/ArenaBuilder.lean` | hand | Complete empty/nonempty source construction, measured root assignment, bounded arena and finite traversal; four guards. |
| `EpochBasis/FragmentMasks.lean` | hand | Positive bounded fragment masks, exact singleton/extension validity, aggregate visibility bounded by slots, and typed mask certificates; seven guards. |
| `EpochBasis/FragmentSequence.lean` | hand | Exact singleton and extension slots, visibility-bit and counter correspondence, expansion length, and exact visibility counts; nine guards. Valid masks count precisely the true flags in the expanded sequence, including repeated occurrences. |
| `EpochBasis/FragmentConstruction.lean` | hand | Actual owned-slot coalescer totality and exact original sequence, input-indexed certificates, mutable-last-slot writeback, and full measured arena/traversal composition; seventeen guards. Cached visibility equals the original input's true-flag count, including actual live-root field observation and an explicit empty NIL case. Identity injectivity remains separate. |
| `EpochBasis/SourceConsignment.lean` | hand | Actual from_slots/materialization equality, canonical image support, output-cardinality bounds, producer recovery and certificate erasure/success; twenty-six guards. Emitting occurrences quotient exactly to constructed support; decoded maps identify precisely repeated emitting source identities. Observations descend exactly when constant on equal images, and collisions obstruct full position recovery. Cached-root bounds retain the actual thread and NIL/live distinction. |
| `probes/consignment/iterator-clause.rs` | diagnostic | Minimal owned/borrowed iterator composition reproducing the pinned Charon associated-type lifting failure; independent native controls. Not an assurance gate. |
| `probe-kripke-model.py`, `probes/kripke-model/` | diagnostic | Six copied-source Permit, Petri and quiver roots with pinned tools, locked dependencies, artifact checks, and process-lifecycle regressions. Production module trees determine the copy sets. The concrete owned Permit, Petri and view-bound quiver word roots emit Lean. The borrowed-label Permit doctest, complete explorer fixture and arbitrary-path quiver interpretation remain unsupported; each passes only when it reproduces its pinned Aeneas errors. No assurance claim. |
| `extract-epoch-basis.sh`, `share-epoch-basis.py`, `test-share-epoch-basis.py` | hand | Pinned regeneration and exact declaration sharing, with controls for changed, missing, duplicate, and unexpected have-set declarations. All comparisons complete before either normalized output is written. |
| `Epoch.lean` | hand | Stable aggregate import for the extracted Epoch proofs; all forty-four public theorem declarations across the ten handwritten Epoch proof modules have exact build-enforced axiom footprints. |
| `Titania/Types.lean`, `Titania/Funs.lean`, `Titania/FunsExternal_Template.txt` | generated | Titania's current typed head, bounded consistency-proof, generator, and verifier graph, and the signature template of its external functions, the opaque `empty_digest`, `leaf_hash`, and `node_hash` included. Regenerate with `extract-titania.sh`; do not edit. |
| `Titania/TypesExternal.lean`, `Titania/FunsExternal.lean` | hand | Shared nonzero-word behavior, executable scalar and vector models, and opaque SHA-256 boundaries for the Titania graph. |
| `Titania/Intrinsics.lean`, `Titania/Proofs.lean` | hand | Exact scalar intrinsic models plus head and strict subproof refinement, successful bounded-proof construction, generator range refusal, global proof bound, proof-import refusals, invalid-size verification refusal, and the node and leaf hash premises `NodeHashRefinement` and `LeafHashRefinement` over the pinned generated graph. The verifier-loop refinement, the acceptance transfer to the kernel verifier, and collision extraction at generated acceptance are in `Minerva.Verification.Titania`, under claim `TITANIA-CONSISTENCY-GENERATED-MODEL`. |
| `Titania.lean` | hand | Stable aggregate import for the staged Titania generated-model boundary. |
| `ledger/archive.pin` | hand, checked | The first tab-separated field is the exact pre-cut Git revision. The other two fields are its original claim ledger and checkpoint blob IDs. The new ledger starts empty. Earlier evidence remains available with `git show <revision>:proofs/MinervaExtract/claims.json` and `git show <revision>:proofs/MinervaExtract/history.pin`. Run the old revision's sentry to recheck it. |
| `ledger/claims.json` | hand, checked | Clause-addressable correspondence ledger: claim scope, exclusions, logical and corroboration status, typed assumptions and evidence, anchored touchpoints, defeaters, and review history. Its structured checker is the ledger sentry (`minerva/tests/marcellus.rs`, module `ledger`): six typed verdicts, Drifted, Dangling, Stale, Unrenewed, Incoherent, and Overclaim, over recomputed digests, resolved references, declared defeater actions (syntactic presence of a `stale`-action and a `withdraw`-action defeater; the prose firing conditions stay human-judged), renewal coupling, and the vocabulary law. The sentry is read-only and fails closed; it runs under unfiltered root or workspace `cargo test` invocations and under the `verify.sh` watch leg (a `--lib`/`--doc`-filtered run skips integration targets). For the sibling pin, `verify.sh`'s preflight is the fail-closed pre-compilation boundary; a bare `cargo test` compiles the sibling first and detects drift after. The status rule is normative as the meet over the evidence-health chain `contradicted < stale < untested < current` (R-166); `current` records evidence health, never dialectical closure. An unresolved defeater does not lower it. The review history is one committed sequence under the minted `review_seq`, and the ledger's `history_commitment` is its RFC 9162 head over RFC 8785 canonical rows (R-169; see `history.pin`). |
| `claims-schema.jq` | hand | Closed schema and aggregate recorded-status validation for the correspondence ledger; the shell lane's independent witness beside the sentry's Rust mirror of the same rules. A foreign-observational-conformance assumption requires an anchored Lean external model. Holds the R-169 shape, sequence, and printable-ASCII domain laws; head recomputation is the sentry's alone. |
| `ledger/history.pin` | hand, checked | The history-tree checkpoint (R-169): `tree_size` and `root_hash` of an accepted prior commitment over the review rows, then the persisted RFC 9162 consistency proof from that head to the ledger's recorded `history_commitment`. Each row canonicalizes per RFC 8785 joined with its claim id; the tree is computed by the `titania` workspace member. The sentry verifies the supplied proof against the two recorded roots without touching a leaf, then couples the pinned head to the data by recomputing the first `tree_size` rows. The pin moves only forward, by review; the sentry's ignored `emit_` test regenerates the proof lines. |
| `verus-bench/join.rs` | hand | The Verus micro-benchmark the R-112 Verus rule owes. |
| `extract-intuit.sh` | hand | Pinned production-source extraction and byte drift check for `intuit`; `--write` adopts generated output. |
| `extract-belle-named-formula.sh`, `prepare-belle-named-formula.py`, `test-prepare-belle-named-formula.py`, `belle-named-formula/` | hand | Actual-crate wiring root, pinned strict capture, exact inventory and provider-contact checks, generated primitive and representation templates, and negative controls. Both providers replay before every capture; fresh generated Lean compiles before checking or adopting bytes. |
| `extract-intuitif.sh`, `native-proof-tooling.sh`, `horatio/src/intuitif/`, `horatio/src/bin/proof_tooling/` | hand | Actual-crate capture, canonical Intuit identity/body checks, exact generated inventory and operational certificate production with Rust. Pure compatibility and projection operations remain in Horatio's library; the native command owns bounded source, process and receipt contacts. The launcher builds from isolated admitted inputs. The maintained verifier pairs the native operational, preparation and effects controls with the seven-artifact drift check. |
| `extract.sh` | hand | The pinned drift check and regenerator for the established Rust contacts anchored by `claims.json`. |
| `normalize-station-zero.awk`, `test-normalize-station-zero.sh` | hand | Fail-closed normalization of only the missing-row zero in the complete pinned generated `high_water_of` body. Two exact-output controls preserve unrelated zeros; seven refusal controls include changed lookup, duplicate target and a later declaration supplying missing branches. `extract.sh` changes to this directory before invoking the normalizer. |
| `extract-titania.sh` | hand | Titania's separate pinned drift check and regenerator. Its graph is a touchpoint of `TITANIA-CONSISTENCY-GENERATED-MODEL` only, so a change of the graph renews that claim and no other established claim. |
| `extract-retention.sh` | hand | Pinned Rust tests and unpatched regeneration for the proof-local Retention kernel. The complete `verify.sh` lane runs this check. |
| `extract-adapter.sh` | hand | Pinned Rust tests and unpatched regeneration for the proof-local adapter validator; included in `verify.sh`. |
| `extract-cubical.sh` | hand | Pinned unpatched regeneration of the production cubical kernel in one Charon run with twenty-four roots (eighteen in `table.rs`, four in `table_reach.rs`, two in `table_tally.rs`); refuses any artifact other than `Types.lean` and `Funs.lean`, and any generated axiom. Included in `verify.sh`. |
| `extract-exact-history.sh` | hand | Pinned Rust and scope tests plus unpatched regeneration for the proof-local exact record kernel; included in `verify.sh`. |
| `capabilities.tsv` | hand | The classified source-capability manifest for the private `VersionVector` representation (R-159); classes are human-reviewed metadata, not derived from syntax. Its fail-closed checker is the marcellus policy test (`minerva/tests/marcellus.rs`, over the sibling `marcellus-audit` crate): syn-parsed module-tree closure, parent-binding pin, structural field privacy, token-level identifier census, and a macro-surface allowlist closing the expansion route. |
| `marcellus.pin` | hand, checked | Digest pin for the sibling `marcellus-audit` crate's compiled surface (`Cargo.toml` and every regular file under `src/`), with the acquisition commit and origin in the first row. The path dev-dependency is a source edge with no registry checksum; this pin closes it, and both validators require the root manifest's dependency line to name the pinned root (`[patch]` sections refused). `verify.sh` checks the pin before cargo may compile the sibling; the ledger sentry recomputes every row in typed form; the `gate` touchpoints anchor the pin file, so a sibling change stays red until a dated review renews it. |
| `verify.sh` | hand | The complete pinned gate: the semantic manifest audit and sibling pin preflight, the locked marcellus watch (the sibling's own unit tests, then the policy target), native Horatio control suites, extraction drift, Lean elaboration and axiom guards, then Verus. |

For a *new* claim, write a complete claim-shaped JSON draft with empty
`review_history` (touchpoint hashes may be placeholders), then run
`MINERVA_CLAIM_DRAFT=/absolute/path/claim.json cargo test --test marcellus ledger::emit_establishment_candidate -- --ignored --exact --nocapture`.
The print-only helper refuses existing claim ids, checks repository-contained live
anchors and the closed schema, and prints a candidate with the next review sequence.
Review the evidence and replace `ESTABLISHMENT RATIONALE` before adding it to
`claims.json`; then regenerate the history commitment and checkpoint proof as below.
It performs artifact bookkeeping, not evidence endorsement. Complete pending
renewals before preparing the new candidate so its sequence remains current.

For renewal of existing ledger entries, run
`cargo test --test marcellus ledger::emit_renewal_rows -- --ignored --exact --nocapture`
first. Inspect each changed anchor, review the listed required evidence, replace
`RENEWAL RATIONALE`, and copy the touchpoint digests and completed rows into
`claims.json`. Run
`cargo test --test marcellus ledger::emit_history_commitment -- --ignored --exact --nocapture`
and update `history_commitment`; finally run
`cargo test --test marcellus ledger::emit_checkpoint_consistency_proof -- --ignored --exact --nocapture`
and update `history.pin`. Each tool only prints candidate values and does not modify
the ledger or pin.

### Reconciling branches and saved work

Raw ledger admission rejects duplicate decoded object names at every depth,
decimal or exponent numeric spellings, and integers outside the JCS safe domain.
Parsing accepts at most 64 MiB and retains serde_json's nesting limit. The sentry,
reconciliation inputs and selected candidates share this admission boundary;
valid ledger schemas, grades and history laws are unchanged. Selected staging
uses its bounded regular-file reader and admits sealed ledger bytes before
creating session or Git lock state.

For successive ledger conflicts in one merge-backend rebase, use a session:

```sh
proofs/MinervaExtract/reconcile-ledger.sh --session /tmp/minerva-rebase
# Review the candidate and run the relevant evidence checks, then:
proofs/MinervaExtract/reconcile-ledger.sh --session /tmp/minerva-rebase \
  --rationale 'the reviewed integration rationale'
```

Repeat these commands at each ledger conflict. The session supplies the current
source/base/target revisions, allocates candidate directories, and selects the
preceding receipt automatically. It reports new reviews separately from retained
replay mappings. The session must be outside the worktree and shared Git
directory, in caller-controlled storage. The one-shot interface below remains
available for explicit revisions and stash restoration.

Session identity binds the worktree, original source tip, target tip, branch, and
ordered rebase plan. Editing the plan or starting a different rebase requires a
new session. Receipt continuity still permits intervening commits that leave the
ledger unchanged. A prior candidate is eligible only if its complete history is
retained in the current target and its supplied rationale is not the placeholder.
That establishes retained bookkeeping, not evidence endorsement: every candidate
still requires review. Manually adopting an unreviewed candidate does not make its
evidence valid.

Candidates are immutable bundles named by their content digest. Repeating the
same inputs, rationale, and UTC date returns the existing bundle; changed inputs
produce a new bundle. Session locks exclude concurrent writers, incomplete
publication is recoverable, and changed bundle contents are refused. Sessions
permit at most 512 bundles, with at most 64 MiB per member. File locks and
directory synchronization must be supported by the storage filesystem.

Read an immutable session bundle with `--explain` before reviewing or after
retaining it for provenance:

```sh
proofs/MinervaExtract/reconcile-ledger.sh --explain /tmp/minerva-rebase/step-DIGEST
```

The JSON account printed to stdout compares `target-claims.json` with the saved
`claims.json`. Successful stdout contains exactly one JSON value; Cargo and test
diagnostics go to stderr. The wrapper uses private temporary output, publishes it
only after the maintenance entry point succeeds, and removes its scratch directory.
It lists changed anchors and their direct evidence references,
before/after evidence support for clauses and assumptions, recorded human evidence
health, latest review references, and every required obligation in both snapshots.
Evidence carries sorted support IDs; the per-claim before/after statement context
prints each clause and assumption once, including changed statement text.
An added or removed evidence edge is visible even when artifact digests are equal.
Recorded refreshes from `report.json` are also shown when the final anchor equals
the target. Nonrequired evidence appears when its assertion, supported statement,
or a directly referenced anchor changed.

This is a *saved candidate comparison*. Prior adoption and staging are unknown;
the directory may already have been used. Results and evidence health remain
recorded human assertions, and review references identify evidence IDs rather than
binding an evidence-metadata snapshot or proving a check ran. Direct links do not
establish dependency completeness or independence, and grant no permission to skip
checks. The existing evidence-review obligation remains. Other metadata changes
are available in `report.json`.

The command uses the bounded regular-file bundle reader, verifies the bundle
inventory/digest and snapshot schema/reference/history consistency, and refuses
malformed or inconsistent consumed inputs. It reads no live Git or proof inputs,
opens no session lock, and changes no ledger, session, or Git state. It accepts
draft bundles and remains usable after the original worktree has moved. The
existing ignored maintenance entry point may be compiled by Cargo; it executes
no proof or evidence checks. Bundle/report bytes and schemas are unchanged.

Session format 2 also records the index entries/flags, original working ledger
and checkpoint bytes/modes, and the preparation date/rationale. These make
the candidate reproducible and provide the before/after snapshots for recovery.
Format 1 directories are refused with instructions to prepare a new session;
the one-shot report schema and ledger formats remain unchanged.

Preparation requires an unresolved ledger or checkpoint conflict and changes no
tracked files, staged entries, or refs. After reviewing a session candidate and
its evidence, install that exact bundle:

```sh
proofs/MinervaExtract/reconcile-ledger.sh --adopt /tmp/minerva-rebase/step-DIGEST
proofs/MinervaExtract/reconcile-ledger.sh --stage /tmp/minerva-rebase/step-DIGEST
git rebase --continue
```

Use the complete candidate path printed by preparation. Adoption regenerates
the candidate against the recorded revisions, current live anchors, and saved
recipe, then compares every output byte before installation. It preserves file
modes and holds Git's index lock while installing the ledger and checkpoint.
It changes no index entries or refs and does not run or endorse proof evidence;
the adoption request retains the caller's existing evidence-review obligation.

Repeat the same adoption command after interruption. Both candidate files are
prepared and synchronized before either destination changes. Installation moves
each live file into a private journal in the worktree's Git metadata, checks the
captured bytes/mode, then publishes the candidate only if the destination remains
absent. Directory changes are synchronized. An editor save racing capture or
publication is preserved and causes refusal. The journal retains the displaced
inodes, including subsequent writes through an editor's already-open descriptor.

Recovery accepts the recorded original, the installed candidate, or a missing
destination with its validated capture retained. The recorded rebase, index, and
non-ledger inputs must still match. A completed candidate pair is idempotent.
Process death can leave a partial pair and an owned index-lock marker; the
original session can recover that marker and finish the pair. A foreign lock is
never reclaimed. Unexpected caller edits are preserved and refused, with the
owned lock released on a handled refusal.

Lock markers now use the full canonical candidate path digest, avoiding collisions
between identical bundles in different sessions. Finish interrupted attempts from
the earlier basename-marker implementation with that implementation before upgrading.

The journal and its reserved members belong exclusively to Marcellus during an
installation attempt. Interrupted scratch writes are recognized by exact byte
prefix, including incomplete UTF-8 in a candidate path. Published scratch is
removed only after checking its identity, contents, and mode. Concurrent edits
to the private journal are unsupported; the tracked destinations remain safe
under editor saves as described above.

Adoption currently requires Unix and caller-controlled local storage supporting
hard links, file locks, and directory synchronization. The ledger and Git
metadata must share a filesystem. File modes are preserved; no ACL preservation
contract is added. Captures remain in `minerva-installations` under the worktree's
Git directory. At 512 records, archive reviewed records before installing another
candidate. Automatic deletion would risk losing late editor writes, so cleanup
remains explicit. Other Git writers must respect `index.lock`; it does not
exclude editors or provide a hostile-filesystem sandbox. Detected input changes
prevent successful completion. Git continuation, evidence scheduling, and shared
verification prerequisites remain driver work.

`--stage` runs the complete ledger sentry against the selected candidate and
worktree, including canonical bytes, live anchors, renewal coupling, committed
append-only history, and checkpoint progression. It also requires each proof
anchor to be a regular file with the recorded bytes in the proposed Git tree.
An unstaged source edit cannot justify a ledger committed against older source
bytes, including edits hidden by Git's assume-unchanged flag.

The command builds a private index from the recorded original and resolves only
the ledger and checkpoint entries. It writes the exact candidate blobs without
Git clean filters and uses their recorded executable modes. Unrelated index
entries and flags are preserved. Split indexes become standalone snapshots;
repository configuration is unchanged. A checked before/after record is retained
in the candidate's Git journal before atomic publication under `index.lock`.
Repeating `--stage` accepts only those recorded index states and the same rebase,
installed files, and evidence inputs. Unexpected edits are preserved and refused.

Staging requires the normal worktree index, a complete Git history, and Git 2.36
or newer. Private Git commands enable object flushing with
`core.fsync=objects` and `core.fsyncMethod=fsync` before the index can reference
new objects. These controls were introduced in
[Git 2.36](https://github.com/git/git/blob/v2.36.0/Documentation/RelNotes/2.36.0.txt).
Index snapshots retain the session's 64 MiB file bound. The command reports the
staged tree ID; it does not advance refs, continue Git, execute proof evidence,
or attest that the caller completed the required evidence review.

A private continuation observer now checks a recorded staged step against Git's
commit tree, first-parent path, source order and branch state. It distinguishes
pending work, a commit created before cursor advancement, a later conflict and
an observed completed rebase. It accepts linear pick-only merge-backend plans of
at most 512 steps, with the normal index and no assume-unchanged or skip-worktree
entries. Unsupported index flags are preserved and refused. It is an in-memory
observation boundary requiring complete history without replacement objects or
grafts; durable execution
ownership, restart recovery and an unattended continuation command remain future
work. Continue using the manual Git command above. See the
[continuation progress notes](../../belle/DESIGN.md#reconciliation-continuation-observations).
Session snapshots and saved/live index comparisons include submodule changes
regardless of Git's ignore configuration. Regenerate older candidates if their
snapshots hid such changes; repository configuration is preserved.
Reconciliation reads disable optional Git writes and automatic diff index refresh.
Unchanged file contents with new stat metadata do not rewrite the live index.

The one-shot mode of `reconcile-ledger.sh` wraps Marcellus's language-independent reconciliation
engine with this lane's schema, live artifact checks, and Titania commitments.
It prepares files in a new directory outside the worktree and shared Git directory,
without changing tracked files, the index, branches, or the current rebase.
Declare the source to integrate after resolving other conflicts:

```sh
proofs/MinervaExtract/reconcile-ledger.sh \
  --source feature-branch --out /tmp/integration-draft
```

Omitting `--base` derives the unique Git merge base of the resolved source and
target commits. Automatic selection refuses unrelated or ambiguous histories,
shallow repositories, replacement objects, and grafts. It never chooses one of
several merge bases. An explicit `--base` retains the existing replay semantics,
including preceding `--prior` receipts; select that base after reviewing the
replay context. For a rebase or stash replay, continue supplying the replay base:

```sh
proofs/MinervaExtract/reconcile-ledger.sh \
  --base 'REBASE_HEAD^1' --source REBASE_HEAD --out /tmp/petri-replay-draft
```

The target defaults to `HEAD` and must be the current worktree's `HEAD`. Revision
names are resolved once to commit ids. Only the ledger and checkpoint may still
be unmerged; live source, proof, and pipeline files must already reflect the
intended combined result.

One-shot `report.json` retains schema 1 and adds two versioned objects:
`input_selection` records declared refs, exact resolved base/source/target
commits, and whether the base was explicit or the unique Git merge base;
`reconciliation_plan` records affected claims, retained replay mappings, new
replayed reviews, anchor changes, renewal rows, and pending evidence obligations.
The same plan prints a readable summary. These additions preserve existing
`--prior` receipt fields. Session bundle bytes and the saved `--explain` contract
are unchanged.

The plan derives direct evidence links and obligations from the existing
validated saved-candidate account. Ledger structure, reference consistency,
retained target history, and checkpoint consistency are checked bookkeeping.
Every required obligation from both target and candidate remains visible,
including unchanged claims; relevant nonrequired evidence also appears when its
recorded assertion, supported statement, or direct anchor link changed. These
are review obligations, not an automatically inferred dependency closure or an
evidence schedule. `evidence_execution: not_performed_by_this_command` and
`fresh_verification: unverified` describe verification for the combined candidate.
Recorded human results, health, review references, and claim grades stay as
recorded in each snapshot. Neither a replayed review nor an updated digest
establishes a fresh evidence result or automatically invalidates earlier evidence.

The output contains `claims.json`, `history.pin`, `report.json`, and unchanged
input snapshots. Existing target review rows remain byte-for-byte intact in the
rendered history. Source reviews are replayed after the target sequence with the
integration date and provenance; their original contents remain in the source
snapshot. Combined artifact identities receive separate renewal candidates.
The original checkpoint head is retained and its new consistency proof is
computed and verified with Titania. Unchanged JSON formatting is preserved.

Inspect the report's changed metadata, live anchors, required renewal evidence,
and source-to-target review mappings. Competing semantic edits, missing anchors,
rewritten histories, and invalid checkpoints are refused. This operation checks
artifact bookkeeping; it does not run Lean or endorse evidence. Review the merged
source/proof changes and run their relevant checks. Then regenerate into another
new directory with `--rationale 'the reviewed integration rationale'`. Omitting
the rationale produces a draft marked `RECONCILIATION RATIONALE`.

Adopt the reviewed candidate and check it before continuing Git:

```sh
cp /tmp/petri-replay-reviewed/claims.json ledger/claims.json
cp /tmp/petri-replay-reviewed/history.pin ledger/history.pin
cargo test --locked --test marcellus
git add ledger/claims.json ledger/history.pin
git rebase --continue
```

Retain the reviewed candidate's report and snapshots. For a subsequent replay,
pass `--prior /tmp/petri-replay-reviewed/report.json`; the receipt must match both
the original source base and the retained target history. Regenerating with a
reviewed rationale keeps this receipt consistent; editing candidate review rows
after generation invalidates it. A commit that does not change the ledger needs
no new receipt.

For stash restoration, use the saved stash **object id** as `--source` and its
first parent as `--base`, with the preceding report as `--prior`. Stash names are
shared across worktrees and can move. This merges the saved ledger against the
already-restored live files; staging and committing remain explicit Git actions.
`--base HEAD --source HEAD` also prepares ordinary live-anchor renewal candidates.
Use `--help` for the complete command interface.

## Build

There are two reproduction routes. Both work in an ordinary checkout with a
local `proofs/.lake` directory; no shared-volume layout or symlink is needed.

| Route | Checks | Additional tools |
| --- | --- | --- |
| Tracked proofs | Elaborates the tracked generated definitions and handwritten proofs, including their axiom guards | Elan/Lean, Git, Bash, `jq`, `realpath` |
| Independent regeneration | Rebuilds pinned translators and compares the listed extraction lanes with the tracked generated files | Rustup/Cargo, Elan/Lean, opam/OCaml, a C toolchain and GMP development libraries, plus the `marcellus` sibling |

The authoritative Lean package is `proofs/`. Its `lean-toolchain`,
`lakefile.toml`, and `lake-manifest.json` pin Lean 4.31.0, the Aeneas Lean
backend, and the complete dependency graph. `MinervaOrder` supplies semantic
foundations to the extracted libraries; it cannot import extraction artifacts.
Do not run `lake update` as part of reproduction.

The shared occurrence runtime has a standalone source test lane. From the
repository root, run all thirty-one tests (eleven core, eight adapter, eight
local-weight and four existing producer controls) without any extraction script
or generated file:

```sh
shared_runtime_check=$(mktemp -d)
rustup run nightly-2026-06-01 rustc --edition 2024 --test -D warnings \
  proofs/MinervaExtract/DependentPayload/occurrence_shared.rs -o "$shared_runtime_check/tests"
"$shared_runtime_check/tests"
```

The normal Cargo workspace checks do not discover this proof-local Rust root.
These tests check the source implementation and native owner association.
The handwritten shared correspondence proves generated admission and successful
navigation/encoding behavior under its stated premises. Formal native linkage to
the existing captured-return packets and whole-query resource bounds remain
separate work.

The source's guarded `OccShared` extraction names prevent collisions with the
existing native model. A shared translation must supply both
`--cfg minerva_verify` and `--cfg minerva_occurrence_shared`; these annotations
do not change normal Rust names or behavior. This source lane does not enroll
generated artifacts or establish a translation-correctness claim.
The existing sequential sharing checker pins the five native enum annotations
exactly, including Payload's rustdoc-interleaved attribute, and rejects drift.
Its normal replay retains the existing native names and generated artifacts.

The standalone shared contract checker takes an explicit `bootstrap`, `admission`,
`weights` or `navigation` contract and a supplied directory containing only whole
`Types.lean` and `Funs.lean` files. From the repository root:

```sh
python3 -B proofs/MinervaExtract/check-occurrence-shared-roots.py \
  --contract bootstrap /path/to/OccurrenceShared
```

The matching `test-occurrence-shared-roots.py` accepts the same arguments. These
checks validate source anchors and generated shape. They do not select an active
contract, adopt a model, invoke translators or establish semantic correctness.
The optional `--invocation-script` checks only the supplied cfg recipe.
Complete canonical function spans are pinned by SHA256, including leading
markers, attributes, bodies and trailing text through the next marker or end.
UTF-8 input newline bytes are preserved; no span normalization is applied.
Any span edit requires a reviewed catalogue digest update. These fingerprints
establish canonical artifact shape and identity, not body semantics.

The adopted shared model is the cumulative `navigation` contract: all 65 carriers
and 161 whole generated definitions, including the 84-definition weights closure
and the actual selection/encoding operations. Its active metadata and complete
`OccurrenceShared/{Types,Funs}.lean` pair enter together. `bootstrap`, `admission`,
`weights` and `navigation` retain explicit cumulative root contracts; the full
navigation union has 161 definitions. From `proofs/`,
`./MinervaExtract/extract-occurrence-shared.sh` regenerates the explicit active
contract and requires byte identity. `--verify CONTRACT` checks an explicit
contract in scratch without adoption;
`--write CONTRACT` publishes the whole pair and matching metadata. The optional
`--source-built` mode retains source/toolchain checks and reports actual binary
hashes; it is check-only.
The wrapper pins both cfg flags; the pipeline checks tool revisions, binary
hashes and the Rust toolchain, runs the standalone native tests and mechanical
contract controls, and uses no generated patches. Cooperating replays/adoptions
use a persistent advisory lock. Handled failures attempt to restore old files;
incomplete rollback retains and reports recovery copies. Cancellation reaps the
child; there is no crash/kill-9 atomicity across the three adopted files.
Extraction and publication evidence establish artifact
identity and shape, not translator adequacy or execution correctness.

`occurrence_shared_weights.rs` builds every stored local DAG weight in order,
including unused records and duplicate capture uses. `CountMode::Full` counts
all occurrences; `At(endpoint)` filters static releases. A successful private
`LocalWeights` borrows the exact checked source and owns the caller-initialized
cells. Typed refusal returns that same buffer and committed prefix; checked
overflow and resource exhaustion remain distinct. Its separate `WeightWork`
charges nodes, capture entries, reads, additions and writes. Initial allocation,
initialization, retained capacity and immutable accessor costs are outside that
account, which neither replaces selected-run meters nor bounds machine time.

### Route 1: check the tracked proofs

Install [Elan](https://github.com/leanprover/elan#installation), Git, Bash,
`jq`, and `realpath` (GNU coreutils on systems lacking it). Use Elan's normal
installation and put its executable on `PATH`; `ELAN` may name an alternate
Elan executable. Network access is needed to acquire the pinned Lean release,
Git dependencies, and optional Mathlib cache. From a new checkout:

```sh
git clone https://github.com/almanaculum/wills.git minerva-proofs
cd minerva-proofs/proofs
elan toolchain install "$(cat lean-toolchain)"
elan run "$(cat lean-toolchain)" lake env true
git diff --exit-code -- lake-manifest.json lean-toolchain
elan run "$(cat lean-toolchain)" lake exe cache get
./verify-lean.sh
git diff --exit-code
```

`lake env true` fetches the exact manifest revisions before `verify-lean.sh`
audits them. The cache command downloads upstream dependency artifacts; it
can be omitted to compile those dependencies locally. Project proofs are built
from the fresh checkout in either case. `verify-lean.sh` checks the import
boundary and axiom-provider fixtures, then builds every default proof target.
This route needs neither the Rust translators nor Verus nor `marcellus`. It
checks the tracked Lean development; source-to-generated-file identity is the
separate second route.

### Route 2: independently regenerate the tracked files

The translator source pins are:

| Component | Revision/toolchain |
| --- | --- |
| Aeneas | `daa85d7e89400fa978be83fedbc7e475a83f0889` |
| Charon (also recorded by Aeneas's `charon-pin`) | `340b1af4df92608d0911fc2ba26eef3fd3a30ab4` |
| Charon's Rust compiler | `nightly-2026-06-01` |
| Belle named-formula native check | `1.98.0` (`rustc 1.98.0 (88d9e12ae 2026-08-18)`) |
| OCaml build environment | OCaml 5.5.0 and the package versions in [`toolchain.opam.export`](toolchain.opam.export) |

Install Rustup and opam, initialize opam if necessary, and install a C compiler,
linker, `pkg-config`, and GMP headers (for example, Xcode Command Line Tools
and Homebrew `gmp`/`pkg-config` on macOS, or `build-essential libgmp-dev
pkg-config` on Debian/Ubuntu). The recorded OCaml package set was used on
macOS arm64; other host platforms require their own successful output check.
The export pins OCaml package versions, not an OS image or bit-reproducible
native executables.

From the root of a **second fresh Minerva checkout**, create a private build
location and import the OCaml environment:

```sh
repro_work=$(mktemp -d)
opam switch create "$repro_work/ocaml" --empty
export OPAMSWITCH="$repro_work/ocaml"
opam switch import proofs/MinervaExtract/toolchain.opam.export
./proofs/MinervaExtract/build-tools.sh "$repro_work/tools"
export AENEAS_ROOT="$repro_work/tools/aeneas"
unset AENEAS CHARON
(
  cd proofs
  regen_lean_toolchain=$(cat lean-toolchain)
  elan toolchain install "$regen_lean_toolchain"
  elan run "$regen_lean_toolchain" lake env true
  git diff --exit-code -- lake-manifest.json lean-toolchain
  elan run "$regen_lean_toolchain" lake exe cache get
)
```

`build-tools.sh` (retired) clones both upstream repositories, checks
out the exact commits, builds Charon with its locked Cargo dependencies and
pinned Rust compiler, then builds Aeneas with Dune. These are the release Cargo
and `build-bin` Dune steps from the pinned
[Aeneas build instructions](https://github.com/AeneasVerif/aeneas/blob/daa85d7e89400fa978be83fedbc7e475a83f0889/README.md#installation--build)
and [Charon Makefile](https://github.com/AeneasVerif/charon/blob/340b1af4df92608d0911fc2ba26eef3fd3a30ab4/charon/Makefile),
without their formatting/test-generation steps. It refuses modified upstream
sources and writes `build-info.txt` (revisions, compiler versions, and hashes
of Aeneas, Charon, and `charon-driver`) and `ocaml.export` beside the build.
Keep these with the reproduction log. The binaries depend on this host's
system libraries and Rustup installation; copying just the executables is
not a supported distribution method.

The repository audit gate lives in `proofs/native/` against
[`LupumLabs/merci`](https://github.com/LupumLabs/merci) (which absorbed the
former `marcellus-audit` crate). Run the extraction lanes from a fresh checkout:

```sh
export RUSTUP_TOOLCHAIN=nightly-2026-06-01
rustup toolchain install 1.98.0 --profile minimal
export CARGO_TARGET_DIR="$repro_work/cargo-target"
export RUSTFLAGS='' CARGO_ENCODED_RUSTFLAGS='' RUSTC_WRAPPER='' RUSTC_WORKSPACE_WRAPPER=''
cargo fetch --locked --manifest-path proofs/Vav/probes/owned-client/Cargo.toml
cargo fetch --locked --manifest-path proofs/MinervaExtract/belle-named-formula/Cargo.toml
for lane in extract extract-epoch-basis extract-titania extract-retention extract-exact-history \
    extract-name-world extract-affectus extract-cubical extract-evidence-query extract-belle-named-formula extract-desc-client extract-vave; do
  "./proofs/MinervaExtract/$lane.sh" --source-built || exit 1
done
./proofs/Vav/extract-owned-client.sh --source-built
git diff --exit-code
```

The regeneration lanes in this route require `AENEAS_ROOT`; `AENEAS` and `CHARON` can
relocate executables within a supported installation. `--source-built` is an
explicit, read-only comparison mode: it prints the executable hashes, requires
the same clean upstream revisions and Rust compiler pin, runs the same
translation and deterministic repairs, and fails on any generated-byte drift.
It cannot be combined with `--write`. A successful result establishes output
identity for **this independently built toolchain**, conditional on its build
and translation adequacy; it does not attest that arbitrary executables were
built from the adjacent source checkouts.

Without `--source-built`, extraction still requires the recorded binary hashes:

| Executable | SHA-256 |
| --- | --- |
| Aeneas | `7aeaec510f3a5406c75e42433184e14b1c9932332fd93ab58e6263132be5970f` |
| Charon | `01fcfbd1992682f9630481f1197f347c9807dc0793002b6a6506754962ff4803` |

These identify the original macOS arm64 builds. This repository does not
publish a binary bundle for those hashes, and the source recipe does not
promise to reproduce them. Readers should use `--source-built` for independent
regeneration. The complete historical `verify.sh` review gate continues to
require the recorded binaries, the pinned arm64 macOS Lean/Verus builds, the
sibling watch, and claim-ledger checks. Set `AENEAS_ROOT`, `VERUS_DIST`, and
`LEAN_ELAN_HOME` explicitly when replaying that gate. `--write` remains the
intentional adoption path with recorded binaries; neither publication route
renews claims or validates translation semantics by itself.

### Public-controller replay

The public controller uses the ordinary provider pins and no lifecycle compiler
or external Lean summaries:

```sh
AENEAS_ROOT=/absolute/path/to/provider/aeneas \
  ./proofs/MinervaExtract/extract-public-controller.sh
```

The script runs the standalone Rust tests, checks compiler revisions and binary
identities, extracts all six roots and compares both generated files byte for
byte. `--write` adopts an intentional capture with the recorded binaries;
`--source-built` retains the source/toolchain checks while comparing an independent
build's output. Setting `MINERVA_REPLAY_EVIDENCE_DIRECTORY` retains the actual
`public-controller.llbc` through the existing no-overwrite replay authority.
The script does not prove compiler adequacy or renew a native execution claim.

### Retiring-owner writer replay

The writer uses the existing provider toolchain and a separate reviewed lifecycle
compiler. Set both roots explicitly. Replace the placeholder paths below;
`TMPDIR` must be an existing writable directory on `/Volumes/helio` outside the
checkout:

```sh
AENEAS_ROOT=/absolute/path/to/provider/aeneas \
WRITER_AENEAS_ROOT=/absolute/path/to/reviewed-lifecycle/aeneas \
TMPDIR=/Volumes/helio/path/to/existing-scratch \
  ./proofs/MinervaExtract/extract-dependent-writer.sh
```

`--source-built` selects the existing independent provider comparison mode;
`--write` is the intentional adoption path and cannot be combined with it.
Provider pins stay unchanged. `WRITER_AENEAS_ROOT` must satisfy the native
qualification for the scoped reviewed compiler (`../Issy/toolchain/README.md`, retired),
checked before and after translation. Only the Aeneas translator comes from that
root. The actual Charon frontend and adjacent driver retain the provider-selected
pinned `340b1af4` build used by the successful capture; provider validation still
applies to `CHARON` overrides. Full-bundle qualification also checks the reviewed
root's distinct Charon build at the same revision, which this writer capture does
not execute. The governed replay separately retains the actual frontend, driver
and translator paths and byte bindings. The shared Lean backend is unchanged.

The capture uses `--monomorphize-mut=except-types --remove-adt-clauses
--lift-associated-types=*`. Before preparation, Horatio checks the complete
original raw route against the four current source files and emits `context.json`
and `WriterCallRouteRetained.lean`; replay checks that actual certificate in
Lean. Native preparation validates only the retiring owner's invariant phantom
marker, leaving the canonical Rust carriers intact. With
`MINERVA_REPLAY_EVIDENCE_DIRECTORY` set, replay retains the raw and prepared LLBC,
route evidence and toolchain qualifications. Drift in required bodies, shared
declarations or bindings is refused. This pipeline does not prove compiler
correctness, native custody or cleanup adequacy.

### Concrete public-writer consumer replay

[`DependentPayload/public_writer.rs`](DependentPayload/public_writer.rs) owns two
cells containing the actual existing `Produced`, `Written`, `Uncertain` or
`Packet` values. `Store::use_query` derives current readiness from the selected
cell's phase, queued event, slot epoch and issued key association. The same
source call observes that state, runs the canonical public controller, and calls
the canonical lifecycle `protocol::take` only for `Enter0` or `Enter1`. Its
private, non-`Copy`, non-`Clone` held grant retains the selected slot, key, removed
event and actual `Produced`. Consumption calls the existing `Produced::write`
and `Written::release`; their generated backward functions remain intact.
Acquisition or service faults have separate typed results and do not become
protocol `Unavailable` replies.

Installation and retirement use the same chooser's `Keep0`/`Keep1` and
`Drop0`/`Drop1` codes and control updates. Maintenance uses `Tick`, preserves FIFO
order and can close each modeled ready gate. Closed and spent occupied cells
remain occupied. Retirement returns the entire removed packet or unfinished
owner, including pending queue/phase data. Cancelling or reconciling that owner
is an explicit caller responsibility; retirement does not assert its release.

Keys are source-issued checked `u32` occurrence numbers plus an epoch. The issuer
never recycles within one `Store` lineage, including after retirement. A new
`Store::new` starts a separate lineage; keys have no global cross-store identity.
`produce_install` checks capacity and identifier preparation before producer
work; `install` checks them before the protocol Return boundary. Identifier
exhaustion is a typed admission failure, not a ninth
reply or an alternate result after `Keep`. Failed `install` returns the exact
supplied owner and store; failed `produce_install` retains the store and actual
producer refusal. This finite admission boundary does not promise infinitely
many fresh native returns or restrict the packet's dependent content.

Run from the repository root, replacing the provider paths as in the writer
replay above:

```sh
AENEAS_ROOT=/absolute/path/to/provider/aeneas \
WRITER_AENEAS_ROOT=/absolute/path/to/reviewed-lifecycle/aeneas \
TMPDIR=/Volumes/helio/path/to/existing-scratch \
  ./proofs/MinervaExtract/extract-public-writer.sh
./proofs/MinervaExtract/native-replay.sh test
(cd proofs && lake build DependentPayload.PublicWriter.Funs)
```

The script first reproduces the canonical writer and controller through their
existing provider checks. Ordinary pinned Charon performs capture; the separately
qualified lifecycle Aeneas performs translation, with qualification before and
after. `--write` adopts intentional output; `--source-built` compares independently
built provider output without changing pins. Set
`MINERVA_REPLAY_EVIDENCE_DIRECTORY` to a fresh existing resolved directory on
`/Volumes/helio` outside the checkout to retain the seven provider/consumer LLBC
stages, writer route and qualification evidence without overwriting prior files.

Native replay checks all 27 consumer bodies and 32 required call contacts. It
shares nineteen complete declarations only after checking both generated bodies
and current Rust provenance: six canonical writer owners/outcomes, four lifecycle
carriers and nine controller carriers. Checked external bindings import those
canonical providers, with thirteen type and six function axiom guards. Thirteen
consumer controls exercise source prefixes in both FIFO orders, equal-valued
distinct packets, current revocation, stale keys after reuse, second use,
admission/refusal preservation, a complete successful producer/install/use prefix
and explicit exceptional ownership. External Rust
controls accept moving a grant once and reject copying, cloning and private-field
forgery.

The owning correspondence leaves are
[`PublicWriterExecution.lean`](../Minerva/Minerva/Verification/DependentPayload/PublicWriterExecution.lean),
[`PublicWriterStorage.lean`](../Minerva/Minerva/Verification/DependentPayload/PublicWriterStorage.lean)
and
[`PublicWriterGrantedEntry.lean`](../Minerva/Minerva/Verification/DependentPayload/PublicWriterGrantedEntry.lean).
The storage leaf has 57 exact axiom guards for preparation, installation,
maintenance, retirement and the actual backward callback equations, including
restoration of only the selected owner's scalar through installation and the
original producer callback.
The source exposes no intervening callback between observation and use, but its
owned phase and removed `Copy` event model acquisition rather than certify a
native capability or scheduler. This consumer does not add `write_from_retiring`
contact, native atomic observation, archive/producer protocol coverage, compiler
adequacy or source-to-binary preservation. `Store::packet` deliberately permits
packet inspection: public-observation uniformity concerns chooser execution,
not opacity of the entire store API.

### Intuitif bounded probe capture

`intuitif-capture/root.rs` selects 163 roots from the actual `intuitif`
crate and directly includes `intuitif/examples/support/runtime.rs` and
`continuation.rs` by source path. The public protocol remains `Catalog::search`
and consuming `Search::step`: each step attempts at most one caller-ordered probe
and retains cumulative reservation accounting. There is no separate one-shot
selection model.

The actual `Catalog::full_scan_reservation` method is captured through one
proof-local forward contact. It computes a checked aggregate reservation for
attempting every entry, returning zero before addition for an empty catalog.
The owning `Selection` proofs connect its exact natural total and overflow
behavior to existing generated-step accounting and traces. A successful budget
excludes aggregate reservation refusal while preserving checker errors and
possible unused reservation after early selection.

With the recorded translator installation, run from the repository root:

```sh
AENEAS_ROOT=/absolute/path/to/aeneas ./proofs/MinervaExtract/extract-intuitif.sh
```

`--write` adopts all seven generated artifacts together. The default requires
the recorded source, binary and compiler pins. Explicit `--source-built`
reproduces from clean pinned translator sources and retains measured tool and
adjacent-driver identities in a distinct schema-2 invocation receipt; it does
not claim that a locally built binary matches the historical binary fingerprint.
Default admission rejects that receipt unless the caller also opts in. Both
routes retain the source, Rust and Lean pins, complete compiler-override
firewall, fresh Cargo target, locked/offline capture and before/after input checks.
Source-built translation uses Aeneas's documented `-sequential` option for both
the canonical provider and Intuitif. Its private receipt records the exact
commands, input/output hashes and wall/user/system times; the default historical
invocations retain their recorded options.

Offline dependency inputs honor `CARGO_HOME`, including relative and symlinked
paths. The audit resolves relative paths from the capture working directory;
standalone `helper-quality` resolves them from its caller's working directory.
The helper build still uses its own isolated temporary Cargo home and copies
only the pinned registry inputs; caller Cargo configuration is never copied or
executed by that build.

The native launcher also selects registry inputs before its first build and
before cached control runs. `native-registry-locks.tsv` is the deterministic
allowlist for the root, policy-helper and capture lockfiles. It records their
exact hashes and the union of source-qualified locked archive checksums. With
the pinned Cargo 1.98 and an empty Cargo configuration, this lane supports
crates.io's sparse `index.crates.io-1949cf8c6b5b557f` bucket; it does not guess a
registry from archive filenames or import caller configuration, credentials,
source checkouts or other buckets. Only present locked archives, their opaque
per-crate sparse index records and the registry's `config.json` are copied into
independent private files. Unrelated registry contents do not count against the
unchanged, separate cache and index limits. An absent unused locked archive is
allowed; `--locked --offline` still refuses a missing input actually needed by
the invoked build or control. Present locked archives must match their exact
checksums, and selected source and private bytes are rechecked before publication.

After changing any of those lockfiles, regenerate the allowlist with the
ordinary, pinned Rust maintenance command, then review it with the lock change:

```sh
cargo +1.98.0 run --locked --offline -p horatio --bin proof-tooling -- --native-registry-plan "$PWD" > /absolute/fresh/native-registry-locks.tsv
cp /absolute/fresh/native-registry-locks.tsv proofs/MinervaExtract/native-registry-locks.tsv
```

This command parses the complete TOML documents with the maintained Rust parser.
Native build admission independently recomputes the projection, so stale,
incomplete or source-ambiguous allowlists cannot publish an admitted producer.

The lane first replays the canonical Intuit extraction, then compares complete
captured provider types and function bodies before sharing them. All 136
generated definitional agreements have exact axiom guards. The 25 captured
discriminant instances use the unchanged qualified adapter; 37 named preparation
controls retain the source and body boundary. Rust tests also check the bounded
ordinary-LLBC decoder, full typed control/operand projection, primitive contracts
and certificate emitter. The detailed operational, preparation and native effects
suites run in Horatio and through `native-proof-tooling.sh --test-controls` in the
required verifier. Root-package Cargo tests directly exercise the public producer
and emitter, including actual service-entry, argument, root and field refusals;
that root test is separate from the complete detailed control suite.

The 37 preparation boundary controls run before adoption without reading the
committed Intuitif outputs. This permits `--write` to adopt intentional changes
or recover missing artifacts. The migration's five-file golden comparison is
separate and explicit:

```sh
proofs/MinervaExtract/native-proof-tooling.sh --test-intuitif-preparation --golden RAW-DIRECTORY LLBC INITIAL-MANIFEST
```

That opt-in check compares the current Intuitif reference files on disk and
reports parity only when requested; after adoption it does not by itself prove
agreement with an earlier accepted baseline. The maintained extraction check
still compares all seven final artifacts byte for byte.

The explicit native portability and output-independence modes consume
`genuine-replay-spec.json` from a completed `extract-intuitif.sh --source-built`
run. Set `INTUITIF_CAPTURE_EVIDENCE_DIR` to a fresh directory outside the checkout
for that replay. Completion writes both the specification and `replay-receipt.json`
after capture, translation, private kernel checks and final artifact comparison
or adoption succeed. Keep the specification's capture, input manifest, prepared
files and referenced tool/helper/kernel evidence available and unchanged.
An interrupted replay without its completion receipt is not this prerequisite.

From the repository root, use absolute evidence paths:

```sh
proofs/MinervaExtract/native-proof-tooling.sh --test-intuitif-portability /outside/complete-replay/genuine-replay-spec.json
proofs/MinervaExtract/native-proof-tooling.sh --test-intuitif-output-independence /outside/complete-replay/genuine-replay-spec.json
proofs/MinervaExtract/native-proof-tooling.sh --test-intuitif-real /outside/fresh-real-controls /absolute/path/to/pinned-source-built-aeneas
```

The portability mode also runs the actual policy/receipt and configured-cache
controls. Output independence runs five preparation subprocess/receipt scenarios
over the saved genuine inputs. Each mode creates fresh external control evidence;
its destination must not already exist. The real mode instead performs three
fresh captures and five controls, using the supplied clean pinned Aeneas checkout
and its built Charon/adjacent driver. Its fresh destination's parent must exist.
These ignored controls run only through their explicit modes; the required
`--test-controls` lane compiles them without claiming their execution.

The exact seven artifacts are `Types.lean`, `Funs.lean`, `Shared.lean`,
`OperationalCapture.lean`, `RawTypes.txt`, `RawFuns.txt` and `inventory.json`.
Fresh generated Types, Funs and Shared, both discriminant import orders, the
handwritten Operational Core and its emitted certificate compile before
comparison or adoption. Core sees only pinned Lean/Std; local objects and
dependency receipts remain private. Complete source and implementation inputs
are bound by the frozen manifest. The production artifact records four invariant
source/toolchain pins and the admitted common capture policy and source census;
its bytes are independent of the admitted tool mode or locally built executable
hashes. Raw invocation and output receipts retain those measured identities,
commands and translation records. They record a trusted run; hashes and byte
agreement supply no authentication or translation adequacy. The pure historical
emitter golden retains its original metadata.

The shared concrete continuation prepares from the actual full `Option<bool>`
record, offers only remaining Primary then Replica, and consumes observation
results into a fresh continuation. `None` and `Some(false)` have the same
valuation but different eligibility. The handwritten `Continuation` contracts
retain typed preparation outcomes, exact phase usage, buffer frames, catalog and
profile bindings, actual returned receipts, and fresh successor composition.
Consuming recovery returns the actual owner and paid usage or historical
selection, without supplying a receipt, refund, or `NoMatch`. Successful
preparation with both false yields local `NoOffers` with finite-model
`NegationForced`; its row remains unexhausted. Compiler, borrow/alias,
physical-owner authentication, and external-state adequacy remain outside these
generated-value contracts.

The original continuation has 36 exact guards and `ContinuationExamples` has
19. The opt-in actual native route adds 18 complete comparison-helper guards,
28 settlement/current-step/observation/recovery guards, 16 current-preparation
phase contract guards, and 11 concrete trace/example guards. It privately retains
the actual settled owner and historical evaluation contact, constructs a separate
current subject without evaluating its classification again during preparation,
and freshly admits/checks/observes Replica. Later witness checking retains its own
internal evaluator work. Source/generated call-graph inspection establishes the
absence of current classification evaluation during preparation; the preparation
theorems give returned phase/call-result equations, `evaluation_work=None` and no
evaluator refusal, without an operational invocation trace. Seven explicit
transport groups have their own allowance and usage;
all construction/admission/checker/output refusals preserve reached-phase usage
and actual buffer writeback. Historical work, current query and transported truth
remain distinct. The maintained build includes all four example leaves outside
public and core imports; the subject inventory gives every exact guard count.

The maintained `verify.sh` runs library/doctests, the three refusal/retry tests,
the nine ordinary actual-observation tests and fourteen native applicability
tests separately, then this drift check. Both actual-observation routes include
all eight owned Boolean assignments. Intuitif
correspondence is discovered through its owning proof map and maintained
import/guard inventories. It does not add a ledger claim or change the existing
ledger grade.

### Belle named-formula capture

`belle-named-formula/root.rs` depends on the actual `belle` crate and calls
`Subject::Formula(source).interpret(vocabulary, storage, limits)`. The generated
`belle_named_formula.named_formula` retains the outer Aeneas effect, every Rust
`Result` variant, and the returned caller storage. Its complete reached closure
also contains the theorem branch. No successful-only receipt or alternative
lowering implementation replaces that closure.

A second capture selects the actual local Belle library's `Theorem::assume`,
`introduce` and `eliminate` through the three scoped
`crate::kernel::*::{assume,introduce,eliminate}` selectors, together with
`Term::variable`, `introduce`, `eliminate`, `instantiate` and `erase` from the
production `term` module. It uses
`--no-default-features --features intuit`, matching the wrapper's Belle dependency.
The first capture keeps dependency optimized MIR for interpretation; the second
uses local promoted MIR for the rules, scoped trees and their formula/vector
closure. Both captures use unchanged production source. The local capture
retains 45 functions and 26 checked scoped type/function declarations, including
the actual recursive erasure and substitution bodies. Derived `Theorem::clone`
histories remain outside this lane.

Run `AENEAS_ROOT=/path/to/aeneas ./proofs/MinervaExtract/extract-belle-named-formula.sh`
for a byte-drift check, or add `--write` to adopt an intentional update. The lane
requires the existing translator revisions and hashes, Charon's
`nightly-2026-06-01`, native Rust `1.98.0`, and the existing Lean pin. It first
replays both `Issy/extract.sh` and `extract-intuit.sh`, checks the locked leaf
wrapper, then runs both strict Charon/Aeneas captures in separate fresh targets.
The expected raw inventories are three interpretation files and four kernel
files. Exact nonempty ordered declaration IDs, full Rust impl identities and
signatures are checked before translation and preparation. A zero tool exit
with empty output refuses adoption. Negative controls also cover concrete rule
bodies, source/full-span contacts, all formula projections, cache equality,
context order, error maps, foreign signatures and finite trait identities. All
five generated modules and their axiom guards compile from fresh scratch files
before either checking or adopting their bytes.

For both distinct Cargo workspaces, the lane checks resolved features from the
selected build-unit graph and checks the actual verbose compiler invocation,
cfg, profile and target. Workspace-wide metadata resolution alone is not feature
evidence for a selected unit. Both compiler hosts/targets and LLBC target layouts
must agree; LLBC `mir: null` and `rustc_args: []` do not attest Cargo context.
Host-specific compiler/log/graph evidence is retained per run, while tracked
inventory records the checked policy and feature/source/workspace associations.
`--source-built` retains read-only output comparison on other native hosts, which
need their own successful check. Set `BELLE_NAMED_FORMULA_EVIDENCE_DIR` to a new
directory path to preserve raw captures, contexts and fresh compilation artifacts
after scratch cleanup.

Before provider replay, `belle-named-formula/input_manifest.py` records the
recursive Belle and Intuit Rust source sets, workspace and wrapper Cargo
manifests/locks, relevant local Cargo configuration and toolchain files, both
providers' wrappers/scripts/declarations, preparation helpers/templates, and the
Lean manifest, pin and library configuration. The inventory binds source
contacts to this initial manifest. Input checks after capture, after preparation
and immediately before checking or adoption refuse persistent edits, removals
or additions. Temporary fixture controls cover a post-capture nested source
edit, source membership, provider/template changes, locked dependencies and
appearing Cargo configuration; live production sources are never mutated by
these controls.

This binding assumes inputs stay stable throughout provider replay, capture,
preparation and kernel checking. Endpoint hashes are not evidence of an atomic
or immutable snapshot and do not detect an edit-and-revert between checks. The
lane refuses observed drift without overwriting that change or automatically
recapturing. It does not claim unconditional captured-byte provenance.
The complete initial manifest remains in run scratch storage until cleanup; its
printed path permits copying it into diagnostic run evidence. Tracked inventory
persists repository input hashes and the exact optional-config path/check
policy. Private ambient configuration identity is checked during the run but
is not portable inventory evidence. A fresh checkout independently checks the
same output bytes without that private configuration.

The Formula-rooted capture retains 22 carriers, six generated formula projection
helpers and 39 function declarations. Nine Intuit carriers and ten Intuit functions have matching
Rust source origins and item patterns in the same crate. The preparation compares
their layout or body and ordinary attributes, imports `Intuit.Types/Funs`, and
emits ten kernel-checked function equalities in `Shared.lean`. The local
kernel/scoped capture has ten carriers, fourteen projection/scaffolding entries
and 45 function/global/trait/loop declarations. Its twenty-nine kernel
declarations retain exact source-item, full-span, ordinary-attribute and recursive
layout checks against the independently replayed Issy provider. Each of the
twenty-six selected scoped declarations binds its originating Belle LLBC identity
to the full Rust owner, source origin and span; same-named Tree and Term methods
remain distinct. Only the observed ten alpha-renaming cases and two record-pun renderings are normalized
for comparison, with simultaneous, collision/field-safe occurrence-exact checks.
Adopted local bodies retain their actual text except finite carrier/function
namespace qualification. Missing, duplicate or unowned references refuse.

Belle's generated
`Node`, `Formula`, and `Theorem` have different crate identities from the Issy
provider. Source-item and layout checks support explicit representation maps in
`Representation.lean`; recursive roundtrips, cache equations and theorem
accessor equations are proved there. Source contacts and all six projections
justify sharing only `Node`, `Formula` and `Theorem` across the two captures.
The merged modules contain 20 Belle carriers, fourteen projection/scaffolding
declarations and 74 function declarations. Error, formula-vector and formula-slice
maps and roundtrips keep every variant, cache and position. These maps leave atoms,
cached values and hypothesis order intact. The provenance checks do not prove
native DefId equality or compiler adequacy.

`FunsExternal.lean` models the four interpretation foreign operations and imports
the existing `Desc.StringModel` equality/clone definitions for the two separately
checked kernel foreign signatures. No stronger String/Str conversion premise is
introduced. The kernel raw `MaybeUninit` type template is retained as evidence;
any use by a retained generated type, signature or body refuses preparation.
Raw template axioms are never compiled.
`Result::err` returns `None` on `Ok` and `Some error` on `Err`; the captured helper
then calls the pinned standard `Option::unwrap`, retaining panic for `None`.
Its actual success payload type is `usize`. Exact guards cover both result
variants, that panic, and equal/unequal names. `str` equality returns decidable
byte-slice equality. The two String conversion operations use
the explicit `Belle.NamedFormula.Primitives` parameter with their actual
`String → Result Str` and `Str → Result String` signatures. Failure and divergence
remain possible. A correspondence premise can give successful conversion facts
for individual source atoms without globally identifying String with Str.

`inventory.json` lists every reached foreign operation, including pinned
collection models and erased drop glue. `RawTypes.txt`, `RawFuns.txt` and
`FunsExternal_Template.txt` retain the original Formula-rooted raw interface;
`KernelRawTypes.txt`, `KernelRawFuns.txt`, `KernelFunsExternal_Template.txt` and
`KernelTypesExternal_Template.txt` retain the separate local rule/scoped capture.
The template's declarations are an inventory, not compiled axioms. Translation
adequacy, native String conversion, UTF-8, allocation, drop behavior, scalar and
collection models, and machine targeting remain separate trust assumptions.
Capture and representation laws alone do not establish the compiler's semantic
correspondence or derivability of arbitrary generated theorem records; that proof
belongs under `Minerva.Verification.Belle`. Rule returns retain inner `RuleError`
refusal separately from outer Aeneas failure/divergence; capture does not assert
totality for cache-invalid generated records. `TermErasure` proves that actual
successful erasure of a tree admitted by exact formula, slot and cached-rule
equations yields history for the returned theorem, the advertised conclusion and
hypotheses contained in the input scope. The admission contains no erasure or
derivability premise. Complete raw erasure equations retain child refusal
precedence and the public inner-refusal-to-panic branch. `TermConstruction` and
`TermInstantiation` derive structural typing and admitted output scopes from
actual successful public constructor returns with admitted scopes and typed
inputs. Shifting and replacement cover arbitrary binder prefixes; admission
includes unused scope entries. Erasure totality remains separate, and root scope
and tree budgets alone do not bound subtree used support. The maintained family
still contains thirteen generated artifacts and introduces no new primitive model.

### Fresh-checkout regression tests

After committing the publication artifact, run from its repository root:

```sh
fresh_runs=$(mktemp -d)
./proofs/test-fresh-checkout.sh proofs "$fresh_runs/proofs"
# OPAMSWITCH must select the imported environment described above.
./proofs/test-fresh-checkout.sh regenerate "$fresh_runs/regenerate"
```

`test-fresh-checkout.sh` (retired) refuses a dirty source
checkout and clones its exact commit without local Git object sharing. The
proof route starts without `.lake`; the regeneration route clones and rebuilds
both translators and acquires the pinned sibling. Both routes materialize the
existing pinned Lean manifest and fetch upstream dependency artifacts; the
regeneration route also installs native Rust `1.98.0` and fetches the named-formula
wrapper's locked dependencies before its strict capture and fresh kernel check.
Neither copies ignored
`.cargo` configuration or project build products. Both finish by requiring an
unchanged checkout, and retain their build directories for inspection. Installed
toolchains, the selected opam switch, package download caches, and network
access remain prerequisites; this is a fresh-source test, not an offline or
hermetic-machine test. Allow several GB of disk and substantial time for the
first dependency and translator builds.

For the `Released` marker repair, `extract.sh` also translates a scratch-only
nested-marker probe derived from the same fail-closed `horatio` recognition. The
production and probe translations must be byte-identical in `Funs.lean` and both
external templates. `Types.lean` may differ only at the unique `_gate` field, from
`PhantomData G` to `PhantomData (PhantomData G)`. No probe artifact is checked in;
the executable relation is pinned to the translator pair and remains narrower than a
semantic adequacy proof. Horatio admits LLBC and each compared Lean file only through
a size-validated capability, and its CLI reads at most 64 MiB plus one sentinel byte
per artifact. It stages both rewritten LLBC documents as one private sibling directory
and publishes the fixed-name pair with one same-filesystem rename; a failed rewrite
cannot expose a partial bundle, and an existing destination is a refusal. The extraction
invocation uses the workspace lockfile, so this repair cannot resolve a different Rust
dependency graph during regeneration.

The same pinned invocation translates
`minerva/src/metis/dot_set/wire/pure.rs`, compares its generated `Types.lean` and
`Funs.lean` byte-for-byte with the tracked `Pure/` artifacts, and fails on any
Charon or Aeneas warning. It separately selects the production
`dot_set_from_prefix_with_budget_extraction_root`; Horatio validates the exact
non-deduplicated source graph and replaces only the unreachable promoted
empty-slice fallback that Aeneas otherwise lowers to bottom. Exact-anchor
normalization then reuses the canonical `Pure` and `Station` declarations and
qualifies four backend-shadowed monadic lifts. Any source, option, graph-shape,
or generated-anchor drift is a refusal. The `clock_mint_fold_extraction_root` contact composes
the production send fold with `Kairos::new`; its complete generated graph is
compared byte-for-byte with `Hlc/`. It also uses Charon's `--start-from` call-graph
selection on owned `version_vector_new_extraction_root`,
`version_vector_increment_extraction_root`, and
`version_vector_observe_extraction_root` contacts, plus
`version_vector_merge_extraction_root`,
`version_vector_meet_extraction_root`,
`version_vector_difference_extraction_root`, and
`version_vector_prefix_extraction_root`. These private wrappers call the
production operations and compare the resulting `VersionVector/` definitions.
The owned mutation contacts return the mutated vector, avoiding a proof-only
aliasing model. The prefix wrapper observes the returned tail
only through its length, matching the affine outer-cursor boundary. The generic
`dot_fun_insert_extraction_root`
similarly selects the shipped `DotFun::insert` without adding a `Clone` bound,
and its generated definitions are compared with `DotFun/`.
DotFun and VersionVector now independently reach the same Rust `Borrow` trait.
Regeneration requires those declarations to be byte-identical, removes the
DotFun duplicate, and imports the canonical VersionVector declaration. This is
another fail-closed module-composition repair, not translator adequacy.
`dot_parts_extraction_root` composes the shipped raw-parts constructor with the
shipped surrender to `RawDot`; its generated definitions are compared with
`Dot/`. `scholia_anchor_dots_extraction_root` selects the shipped anchor read
through an owned receiver. Regeneration checks shared Dot and Station
declarations before importing their canonical definitions; only the Scholia
store, mark, verge, iterator, and loop graph remain local.
`fifo_policy_extraction_root` composes the two shipped FIFO region predicates
with the shipped VersionVector read; its definitions are compared with `Fifo/`.
The snapshot reader root composes the production consuming cursor's scalar,
fixed-array, nested-remainder, and finish transitions. Its generated definitions
are compared byte-for-byte with `Reader/`. Executable Lean models implement the
two reached checked-slice operations and their take/drop algebra is proved.
The `decode_vector_frame` contact selects the typed production core used by
`decode_vector`: structural count decoding, entry-ceiling refusal, canonical
prefix parsing, and affine suffix retention in production order. Its generated
graph independently reaches Reader and VersionVector declarations.
Regeneration compares every shared emitted type and function declaration
byte-for-byte, retains only the new error type and decoder core, and imports the
canonical modules. The repair fails closed on declaration or ordering drift.
The reader and prefix contacts independently reach the same Rust decode-error
type. Regeneration fails closed on both surrounding declarations, removes the
reader-local duplicate only after its complete emitted declaration is
byte-identical to the canonical declaration, and imports `VersionVector.Types`
so the theorem modules compose. This is a module-composition repair, not
evidence that Aeneas preserves shared-type identity generally.
This is a tracked generated-model contact, not an adequacy theorem for Rust
`core::slice` or for the Charon/Aeneas translation.
`--write` is the only adoption path for any generated module.

`verify.sh` is the lane's review gate. It hashes the complete Verus
distribution, clears its root and solver redirects, delegates the Aeneas and
Charon pin checks to both extraction scripts, and selects the recorded Lean kernel and
Lake build explicitly through Elan. Before building, it checks every Lake git
dependency against the parent package's `lake-manifest.json`, rejects local modifications, and
validates every file-and-identifier touchpoint in `claims.json`. Query and
filesystem enumeration results are written to checked private temporary files
before iteration, so a failed producer cannot masquerade as an empty validation
set. It then
re-elaborates the unified configuration, rehashes source inputs, and builds all
proof libraries without a remote artifact cache. The default retains Lake's tracked local build outputs,
so unchanged Mathlib, Aeneas, and project modules are reused in the same way
that Cargo reuses unchanged crates. `verify.sh --clean` first
discards those outputs for a cold reproducibility check. Both modes run the
same extraction drift check, dependency and tool pins, Lean targets and axiom
guards, and Verus artifact; the cache changes performance, not the claim.
`VERUS_DIST` and `LEAN_ELAN_HOME` may relocate the pinned tool installations;
they do not relax any pin.

## Discipline

Proofs attach to the generated definitions through their stable
source-derived names, never to generated internals; `verify.sh` is the
complete gate, and a proof that breaks after
regeneration is a finding about the source, translation pins, or recorded
patches. Every hand-modeled
external is a definition with proved model-internal representation and
order lemmas (`Span/Proofs.lean`, the external-model section); those
lemmas do not prove correspondence with the Rust implementation. An
axiom is lawful only for an external no theorem reaches. Every current public
theorem declaration in the handwritten extraction tree has a `#guard_msgs` check that
pins its exact transitive footprint to the required logical axioms and any
explicitly named opaque capability. The publication's Unicode-aware census recorded 972
public declarations in 98 modules; generated `Types.lean` and `Funs.lean` files are
regenerated instead. The Vave boundary additionally enrolls its fourteen handwritten
modules in `minerva/tests/proof_hygiene.rs` to reject unguarded public theorems.
The guards fail the build on footprint drift. Completeness
for future public declarations still depends on the separate census until selects
a build-enforced discovery mechanism.
The Rust property tests and Kani harnesses over the same file stay in
force; the rungs are complements, never upgrades.

The `sed` passes in the extraction scripts are also part of a source-level
claim's trusted boundary. They repair generated declarations and derived
order implementations before the tracked files are compared or adopted.
The span theorem call graph excludes the derived-order definitions,
but that exclusion is an audited property of this proof set, not a
general proof that the patches preserve translation semantics.

## Snapshot cursor claim and boundary

`Reader.take_array_success` proves exact returned prefix bytes, exact suffix
advancement, frame-length conservation, and preservation of `CursorRep` over
the generated production function. `take_array_refusal` proves the exact
production error and, by result shape, the absence of a successor cursor.
`retain_suffix_success` proves byte-sequence prefix decomposition and rebuilds
the successor from the current suffix; no borrowed nested output enters cursor
state. `finish_iff` proves finish succeeds exactly at full consumption, while
`finish_trailing` pins the exact trailing-input error.

The same tracked graph now includes production `read_count`. `read_u64_success`
proves that an eight-byte prefix always yields a scalar and advances the cursor
exactly once. The preflight theorems pin the production ordering and arithmetic:
prefix refusal precedes policy, the item ceiling precedes the byte lower bound,
the lower bound saturates at `u64::MAX`, and only a rejected diagnostic narrows
to `usize` with saturation at `usize::MAX`. Acceptance returns the decoded count
and the unchanged successor cursor from the scalar read.
`MinervaExtract.ScalarCasts.usize_to_u64_val` makes the source's `usize` to `u64`
casts explicit and exact for supported Lean platform widths; the Reader proof
consumes that shared law rather than owning a parallel theorem.

`Reader.VersionVector.from_prefix_retain_suffix` composes the generated parser
and cursor contacts. A successful canonical prefix parse supplies an exact
header-plus-rows-plus-tail decomposition and a `CanonicalRep` witness for the
returned vector. Passing that tail's length to the consuming cursor carries the
witness across the boundary, advances by exactly the complementary prefix,
reconstructs a byte-equal tail from the cursor's own frame, and preserves
`CursorRep`. The theorem therefore needs no allocation-identity or
pointer-provenance premise.

`DecodeVector.decode_vector_frame_success` closes the production helper
contact. Success implies a structural count within the configured entry
ceiling, a canonical prefix parse, and the unique suffix-retention transition.
The result carries the canonical wire witness, the exact parser tail, and
`CursorRep` advanced by precisely the canonical prefix length. Separate
theorems pin the refusal order and error layer: count refusal precedes policy
and row decoding; an over-budget count precedes canonical parsing; parser
refusal precedes cursor retention; and retention refusal remains a cursor
error.

A direct extraction probe of the outer `decode_vector` adapter passes Charon
but triggers Aeneas internal assertions while translating public error
construction and the static-label match. The selected typed core is therefore
the current production contact. Extending the theorem through the adapter
requires a translator repair or a separate diagnostic-string model, not another
local composition lemma.

These are generated-model theorems over concrete executable take/drop models.
They do not prove allocation-origin provenance, Rust standard-library
adequacy, translator adequacy, correspondence between Rust's endian primitives
and their executable bit-vector models, operational allocation or work bounds,
the outer field-label adapter, reachability from the complete snapshot decoder,
or source-to-binary preservation. The
`u64::saturating_mul` model is an explicit external adequacy assumption,
alongside the two slice models. Shared-type normalization remains a separate
fail-closed translation repair.

## HLC rank capacity, normalization, and boundary

`Hlc.RankCapacity` proves the finite arithmetic core over natural-number ranks.
Its `Stamp` excludes the logical sentinel by construction, `BelowReset` carries
the strict reserved-target invariant, and the full-prefix and endpoint
recurrences attain `n * m + max d 1` and `n + max d m`. The least reset span is
exactly the ceiling division of the successor demand by the positive logical
capacity. These theorems do not identify the abstract checked terminal rule
with the shipped saturating fold.

`Hlc.mint_eq_packed` proves from the generated source contact that a physical
reading strictly greater than the optional committed physical position mints
exactly the shipped packed identity `(reading, 0, station, tag)`.
`Hlc.mint_invariant` derives equality of the complete `Result<U128>` stamp for
any two such prior positions. Logical saturation cannot fire in this branch:
the later reading selects the send fold's reset case before packing.

The theorem is conditional on a legal common reading above every compared
branch. It does not claim that `SystemTime` supplies such a reading on demand,
or that the extracted pure fold models the thread-safe clock's CAS realization.
The contact's `remote = none` is the shipped final `Clock::now` send fold.
`Hlc.SequentialTrace.ExactStep` owns the exact generated `Advance` and success
equality for each fold call. `FreshStep.toExactStep` is the normalized
later-reading specialization; low-reading packed calls retain their actual
logical result.
`Trace.reachable` composes either form without a second execution hierarchy.
This is a contention-free trace; it does not model CAS retries or shared-clock
interleavings.
`Hlc.MachineCapacity` instantiates the abstract rank domain at the machine HLC
bounds. `Committed` excludes `u16::MAX`, while `BelowReset target` carries the
strict rank bound that also proves physical headroom. `Hlc.PackedTrace` refines
an exact generated step with those two admission proofs. Its `Seed` selects an
explicit fresh fold call whose normalized result initializes the packed run;
the proof no longer identifies `Clock::new` with `(T0, 0)`.
`SendStep` specializes admitted generated calls to low-reading local sends.
`SendTrace` and `SendPrefix` make their exact length, endpoint, indexed
positions, rank progression, and source-derived reachability structural.
`Hlc.FrontierFamily.Branch` is a dependent receipt run over one owner-indexed
`ProducerState`. Its action list is definitionally the selected full-prefix
probe list. Each `ReceiveStep` uses one key from a common probe table for both
the extracted VersionVector observation and the generated HLC receive fold.
The common remote, every generated result, and the branch endpoint are typed
below one reserved target. Each receipt carries its committed current position
and the low-reading premise. The exact generated fold derives the packed
`max + 1` rank law; `Branch.rank_eq_receiveMany` composes those theorems over
the exact selected key list.
`CommonProbes` owns one exact generated `m`-send prefix per foreign author,
all indexed by the same normalized seed. Its remote positions and one-based
ranks are derived from those traces, so a free canonical-rank law is no longer
representable. Every branch also owns the distinguished author's exact
generated `d`-send prefix and begins receipts at its endpoint. Translation
commutes with the receive fold, so the positive maximum frontier attains
exactly the seed rank plus `fullDemand(n, m, d)`.
`Branch.vectorReachable` and `Branch.clockReachable` are projections of that
same run; callers can no longer pair unrelated reachable endpoints.
`Branch.exactHistory`, `Branch.stamp_eq_packed`, and `Family.stamp_invariant`
then give every frontier its exact thresholds and one complete fixed identity.
The generated common prefixes, distinguished prefix, and collision-free
nonzero roster are quantified before the frontier, and the state type fixes
its owning author. Legal time-source readings and protocol production of the
admitted traces remain explicit refinement premises. Normalized initialization
is an exact generated fold call, and the reserved target is the final mint
reading, so incompatible headroom and mint levels are unrepresentable in
`Branch`. Constructors must still discharge each fold's low-reading and
safe-prefix proofs; the shipped public operations do not return the abstract
terminal exhaustion result. The theorem does not extract the lock-free
producer or its atomic realization. The narrow
source target is the by-value `Producer<Clock<_>>`: its private owned clock has
no sibling handle, the shipped strong CAS is uncontended, and the implementation
samples physical time once before the retry loop. A later source bridge must
prove those facts rather than importing a general shared-clock model.

S610 closes the translator boundary with two source-identical Charon views.
The full non-deduplicated graph remains intact for exact recognition of the
owned carrier, the single time-source sample, the twelve-call atomic loop, and
the opaque method surface. A second graph selects the same roots and source
files while making `crate::kairos::clock` opaque. Horatio compares translator,
target, options, and root signatures, then parses both nonempty file tables as
unique numeric IDs and unique `(crate, local path)` identities. Every identity
retained by the opaque view must preserve the full view's embedded source or
explicit unavailable-source marker. Opacity may remove dependencies and
renumber survivors, so the relation is deliberately opaque-to-full rather than
table equality. The only permitted opaque Clock capabilities are
`with_default_config`, `observe`, `station_id`, and `now`. Horatio binds their
canonical inherent-method identities, safe Rust ABI, exact
`impl<TS: TimeSource> Clock<TS>` binder, `ToU16` constraints, shared receivers,
inputs, outputs, and public visibility in both graphs. A body-independent census closes every
inherent Clock method. A separate self-type census resolves trait
implementations, treats only `Structured` bodies as transparent, and refuses
every owned non-translatable trait method. Every populated trait implementation and every function
reference to one must resolve to a valid Self type. Each authoritative method
map entry must agree with the referenced function's trait-method kind, source,
and exact direct or default name identity, including the positional trait
method declaration, before capability classification. Independently, any
opaque function naming a concrete Clock trait implementation is refused,
regardless of locality metadata and even when it is not present in the
implementation method map. Every function sourced from a trait implementation
also resolves back through the exact authoritative map edge. These
checks prevent malformed extra Clock methods from
evading the closed capability surface. Each
opaque method must also be local, top-level, non-initializing, and body-opaque.
Populated
type, trait, trait-implementation, global, and function declarations at slot
`n` must carry numeric ID `n`; the translator's sparse null slots are accepted
as absence, never as unnamed declarations. Relevant type and trait paths must
resolve uniquely to those positional IDs, and each nested trait clause ID must
equal its binder slot.
This covers generic clauses and the implied clauses on trait declarations and
associated types.
Only then is the opaque view released byte-for-byte to Aeneas. Horatio does not
edit LLBC or present unsupported atomics as pure mutable state.

Opaque blanket implementations are treated conservatively. A generic or
otherwise unresolved Self type is refused when the function, implementation,
or implemented trait has the canonical owned-crate prefix. A concrete Clock
Self is refused regardless of ownership or locality metadata. Pre-existing
foreign opaque axioms such as `impl<T> Borrow<T> for T` remain in the external
capability inventory rather than the four owned Clock capabilities.

The generated Producer definitions prove successful sends preserve the owned
clock and copy returned knowledge into event dependencies. Successful receives
preserve clock ownership and return exactly the generated merge of local
knowledge with event dependencies. `Producer.Atomic` separately gives the
finite normal-return strong-CAS trace relation with explicit pre- and
post-state indices; every completed trace exposes the winning committed
position. `ClockConformance` connects only opaque `Clock.now` to minting, while
`ObservationConformance` connects `Clock.observe` and an explicit packed-stamp
position witness to receipt advancement. The split prevents a mint theorem
from acquiring receipt capabilities. The bridge validates the implementation
those premises refer to, but source identity is not semantic translation
adequacy and does not itself prove conformance, termination under contention,
panic or unwind behavior, or binary preservation.

`Producer.Frontier` composes those conditional contacts with the existing
frontier-indexed joint run. Each receipt is indexed by the exact admitted HLC
step and carries one generated Producer return, one atomic transition, source
knowledge equality at both endpoints, and the packed remote-stamp witness. The
full event dependency merge must therefore reach the same vector as the
admitted step. The recursive `Run` is indexed by the existing `JointRun`, so an
atomic receipt list cannot be paired with another frontier schedule. A named
`ObservationAlignment` premise requires a retrying normal return to end at the
admitted step position; it neither asserts first-attempt success nor follows
from by-value ownership. `BranchExecution` joins that receipt run to the final
generated mint and derives the canonical `(target, 0, station, tag)` identity
under explicit Clock conformance and denotational stamp agreement. A separate
`MintAlignment` capability requires the hidden atomic post-state to be exactly
`some (target, 0)`; canonical event packing alone is not used as a substitute
for that refinement. The layer does not construct these witnesses for every
frontier or prove their source existence.

`Producer.Exclusive` adds the R-181 lane beside that shared path. Windowed
runs make environment primary-word writes explicit per load-to-comparison
window while the diagnostic words stay quiet by construction, and the
universal theorem proves every run with a write-free first window is the
one-attempt run with the exact fold commit and unique post-snapshot. The ABA
witness separates comparison-point value agreement from the rely, and a
kernel-checked schedule shows one interfering write makes the retry branch
reachable. strengthens the same model without claiming termination:
strict abstract-rank growth makes a successful strong comparison certify that
its window was write-free, while any finite run whose initial state, remote,
and environment writes remain below one sampled reading returns and commits
the canonical `(reading, 0)` endpoint regardless of retries. The explicit
retry schedule inhabits this absorption theorem, so the result is not merely
an uncontended corollary. On the exclusive lane the alignment premises disappear: per-occurrence
exclusive conformance bridges, each conditional on its own opaque return,
yield windowed runs, and the composition derives every transition, endpoint,
and the mint's denotational stamp agreement through the universal theorem.
`Deliveries.toRun` and `BranchExecution.ofExclusive` then construct the
complete branch witness from initial state agreements, explicit normal
returns with their knowledge and stamp-position data, and the bridges. The
chain consumes each bridge as a family over the snapshots sharing its
admitted position, because the metric component is derived during
construction; no bridge quantifies one clock over readings. These bridges
are stronger assumptions than the shared path's conformance premises: their
discharge is the recorded exclusive-window ledger assumption, and deriving
them from safe ownership stays outside the lane.

`Producer.Calculus` adds the R-182 premise calculus over those bridge
propositions without discharging any of them. `Hlc.StampWord` first proves
the generated packer total with an exact closed-form 128-bit word and
injective in all four packed fields. On that base, the mint bridge is
proved equivalent, below one admissible reading, to its packed return
link: the run and window conjuncts are kernel-constructed routing, and the
packing equality is the one deductively contentful clause. The receive
bridge is proved constructible from one successful model fold, so its
proposition carries no return-binding content; the extra-logical receive
reading lives entirely in the ledger assumption, and the filler proof is
the drift guard that a future contentful receive conjunct must break.
Transport theorems show each bridge depends on its snapshot only through
the position, which is the exact admissibility proof for the snapshot
families `Deliveries` and `BranchExecution.ofExclusive` consume: one
representative bridge generates its family. The countermodel pair pins
the mint/receive asymmetry: a per-clock mint capability quantified over
readings is refuted against every successful opaque return, because two
enabled readings would force one pure stamp to pack two distinct physical
fields, while the same receive capability is kernel-derivable at a fresh
clock. Consistency here is per occurrence: each bridge instance is
interpretable at its own snapshot and reading, and no single
interpretation of the union across occurrences is claimed or possible.

The Producer tests exercise that residual path with `VirtualTimeSource`. The
bounded family witness enumerates all 23,904 branches for `N = 2..5`,
`m = 1..4`, `s = 1..4`, and every distinguished author. It uses ordered
exact-once full-prefix receipts through the shipped receipt-level contract and
checks exact dependencies, threshold answers, common local prefixes, complete
canonical stamp bytes, and within-history stamp uniqueness. This is finite
execution evidence, not a quantified refinement of the atomic `Clock`
realization.

## VersionVector claims and boundary

`VersionVector.merge_refines` states the representation theorem directly: two
represented abstract counter functions merge to their pointwise join.
`VersionVector.merge_pointwise_max` is its concrete denotation core, with
absent keys denoting zero. `VersionVector.merge_positive` proves that the same
operation
preserves the no-stored-zero invariant. The generated loop consumes one entry
from the finite modeled iterator at each continuation and therefore
terminates. These are contract-relative generated-model theorems. Interpreting
them as statements about the shipped source additionally assumes
Charon/Aeneas adequacy and the two fail-closed VersionVector merge backend
patches; their collection steps assume that the executable list definitions
faithfully state the client-observed `BTreeMap` contract. No independent source
verifier has yet discharged the merge body.

`VersionVector.Ordered` now names the separate collection observation required
by canonical encoding. `ordered_foldMax` proves that the modeled insertion fold
preserves strict station order, and `merge_preserves_wellFormed` combines that
result with zero elision. A generated merge of two `EncoderWellFormed` vectors
therefore satisfies the complete semantic encoder premise. Only the left
input's order is mathematically needed by the executable insertion model; both
inputs remain positive because every scheduled value can be inserted. Transfer
to Rust still assumes that ordered iteration and entry updates conform to this
list model.

The primitive constructor surface is selected independently through owned
wrappers. `new_wellFormed` establishes the complete semantic encoder invariant.
`increment_preserves_wellFormed` proves exact saturating increment replacement,
preserves positive counters and strict station order, and proves the returned
counter remains positive even at `u64::MAX`. `observe_preserves_wellFormed`
covers both branches: a strict advance replaces one binding with a positive
counter, while zero and non-advancing observations leave the vector unchanged.
`ConstructorReachable` records exact generated results for arbitrary finite
histories through these contacts, and `constructorReachable_wellFormed` closes
the invariant by induction.
The lookup and insertion contracts are executable ordered-list models; their
correspondence with Rust `BTreeMap` remains an explicit assumption.

The production property suite independently compares the wrapper's complete
ordered support against a linear `Vec` oracle and includes a fixture in which
each collision side wins, disjoint entries survive, and zero observations
remain absent. This is differential evidence, not a universal proof of the
standard library. The generated model has no failing or diverging result for
the modeled operations. At the Rust boundary, `merge` contains no explicit
panic, indexing, fallible arithmetic, or unwrap; cloning/inserting may
allocate, and allocation failure, allocator behavior, peak allocation, and
source-to-binary preservation remain outside this theorem.

The prefix-decoder contact is deliberately representation-first.
`VersionVector.Wire.extraction_root_success` and
`VersionVector.Wire.extraction_root_refusal` prove that the selector preserves
the generated decoder's result while observing an accepted tail only by its
length. `VersionVector.Wire.from_prefix_success_decomposes` proves that every
generated success factors through successful frame inspection and the exact
row loop initialized with an empty map. `CanonicalRows` retains each exact
twelve-byte row alongside its big-endian station and counter, requires positive
counters and strict source order, and erases to the returned ordered map.
`VersionVector.Wire.from_prefix_loop_rows` proves this relation by a decreasing
remaining-byte invariant; `VersionVector.Wire.from_prefix_success_rows`
composes it with frame inspection and proves that the complete input is the
validated five-byte header, exact row slice, and returned affine tail. The
fixed-width big-endian models are injective, so semantic station and counter
equality determines every row byte. `HeaderSem` similarly pins the version and
count encoding. `CanonicalRep` combines those facts with the returned ordered
map; `canonical_rep_functional` proves that the map has one accepted wire
prefix, and `accepted_prefix_unique` proves that any two parser successes
returning the same vector consume that byte-identical prefix.
`Reader.VersionVector.from_prefix_retain_suffix` then proves that the outer
cursor carries this canonical witness, advances by exactly the accepted prefix,
and reconstructs the same tail bytes from its own frame. The production length
check compares in `u64` before diagnostic narrowing, which is
behavior-equivalent for safe Rust slices and makes representability explicit in
the generated model.

The encoder contact makes its semantic domain explicit. `EncoderWellFormed`
separates positive counters and strict station order from
`EncoderRepresentable`, which requires an exact `u32` count and a complete
frame no larger than `isize::MAX`. The production API checks the latter domain
before allocation and reports typed count, layout, or reservation refusal.
`encoder_exact` follows the generated checked plan, fallible reservation,
header construction, map iteration, and fixed-width appends. It proves that an
admitted call returns `Ok` with the exact bytes. `encoder_canonical` packages
that successful result into `CanonicalRep` for the source vector.

The executable `try_reserve_exact` model takes the success branch and preserves
the vector value. It supports the functional successful-output theorem but does
not establish allocator availability or the Rust reservation failure branch.
The public Rust API nevertheless exposes that refusal without leaking
`TryReserveError`, and no partial frame escapes on any error.

Parser completeness closes the converse direction. `from_prefix_loop_complete`
proves that every ordered positive `CanonicalRows` witness is consumed exactly,
reconstructs its represented map, and returns the supplied affine tail
unchanged. `from_prefix_complete` composes that row theorem with exact header
preflight for an arbitrary `CanonicalRep` prefix. `from_bytes_complete` then
proves acceptance by the selected production whole-frame decoder when the tail
is empty.

`encoder_prefix_round_trip` and `encoder_round_trip` combine completeness with
`encoder_canonical`. Every admitted generated production encoding returns `Ok`;
the prefix decoder recovers the source vector and an empty tail, and the
production whole-frame decoder recovers the source vector. Together with parser
soundness and `canonical_rep_functional`, this gives the generated model one
relational specification for acceptance, canonical encoding, inversion, and
non-malleability over the admitted encoder domain.

`canonicalRep_wellFormed` erases the positive and ordered evidence already held
by `CanonicalRows` into `EncoderWellFormed`. Consequently every successful
generated prefix or whole-frame decode is semantically valid without another
row-validation proof. `merge_encoder_prefix_round_trip` and
`merge_encoder_round_trip` compose full merge preservation with the existing
codec results: callers supply well-formed merge inputs and only the independent
`EncoderRepresentable` premise for the merged result.

The generic round-trip result remains conditional on `EncoderAdmissible`; the
constructor and merge preservation theorems derive its semantic half for the
selected production operations. Meet inherits the independent encoder-capacity
bound from either input. Restriction inherits it from
`schedule.toFinset.card`, the distinct roster size, while its generated fold
proves that every output key belongs to that roster. The schedule may contain
duplicates in arbitrary order; only the existing normal-return adapter premise
connects this finite model to a generic Rust iterator. All results remain
conditional on the translation, ordered-map, scalar, slice, and
successful-reservation models. They do not prove allocator availability, every
encoder refusal branch, complete
malformed-input classification, operational work or allocation bounds, the
outer diagnostic-label adapter, reachability from
`EpochLedgerSnapshot::from_bytes`, source-to-binary preservation, or a
mechanized Rust-standard-library bridge.

`VersionVector/Exchange.lean` (S824 intake) states the topology
results of `MinervaOrder.FairClosure` at the generated `merge`. Canonical
vectors under the denotational order are a join-semilattice whose join is
the value the generated merge returns (`merge_ok`, `join`, the
`SemilatticeSup` instance), with the empty vector and a single observation
as a strict pair (`bottom_lt_unit`). Anti-entropy in which each station
replaces its vector by the merge of what it reads (`exchange`) has the
edge-nondecreasing tables as its common fixed points
(`commonFixed_exchange_iff`), the merge of the seeds that reach a station as
the least one above the seed (`exchange_leastCommonFixed`), the global merge
at every station after diameter many coverage rounds of a strongly connected
graph (`exchange_diagonal_of_diameter`), and a diagonal least fixed table
for every seed exactly under strong connectivity (`exchange_agree_iff`).
These are word-level theorems: no fairness, no potential, and no run
enters. Which schedules reach the least fixed table is not stated here; the
fair-run stabilization over canonical vectors is owed with a potential. They
are corollaries of the governed lattice-law theorems over the same roots; no
new extraction touchpoint is introduced, and no claim row changes. Nine
guards pin every public theorem footprint.

## DotFun duplicate-refusal claim and boundary

`DotFun.insert_policy` states the exact two branches of the generated generic
insertion root. If the ordered collection model finds the dot, insertion
returns `false` and the original store, including its held payload, is unchanged.
If the dot is absent, the payload is inserted at the modeled ordered position
and the operation returns `true`. The theorem quantifies over the payload type;
neither the Rust selector nor the generated Lean definition adds a `Clone`
bound.

This is a narrow occurrence-policy touchpoint, not the whole proposed
occurrence-to-policy refinement. It establishes duplicate refusal rather than
overwrite or ACI compression. Rust consumes the rejected incoming value and
returns only `false`; Lean does not model affine ownership, and the theorem
does not claim recovery or conservation of that rejected payload. Cross-key
collisions, logical-outcome typing, preservation of multiple occurrences, and
compression remain separate obligations.

The theorem is contract-relative to executable borrowed-lookup and insertion
definitions over the shared list-backed `BTreeMap` carrier and to the reused
NonZero comparison model for `Dot`. Transfer to the shipped generic Rust method
assumes Charon/Aeneas adequacy and semantic preservation of the fail-closed
ZeroablePrimitive field-name patch. A Rust test with a deliberately non-Clone
payload corroborates the type boundary; it is not a theorem about ownership.

## Dot identity-crossing claim and boundary

`Dot.parts_policy` states both branches of the generated identity crossing.
Counter zero is refused as `InvalidDot` carrying the unchanged station. Every
nonzero machine word produces a `Dot` carrying that exact word and immediately
surrenders to the exact `RawDot { station, counter }` supplied by the caller.
The theorem quantifies over the whole `u32` station domain: station zero is
accepted when the counter is nonzero because authentication is deliberately a
consumer-boundary law, not a `Dot` law.

This is a generated-model theorem over the shared executable NonZeroU64 subtype
model. Reading it as a shipped-source claim assumes Charon/Aeneas adequacy,
semantic preservation of the fail-closed ZeroablePrimitive name patch, and
correspondence between Rust `core::num::NonZero` construction/get and that
model. It does not establish the compiler's niche layout, authenticate station
identities, or reach a binary. The existing Rust tests independently pin zero
refusal, the whole station domain, and raw-coordinate round trip.

## Influence claim and boundary

`Influence.Exchange.horizon_merge_agreement` (S826 intake) states
what the shipped topology check decides. An `Influence` is a reflexive
relation over at most sixty-four stations, one `u64` row per reader with one
bit per source (`row`, `reads`); a well-formed relation over `n` stations has
its station count in range, every self-loop, and no row or bit at or beyond
`n` (`WF`), and denotes a reflexive graph on `Fin n` (`graphOf`,
`edge_graphOf`). The generated identity denotes equality (`identity_wf`);
the generated composition relates `u` to `v` exactly when some station reads
`u` first and is read by `v` second, and preserves well-formedness
(`compose_eq`, `compose_wf`); the generated completeness check answers
whether every station in range reads every station in range
(`is_complete_eq`); the generated product denotes the temporal product of
the declared rounds (`product_eq`, `denoteProduct`); the generated horizon
returns the least prefix whose product is complete, or none when no prefix
is complete (`horizon_eq`); the generated masked relation and word relation
denote the firing relation and the word relation (`masked_eq`, `word_eq`).
Every loop is proved by its invariant and a decreasing measure; no
collection model and no external function enters this slice.

The bridge composes the generated code with the semantic layer. The temporal
product of the denoted graphs is the number-level product
(`graphsOf`, `product_graphsOf`, `complete_graphsOf`), the word relation of
the denoted graph is the number-level word relation (`wordRel_graphOf`),
and agreement by a prefix is completeness of that prefix
(`AgreesBy`, `agreesBy_iff`, by `MinervaOrder.TemporalExchange.agree_iff_complete`).
So for every join-semilattice with a strict pair, the generated horizon is
the exact worst-case coverage-round time to agreement of the declared
sequence: `some r` means every seed agrees after the first `r` rounds under
every covering schedule and some seed does not after any fewer; `none`
means no prefix of the declaration agrees (`horizon_agreement`), and the
generated product with the generated completeness check decides agreement
for the whole declaration (`product_complete_iff`). `Influence/Exchange.lean`
names the join: canonical vectors under the generated `merge`, the strict
pair of `VersionVector/Exchange.lean`, so the shipped horizon is the exact
agreement time of anti-entropy over the shipped merge
(`horizon_merge_agreement`, `product_merge_agreement`). Sixty-nine guards
pin every public theorem footprint.

The boundary is the declaration. Which sequence a deployment realizes is the
caller's statement, never a claim; the theorems are word-level, so fairness,
potentials, and runs stay outside; relations without self-loops or with
stray bits lie outside the model and the shipped constructors never produce
them; the row width is the station bound, and a wider roster needs another
representation. The vector side inherits the executable ordered-map model of
the merge claim. The ledger row `INFLUENCE-TEMPORAL-HORIZON-GENERATED-MODEL`
records the six selection roots, the generated horizon, the three theorem
touchpoints, the audit and unit tests, and the pipeline needle.

The same session repaired the Ideal stanza of `extract.sh`: horatio's
wrapper-module census had refused the inherent-impl method shape the pinned
Charon emits for `Released::new` since the census length test was tightened,
and the synthetic fixture never carried that shape. The observed name has six
elements: the four module idents, one `Impl` element whose `Ty` carries the
impl block's generics and the `Released` type under `skip_binder` with kind
`InherentImplBlock`, then the method ident; no separate type ident precedes
the `Impl` element. The census now admits a free function directly in the
wrapper module or a method of an impl block directly in it, requires the
exact single-key `Impl` element and a terminal ident, keeps refusing a nested
submodule and a type ident before the impl element, and the fixture carries
the observed `Impl` shape.

## Declared-set claim and boundary

`Influence.Exchange.union_merge_agreement` (S827 intake) states what
the shipped decisions on a declared set decide. The generated `post` sets bit
`v` exactly when `v` is in range and reads some station whose bit is set in
the source word (`post_eq`), so it denotes the image of the denoted graph, the
one-round reach set of a station set (`Encodes`, `post_image`,
`encodes_singleton`). The generated `union` denotes the disjunction of two
relations and preserves well-formedness (`union_eq`); the generated
`union_all` folds it over the identity and denotes the static union of the
declared set with every self-loop (`denoteUnion`, `union_all_eq`). The
generated `is_strongly_connected` composes `n - 1` copies and tests
completeness (`is_strongly_connected_eq`), which is strong connectivity of
the denoted graph (`replicate_graphsOf`, `complete_replicate_iff`,
`is_strongly_connected_sc`). Every loop is proved by its invariant and a
decreasing measure; no collection model and no external function enters.

The bridge composes the generated code with the declared-set layer. A
declared slice is a labelled alphabet, letter `a` the `a`-th relation's graph
(`alphabet`, `union_alphabet`); the denoted union graph's edges are the
alphabet's static union with every self-loop (`edge_union_graph`), and
self-loops change no reachability (`reflTransGen_or_eq`), so strong
connectivity of the denoted union is strong connectivity of the alphabet's
union (`sc_union_graph`). Hence the generated `union_all` then
`is_strongly_connected` answers `true` exactly when some word over the set
has a complete product, and then a word of at most `2 n - 2` letters does
(`union_all_primitive`, by `MinervaOrder.DeclaredSet.primitive_iff_unionSC`
and `exists_complete_word`); and `is_strongly_connected` answers `true` on
every member exactly when every member is strongly connected
(`members_sc_uniform`), so every word completes within `n - 1` rounds
(`members_sc_complete`). `Influence/Exchange.lean` names the join: for
canonical vectors under the generated `merge`, the decision on the union is
exactly whether some word of at most `2 n - 2` rounds makes every seed agree
under every covering schedule, and `false` exactly when no word of any length
does (`union_merge_agreement`); the decision on every member is exactly
whether every infinite word has one uniform round bound after which every
seed agrees, and then `n - 1` rounds suffice (`members_merge_agreement`).
Thirty guards in `Declared.lean` and four in `Exchange.lean` pin every public
theorem footprint.

The boundary is the declaration and the decision. Which set a deployment
realizes is the caller's statement, never a claim. The exact adversarial
horizon over a set is a game on reach sets that the semantic layer states and
the crate does not ship: the crate ships the two decisions and their bounds.
Recurrence, fairness, and window disciplines are semantic-layer statements
over the same decisions and enter no generated function. The ledger row
`INFLUENCE-DECLARED-SET-GENERATED-MODEL` records the three selection roots,
the generated connectivity test, the four theorem touchpoints, the audit and
unit tests, and the pipeline needle. The influence horizon row was renewed
for the regenerated file, and every other row for the shared pipeline.

## Station removal claim and boundary

`Station.remove_refines_row` follows the owned station-local extraction root through
the shipped `StationDots::remove`. On canonical input, every generated branch returns
a canonical station denoting exactly the prior finite support with the requested
counter erased. The returned Boolean is exact membership, the floor never rises, and
removing a positive prefix counter retracts it to the preceding counter. The proof
covers exception removal, zero and empty-prefix refusal, prefix survivor parking, the
at-floor path, and `u64::MAX` without an overflowing parked range.

`Station.remove_accounting` derives the shared
`MinervaOrder.Amortization.remove_cert` equation from exact denotation. This is a
semantic funding certificate, not a runtime bound. Reading either theorem as a Rust
source claim assumes Charon/Aeneas, the recorded field-name repair, `RangeInclusive`,
and `BTreeSet` observational adequacy. The whole-`DotSet` map boundary, empty-row
deletion, receipt-role policy, allocation, unwind, aliasing, and source-to-binary
preservation remain outside the claim.

## Whole-set removal claim and boundary

`Station.dot_set_remove_spec` follows the owned root through the shipped
`DotSet::remove(Dot)`, borrowed `BTreeMap::get_mut`, station-local removal, and
conditional key deletion. Its premise is the executable map invariant: strictly
ordered station keys and canonical nonempty rows. The result preserves that invariant,
denotes exactly the branded `pure.FrameSupport` with the requested tagged identity
erased, reports exact tagged membership, and leaves every non-selected station row
unchanged. The selected key remains exactly when its resulting row is nonempty.

The executable list-backed map model does not establish Rust `BTreeMap` internals,
allocation, comparator implementation, aliasing, panic or unwind behavior. The claim is
store-role only and does not authorize subtraction from a grow-only receipt-role
have-set. Translation adequacy, the recorded field-name repair, collection-model
conformance, and source-to-binary preservation remain explicit boundaries.

## Whole-set merge claim and boundary

`Station.dot_set_merge_spec` follows the owned root through the shipped
`DotSet::merge`, ordered `BTreeMap` traversal, station lookup and replacement, and
the separately proved station merge operation. Canonical inputs produce a strictly
ordered map of canonical nonempty rows whose branded station-tagged denotation is
exactly the union of the two inputs. Equal counters at different stations remain
distinct identities.

The executable list-backed map and set models do not establish Rust collection
internals, allocation, comparator implementation, aliasing, panic, unwind, or
source-to-binary preservation. Translation adequacy, the recorded generation
repairs, collection-model conformance, and canonical-input premise remain explicit.
Intersection is a separate proof and claim.

## Guarded-release semantic minimum

`GuardedRelease.Semantics` totalizes ordered prefix-committing attempts over a
finite proof-keyed buffer. A successful scalar transformer requires the exact
key to be present, selected by the current chooser, and deliverable at the
current progress. It removes only that key, advances once for its resident
occurrence, and appends the exact progress-labeled release. The first refusal
is sticky; later input keys extend its exact remainder without changing state
or trace. `transform_append`, `transform_eq_attempt`, and `transform_assoc`
establish ordered semantic composition, not compactness or parallel work.

`GuardedRelease.Counterexample` checks the complete two-point progress order.
Its transition is extensive, stale is terminal, deliverable and stale are
disjoint, and their union is upward closed. Both occurrences are deliverable
at entry; releasing the selected first occurrence advances progress and makes
the second stale. The kernel theorem therefore rejects snapshot-positive
admission under exactly the generic gate laws.

`GuardedRelease.Scan` is the positive boundary. Every weighted occurrence is
always deliverable, `advance` adds its nonnegative weight over `Nat`, and the
dynamic chooser consumes the stable input order. `(count, weight)` with
componentwise addition is a constant-dimensional monoid summary. The proofs
establish concatenation, every prefix's exact scalar progress, dynamic key
order, complete scalar label reconstruction from retained occurrences and
their prefix summaries, and unbounded summary values. Finite progress is not a
premise for compact algebra.

These modules are handwritten semantics with axiom-footprint guards. They do
not select or model `Ideal`, pending `Vec` operations, `Kairos` comparison,
`Released` minting, or any Charon/Aeneas translation. Release authority must
cross those boundaries through a generated `Ideal` one-step contact and an
explicit observation relation.

## FIFO component claims and boundary

`Fifo.regions` states the two generated region predicates over the full sender,
sequence, and `u64` counter domains. A sequence is deliverable exactly when the
observed sender counter is below `u64::MAX` and the sequence is its mathematical
successor. A sequence is stale exactly when it is at or below that counter.
Consequently the regions are disjoint, every larger non-successor remains
waiting, and an exhausted counter admits no fabricated successor: sequence
`u64::MAX` is stale and not deliverable when progress is already at the ceiling.

`Fifo.advance_eq` selects the shipped owned `Fifo::advance` transition and
proves its generated result equals the executable ordered-map update.
`Fifo.advance_counter` proves the extensional contract: the named sender
becomes `max(old, seq)` and every other station is unchanged. The independent
Rust property compares the shipped transition with a linear `Vec` oracle
across biased existing-key, absent-key, no-op, insertion, and counter-ceiling
cases. `OrderedEntries.lean` owns the pure transition once;
`Fifo/Semantics.lean` retains FIFO aliases and wrapper laws, while the FIFO
component and Ideal release graphs keep separate collection-model correspondence
proofs.

The generated contacts reach `VersionVector::get`, `VersionVector::observe`,
and ordered `BTreeMap` lookup and insertion through the executable list-backed
finite-map model. Reading the theorems as source claims assumes Charon/Aeneas
adequacy and that Rust `alloc::BTreeMap` observations conform to that model.
The advance claim proves a gate component only. It does not establish that an
event was deliverable, selected, removed, or branded `Released`; it excludes
`Ideal`, allocation failure, unwind, and source-to-binary preservation.

## Checked correspondence ledger

The ledger stays outside production code in `ledger/claims.json`. The clean
cut archived the earlier correspondence ledger at the revision recorded in
`ledger/archive.pin` and started the live ledger with zero claims. Each claim
admitted to the live ledger records a theorem-facing contract,
scope and exclusions, logically assumed transfer premises, clause-addressable
evidence, independence rationale, anchored touchpoints, defeaters, aggregate
corroboration status, and review history. `verify.sh` validates the closed schema,
referential integrity, aggregate status derived from the recorded evidence,
repository-relative paths, identifiers, and SHA-256 anchors before running
extraction and proof checks. The latest review entry commits to the ordered
touchpoint digest set. A changed source, generated definition, executable
external model, theorem, test, harness, or translation pipeline therefore
cannot retain a recorded `current` status without a new reviewed commitment.
Live proof and test outcomes remain
the responsibility of the proof lane, not facts inferred by the JSON schema.
Other proof families, including Intuit, Belle and Intuitif, have owning proof maps
and capture inventories without implicit admission to this selected registry.

This is a drift detector and review index, not a semantic bridge. A matching
digest proves identity and freshness, not statement correspondence. The
generated byte-for-byte check, Lean kernel, Rust evidence, and explicitly
assumed translation and external-model edges retain their separate grades. Span
and Pure are direct file inputs; the other contacts use private proof-selection
roots in production Rust.

## Epoch coverage and basis construction boundary

`EpochBasis.Coverage.cover_spec` follows the actual production coverage prelude.
Canonical text and move contexts make it total. Its indexed result preserves the
full shadow and checked seal, records the exact canonical text/move/protocol
union, and encodes refusal priority: foreign seal, first missing delivery, then
first post-seal coordinate. `cover_retains` proves ownership preservation for
every normal return without canonicality assumptions. `incomplete_missing` proves
that its positive counter is inside the sealed prefix and absent from that union.
`beyond_exceeds` and `accepted_bounds` give denotational bounds for ordered joins.

The private Rust `CoveredShadow` keeps the owned shadow and computed context bound
to the borrowed seal through materialization. The private-field vector `Excess`
witness serves both bound checks. `VersionVector.Bounds` proves its exact first
match, station minimality, and bounded successor. The protocol insertion loop and
floor/high-water observations reuse the canonical Station proofs. Public APIs,
error priority, serialization, and runtime observations remain unchanged.

`EpochBasis.constructor_subject` follows the separate production constructor and
preserves the exact text, moves, map, and full seal. Its opening is the actual
merged context floor. `constructor_spec` proves totality for canonical contexts;
`Certified` and `certify_erases` retain the actual result through dependent erasure.
Passive `Dotted` reads need no store operations; construction and mutation retain
their original constraints.

`EpochBasis.Refound.translate_spec` follows the actual frozen-map read. Under the
queried station's live-count bound it is total, retains compacted-entry precedence,
and gives exact positive, bounded, station-preserving window images. The production
materialization cursor calls this read. `Materialization.carry_exact` proves its
exact subsequent state transition; `carry_spec` derives totality, `carry_retains`
preserves state on every normal return, and `emitted_spec` identifies the actual
image, filtering condition, predecessor anchor, and rank. Rank construction uses
the existing timestamp packer proof, including rollover and saturation.

`EpochBasis.SlotFold.root_exact` connects the actual `ConsignmentParts::carry`
selector to a finite materialization fold over actual borrowed cursor reads.
`root_spec` supplies totality and canonical visible output under finite traversal
and per-visited-station live-count bounds. Initialization, buffered emission,
exhaustion, and an empty root have direct theorems. This uses executable vector-pop
and nonzero-saturation models, with exact Dot-key replacement in the existing
collection model. Constructor/mutation validity and native traversal adequacy remain
separate obligations. Arena properties compare every emitted slot and exhaustion
against an independent vector observation.

`EpochBasis.SlotTraversal.root_trace` now derives that source Trace from a finite
structural arena interpretation. Exact node lookups, ordered child IDs, fragment
widths, and vector-capacity bounds replace the successful-execution premise.
`next_spec` preserves the thread and computes the denotation's exact head/tail;
`consignment_spec` composes this traversal with the actual materialization root,
requiring live-count bounds at every visited station for materialization totality.
The proof preserves source saturation and permits repeated finite subtrees.
It does not derive the structural predicate from native constructors/mutations,
or infer identity uniqueness or agreement with the authoritative Rhapsody walk.
At most eight fragments of at most 64 slots imply a 512-slot buffer. The general
structural predicate requires explicit buffer capacity without that fragment-count
limit. A separate theorem proves the first-shift failure above the 64-bit width.

The actual `build_from_fragments` constructor now passes pinned Charon and Aeneas
through a concrete owned fragment-vector selector. Explicit indexed base collection
and aggregate accumulation avoid higher-order lowering failures while retaining
source chunking, allocation, and metadata operations. Seven allocation laws prove
exact append/reuse, sentinel refusal, preservation of prior node interpretations,
and the actual empty constructor's structural witness. Three chunk laws preserve
the partial tail and prove progress; a bit-count law gives exact population count
bounded by 64. Two panic literals receive explicit kernel-checked length proofs,
eliminating the backend's native decision axioms without changing their bytes.
Scholia and construction share the same executable `Result::ok` definition in
`ResultModel`.

Aggregate refresh now has exact leaf/internal sum laws with checked Usize bounds,
whole-thread update semantics, and structural preservation. Constructor preparation
preserves the exact base sequence and ordered index replacement. The complete
source leaf-step theorem composes chunking, cloning, allocation, indexing,
refresh, and level append, establishing a fresh bounded leaf interpretation and
preserving prior interpretations. Nine guards cover this composition boundary.

The complete leaf pass now carries a capacity budget for every remaining chunk.
Its exact leaf-effect certificate yields an ordered represented forest, the
original fragment-slot expansion, consecutive live IDs, preserved arena prefix,
and exact leaf count and traversal work. The initialization theorem composes
actual chunk creation and the empty initial level, deriving its capacity from the
input slice. Ten guards cover the pass and its certificate consumers. Per-leaf
index replacement remains exact, including repeated base dots.

The complete parent-update loop now proves exact writes for the borrowed child
suffix, including repeated IDs. Its four guarded laws retain every node kind,
cached aggregate, unselected parent, and other thread field, preserving prior
finite tree interpretations. Child bounds are explicit; parent validity remains
an obligation of the enclosing constructor.

One complete internal-node body now composes cloned child IDs, fresh allocation,
parent assignment over the original group, exact aggregate refresh, and output
append. Its certificate retains exact old-node parent changes and new-node fields
while preserving structural interpretations. Three guards cover this boundary.

The recursive `Measured` predicate additionally requires exact cached counts at
every node and descendant. Nine guards establish measured leaf forests, transport
count correctness, reconstruct ordered child reads and sums, and certify a source
internal-node step from a measured forest and aggregate budgets. Cached visibility
counts every mask bit. Source mask certificates and exact sequence preservation
identify it with the original input's true-flag count.

The complete internal and outer loops now establish global arena bounds, decreasing
levels and a measured root. Concrete owned-vector selectors reach the production
coalescer and builder, preserve the original slot sequence, and expose actual
cached root fields with disjoint NIL/live cases. Source certificates derive mask,
count and traversal premises; the conservative input-slot node budget remains
explicit. Emitted visible support is finite and bounded by the original input's
visible occurrences, and by cached visibility for the same input index. The
constructor bound retains the actual thread and materializer return, with empty
support at NIL and a bound by the live root's cached field otherwise. Duplicate
or omitted images can make these bounds strict. Arbitrary iterator implementations,
mutations and authoritative walk provenance remain separate obligations.

Finite emitting occurrences now retain original source positions and their exact
generated images. Their quotient by equal station-tagged images is equivalent to
the constructed visible support, including an exact cardinality and representative
law. Output count equals emitting-occurrence count exactly in the absence of
image collisions. An observation factors uniquely through the output exactly
when it agrees on equal-image occurrences; collided positions cannot all be
recovered. This is an explicit set-level contact with the quotient semantics,
not a proof transfer from Cubical Agda or a dependent-family descent theorem.

The extraction lane compares 15 type and 56 function declarations exactly with
Station/VersionVector/Hlc before importing them. Pinned repairs match the main lane's
NonZero field names, Ord::max projection, and mutable-closure return carrier.
Nine controls test fail-closed normalization. Optional operations and nonzero
construction/comparisons use shared executable models. Rust properties corroborate
bound witnesses, refusal priority/recovery, accepted seal identity, and opening.

These results do not yet compose the full `EpochShadow::consign` operation or prove
full `Recension::consign_store`, global map validity, input-store coveredness, witness minting,
restore authentication, or native Rust adequacy. Protocol bounds at seal creation
remain a separate premise. The concrete borrowed cursor and direct thread-input
fold pass both pinned translators. `Rhapsody::from_parts` retains the reduced
iterator-clause failure documented in `probes/consignment/mod.adoc`; DotStore
GAT/RPITIT enters later at pair construction. Lifetime-specialized
lowering still loses required regions. No opaque store or lifetime-erased model,
Cubical proof transfer, or dCBPV cross-kernel transfer is asserted.

## Epoch claims and boundary

`Epoch.address_parts_policy` follows the nominal `EpochAddress::try_from_parts`
door across the full `u64 × u32 × u64` input domain. Generation zero has
precedence and returns `ZeroGeneration`. A nonzero generation with counter zero
returns `ZeroDeclarationCounter` carrying the exact station. Two nonzero words
produce an address with the exact generation, station, and counter. Station
zero remains accepted because authentication is a consumer-boundary law. This
reuses the executable NonZero model and does not prove `core`, compiler niche
layout, wire framing, caller authentication, or `Adopted` provenance.

`Epoch.latch_policy` follows a source selector whose requested address comes
only from `&Adopted`. It proves bottom latches that address, a matching latch is
idempotent, and a competing address returns the exact
`EpochAdoptionMismatch` without changing progress. After either outcome,
deliverable is exact address equality and stale is its complement. The
coordinate predicate is separately proved equivalent to structural
`EpochAddress` equality.

The separate `Epoch.adoption_prunes` contact follows the generic public
`Ideal<T, EpochGate>::adopt_epoch` path through `advance_progress` and
`Vec::retain`. On success it proves that pending storage is exactly the
source-ordered winner subsequence, preserving multiplicity and opaque payload
values. A mismatch leaves the complete `Ideal` unchanged.

`Epoch.candidate_insert_policy` and `Epoch.candidate_registry_singleton`
establish the private registry's construction boundary. Every selected write
derives its key from `Declaration::address` and moves that declaration and its
adoption round into one `CandidateState`; fresh construction yields exactly
that singleton. In Rust, the registry map and candidate entry are private,
insertion is the only write door, and removal consumes the complete entry.
The generated theorem states the door's exact normal-return policy. It does
not make arbitrary forged Lean registry structures well formed or prove
`alloc::BTreeMap` itself.

`Epoch.Snapshot.rehydrate_checked_sound` follows the concrete core shared by
the public `Epochs::rehydrate_crash_only` and `Epochs::rehydrate_recorded`
boundaries. Every success records the exact generated
roster and widened-horizon checks, then proves that installation copies the
snapshot's roster and active family exactly while preserving candidate
key/declaration agreement. The theorem requires that registry invariant of the
input snapshot.
`Epoch.Snapshot.snapshot_assembly_registry` follows the typed assembly helpers
used by the production decoder after row and cross-row validation. Given a
valid candidate registry, the exact generated construction produces an inert
snapshot with the supplied active family and an open window preserving that
registry invariant. The production
decoder now separates candidate-row parsing, transactional ordered registry
commit, and typed window/snapshot assembly without buffering a second row set.
The reader, count-preflight, and nested-vector admission subgraphs are now
translated and proved separately. The exact production helper used by
`decode_vector` has canonical affine success and ordered refusal theorems. The
outer field-label adapter and complete `decode_window` graph remain outside the
contact, so complete byte-to-snapshot reachability remains open.

`Epoch.fresh_latch_provenance`,
`Epoch.StabilityProvenance.fresh_latch_denotational_provenance`,
`Epoch.StabilityProvenance.reachable_fresh_latch_denotational_provenance`, and
`Epoch.successful_mint_provenance` follow a selector that delegates to the real
public `Epochs::adopt` method. A winner fixed by that call requires a complete
confirmation join, a witnessed stability watermark covering that join, and the
deterministic maximum candidate under the shipped rank-and-address key. When every
retained report satisfies the ordered sparse-map contract, the generated watermark
fold preserves that contract and the coverage decision proves the complete join lies
pointwise below the witnessed watermark. The latch owns the selected declaration
rather than only its address. Every successful mint clones that declaration into the
opaque witness, derives the registry fold address from it, checks any tagged admission
against this station's arrival evidence, folds the exact local adoption report through
the paired winner round, and marks the window adopted.

The concrete-vector stability constructor, both attributed report doors, and both
membership-narrowing doors now form an explicit generated lifecycle. Construction
establishes ordered retained maps and an empty attestation relation; reports preserve
both invariants for arbitrary incoming schedules; abandonment never changes the
retained report map; every attested member remains abandoned; and every refusal
returns the exact input state. A property test checks that the concrete-vector
extraction contact agrees with the public generic constructor, including duplicate
collapse and roster ordering. The finite-history `Reachable` relation turns those
transition facts into the retained-map and membership premises consumed by downstream
proofs. Durable restore is not a `Stability` source contact here: a caller that
rebuilds from durable reports must enter through the same constructor and report
doors, or supply a separate provenance bridge.

The fresh-latch theorem is deliberately separate from the successful-mint
theorem. Extracted structures can encode an arbitrary registry or an already
fixed winner without its history, while safe Rust values cross the private
registry, lifecycle, or snapshot decode boundaries. Transfer therefore keeps
two explicit envelopes: candidate registries are not forged extracted records,
and a pre-existing fixed winner was earned by the same latch policy. Current
state cannot reconstruct the historical winner witness. The theorem does
not re-prove declaration creation, peer testimony, delivery authenticity, or
remote honesty.

The Epoch models are executable normal-return models whose digests are
ledger-bound. They do not prove Rust collection implementations, destructor
execution for removed payloads, allocation failure, panic or unwind behavior,
later release ordering, compiler preservation, or source-to-binary transfer.
Source transfer remains conditional on Charon/Aeneas and the recorded
collection, Option, and NonZero conformance assumptions.

### Direct Verus source-rung ruling

A bounded tool-fit probe against the pinned Verus
`0.2026.08.09.92f466f` found no honest annotation-light path to a direct
source theorem for the current `merge` body:

1. Cargo-Verus verifies an opted-in smoke function, `BTreeMap::new`, and
   `BTreeMap::clone`, so the failure is not a general Cargo-Verus setup error.
2. The standalone frontend rejects the production loop pattern
   `for (&station, &count) in ...` because reference patterns are unsupported.
3. With only that pattern simplified in a disposable probe, the pinned Vstd
   has no specification for `IntoIterator` on `&BTreeMap`, even though it has
   an assumed specification for `BTreeMap::iter`.
4. `BTreeMap::Entry`, `entry`, `and_modify`, and `or_insert` are unsupported.
   The verifier suggests `assume_specification` declarations; those would add
   assumptions for the decisive update boundary, not verify it.
5. Cargo-Verus's attribute frontend panics in rustc while translating the
   borrowing-iteration and entry shapes. The standalone frontend reports the
   unsupported operations normally, so the panic is an additional integration
   defect rather than the only blocker.

No diagnostic source annotation, alternate implementation, or Verus-specific
dependency was retained. In particular, `merge` was not rewritten to use
`iter`, `get`, and `insert`, and no `update_max` helper was introduced merely
for the verifier. Such a rewrite would change the shipped implementation to
fit the tool while still relying on Vstd's assumed `BTreeMap` specifications.

The direct-source rung is therefore *no-go on the current pin*. Reopen it only
if a pinned verifier can ingest the exact production loop and entry update, or
if the project separately decides that a small production refactor plus
source-facing proof annotations is worth owning. A successful rerun must still
report Vstd's collection specifications as assumptions until their connection
to the production `alloc::BTreeMap` is mechanically justified.

## Open mathematical questions

These are proof obligations, not defects hidden by the passing gate:

1. What executable relation should connect a valid Rust `Span` to the
   generated Lean `Span`, including the `NonZeroU64` representation and
   Rust's constructor-only `start <= end` invariant? The current `Valid`
   predicate states the latter inside Lean but does not prove the relation.
2. Which observation relation should compare Rust `Option` and `Result`
   returns with Aeneas's outer `Result` effect? The existing totality
   theorems exclude `fail` and `div` in the generated model; they are not
   runtime-totality theorems.
3. Should `abuts` mean strict disjoint adjacency, or the current
   saturating-successor predicate that also accepts the overlapping
   `u64::MAX` boundary? The implementation and theorem agree; the algebraic
   vocabulary is unresolved.
4. Before any theorem uses generated `Ord`, what evidence is sufficient for
   the order-helper patch: a direct Lean characterization, differential
   tests against Rust tuple order, or removal through an upstream fix?
5. What evidence should discharge the VersionVector merge theorem's remaining
   standard-library
   collection boundary: a validated `alloc::BTreeMap` model, a verifier-owned
   collection specification, or a narrower representation theorem over the
   exact clone/entry/iteration observations used here? The current source
   theorem and differential oracle deliberately do not choose among them.

## Canonical prefix codec algebra

`Span/Codec.lean` separates three success obligations: every admissible
canonical frame decodes before an arbitrary suffix; every successful input is
the canonical encoding followed by the returned suffix; and every successful
value is admissible under the caller's budget. It derives the exact success
biconditional, suffix stability, budget-monotone success under upward-closed
admission, injectivity and prefix-freeness under a common budget, exact-buffer
decoding, and closure under sequential composition with independent budgets.
Nine compile-failing axiom guards pin the derived theorems to no axioms or
`propext`. This module remains generic; `HaveSetAdapter` instantiates the
canonical-byte and materialization boundary. Neither layer proves an
operational allocation bound.

## Shared-allowance consuming codec

`Span/Consume.lean` extends the algebra to a decoder that returns the exact
remainder of one shared budget as data. Conservation is an equation,
`cost value + remainder = budget`, never a bound: a decoder cannot silently
burn slack, and sequential composition threads the first frame's remainder
into the second frame under a single allowance, closing the composition
boundary R-136 left at independent budget pairs.

Each theorem names the algebraic law it spends. The four laws (round trip,
canonical success, static soundness, exact conservation) are stated over a
bare `Add`. Fit-soundness is derived, not axiomatized: conservation already
witnesses the fit. Sequential composition spends associativity; the identity
codec spends the unit; left cancellation enters exactly where the remainder
must be the one the algebra determines --- the success normal form, budget
extension (`decode_extend`: the new remainder is the old plus exactly the
extension), and the composite round trip. Commutativity, subtraction, a
primitive order, and antisymmetry appear nowhere. Erasing the remainder
recovers the three-law codec, so injectivity, prefix-freeness, and
exact-buffer decoding transfer. Over `ℕ`, `Fits` is `≤` and truncated
subtraction computes the unique remainder on the fit domain. Twelve
compile-failing axiom guards pin the footprint to subsets of `propext` and
`Quot.sound`. The shipped pure core returns this remainder in a distinct
success carrier, so the canonical decoded value remains budget-independent.
The generated entry-point theorem proves exact conservation and derives
`Fits`. It also connects the generated admission-cost helper to the same
canonical frame cost. `Pure/Encoder.lean` supplies exact whole-frame emission,
and `Pure/Prefix/Laws.lean` packages the complete bounded consuming-codec laws.
The checked adapter then materializes those bytes to the unique canonical map.

## The orchestra

`Span/Orchestra.lean` composes budget-gated stages whose budgets come from
three different places: a threaded allowance (the consuming codec, embedded
by `orchestrated`), a budget minted from a previously decoded value
(`minted`), and a cap re-issued per item of a decoded count (`reissued`).
The design law: where a stage gets its budget is typed wiring, not algebra.
Each success records a local accounting fact in its own carrier; there is no
global conservation equation across currencies, because a minted budget is
issued from a decoded value, never carved from the outer stock.

The mint is an ordinary function with no homomorphism, injectivity, or
order law, and the minted composite spends no algebra at all: the
intermediate context is computed from the decoded value, so nothing needs
identifying (contrast threading, where left cancellation identifies the
intermediate remainder). Tail safety is structural --- a mint's domain is
the decoded value --- and `tailInvariant_iff_factors` proves the raw
suffix-aware form equivalent. The re-issued cap is never decremented: it is
a repeated specification, not a depleted stock, with per-item exact
accounting and the count-linear total (`reissue_total_le`) living in a
separate ordered layer. Two kernel-checked refusals pin the anti-patterns:
an absorbing top defeats cancellation, so an unbounded budget is a tagged
absence of a gate; and addition is not dominated by join, so total spend
and cap envelope stay two summaries. Erasure recovers the three-law codec,
giving injectivity and prefix-freeness on a common admission fiber.
Amplification envelopes (`size_le_envelope`, `superadditive_sum_le`)
compose monotone per-stage bounds into an input-length bound.

The layer also pins why the dependent wiring is lawful. The type-level
structure `minted` instantiates is the branchwise dependent Kleisli
extension for exception-shaped effects (`depExtend`, with its agreement and
uniqueness laws): the dependent continuation is owed only on the success
branch, so no condition on the producer appears. The tempting guards are
refused kernel-checked: over `Option`, thunkability is exactly
never-refusing (`thunkable_iff_total`), so it would exclude every decoder
that can refuse, and centrality is vacuous (`central_vacuous`), so it
distinguishes nothing. Twenty-one compile-failing guards pin the footprint to
subsets of `propext` and `Quot.sound`. No claim covers failed executions,
allocation, or the shipped decoders as instances.

## Compact canonical rows

`Span/Rows.lean` models a row as a bounded floor and a list of bounded,
nonempty closed runs. The endpoint obligations live in the run type; the
remaining `Canonical` predicate states only that the first run clears the
prefix and adjacent runs leave a strict gap. It derives global separation,
exact exceptional cardinality, and total denotation cardinality
`floor + cost`. Its `Contains` predicate is the operationally honest semantic
view. The accompanying `Finset` is proof-only and is never an input to an
executable normalizer, so a floor near `u64::MAX` remains one number rather
than an attempted enumeration.

The `(start,len)` wire view has an explicit guarded-difference validity
predicate. Conversion to and from closed runs is inverse, and a valid wire
length is exactly the closed interval's cardinality. Nine axiom guards pin the
theorems to subsets of `propext`, `Classical.choice`, and `Quot.sound`.

The shipped pure decoder has a Vec-only canonical re-encoder and its
exception-dot admission cost. Property tests generate canonical multi-row
frames and check exact consumed-prefix reproduction, summed cost, exact-cost
replay, and refusal one budget unit below that cost.
Aeneas translates these methods into the tracked `Pure/Funs.lean`.
`Pure/Cost.lean` proves the generated indexed admission-cost loop computes the
flat semantic charge exactly when it fits `U64`. One guarded canonical-erasure
theorem identifies that charge with `CanonicalFrame.cost` for generated values,
raw canonical wire frames, and bounded-codec conservation. `Pure/Encoder.lean`
proves the generated station scan, checked count conversion, station and frame
headers, exact run slices,
and complete encoder emit one total canonical flat-frame spelling. The
executable shared-Vec iterator replaces the former encoder axiom; derive-only
sinks remain axioms. These private helpers remain excluded from the Creusot
reading, while the decoder's existing obligations stay proved. The generated
Lean decoder theorem establishes outer-effect totality and canonical meaning
for every success. `Pure/Prefix/Bytes.lean`, `WireState.lean`,
`Completeness.lean`, and `Laws.lean` close accepted-prefix decomposition,
bounded reverse acceptance, and the complete consuming-codec laws.

## Signed-envelope claim and boundary

`Envelope.Admission.admits_iff_forkFree` (S834 and intake) states
what the shipped admission decision decides. A `SignedEnvelope` records, for
at most sixty-four stations, the raises of a tail that may raise a head's
target and those that may lower it, one `u64` row per head (`raiseRow`,
`lowerRow`, `allowsPos`, `allowsNeg`); a well-formed envelope over `n`
stations has its count in range and no arc at or beyond `n` (`WF`), and
denotes a signed graph on `Fin n` (`envelopeOf`). The generated queries decide
the denoted arcs (`positive_eq`, `negative_eq`); the generated admissions add
one arc and preserve well-formedness (`allow_positive_eq`, `allow_negative_eq`);
the generated `inhibited` denotes the heads with a negative arc from another
station and the generated `retaining` the stations with a positive self-arc
(`inhibited_eq`, `retaining_eq`); the generated `admits` decides that the two
sets are disjoint, which is the semantic `Safe` predicate (`admits_eq`); the
generated `refusal` answers `none` exactly when the envelope is safe and
otherwise names a negative cross arc into a retaining head (`refusal_eq`); the
generated `union` denotes the union of the two denoted graphs (`union_eq`); the
generated `is_monotone` decides the absence of negative arcs
(`is_monotone_eq`). Every loop is proved by its invariant and a decreasing
measure; no collection model and no external function enters this slice.

The bridge composes the decisions with the semantic law. Acceptance by the
shipped `admits` means that for every choice of heights and every inflationary
network whose raw signed arcs lie inside the denoted envelope, no seed forks
under unit updates (`admits_forkFree`) and every seed reaches the least fixed
point above it on every fair schedule (`admits_leastClosure`); on active
stations the decision is exact (`admits_iff_forkFree`, by
`MinervaOrder.SignedEnvelope.safe_iff`). A refusal is a carrier: the
inhibited-station network on the refused pair realizes the envelope and forks
(`refusal_forks`), and so does some realization whenever the decision answers
`false` (`admits_false_forks`). Acceptance by `is_monotone` extends the
least-fixed-point guarantee to the jump discipline (`is_monotone_leastClosure_jump`).

The boundary is the declaration. Which arcs a door can show is the caller's
warrant; the decision is exact for the declaration and says nothing about a
realization that violates it. The law is universal over realizations: a
concrete network inside a refused envelope may still converge, and the
decision does not test one network. The exact law for the jump discipline on
chains above height one is not stated; `is_monotone` is its sufficient rule.
Claim `SIGNED-ENVELOPE-ADMISSION-GENERATED-MODEL` records the eleven selection
roots, the generated decisions, the theorem touchpoints, the audit and unit
tests, and the pipeline needle.

 adds `Envelope.Certified`: raw and operational certificates supply the
containment premises with their observation made explicit. Operational admission
checks the canonical unit target and transfers along equality of action families.
The fixed-input merge instance connects the generated pointwise-max theorem to a
proved raw envelope under a full-box encoding contract, with separate unit and
jump closure guarantees. The original certificate interface leaves the raw
decision claim unchanged. Its source interpretation retains the version-vector
collection-model boundary and normal-return partial correctness. See the integration note (`docs/metis-signed-certification.adoc`, archived)
for the exact scope and remaining analysis obligations.

The subsequent execution integration adds the actual causal gate advance selector to
VersionVector's extraction lane. `Execution.Certificate` binds evaluator, actions, and
representation in its type and proves composition over generated calls. `BoxEncoding`
discharges full-box representation using generated constructor histories;
`CausalAdvance` derives the caller's envelope through the min/max expression fragment
and proves finite histories and covering/fair execution results. These are recorded in
`CAUSAL-ADVANCE-EXECUTION-GENERATED-MODEL`, separately from the scalar envelope
checker. Successful generated evaluation is proved; the R-174 transfer to Rust remains
normal-return partial correctness. No Horatio repair is required for this selector.

## Issy bisimulation checker

See the [Issy reading map](../Issy/README.md#bisimulation-certificates) for
the focused `extract.sh --spoiler` replay and the proof from checker acceptance
through Or's packed query binding, resource checks and evaluation.

## Concrete Petri cycle

`minerva/src/metis/petri/cycle.rs` is an internal compiled application of the shared
firing kernel. Its owned state retains all three `u64` token counts; owned action
and error values avoid the unsupported borrowed executor graph. The selected
root passes its actual derived equality, one-token invariant, and default
cancellation callback, and the `NoTerminal` designation to the same generated
explorer proved in `Kripke`.

`Petri.Cycle.certificate` is constructed against `Kripke.enumerated` for that
exact generated model. It relates the independent natural-number cycle to all
of its represented successors. The decoder is injective, initial and row
exhaustion are exact, and every callback returns normally on all machine inputs.
Off-domain overflow remains a typed refusal, rather than an absent token edge.
`complete_safe` and `violation_path` transport actual `check_cycle` results to
the relabelled reachable Petri system; `no_violation` rules out an invariant
counterexample for this fixed model. Under `NoTerminal`, `complete_no_terminal`
reads a complete run as the absence of a reachable terminal marking, and
`no_stuck` rules out a stuck result. `complete_deadlock_free` states the same
fact in the declared net's terms: no reachable marking of the net is terminal. Incomplete results still establish no
completion, and the proof does not promise adequate resources for every limit.

The claim retains translation adequacy and the explorer's collection models.
It does not refine the borrowed executor, a native binary, arbitrary callbacks,
or physical evolution. The existing full-executor mutant and overflow tests
remain independent regressions. The detached Petri feasibility probe now copies
the additional compiled module and its locked property-test dependency closure;
its original borrowed extraction root still has the documented translator gap.

## Conditional hybrid action interpretation

`Petri.prepare_hybrid_iff` composes the existing generated dense preparation
with `MinervaOrder.PetriNet.Hybrid.Model.Action`. The success equation retains
both result layers and the returned scratch marking. Widths, row agreement,
budget, representability, physical guard/reset agreement, and valid complete
states remain explicit. This is a success-only interpretation theorem; the
physical premises are not facts supplied by the generated token kernel.
`prepare_reachable_hybrid_iff` discharges target representability from a proved
reachable capacity bounded by `U64.max`; it retains the independent budget and
physical conditions.

`Petri.accepted_action` constructs a dependent semantic witness with the exact
decoded source and action and its valid target. A subsequent witness can use
that target as its source. These three guarded declarations add no generated
types, selectors, lowering repair, or source-assurance claim. In particular,
they do not establish a Rust ODE checker, borrowed commit protocol, or dCBPV
effect interpretation. See the hybrid handoff (`docs/mary-petri-islands.adoc`, archived)
for the concrete-caller boundary and the erased-newtype obligations.

## Exact affine delay checking

The canonical Kripke extraction also selects the complete public
`AffineSegment::check` call. It uses bounded canonical rational content and
strictly positive rational duration, with widened arithmetic and reduction
before endpoint representability. The unit-velocity profile admits exact
contact with one and refuses overshoot. An unrepresentable exact endpoint is
a separate error; no approximation or fixed time grid is introduced.

`Petri.Affine.check_spec` proves normal return for all four raw `u64` inputs
and specifies each result boundary. `check_sound` preserves the raw source
and duration and relates the actual returned endpoint to a positive real
hybrid segment for every fixed marking. `check_canonical` establishes
coprimality of all three returned fractions. Thirteen exact guards cover
these results and their arithmetic and constructor lemmas.

The affine graph introduces no external model or translation repair. Private
`Positive` values erase to `U64`; constructor equations establish positivity.
A named `AffineContent` field avoids accessor/projection ambiguity after
lowering. Explicit matching avoids opaque library combinators. The pinned
backend's `NonZeroU64` niche pattern remains unsupported by direct extraction.
The immutable segment carries data, not commit authority. Borrowed execution,
event selection, general numerical solvers, dCBPV interpretation, and native
adequacy remain outside this contact.

## Owned Petri execution

The production extraction selects `handoff.execute`, a concrete owned caller
of preparation and application with a pure replacement decision.
`Petri.Execution` proves normal return under explicit shape premises, ordered
selection refusals, cancellation, provider failure, and exact committed fields.
Refusals can change scratch without changing the committed marking, local
value, or firing budget. A commit returns the retired local value and charges
one firing. Shape and context preservation support two actual generated calls,
including a second decision computed from the first returned state.

The separate `Minerva.Verification.PetriScratchUniformity` correspondence proves
scratch-independent typed preparation outcomes under equal valid widths.
`PetriPreparationUniformity` uses the actual generated preparation return and
reconstruction function to preserve the full ready packet, or each real scratch
owner on refusal. Its handoff observation retains net, complete marking, actual
affine local content and allowance. Shape closure lifts equal action and pure
`Decision` histories to equal typed outcome words and projected final states.
The actual candidate remains owned throughout. These field equations do not
prove serialized LLBC admission, arbitrary provider conformance, native borrow
or allocation behavior, or a finite quotient of native execution states.

`Petri.Execution.accepted_commit` returns hybrid action evidence whose type
requires its target to equal the actual returned marking and decoded local
value. The place domain stays fixed across executions. Physical validity,
guard, and reset agreement are explicit premises; pure replacement correctness
does not establish them. Eleven exact axiom guards cover the caller and bridge.
The separate generated-model claim excludes arbitrary provider effects,
unwind/destructors, net admission, live delay commitment, source-language
interpretation, and native adequacy. Public Rust APIs and translator pins are
unchanged.

### Detached diagnostic

Run `python3 proofs/MinervaExtract/probe-kripke-model.py petri-owned --output <new-directory>`
from the repository root. This diagnostic copies the same production closure
as `petri`, including its locked property-test dependencies, and selects an
thin wrapper of the same production `handoff.execute` caller.
The caller returns its execution after selection refusal, cancellation,
provider failure, and commit. Commit also returns the retired affine content.
The supplied replacement exercises ownership; it does not certify a physical
reset or delay. Four native controls cover those outcomes, refusal precedence,
partial scratch writes, and reuse of the returned execution.

The execution now separates immutable net metadata from private mutable state.
Checked lookup copies the transition descriptor; the firing handle borrows only
marking, candidate storage, local state, and remaining budget. Explicit refusal
propagation avoids the pinned backend's ill-typed `Try` residual for a borrowed
return. Cancellation uses the handle's ordinary scope exit. No new allocation,
owned-token API, external model, or translation repair is needed.

All 71 detached tests, Charon, and Aeneas pass. The two unmodified generated Lean
modules also typecheck against the repository's pinned proof dependencies.
The probe requires generated definitions and any imported external templates;
a fully modeled graph need not emit templates. Its report fingerprints sources,
tools, logs, and artifacts and retains `assurance: false`. Both Petri kinds copy
the module tree of `minerva/src/metis/petri.rs`, found by following its `mod`
declarations, so a new submodule cannot leave the copy stale. A test compares
that tree with the tracked Petri sources.

Two kinds record known limits of the pinned Aeneas. The unchanged Permit
doctest labels its steps with a borrowed `&'static str`; the `permit-owned`
control replaces only the label with an owned enum and translates. The `petri`
explorer fixture drives the borrowed executor and has no complete-source
refinement claim. For these two kinds the Rust tests and Charon must pass, and
Aeneas must exit with status 2 and exactly the pinned errors (message, source
file, and compiler source). For `permit` these are one value-type assertion and one
projection error. For `petri` they are nested borrows at net validation, one
value-type assertion, two projection errors, and three bottom-value assertions.
The report records them under `limit`. Another stage,
another exit status or signal, another error set, or a successful translation
fails the probe, so a toolchain change that moves or lifts a limit is noticed.

Check this template-free output separately, from the repository root:

```sh
petri_probe=/absolute/path/to/probe-output
mkdir -p "$petri_probe/lean-check/Model"
cp "$petri_probe/generated/Types.lean" "$petri_probe/generated/Funs.lean" "$petri_probe/lean-check/Model/"
cd proofs
LEAN_PATH="$petri_probe/lean-check" lake env lean --root="$petri_probe/lean-check" -o "$petri_probe/lean-check/Model/Types.olean" "$petri_probe/lean-check/Model/Types.lean"
LEAN_PATH="$petri_probe/lean-check" lake env lean --root="$petri_probe/lean-check" "$petri_probe/lean-check/Model/Funs.lean"
```

Emission success alone does not establish well-typed generated definitions or
semantic correspondence.

The intentional API change is `PetriFiring<'e, 'n, X>` to
`PetriFiring<'e, X>`. Derived debug output reflects the separated state and
the handle no longer prints net metadata. Runtime refusal order, cancellation,
provider error and unwind, retired-value return, and successful-firing budgets
are preserved. Next, bind the actual returned execution to the semantic state
relation before adding typed action/delay commit and dependent acceptance.
Hybrid delay accounting remains explicit future work: the existing budget
counts successful firings only.

### Complete public affine client diagnostic

[`petri_affine_contact`](../../minerva/examples/petri_affine_contact.rs) is an executable
client of the public fixed controller/plant API. Its `run` constructs an owner
through `Execution::start`; `continue_to_contact` retains the first actual
record, selects only after commitment, captures the returned owner's normalized
content, and returns the complete owner with the selection and any second
record. The continuation preserves the owner's net lifetime. Records remain
historical data; selection reads `Execution::local` on the returned owner.

From the repository root:

```sh
cargo run --locked --no-default-features --example petri_affine_contact
cargo test --locked --no-default-features --example petri_affine_contact
python3 -B -m unittest discover -s proofs/MinervaExtract/probes/petri-lowering -v
python3 proofs/MinervaExtract/probe-petri-lowering.py \
  --aeneas-root "$AENEAS_ROOT" \
  --root affine-contact-example --root affine-contact-continuation --root fusion-start \
  --output /absolute/path/to/new-external-output
```

| Root | Selected boundary |
|---|---|
| `affine-contact-example` | The actual example's constructor and dependent continuation |
| `affine-contact-continuation` | The same continuation, starting with an existing owner |
| `fusion-start` | The production fixed owner's constructor |

These roots are opt-in; the probe's original default roots remain unchanged.
Example extraction includes the production Minerva dependency. Admission
requires the final LLBC to contain the actual local example bodies and the
transparent `fusion::Execution` callees from the repository source. An
intermediate library artifact or an opaque replacement cannot satisfy that
check. Every translation enables Aeneas `-checks`; successful output must retain
the selected definitions and compile fresh `Types` and `Funs` with warnings
denied, excluding cached project oleans. `--root commit` supplies an independent
positive control through the same generated-module checks.

Nine native controls cover first refusal and cancellation, zero-duration
selection, second cancellation and resumption, both reset continuation choices,
controller firing accounting, and normalized full-width rational selection.
They supply runtime regression evidence. The governed replay extracts the real
example and its production callees through Charon. Pinned Aeneas refuses the
complete root at the fixed constructor's global reference and the
continuation-only root at `PetriFiring::preserve`'s mutable-borrow copy. The
separate constructor reproduces the global-reference refusal; the commit
positive control passes checked translation and both fresh Lean stages.
Neither client root currently supplies a generated Lean correspondence.

The diagnostic retains
`assurance: false` and records source/tool identities, commands and failures.
Unsupported source shapes remain a blocked result with exit 1; they do not
become successful limit checks. No generated model, source-transfer claim,
native ownership theorem, tool pin, or public API is adopted by this diagnostic.

### Public finite presentation boundary

[`minerva::presentation`](../../minerva/src/presentation.rs) exposes the existing model
trait as `SurfaceModel`, with `Successor`, `Final`, admitted `ClosedView`, retained
executions, terminal classification and inspectable typed refusals. Potentia
path and incidence types retain their original identity. The explorer, invariant
policy, search limits and verdicts remain private. The implementation and
canonical extraction selectors retain their `kripke` and `kripke_quiver` paths;
re-exporting them establishes no additional source-transfer or native claim.

The [public example](../../minerva/examples/presentation.rs) recomputes complete marking
successors through the shipped `PetriNet`, independently of the proposed carrier.
The [external boundary controls](../../minerva/tests/presentation.rs) use only public
routes and retain non-Clone actions, occurrence words, Potentia type identity,
source binding, root separation and typed refusal coordinates. Canonical
regeneration and the existing correspondence guards govern the implementation.
See quiver execution (`docs/metis-quiver-execution.adoc`, archived) for the API and
paired Alma intake. The six actual Alma presentations and their cover/refusal
controls remain required acceptance work; this Minerva example does not replace
them. No proof inventory or assurance scope is widened by public visibility.

### Potentia word and path-map extraction

`extract-potentia.sh` replays the actual `potentia` package with the existing
pinned compiler and translators. Its roots select quiver admission, the owned
word constructor, expanded-length preflight, expansion, prefix accessor and owned
composition, plus path-map construction, receiver-bound `map_word`, and the
private `then_checked` helper called by native `PathMap::then`. This helper keeps
the Boolean carrier-refusal branch, composes all object and generator images,
and calls the actual map constructor for final incidence admission.
The same lane selects the private `map_nerve_checked` helper, its pure typed
`map_cuts` loop and actual nerve construction and reindexing, including path
vertex access, segment copying, and complete cut translation. An extraction-only
local forwarding root keeps Affectus's production `SimplexMap::new` reachable:
the pinned Aeneas prepass filters otherwise unreferenced foreign functions.
Its generated constructor and both validation scans are required by replay.
Generated definitions and the sole
`Option::ok_or` external interface are compared byte-for-byte; the external
binding reuses `OptionModel`. There is no generated-code rewrite. `Potentia`
is an explicit Lake target and the replay is enrolled in `verify.sh`.

Handwritten [correspondence](../Minerva/Minerva/Verification/Potentia/README.md)
belongs to `Minerva.Verification.Potentia`. It proves exact successful image
admission, full preflight completion and full-size capacity refusal. Proof
refinement and its erasure use `ResultModel.Dependent` on the actual generated
values. This is a generated-model/source-selection contact, not a new governed
ledger claim or a proof of the whole path-map or Vav interpretation API.
The nerve correspondence separates checked path incidence, complete cut
admission, and checked simplex maps. Their combination establishes total
reindexing, exact subwords and cuts, capacity preservation, and complete
certificate erasure. Nerve mapping proves exact aggregate substitution and every
prefix-expanded cut. Naturality consumes four actual returns; full aggregate fit
supplies both routes. Global target incidence remains an explicit premise.
The standalone `potentia` namespace and the older Kripke extraction's
`minerva.potentia` namespace remain independent generated carriers. The optional
`Minerva.Verification.Potentia.KripkeBridge` proves reversible carrier conversion
and exact quiver/path constructor correspondence, including complete results and
refusal fields. Direct source annotations under `potentia_direct_extraction`
rename only the extracted `Endpoint` and `PathError` enums to `PotentiaEndpoint`
and `PotentiaPathError`. This avoids the pinned discriminator attribute's global
instance-name collision when both models are imported, without changing the
native API, the Kripke names, generated definitions by hand, or tool pins.

`AENEAS_ROOT=/path/to/pinned/aeneas proofs/MinervaExtract/extract-potentia.sh --probe-native-then`
also selects the public native composition wrapper. It currently exits at the
pinned Aeneas error `Unsupported operation: &raw const` for the conversion in
`ptr::eq(self.target, next.source)`. This diagnostic does not adopt generated
files. The normal replay selects the actual helper, with no pointer primitive
added to the external interface. The optional `MapCompositionGuard` proof uses
the existing native carrier-identity contract to connect the supplied Boolean
to owner equality; validity, targeting, comparison adequacy and faithful
generated payloads are explicit premises.


The normal replay also runs a separate full-root Charon extraction selecting the
public composition wrapper. A bounded, explicit-input projector checks compact
source, selected-declaration and metadata pins before emitting
`Potentia/OwnerContact/Artifact.lean`. Its handwritten value semantics lives in
`Potentia/OwnerContact/Fragment.lean`; conditional correspondence and controls
live in the optional `Minerva.Verification.Potentia.OwnerContact` and
`OwnerContactExamples` leaves. The generated artifact retains the constructor,
wrapper and helper operations plus four independently decoded supported
mutations. It is separate from the normal Aeneas `Types`/`Funs` models.

The original contact derives loaded comparison operands, exact Boolean
forwarding, false-before-numeric refusal, complete constructor outcomes and
conditional helper/wrapper success from actual decoded instructions. The added
`OwnerContactOutcomes` and `OwnerContactOutcomesExamples` leaves give universal
erased-event value equations for decoded helper 30 and public wrapper 9. For
every explicit oracle and complete loaded map record, execution at `fuel + 512`
and `fuel + 527` reduces to `checkedValue` and `wrapperValue`; the helper
equation covers both Boolean branches, complete typed `Err` payloads and outer
failure or divergence. Successful-run inversion
recovers the actual oracle rows and complete returned record, including endpoint
references, boxed dimensions, arrays, padding and lengths. The bounded
`admittedRows` example remains a successful-row witness, not a general native
simulation.

The owner-observation theorems are parametric in explicit `Oracle` contracts.
Their equations erase events and establish no native trace, termination,
resource bound, pointer/borrow/unwind/framing/role fidelity, source-to-LLBC or
decoder fidelity, or native numeric-callee behavior. Reference/dereference and
storage, borrow and unwind behavior remain abstract observations. The projection
does not repair Aeneas or change the external pointer interface. The six
optional leaves have 93 exact guards: 36 Fragment, 8 Artifact, 23 OwnerContact,
8 OwnerContactExamples, 8 OwnerContactOutcomes and 10
OwnerContactOutcomesExamples. They remain outside the public proof aggregate.
The six-leaf strict build is listed at the [contact boundary](../Minerva/Minerva/Verification/Potentia/README.md#selected-llbc-owner-contact).

`test-emit-potentia-owner-contact.py` receives the same explicit LLBC, pins and
source paths and an explicit scratch output directory. It checks positive
replay, metadata/label and provenance rejection, malformed encoding,
independent operation mutations and encoding-independent emission. The input
bound is 16 MiB, and output checks compare deterministic Lean data rather than
whole-file LLBC bytes or historical output paths. Normal extraction and these
controls must succeed before `--write` adopts any artifacts.

The replay separately selects native `PathMap::map_nerve`, preserving the original
native composition root set. `emit-potentia-nerve-owner-contact.py` checks the
actual wrapper, both accessor bodies, resolved calls, instantiated signatures,
field metadata and seven source bindings before emitting `NerveArtifact.lean`.
The new `NerveFragment` checks normal operand origins, moves and whole result
forwarding. Its retained unwind instructions are outside the semantic claim.
Supported normal-operation controls are independently redecoded; a supported
cleanup-only mutation can preserve normal contact with refreshed test provenance,
while stale production pins refuse it. This does not certify cleanup execution.
Before drift checking or adoption, the replay compiles the finite model, produced
artifact and generated controls with the existing pinned Lean toolchain and
strict flags in a fresh Std-only scratch closure. Emitting an expected control
equation alone does not count as checking it.

The new projector bounds input at 16 MiB, raw traversal at 400,000 nodes and
128 levels, selected instructions at 256, and each output at 8 MiB. It checks
remaining traversal capacity before queuing children. Resolved output paths
must differ from one another and all admitted inputs, including hardlink aliases.
Both outputs are staged before publication. An ordinary second-install failure
restores the first output; restoration failure returns failure and retains a
backup when available. Publication assumes one writer and is not crash-atomic.

The optional `NerveOwnerContact` leaf supplies complete loaded nerve snapshots
and refines the actual generated helper guard through explicit native identity
and faithful decoding premises. It adds no pointer primitive, native execution
axiom or normal-lane external. The private cuts helper now forwards its existing
typed error instead of calling `expect`; admitted prefix completion excludes that
branch after aggregate success. A prefix-expansion error in a malformed
private/generated state changes from formatting panic to typed expansion failure.
Tool and dependency pins are retained.

### Quiver admission diagnostic

Run `python3 proofs/MinervaExtract/probe-kripke-model.py quiver-lock-owned --output <new-directory>`
from the repository root. Its thin root uses the actual one-acquire lock model,
two complete state labels and one generator. It calls `ClosedView::new`, admits
an initial root and exact path, and checks the interpreted action and endpoints.
It does not run the explorer or make a terminal or native-lock claim.

Run `python3 proofs/MinervaExtract/probe-kripke-model.py quiver-lock-bound-word --output <new-directory>`
for the positive control. The same actual model and complete presentation call
`ClosedView::interpret_word`, which constructs its path on that view before
rechecking every occurrence and retaining the returned owned actions. Word
admission errors precede model calls; rechecking reports the first failing
generator. The execution borrows the view and outlives its input word. Root
admission remains separate. The arbitrary-path entry keeps its exact-carrier
guard and original error variants. Both modes share the complete quiver input
policy below; positive translation failures have no known-limit exception.

The detached crate copies the actual Kripke, lock and quiver-adapter module
trees, including their Rust controls. It also copies Potentia and Affectus
module trees and their unchanged manifests into sibling crates. Only those
exact local package identities and dependency edges are admitted; other local
dependencies, identity drift and missing modules refuse preparation. Existing
Permit and Petri modes retain their registry-only closure. Charon explicitly
includes the companion implementations in its selected root closure. Module
path overrides refuse preparation, including raw identifiers, comments and
nested conditional attributes.
Companion `package.default-target` and `package.forced-target` also refuse by
presence; dependencies must use the same built-in host target as the root.

Before and after each stage, the quiver profile rechecks the selected source
closure and its exact detached input inventory. New build scripts, source or
configuration inputs refuse the run; only the fixed diagnostic outputs and
compiler/translator output trees are excluded. Cargo's ancestor and Cargo-home
configuration lookup slots are fingerprinted for presence and content drift.
This diagnostic refuses top-level config `include`, `paths`, `patch`, `source`
and `replace` by presence, including empty values. These keys can introduce
transitive configuration inputs or override the copied-local and locked-registry
dependency closure, which this profile does not admit.
Custom intermediate build directories and standard-library rebuild selection
also refuse by presence in configuration and inherited or configured environment.
Cargo intermediates use the fresh detached target tree, which cleanup removes;
additional standard-library source and dependency inputs are not admitted.
Custom Miri compiler, source and sysroot-cache selectors (`MIRI`, `MIRI_LIB_SRC`
and `MIRI_SYSROOT`) also refuse by presence in inherited or configured environment,
including empty values. Charon retains its existing pinned-toolchain default
Miri setup.
Configured `HOME` refuses by presence so nested Cargo keeps the fingerprinted
configuration lookup. Configured `CARGO_HOME`, which pinned Cargo itself rejects,
also refuses before stages. Inherited home selection retains its existing
validation and relative-path resolution.
Compiler, wrapper and linker overrides and custom rustflags also refuse by
presence in configuration and inherited environment, including empty values.
Flag refusal covers build, target, profile and host tables and Cargo environment
equivalents. Response files and external implementations selected by flags are
not admitted.
Custom code-generation backends and target specifications refuse by presence,
including parsed profile selectors, `build.target`, Cargo environment
equivalents and `RUST_TARGET_PATH`. The native and Charon stages use the pinned
compiler's built-in host target; external backend libraries and JSON target
files are outside the admitted input set.
The native Cargo stage uses the resolved toolchain compiler after revision and
executable checks. Its path, bytes and version are recorded, and its identity is
rechecked at stage boundaries. Charon retains its own wrappers; the adjacent
driver selected by its launcher is also explicitly pinned and rechecked.
Configured or inherited Cargo runners also refuse, including nightly host
channels. Caller/configured private `CHARON_*` controls and
`CARGO_PRIMARY_PACKAGE` refuse; the pinned launcher and Cargo supply their own
child controls. The public `CHARON` binary selector remains subject to pin checks.
Configuration contents are not logged. See the
[Cargo configuration reference](https://doc.rust-lang.org/cargo/reference/config.html).
Stage-boundary checks detect persistent drift; they do not prevent transient
input changes or execution within a stage.

Admission separates the complete row sweep, each row, occurrence matching and
owned action collection into private functions with one loop each. The initial
scan returns validation rather than a borrowed vertex; the path scan returns
owned indices and its target before constructing the borrowed path. These
boundaries preserve query order, first-end truncation, refusal precedence and
non-`Clone` actions without adding an opaque translator model or changing the
carrier check. Constant per-element empty options avoid a closure in admission.
Concrete error matches retain the original variants without callable enum
constructor shims. Rechecking borrows model, quiver, slots and admitted actions
directly. Potentia validates each source endpoint before its target.

At the pinned compiler and translators, all 126 detached Rust tests and Charon
pass. The retained LLBC contains structured bodies for the actual adapter
constructor, root, path and interpreter, Potentia's quiver/path operations and
the lock transitions. This root selects no Affectus operation. Aeneas completes
preprocessing, then exits with status 2 before emitting Lean:
`Unsupported operation: &raw const (*_5)`, source `kripke_quiver.rs`, compiler
source `interp/InterpExpressions.ml, line 1468`. The retained span identifies
the interpreter's exact-carrier check. The previous outer-loop, early-return
and borrowed-witness join errors no longer reproduce. This mode requires the
new precise stage, status and single error;
changed diagnostics or successful translation fail the diagnostic and require
reassessment. The report fingerprints the copied manifests and sources,
selected LLBC, tool identities and logs, and retains `assurance: false`.

The positive word control passes Rust, Charon and Aeneas and emits four Lean
modules. Byte-exact copies of its generated definitions typecheck against the
emitted external templates used as declared axiom interfaces. Those templates
leave two external types (`IntoIter`, `MaybeUninit`) and five functions
(slice/array equality and inequality, array iterator construction and advancement,
and `Option::ok_or`) uninterpreted. This checks generated typing under those
declarations; it supplies no implementation or correspondence proof for them.
The positive report requires nonempty generated definitions and any imported
templates, fingerprints all artifacts, and retains `assurance: false`.

Together these controls establish a successful construction-bound route and
the remaining arbitrary-path symbolic-translation boundary. Neither supplies
a generated-model correspondence theorem. Interpreting the external boundaries
and proving actual admission/root/path correspondence remain next steps.
Native-prefix custody additionally needs an operational covering relation and
independently checked store/history agreement.

Run the harness controls with
`python3 -B -m unittest discover -s proofs/MinervaExtract/probes/kripke-model -p test_probe.py -v`.
They cover copy/dependency closure, input drift, exact stage failures,
unexpected-success refusal, report artifacts and process cleanup.

## Kripke claim and boundary

`Kripke.check_total`, `Kripke.complete_sound`, `Kripke.complete_final`,
`Kripke.violation_sound`, and `Kripke.stuck_sound` connect the shipped bounded
explorer to `MinervaOrder.Spine`. The generated search is generic over its
`Model`, `Invariant`, and `Final` instances, so the theorems quantify over every
instance whose model and invariant calls answer (`Total`), whose designation
calls answer (`Answers`), and whose equality answers of `true` are literal
equalities (`EqSound`). A complete run covers every state reachable from an
enumerated root through enumerated steps, read as the spine's interior at each
root, and the designation accepts every such state without an enumerated step
(`complete_deadlock_free` is the interior form). A violation trace is an
enumerated path to a state the invariant refuses with the returned diagnostic.
A stuck trace is an enumerated path to a state whose row is exhausted and which
the designation refuses. An incomplete verdict claims nothing. Each generated loop has one lemma with the charged work, the
scanned prefix, or the parent cursor as its measure.

The claim assumes translation adequacy and the list models of `try_reserve`,
`try_reserve_exact`, and `swap_remove`; a model reservation always succeeds. It
does not automatically prove arbitrary callbacks exact for an intended relation.
 adds conditional transfer through `Kripke.Exact`, whose root and step laws
refer to the actual callback/model instance. `Kripke.Designated` adds a declared
final predicate that the actual designation decides exactly, and transfers
terminal acceptance and stuck traces to the declared system. `Generator.Binding` discharges those
laws for finite enabled/disabled choice rows and supplies the same semantic
reference to `Spine.Checked.Enumerator`. These proof-language adapters do not
claim a translated Rust model implementation. Thirty-seven additional guards cover
the semantic bridge, generator, independent certificate safety, and regressions.
All retain the standard foundation without external-model axioms.

The completion adapter strengthens the generated search proof to retain its
closed table without changing existing complete-run or violation contracts.
`ReadRows` records semantic row-prefix evidence; `Presents` is step agreement
and accepts `Exact.steps` directly. Persistent intended valuations and certified
end markers produce admissible completions. `complete_forcing` transports any
formula on the stored worlds once every row is closed. Root coverage comes
separately from `ClosedTable.roots`, and `Exact.roots` relates it to declared
initial states. The row indices use noncomputable choice. No runtime snapshot,
finite-indexed presentation, or bounded intuitionistic certificate checker is
implemented. Across the fifteen handwritten Kripke modules, 264 theorem guards
and one finite-instance guard pin the axiom dependencies.

The public state-equality contract now requires exact modeled-state equality.
Behavioral reductions need a separately proved quotient model and invariant/trace
interpretation. Rust signatures and search behavior are unchanged. The
shortest-path property of a trace, the exactness of the dedup scan, the
`expanded` and `terminals` counts, and the order between a violation and a stuck
state are Rust-tested and outside the theorem graph. The designation is the
caller's; livelock and endless disabled rows are outside the stuck verdict.
The closure adapter `check_with` is safe Rust glue outside the extracted call
graph.

### Generated occurrence-word interpretation

The same canonical extraction now selects the generic
`ClosedView::interpret_word` directly, including actual Potentia dependencies.
This entry constructs its path on the receiver and rechecks the complete copied
occurrence word. It avoids selecting the separate arbitrary-path interpreter's
raw address comparison. The copied-source diagnostics retain their independent
positive and exact negative acceptance rules.

`Minerva.Verification.KripkeQuiver` proves partial correctness of the generated
entry. Successful `Path::new` retains the receiver value, source, bounded length,
exact word and forward incidence path. Successful rechecking derives every used
array/slice bound and retains one actual callback action per occurrence in order,
with literal cache agreement under sound successful equality answers. No callback
totality is needed for these success-only statements. `WordWitness` composes the
facts; `certify_word_erases` preserves all modeled outcomes while attaching the
proof to successful executions through the existing dependent Result adapter.

An enumerated path additionally needs `WordOpen`: every selected slot precedes
the first end marker of its source row. Rechecking a selected callback alone
cannot establish earlier-slot openness. The generic constructor is additionally
selected and conditionally proves forward cache soundness, unique numeric
occurrences, first ends and complete enabled-step coverage for its supplied
numeric rows. This does not cover absent states or certify a caller's intended
relation. The generic root entry is also selected. Its actual initial loop
classifies every normal result using a successful prefix, bounded cursor and
exact callback or comparison answer. True-answer `EqSound` identifies the
successful selected value and establishes `Kripke.Root`; false comparison
answers do not assert literal disequality. Lookup refusal precedes initial
callbacks, and the returned vertex retains the exact carrier and numeric index.
`RootedWordWitness` composes actual root and word successes on the same admitted
view into an exact rooted action path and reachable endpoint. Terminality there
is equivalent to absence of outgoing incidences at its numeric vertex.
This proves neither exhaustive initial enumeration nor success of every
semantic root/path. Deadlock policy, fairness, native allocation, address
identity and operational custody remain separate obligations. The boundary's
74 theorem guards and 52 example guards contain only standard Lean axioms.
Root lookup reuses `BoolModel`'s `then_some`, moved unchanged from Span without a
duplicate primitive or altered Span theorem. The newly reached
`Option::ok_or` has an executable shared model with no axioms. Constructor
collection reuses `ArrayIntoIterModel`, with no new opaque primitive interface.
Two additional exact guards prove that successful actual `collect_actions`
reconstructs the original observed array as `actions.map some`, with length `A`.
No equality law, callback totality or cloning premise is needed. Three controls
check empty collection, order with repeated equal actions, and the first
unobserved occurrence's exact index and slot. This establishes neither row
openness nor uniqueness; native iterator/destructor conformance stays separate.
The constructor correspondence additionally proves unique numeric source/slot
matching, retained open callback observations and bounded first ends. Accepted
false `PartialEq::ne` answers require their own `NeAcceptSound` premise; the
true-equality premise used for rechecking does not imply it. An explicit default-
method equation derives `NeAcceptSound` from `EqSound`. `AdmissionWitness`
retains the exact view and cached word, supplies `WordOpen`, and composes with
actual word interpretation. Its numeric matching coverage and complete cache
recover the exact action and target of every enabled open slot. Absence of
outgoing numeric incidences is equivalent to enumerated terminality; classifying
that terminal state as completion or deadlock requires separate policy.
`certify_view` attaches this witness without changing
normal refusals, outer failure or divergence. No callback-totality or Clone
premise is introduced. See the
[owner boundary](../Minerva/Minerva/Verification/KripkeQuiver/README.md) for module
roles and focused checks.

`Selection` composes the actual root call with one supplied word at its returned
index. This is a specification composition, not a generated Rust wrapper or a
general dCBPV branching operation. Root refusal remains a normal RootError and
stops the continuation. Either normal word result returns `WordAttempt`, which
retains its exact root and nested WordError or Execution. Packet return alone
does not mean the word succeeded. `WordAttemptWitness` retains the actual call
equations and literal initial-prefix semantics on both word results; only an
Execution receives rooted-path evidence. The existing Result adapter attaches
this proof, and erasure recovers every packet, root refusal, outer failure and
divergence exactly. No native custody or mutable poststate is fabricated on
outer effects. Constructor-derived controls exercise normal word refusal and
empty-word success; supplied generated receivers test outer effects separately.

`AdmittedSelection` composes actual view construction with that selected
root/word attempt. Either normal selection result returns `AdmittedWordAttempt`,
retaining the exact constructed view, original inputs and derived admission
evidence. A root refusal keeps the view; a word refusal also keeps its root and
initial evidence. Constructor refusal stops before selection, and outer failure
or divergence constructs no normal packet. Successful word execution alone
receives rooted-path evidence. The existing certificate adapter erases to this
whole retaining specification composition. Six exact theorem guards and six
controls cover constructor precedence, nested refusal retention, rooted empty
execution, outer effects and equal-label numeric roots. This adds no Rust
wrapper, mutable-return relation or general source binder; native realization
and operational custody remain separate obligations.

Canonical extraction also selects `ClosedView::terminal_at`, a crate-private
numeric entry that constructs its vertex on the receiving view. Unknown indices
return `None`; the existing vertex-taking method keeps its native identity guard
and shares the same classification core. An incidence-only numeric scan avoids
carrying a borrowed vertex through the translated loop. Exact generated outcome
equations distinguish Live, Final, NonFinal and finality's outer failure or
divergence without a totality premise. Complete admission gives normal verdicts
their meaning at the exact indexed label. `RootedTerminalWitness` associates the
actual classification with the returned rooted path target, retaining
reachability, terminality and exact policy acceptance or refusal. This does not
establish native deadlock, operational custody or arbitrary-path guard adequacy.

The separate `CarrierIdentity` layer formalizes the non-factorization and
conditional branch law. A partial world maps live complete owners to abstract
locations and requires their separation. A supplied native interface states
reference validity, addresses and exact thin-pointer comparison. `Targets`
relates a valid reference to its owner independently of the guard answer.
These premises derive both alias acceptance and foreign refusal. Extending a
world preserves existing associations; injective name changes preserve
membership. Equal erased payloads cannot support both required answers through
a deterministic payload-only primitive. Eight exact guards cover these laws.

`CarrierGuard` is a specification for the separate native arbitrary-path
interpreter, not newly generated wrapper code. Its supplied Boolean guard
precedes the actual generated path-prefix read and recheck core. Replacing
that guard with owner equality preserves the complete modeled result, including
ordinary refusal, outer failure and divergence. Success retains the supplied
path and ordered callback actions; an owner-indexed payload snapshot connects
the two carrier values. Six exact guards cover this specification.

Native validity, targeting, nonzero live storage separation, primitive behavior,
guard purity, source control flow and callback correspondence remain external
obligations. No theorem here establishes the blocked raw-pointer lowering,
callback traces, mutation rollback, native path admission, initiality or row
openness. Owner names are scoped proof bookkeeping without dereference authority.
Ten exact identity-example guards check aliases with distinct borrow events,
equal foreign payloads, two projected fields, world extension, consistent
renaming, scoped validity after location reuse, and wrong-carrier precedence
over poisoned prefix reads and generated callback failure. Accepted-core outer
failure and divergence are retained. These controls check supplied model
instances and stay outside the public umbrella; they are not native-memory or
translator assurance.

`KRIPKE-LOCK-PROGRAM-GENERATED-MODEL` covers the lock-program model of
`minerva/src/deadlock.rs`. `Kripke.Locks` proves its callbacks at the generated code.
`Minerva.Verification.KripkeLocks` proves the bisimulation with
`Minerva.Process.Deadlock.Locks.system` over encoded states and the verdict
readings: `Complete` gives `DeadlockFree` at the root, `Stuck` gives a reachable
stuck state with a wait-for cycle under `Balanced`, and a passing `check_order`
gives `DeadlockFree` with no exploration. The model is of lock programs, not of
Rust source. `Kripke.LocksDiagnosis` proves `diagnose` at the generated code, and
`Minerva.Verification.KripkeLocksDiagnosis` reads a returned cycle as a wait-for
cycle and, at a state reachable from the root, a returned leak as a refutation of
`Balanced`; at a reachable stuck state `diagnose` returns a diagnosis.

`KRIPKE-MIXED-SCRIPT-GENERATED-MODEL` covers the separate finite mutex/join
model in `minerva/src/deadlock/join.rs`. `Kripke.Join` and `Kripke.JoinAdmission` prove
its actual generated callbacks, constructor refusals and recorded policies.
`Minerva.Verification.KripkeJoin`, `KripkeJoinAdmission` and `KripkeJoinVerdicts`
prove exact three-field decoding, both step directions, roots, finality and
admission interpretation.
`Complete` gives deadlock freedom for the finite scripts and their scoped
process encoding; `Stuck` gives a reachable stuck state representing the exact
trace endpoint in both systems. Balanced guards and globally linear completion
consumption additionally give a mixed wait cycle. These 96 guards admit only
standard Lean axioms. Threads are present at the root and completion is consumed
once; native spawning, handle transfer, unwinding and source lowering remain
outside this claim. Translation and inherited collection conformance remain
assumptions, and `Incomplete` establishes no verdict.

The mixed resource-order checker adds a sufficient static certificate to that
claim. It uses one strict order over the disjoint mutex and completion resources.
At every acquire or join, the caller's completion and all mutexes held at that
prefix must rank below the request; releases impose no inequality. Balance and
global join linearity are checked separately. `Kripke.JoinOrder` proves exact
acceptance and deterministic refusals at the generated checker.
`Minerva.Verification.KripkeJoinOrder` reads the actual shaped rank slots without
defaults and carries acceptance to deadlock freedom for the finite scripts and
their scoped encoding, with no exploration. A refused rank table does not prove
a reachable deadlock, and the policy does not synthesize ranks. The mutex-only
order contract and native source profile keep their original scope.

The static-order extension adds 32 guards: sixteen mathematical
order/encoding/example guards, nine generated-checker guards and seven
interpretation guards. All retain the standard Lean foundation without admitted
proof dependencies.

### Ranked flat reference boundary

`MinervaOrder.RankedForest`, `RankedChecked`, and `RankedInterpreter` provide a
checked natural-number reference for the shipped flat ranked syntax. Acceptance
constructs the existing literal certificate; table evaluation is proved equal to
tree evaluation, selection to the unit action, and terminal checking to the
absence of deficits. `Envelope/RankedReference.lean` supplies both indexed
certificates and a finite completed-result leastness theorem. Its executable
regressions include repaired disabling and a frozen input with nonconstant endpoints.

These reference certificates do not yet certify the Rust selected mutation or
terminal observation. Reference `none` does not model Rust allocation failures or
diagnostic ordering.

### Ranked generated expression boundary

`Ranked/Types.lean` and `Ranked/Funs.lean` extract the production `select` and
`completion` methods and their callees directly. The source separates numeric
and guard node evaluation, prefix-table filling, demand clamping, and blocker
release into private functions. Explicit loops bound each mutable borrow before
the next write. This resolves the pinned translator's branch-context joins without
adding a shadow evaluator or changing checked-program behavior or public APIs.

`Ranked/Nodes.lean` proves every generated numeric and Boolean node agrees with
each successful flat reference evaluation. The saturation proof covers the full `u64` width: machine
saturated addition followed by a representable cap equals capped natural addition.
`Ranked/Forest.lean` proves both generated table loops compute successful reference
scans when scratch has the same length as the node table, then connects their
results to decoded expression trees. The invariant
preserves the evaluated prefix; the unevaluated scratch suffix is arbitrary.
Slice lengths bound writes and index increments. No state-space enumeration or
height unrolling enters the proof. `Ranked/Examples.lean` checks full-width
arithmetic, all node constructors, nonzero scratch, and the empty forest.
Ten exact theorem guards admit only standard Lean axioms.
`RANKED-EXPRESSION-EVALUATION-GENERATED-MODEL` records this successful-expression
contract and its explicit premises in the assurance ledger.

Regeneration uses the existing pinned Charon/Aeneas pair and rejects new external
model templates. One fail-closed repair projects the `Ord::max` comparison field,
as already required by other extraction lanes. There are no ranked external models.
Translation adequacy and source-to-binary preservation remain distinct assumptions.
The pinned Verus microbenchmark was reproduced (three verified, zero errors);
this does not constitute a direct-source ranked proof or establish that such a
proof is impossible. Aeneas provides the current connection to the existing Lean
reference and its tree denotation.

The expression claim supplies no execution certificate. Production validator
acceptance, row/domain and bounded-state correspondence, blocker ranges and
release, selected mutation, and composition with semantic unit actions remain
outstanding. Allocation and diagnostic behavior are outside this expression claim.
Petri-net dynamics will require an occurrence/history correspondence over the
proved actions, independently of these expression-storage choices.

### Ranked generated demand and completion boundary

`Ranked/Demand.lean` proves the lowered demand loop reads every row's numeric
root from the same snapshot and caps it by that row's height. Its refresh theorem
composes the actual generated numeric and demand loops. Successful numeric
reference evaluation, in-range demand roots, and exact scratch dimensions imply
the exact refreshed tables, independently of old scratch contents. The program,
physical values, and guard scratch remain equal to their inputs.

`Ranked/Completion.lean` proves the generated comparison loop returns `Complete`
exactly when every demand is at most its corresponding physical value. Composing
refresh establishes this result for the production completion lowering under the
same premises and equal state/row lengths. No equality with demand is required:
an above-demand seed retains its value. The loop's decreasing bounded index
establishes termination and safe indexing, including the empty domain.

`Ranked/CompletionExamples.lean` pins stale scratch, a last-coordinate deficit,
maximum-width height clamping, above-demand completion, and empty input. Eleven
exact theorem guards cover this boundary. The separate
`RANKED-DEMAND-COMPLETION-GENERATED-MODEL` claim records these premises and
retained fields without expanding the expression-only claim.

This is a generated terminal readout proof. Validator acceptance must still
establish its input invariants, and selected mutation must still refine the
semantic unit actions before `Envelope.Execution.Certificate` and
`TerminalCertificate` can certify Rust least completion. Runtime pruning also
owes preservation of visible prefixes, selection counts, and cancellation or
resumption. Translation adequacy and source-to-binary preservation remain
outside the kernel theorem.

### Live exact affine execution

The Kripke lane also selects production `metis::petri::hybrid::execute`, which
uses the public `prepare_affine` and consuming `AffineStep::commit` methods.
Typed reset/delay requests share one exclusive execution-state borrow and keep
the checked change private. Reset installs zero only at contact after structural
firing preparation; delay installs the exact admitted segment target. Commit
accepts no replacement. Generic provider calls retain their separate contract.

`Petri.AffineExecution.execute_spec` proves normal generated return under explicit
shape, positive denominator, interval, and positive-duration premises that restore
the erased Rust invariants. The result relation fixes refusal precedence,
scratch updates, retired content, installed content, and action-only budget
accounting. All returned states preserve shape and valid content; noncommit
outcomes preserve committed fields. `accepted_commit` derives physical validity,
guard/reset, and complete flow-segment evidence, indexed by the actual returned
owner. Only the fixed token-net interpretation remains external to this physical
contact. The reference affine profile now accepts an arbitrary token net;
its original one-place example remains the same specialization.

`execute_then_contact_spec` composes actual generated calls and checks that the
second duration constructor receives the actual first target's denominator minus
numerator and denominator. Below contact, that request denotes exactly one minus
the returned physical value. A second refusal or cancellation preserves that
value. This Lean composition and its native property-tested client do not assert
an extracted two-call source-language interpreter. Fourteen new guards admit
only standard logical axioms; no additional external model or translator repair
is used. Native-code adequacy, arbitrary provider effects, general numerical ODE
certificates, and an iterative horizon driver remain outside the claim.

`Petri.AffineSupport` packages the generated states with their shape, content,
and fixed token interpretation. A supported commit retains its actual call,
returned owner, and retired value. A distinct interrupted record retains the
typed refusal or cancellation and its actual owner. Their physical acceptance
and committed-state frames are derived from those calls. These Lean records
are evidence; copying them creates no native authority.

`execute_then_contact_supported` starts from an actual committed first call.
Its dependent sums retain the generated subtraction and duration constructor,
then a supported second return or interruption indexed by that exact first
target. Two commits yield `Accepted.then_path`; interruption preserves the
single committed path to the actual second returned owner. The exact selected
contact delay is always admitted, so its interrupted case can only be
cancellation. A successful second call reaches decoded content one.
The broader `execute_then_contact_spec` remains a two-attempt theorem and can
also support recovery after a first noncommit. These supported records interpret
actual calls; source-caller refinement is established separately below. They do
not add arbitrary dependent substitution or future-world transport.

`Petri.AffineHistory` composes finite histories of these supported commits.
Each constructor starts from the preceding returned owner and retains its
request, retired content, and generated-call equation. Append and split are
inverse at an existing boundary, and reassociation is equality of retained
records. No public return is identified by endpoint equality alone. Cuts beyond
the number of commits leave an empty successful suffix.

Completed executions retain their history; stopped executions retain the
committed history and the actual interrupted call. A successful history can
be prepended to either outcome. Splitting and rejoining recovers the complete
record, including a typed stop and its returned owner. The physical path of a
stop ends at that actual returned owner's decoded state; private scratch can
differ from the last committed owner. This is finite record algebra, without a
source-language evaluator, observer quotient, world transport, or retry policy.
The history length counts commits, including delays, and is not a resource bound
for an iterative driver.

`Petri.AffineContact` keeps the complete `ContactExecution` as its source record.
Its duration selection remains indexed by the actual first returned owner;
projecting to `AffineHistory.Execution` does not replace that source record.
The generated subtraction/constructor sequence and the two-call sequence have
exact return equations. Splitting the projection after its first commit recovers
the precise intermediate owner and continuation. Both outcomes represent two
calls. Return has two committed labels and reaches contact; cancellation has one
committed label and preserves the first committed fields at the actual stopped
owner. `Execution.attempts` counts represented calls, including interruption;
it is not elapsed time, firing budget, machine work, or an unrecorded retry count.

`Petri.AffineResult` reversibly normalizes each generated `(owner, Handoff)`
into `ResultModel.State.Computation`. Commit retains its retired value; refusal
and cancellation are distinct typed stops paired with the actual returned
owner. Outer failure and divergence remain outside the returned-state carrier.
The contact `state_sequence` theorem agrees exactly with the existing
success-selective `State.chain`. Its final-result projection does not recover
the earlier handoff or duration; those remain in the complete contact record.

`PETRI-AFFINE-SUPPORTED-HISTORY-GENERATED-MODEL` records this handwritten
composition boundary separately from the live affine caller claim. Its 45
exact guards cover supported records, contact selection, finite-history laws
and the contact/state-result projections. Translation adequacy remains assumed; unchanged native controls
corroborate the local Rust operations without proving an interpreter or driver.

`Petri.AffineCaller` separately proves the actual private Rust
`hybrid::contact::execute` selected by the pinned pipeline. The caller returns
the execution on every branch and records the initial request and both commit
choices. First refusal/cancellation prevents selection. After a first commit,
the actual intermediate content determines the remaining duration. At contact,
the duration constructor returns `Zero` without a second call; below contact,
the retained duration drives a second call whose handoff and actual returned
owner are preserved. The caller performs no retry or allocation of its own.

Its indexed `Run` distinguishes these three paths and retains the internal
intermediate owner through the actual first-call equation. The exact source
return and converse witness theorems relate every valid generated return to
this record and its physical history. They do not reconstruct the intermediate
owner from the copied content snapshot. Ten standard-axiom guards establish
normal return, typed branch correspondence, zero-only selection refusal, and
one or two represented affine calls. These counts are separate from firing
budget, elapsed time and machine work.

`PETRI-AFFINE-CONTACT-CALLER-GENERATED-MODEL` records this extracted source
boundary. The Rust regression and full-width property tests cover first stops,
scratch preservation, contact selection, cancellation and action-only budget
accounting. Translation adequacy and native binary preservation remain outside
the kernel proof; no dCBPV evaluation, substitution or authority interpretation
is claimed.


`PETRI-FUSION-DISPATCH-GENERATED-MODEL` covers the private typed controller/plant
dispatcher, its generated fixed-table/net constructors and actual returned
owners. Twenty-five exact guards classify every shaped, content-valid request;
fixed-table/resource premises additionally yield the living sacrum's physical
steps and finite histories. Refusals and cancellations retain committed state
and the actual candidate scratch. Controllers preserve content; reset requires
contact; delays preserve token budget. Records include every attempt, while
physical paths contain committed requests and firing counts omit delays.

The post-allocation initial state interprets the semantic sample's start. Native
`Execution::start` and allocator success are not selected roots. No new external
model or translation repair is introduced. Five native controls include an
independent phase/time sequence model and full-width rational controller content
preservation. The effectful dCBPV client and bounded runtime driver remain the
next distinct boundaries described in `docs/petri-next-steps.adoc`.

### Affectus cube operations

`Affectus/Types.lean` and `Affectus/Funs.lean` are unpatched translations of the
production `affectus` cube operations. `Affectus/Admission.lean`, `Model.lean`, and
`Operations.lean` prove exact admission and total evaluation, composition, and
identity. `Minerva.Verification.Cube` identifies admitted records with the finite
coordinate syntax used by contextual phases. See [the boundary](Affectus/mod.adoc)
for invariants, reproduction, and exclusions.

### Cubical kernel

`Cubical/Types.lean` and `Cubical/Funs.lean` are unpatched translations of the
production `cubical` kernel, `cubical/src/table.rs`, with one Charon root per
public function. The modules beside them prove those functions against the vector
systems of `Minerva.Process.Cubes`: on `Ok true` the certified table holds the number
of run classes at every vector of the box, the four checks decide, a verdict `Ok false`
refutes a hypothesis, and no public function of `table.rs` panics; the translation is assumed
(`CUBICAL-KERNEL-GENERATED-MODEL`, [the proof map](Cubical/README.md)). The
reach module `cubical/src/table_reach.rs` is translated in the same run and proved by
`Cubical/Reach*.lean`: the reach table marks exactly the reached vectors, `deadlock`
returns the least reached dead vertex other than the top, `witness` returns only genuine
runs, and none of the four panics. The tally module `cubical/src/table_tally.rs` (`forward`,
`forward_table`) is translated in the same run and proved by `Cubical/Forward*.lean`:
`forward` decides the forward cube axiom, and the table of `forward_table` then holds the
run-class count at every vector of the box. Charon emits
definitions in source path order, so a later module file must sort after
`table.rs` (for example `table_reach.rs`, declared with `#[path]` at the end of
`table.rs`); otherwise every existing definition moves in `Funs.lean`. See
[the boundary](Cubical/mod.adoc).

## Actual DotFun observed support

The DotFun roots now select both duplicate-refusing insertion and the actual
owned u8 observed-support contact. The latter calls the public keys loop and
returns the literal payload store beside its canonical DotSet. The owning
`Minerva.Verification.DotFunObserved` leaf constructs normal return and exact
tagged-key support, with a separate context composition bridge. Shared Dot and
nonzero declarations are identity-checked against Station. Existing Keys
primitives move byte-identically to VersionVector.TypesExternal and
CollectionModel; native collection/loan and translation adequacy stay separate.
The complete Rhapsody assignment capture remains refused.
