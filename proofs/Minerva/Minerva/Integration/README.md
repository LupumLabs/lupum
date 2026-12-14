# Semantic integrations

This directory owns interpretations and comparison laws between mathematical
subjects. It reuses their carriers and may import their specific modules and
legacy mathematical foundations. It must not import extracted implementations
or verification adapters; `verify-lean.sh` checks that boundary. Rust source
correspondence belongs in `Minerva.Verification`.

`OpenLanguageSpine` compares `MinervaOrder.Spine` bisimulation with the open
languages of `Transition.OpenLanguage`. A bisimulation of the underlying systems
gives equal open languages at related states, and a bisimulation that also
preserves marks gives equal marked languages. The converse fails:
`OpenLanguageSpineExamples` gives the separator, whose two starts have equal
open languages and an `Apart` certificate. Apartness refutes bisimilarity only. It
is never a certificate of non-exactness; report it as "no strategy for relation R".
`wellFormed_of_bisimulation` carries the premises along a
bisimulation with one input predicate. It needs a mark at each target state
related to a marked source state, and finite branching of the target;
`finiteBranching_of_bisimulation` gives the latter when each related target
state is a function of the source state. `marked_map_iff_of_bisimulation`
relates the marked languages of systems with different mark types.
The umbrella imports `OpenLanguageSpine`; the examples are opt-in.

`AdapterQuotient` applies these laws to T7. `quotientRel`, the bisimulation
of `Transition.AdapterQuotient`, gives C x T and C x T/s the same open and marked
languages at each anchor, and `wellFormed_quotient` moves well-formedness, the
premise of Theorem V, from C x T to C x T/s. `exact_quotient` makes the two
products exact against each other. `adapterExact_quotient_iff`: when C x T is well
formed at each anchor, T makes C exact against H if and only if T/s does. Its only
premise is well-formedness of C x T: it has no premise on H or on C x T/s, and no
nonempty alphabet. It does not make T/s a smallest exact adapter. The umbrella
imports `AdapterQuotient`; it has no examples leaf.

`PetriAdmission` interprets a one-shot admission protocol in the canonical
weighted net. It proves conservation, one-token safety, release prerequisites,
release/cancellation conflict, permanent decision consumption and independent
acknowledgement commutation. `PetriAdmissionExamples` instantiates five startup
requirements and checks late acknowledgements after cancellation. This is a
single-attempt model with monotone setup facts, not a proof of native readiness,
revocation, cleanup or eventual progress. Source and dependent-return obligations
are recorded in the repository's `docs/supervision-causality.adoc`. Both modules
are built without adding an umbrella import.

`Minerva.Verification.PetriAdmission` supplies the separate generated-kernel
adapter: complete row/layout agreement links `firing.prepare` to the candidate
marking, including conservation, successful preparation under admission and
budget, and exact scratch-preserving refusals. Its concrete row fixtures do
not certify publication or native capability transfer.

`Minerva.Verification.PetriAdmissionPublication` connects those same rows to
generated preparation, provider application and restoration of the returned
owner. It proves exact publication, retired local return, budget consumption
and conservation; provider refusal retains the prepared scratch without
committing it. The generic equations live in `PetriPublication`. Provider-call
equations remain premises, and neither module interprets native authority.

`PetriAtomicGather` interprets the single-leader coordination kernel against the
canonical weighted net. A `Plan` witnesses a finite nonempty preset, counting
the leader once and every follower with multiplicity. A `Selection` proves
both exact role matching and availability in the original marking. Existence
of a selection is equivalent to net enabling; its complete consumption and
production equal `fire`. Empty presets have no leader plan.

`PetriAtomicPlan` constructs the plan from a finite bijective layout. Its checked
constructor returns `none` exactly for an all-zero input row. A positive input
admits `Plan.ofLayout`; the first required coordinate is the leader, with every
remaining copy retained among followers. Different layouts give permutations of
the same complete input multiset. List length equals total input weight, so this
is a proof-level construction, not a compact runtime representation of weights.
Five examples cover zero coordinates, repeated leader-place tokens, changed
layout order, single-input transitions, output-only events and empty layouts.

Eight coordination examples cover channel aliasing, wrong-place rejection, follower order,
the spurious marking change, repeated leader-place tokens and unavailable
self-loop inputs. `Verification.PetriAtomicGather` supplies a selection for an
actual successful generated cleanup preparation, under the existing row/layout
agreement. Every cleanup action has a positive input; its plan is now derived
from that same layout. This is a candidate interpretation, not evidence
that the Rust code performs channel communication. The full Multi-CCS semantics,
its finiteness/representation theorems and scoped-process lowering remain open.

`PetriBoundary` connects weighted net composition to the canonical labelled
transition system. Split a component's places into a shared boundary and private
places. Its interface state is the private marking; each offered label records
the event and the complete boundary input and output rows. An offer requires
private enabledness, leaving the shared reservation for the surrounding context.
Keeping both rows distinguishes self-loop reservations from zero demand even
when their net token changes agree.

`plug` lifts a component and context into disjoint private regions and invokes
the existing additive `synchronize`. The context can have private places and
arbitrary weighted actions. The enabling law requires the combined boundary
demand plus each side's private enabledness. Initial markings are supplied once,
as in the existing assembler; the operator does not add initial resources.

Interface simulation lifts to simulation of the composed nets. Interface
bisimulation consequently permits contextual replacement, including replacements
with different private place types. The lifted relation keeps boundary and
context markings equal and relates component-private markings. Every chosen
observation of the boundary and context marking therefore agrees. To relate
initial executions, the supplied initial markings must satisfy that relation.

The three `PetriBoundaryExamples` laws show:

- Self-loops reserving one or two tokens are bisimilar in isolation with two
  tokens, but a context reserving one more token distinguishes them.
- Interface equivalence permits replacing one private place with two differently
  marked private places, for any net context and shared boundary marking.

These are strong event-labelled token laws over an already aligned event
alphabet. They do not hide private events, establish dynamic name passing,
model provider guards or costs, or prove a general bigraph congruence. They give
a sufficient replacement condition; no full-abstraction or necessity result is
claimed. Fixed boundary topology and disjoint private regions are explicit in
the place types.

`PetriBoundaryLayout` connects this split to arbitrary bijective global layouts.
Seven guarded laws show that the two embeddings overlap exactly on the boundary,
existing row alignment and finite synchronization give the exact `plug` rows,
and coordinate bisimulation preserves every marking entry. Contextual replacement
survives independently chosen layouts and different private sizes. Three examples
put the boundary after both private coordinates, add its arc rows, store its
initial value once, and retain separate private rows.

`PetriBoundarySelection` proves that simulation and bisimulation of the original
resource interfaces survive optional action selection into a global event
alphabet. It reuses `align` with identity place embeddings. Some retains the
chosen local action and both boundary rows; None leaves the private states
unchanged with zero contribution. The relation need not be reflexive, because
the already related pair of states is retained. The two laws have exact guards.

`Minerva.Verification.PetriBoundary` supplies the source-side bridge. Its proof
record supports different local action alphabets and records only the actual
selected row calls, zeroed starting buffers, and checked dimensions. None
contributes an empty call list, while Some contributes one admitted aligned call.
Three guarded laws recover dimensions and exact rows, establish coordinate
bisimulation, and transfer contextual replacement to the returned source-row
families. Replacement can be proved on the original component interfaces before
selection. Each trace retains its actual intermediate buffers and call order.

Four guarded `Verification.PetriBoundaryExamples` laws show an absent local
action cannot block an event, its shared place can still change while its private
place stays fixed, a right-only event has only its actual admitted call, and
all-None has an empty accumulation trace. Rust's public validation separately
rejects all-None with `EmptyEvent`; the empty trace does not prove admission.

This does not infer a layout from arbitrary raw descriptors. The production
loop must construct the traces and establish its selected local rows and maps
match those indices. Machine construction bounds, first-error order, provider
admission and execution observations remain distinct obligations. No generated
code or compiler pin is changed by these adapters.

`PetriCleanup` separates phase, release authority, wait identity and each cleanup
obligation for one already spawned, blocked child. Its conservation laws imply
one-safety. Revocation blocks every later release; reaping or identity loss blocks
every later signal. Failure retains pending and settled obligations, retry keeps
them, and completion requires a reaped child with every obligation settled.
Distinct settlements are jointly enabled and commute. Five examples distinguish
descendant drain from output completion and exhibit successful retained retry.

`Minerva.Verification.PetriCleanup` connects complete rows and a bijective layout
to generated `firing.prepare`. Success preserves the invariant; disabled selection
preserves the exact scratch and the original generated execution owner. Conserved completion
requires zero unreaped and pending tokens. Four concrete generated fixtures use
nonzero scratch and exercise revocation, reaping, pending output and completion.
The layout restricts this adapter to finite requirement sets. The abstract model
is pointwise and does not assume finite support.

`PetriCleanupCustody` separates invocation/residual custody from protocol phase.
Retain and collect preserve every marking coordinate; only enabled protocol
actions change it. Trace projection erases custody events, preserves zero-delta
protocol actions, and recovers the existing conservation and completion laws.
Every original protocol trace lifts at either custody location. Its examples
allow a returned worker to finish and reject active cleanup after a failed owner
is collected without protocol retry.

`PetriCleanupHandoff` projects every reduction of the closed scoped relay to one
retain or collect event. Path projection preserves event count and frames the
entire cleanup marking; hiding custody then gives the original net trace.
Six examples reject reordered or repeated handoffs, retain pending cleanup in
the final blocked state, and exhibit copying and wrong-binder counterexamples.
The process invariant counts carrying outputs with multiplicity. It does not
count all references to an origin or establish native ownership.

For an evolving private frame, `PetriCleanupHandoff.Projection` carries the exact
component-tagged execution, represented endpoint, preserved isolation, custody
trace and complete event accounting. Every isolated merged path admits this
witness. `decodeRelay` ignores frame-tagged steps even when their action labels
equal retain or collect. Custody-event count plus frame-step count equals the
raw path length; projection then hides custody events to recover a net trace.
Four examples partition two relays with equal labels, reject raw-word decoding
that retains twice, preserve pending cleanup and leave custody unchanged for a
frame-only retention.

`Verification.PetriCleanupHandoff` connects the residual payload to a supplied
observation of the actual local value restored by generated preparation or
ordinary refusal. It uses the existing returned restoration function and keeps
its exact equations. The observation need not be injective; authentication and
an implementation of the communications are separate obligations.
Its preparation and refusal interleaving laws attach the projection to the
actual restored marking and observed local value, starting at the residual
relay stage. The supplied process path describes the mathematical interleaving;
it is not inferred from generated execution or a native scheduler.

`Minerva.Verification.PetriCleanupCustody` follows the actual generated
preparation, application and restoration returns through that projection.
Preparation and ordinary provider refusal preserve the live state and budget;
successful application publishes the complete candidate and charges one firing.
The generated provider equations remain explicit premises. Neither the custody
label nor a functional error authenticates native authority or external effects.
`Minerva.Verification.PetriApplication` owns the application outcome laws;
`PetriPreparation` remains independently compilable against the prepare-only
extraction used by the checked-lowering probe.

Settlement means a durable, authenticated fact about the same attempt, not just
receipt of an event. Native adapters must establish that interpretation and its
stability across retry. These are safety laws, not proofs of OS cleanup, fairness,
watcher installation or eventual output drain. See
`docs/cleanup-causality.adoc` (archived).

`PetriSupervision` composes the existing admission and cleanup nets on disjoint
place types. Release and pre-start cancellation advance both components in one
firing; acknowledgements and later cleanup actions leave the opposite component
unchanged. Projecting a trace erases these inactive actions and yields valid
traces in both original nets. The decision and startup tokens remain equal on
reachable markings, without identifying their distinct places.

Release needs every ready acknowledgement and live cleanup authority. Revocation,
a consumed decision, reap and lost identity retain their original restrictions.
Retry preserves admission history and unfinished cleanup obligations. Completion
inherits the reachable cleanup prerequisites. A late acknowledgement commutes
with an independent cleanup settlement. Three finite examples demonstrate an
attainable release, late readiness after cancellation, and completion through
retained failure and retry. The arbitrary mathematical requirement types do not
imply that an infinite join can be reached by a finite execution.

`Minerva.Verification.PetriSupervision` checks the composed rows against generated
preparation. Four 17-coordinate fixtures cover successful synchronized release,
missing readiness, revocation despite readiness, and readiness after cancellation,
with exact scratch preservation on refusal. `PetriSupervisionPublication` follows
the generated preparation, application and actual returned firing through owner
restoration. Successful publication preserves whole-net reachability, including
the relationship between the projections; provider refusal preserves the live
source and budget while retaining the prepared scratch. All five modules are
built by the existing globs and remain outside the public umbrella imports.

The model begins with one blocked child. Its `cancel` is pre-start cancellation;
`stop` initiates cleanup after release. Atomic model decisions, complete row
selection, provider-call equations, authentic durable observations and native
capability interpretation remain adapter obligations. Disjoint mathematical
places do not mint separate native execution authorities. No native supervision,
fairness, bounded response time or general dCBPV adequacy is claimed.

`HybridFirstCrossing` connects `Lupum.Order.FirstCrossing` to the legacy
hybrid carrier in `MinervaOrder.PetriHybrid`. `FlowsAbove H g θ` states that
flow is permitted exactly while the guard reading is above `θ`; the reading can
depend on the marking. Six guarded laws:

- `isGreatest_delay`: the first crossing, with validity up to it, is the
  greatest admissible `Segment` duration. No continuity or antitonicity is used.
- `no_delay_at_contact`: no positive delay starts at a contact.
- `firstCrossing_shift`, `isGreatest_delay_shift`: a committed prefix `u ≤ τ`
  leaves the crossing, and the greatest delay, at `τ - u` (`segment_add_iff`).
- `firstCrossing_of_isGreatest`: the converse needs validity along the whole
  flow and continuity from the right at the greatest duration. Without it,
  `Lupum.Order.FirstCrossingExamples.step_no_firstCrossing` is a
  counterexample.
- `segment_iff_above`: a segment is validity plus the strict guard reading.

`HybridFirstCrossingExamples` recovers the affine greatest delay `1 - x`. The
hybrid carrier does not move in this slice; the Petri lane forbids its imports.

`Minerva` builds every integration module, including examples. The public
integration root omits examples. `cargo test --test proof_hygiene` checks every
public integration theorem has an exact, compile-checked axiom guard.

From `proofs/`, run `./verify-lean.sh Minerva`.


## Successful-execution path comparison

`SuccessExecution` compares the configuration-indexed quiver in
`Lupum.Order.SuccessExecution` with the existing labelled-transition
`Minerva.Transition.Execution` carrier. A recorded step supplies its actual
structural occurrence, endpoint equalities and the success proof for the exact
input and successor configurations. The constructive lift retains those
configurations; structural erasure recovers the recorded word and preserves
empty execution and composition through the exact middle configuration.
It does not select missing intermediate data from existential success.

The comparison imports exactly those two owning modules.
`SuccessExecutionExamples` imports only the comparison and remains outside the
public umbrella. Fourteen controls cover identity paths without outgoing
success, unequal endpoint configurations and allowances, loops, parallel
occurrences, recorded two-step execution and the conditional scalar cochain law.
The latter consumes a supplied `WordAssignment`; no source execution attachment
or intended structural substitution is inferred from that premise.

This family has nineteen Order guards, ten comparison guards and fourteen
example guards, recorded in `../success-execution-guard-counts.tsv`.
The existing Lake globs build every leaf; the exact-import/enrollment check and
family proof-hygiene test cover all three. A focused build is:

```sh
./verify-lean.sh Lupum.Order.SuccessExecution Minerva.Integration.SuccessExecution Minerva.Integration.SuccessExecutionExamples
```

The configuration family, success relation and recorded execution data are
supplied. Source/native fidelity, live frames and owners, all outcome channels,
complete success-domain coverage, authority and resource policy remain separate
obligations. No metric, spectral or Vav interpretation is claimed, and Transition
acquires no Order or implementation dependency.

`DependentCodeDcbpvMinus` assembles the admitted finite lexical `done`/`call`
fragment with the existing complete-profile minus model. The signed context is
`totalFunctor outer.context`; snapshot values and their free algebras are actual
model fibres. Its comprehension retains the complete input snapshot. Feeding
the generic value through the constructed signed map and transposing gives a
computation term. The equivalent full-map formula exposes `freeReindex`;
substitution uses the model's actual composition comparison and free-terminal
source comparisons.

The typed input table and recursively lifted final table form a commuting
square of positive full algebra maps on arbitrary complete profiles, including
delayed evidence. The model-term square is derived from that full equality.
Selected extension terms recover their exact boundary and commute with that
square. Existing `PrefixCoherence` witnesses instantiate the same construction
at each actual retained local base and inherited clock. Complete ordered queries
and compiler occurrences retain their separate laws; finite-set observation
does not recover order or multiplicity.

`DependentCodeDcbpvMinusExamples` checks computed unequal-width substitution,
max releases and duplicate answers, delayed input with nonempty future output,
the model comparison, selected-boundary recovery, stopped clocks, retained
parallel arrows and an actual next-prefix model. No distinct `CtxOK`
presentation exists: a context has at most one formation certificate
(`formation_unique`), so the certificate-mismatch case is vacuous
(`unaligned_identity_vacuous`). Snapshot composition retains the selected final
certificate; whole-record identity is equivalent to certificate alignment, which
always holds. These laws do not assert a strict category of raw typed contexts
or simultaneous splitting of the model.

`DependentCodeDcbpvMinusComposition` adds the checker laws C2 and C3 to
the landed C1 (`term_substitution`). C2: the direct comparison of a composite
table, then an explicit composition certificate (the cast of
`contextMap_composition` and the model composition comparison), equals the
successive comparisons on the original term (`term_substitution_comp`); the
full-algebra cocycle is in `DependentCodeDcbpvMinusCocycle`. C3: the identity table's comparison,
then the identity certificate, returns the term (`term_substitution_id`). Every
snapshot is aligned (`snapshot_aligned`), so C3 has no premise. Three tables
agree in both bracketings (`bracketing_pin`). The general minus-model laws
`reindexComputationTerm_composition` and `reindexComputationTerm_identity` stay
in this leaf because the flat `MinervaOrder` tree is closed to new families. No
normalizer or canonical certificate tree is introduced.
`DependentCodeDcbpvMinusCompositionExamples` checks C2, C3 and both bracketings
on the computed unequal-width table.

`DependentCodeDcbpvMinusCocycle` proves N7 and N7id as equations of full algebra maps
(`n7`, `n7id`). The cast `χ` along `Formed.subst_comp_raw` (`χ_id` along `subst_id_raw`) is
explicit in the statements. The structural part is model coherence (`zeta_paste`,
`zeta_natural`, `zeta_unit`); the generator part is `NestedFinalTable` (`generators_comp`,
`generators_id`). Motive-route merges may cite these theorems with the casts kept; raw
certificate trees are never merged, and no normalizer is introduced. The leaf imports only
`NestedFinalTable` and the composition leaf.

The core imports only the two specific nested coherence/substitution leaves and
`MinervaOrder.FutureEvidenceDcbpvMinus`; examples import only that core and remain
outside public aggregates. The composition leaf imports only the core, and its
examples import only the composition leaf. Implementation contact belongs in the separate
`Verification.DependentPayload.Sequential.RecursivePacketModel` leaf. No general
dependent bind, new generated producer call, native custody or progress theorem
is supplied.

## Ordered displayed returns

`OrderedReturnKernel` compares finite timed rows with the existing
`ReturnDisplay.positiveFamily` on the unbounded Nat clock. Each whole output
projects to its input; output types need no global finite enumeration. The
actual kernel supplies the boundary body. An independently constructed section
uses complete future singleton evidence, satisfies algebraicity for every joined
second-order Behavior, and is identified with the selected extension through
its exact singleton restriction.

A finite bank is a pure complete profile precisely when its value is currently
available and every retained event has that value. A distinct delayed event
therefore matters before its release. The selected upward transport can delete
witnesses; branching and duplicate positions belong to the supplied rows.
`OrderedReturnKernelExamples` separates those effects and proves that a
noninjective relabeling can create selected outputs.

The `OrderedReturnKernel.SourceView` helpers take finite parent and witness
banks, an observation and its parent projection. `Survives` compares every
retained parent, including delayed events. `selected` filters the original
witness bank, preserving order, duplicate positions and releases; its queries
are sublists of the raw queries. Given current parent availability,
`displayedQuery` attaches the exact complete-profile singleton proof. Erasing
that proof preserves the chosen observations in source order. Identity
observation retains the entire witness.
`selected_map` and `selected_query_map` transport witness maps that preserve the
parent projection at the bank and query boundaries.
The additional kernel controls compare identity and coarse observations, retain
source sites across different displayed types, and reject a currently available
witness when a distinct delayed parent remains.

`DependentCodeOrderedReturn` realizes that section using an actual `InnerTable`.
Coarse parents retain the root and every packet in the prefix; outputs retain
the fresh whole packet too. Formation certificates are not observed. The
prescribed value row is compiled in the data environment, while the actual
dictionary remains indexed by parent source sites. Existing whole-prefix
compatibility derives their row-support agreement at every Nat endpoint.

Selection is a separate filtered view of the existing source bank. It retains
the actual parent and child sites, their source Programs, order, duplicates and
maximum release. Typed displayed erasure equals the actual selected extension
at every future; whole output data agree in the original source order. The
selected bank also embeds through the existing `Supplied` source equivalence.
Support equality does not recover source positions or identify refined policies.

`DependentCodeOrderedReturnExamples` swaps single and duplicate source rows over
equal parents: flattened whole outputs agree but the second answer's parent
differs. Other controls cover delayed parents, distinct later parents, later
child incompatibility, and empty source with its retained initial prefix.
No unrestricted selected substitution square, positively expanding upward
transport, stopped-clock generalization, native invocation or authority is
claimed. Existing raw banks, admission and typed substitution remain unchanged.

`DependentCodeOrderedReturnRewrites` transports actual selected occurrences
through a fixed-outer `InnerTable.RowIso`. Parent survival is unchanged, the child
equivalence preserves ordered queries and whole output packets, and the typed
displayed queries agree at every Nat endpoint. The concrete top-level choice
reassociation inherits these conclusions from its derived row certificate.
Both row Programs are formed at the same actual parent prefix and origin;
their source and formation certificates are retained separately. Row congruence is
sufficient for these returns and is finer than observations after outer-release
masking. No general contextual-completeness assertion follows.

`DependentCodeOrderedReturnRewriteExamples` keeps the 3,1,3 row order and duplicate
values under reassociation, checks the site inverse and top-level identity
fallback, and rejects certificates based only on equal support, changed parent
multiplicity or reversed values. An outer-release control has equal ordered
whole outputs and displayed queries at every endpoint while admitting no
`RowIso`.

`DependentCodeOrderedReturnRewriteSubstitution` compares the two concrete routes:
reassociate then apply a typed substitution, or substitute then reassociate. Its
actual row certificate compares tables with the same transformed outer producer,
annotations and snapshot. The trace equivalence transports selected queries and
the displayed queries agree at every Nat endpoint. Original and transformed
source Programs and formation certificates are retained separately; this does
not establish arbitrary selected substitution or stability of a fixed-snapshot
row certificate under re-evaluation.

Its examples use a nonidentity typed substitution with a computed field image
and a duplicate 3,1,3 row. They check forward and inverse occurrence paths, whole
transformed prefixes, cross-context prefix pullback, all-Nat returns and the
top-level gate fallback. The limit control keeps support compatibility at two
snapshots but has a `RowIso` only at the first: re-evaluation reverses the whole
outputs and admits no row certificate.

All eight Integration leaves are opt-in. Their 101 exact public guards are recorded in
`ordered-return-guard-counts.tsv`. The core imports only `ScheduleBank.Host` and
`FutureEvidenceReturnKernel`; the adapter adds `NestedSuppliedOccurrences`.
The rewrite consumer imports only that adapter and `NestedRowIsomorphism`.
The substitution consumer imports that rewrite consumer and
`NestedRowIsomorphismSubstitution`.
Examples import only their owner. Exact import and transitive closure checks
keep the core below the adapter, the row mathematics below its consumer, and
the comparison leaves outside their mathematical foundations.
A focused build is:

```sh
lake build Minerva.Integration.OrderedReturnKernelExamples Minerva.Integration.DependentCodeOrderedReturnExamples
lake build Minerva.Integration.DependentCodeOrderedReturnRewriteExamples
lake build Minerva.Integration.DependentCodeOrderedReturnRewriteSubstitutionExamples
```
