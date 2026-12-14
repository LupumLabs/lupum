# Checked mathematical research

This directory separates research branches from the foundations used to describe
causal concurrency and from correspondence with executable programs. It is not
an archive: `MinervaExperiments` is a default Lake target, and moved proofs retain
their theorem statements, declaration names, and axiom checks.

Placement is a judgment about a branch's role, not its correctness or originality.
An original theorem can be a foundation. An established construction can remain
experimental when its operational interpretation is unresolved. Lack of an
implementation consumer is supporting evidence, not a sufficient criterion.

## Splicing standard history-tree proofs

[`HistoryTreeSpliceShape.lean`](HistoryTreeSpliceShape.lean) derives every
strict direct interval from the two explicit standard layouts by canonical
ordered joins. At most one direct interval is absent from both layouts. Its
support is an explicit frontier in the second verifier's new-root trace.
The shape proof uses the existing history-tree split and verifier order.

[`HistoryTreeSplice.lean`](HistoryTreeSplice.lean) compares two indexed partial
trees of the same named interval. A matching opaque root can be refined by an
available equal-valued expansion. A conflict below an equal root supplies
different represented ordered child tuples with the same parent value. The
checker characterizes canonical closure consistency of the shared frontiers.
[Controls](HistoryTreeSpliceExamples.lean) distinguish a case where no direct
vector passes the verifier against the original outer heads from a valid
direct output with inconsistent evidence and a coherent opaque tree without a
full leaf opening.

[`HistoryTreeSpliceTrace.lean`](HistoryTreeSpliceTrace.lean) reconstructs both
partial trees from the standard verifier's walk, including its implicit seed
at a power-of-two checkpoint. [`HistoryTreeSpliceCut.lean`](HistoryTreeSpliceCut.lean)
uses the merged prefix and the later trace's original suffix atoms to support
all four endpoint trees.

[`HistoryTreeSpliceHistory.lean`](HistoryTreeSpliceHistory.lean) equates
shared-trace agreement with joint closure consistency of the two accepted
vectors and three heads. These conditions yield a unique direct vector in
standard order, derived from the two explicit wire vectors. The standard
verifier accepts it against the original outer heads, including opaque suffix
commitments.

For a direct proof ending at size `c`, `derived_standard_output_verified`
uses a leaf list of length `c`, the length-`c` prefix of any longer common
history. If every named seed's interval lies within that prefix and its digest
equals the interval root there, the derived standard vector equals the proof
generated against that same prefix. The modules build through the research glob
with opt-in imports.

## Future-evidence representations

The first branch studies representations and synthesis inside the complete
future-evidence model. Its original fifty modules previously lived in `MinervaOrder`.
They had no incoming Lean imports outside this branch except the broad library
umbrella. Their results answer questions about that model's representations;
they do not yet supply a required causal-concurrency operation.

| Question | Starting modules under `Minerva.Experiments.FutureEvidence` |
| --- | --- |
| Which native behaviors admit finite section, row, or quotient presentations? | `FutureEvidencePartialSections`, `FutureEvidenceRows`, `FutureEvidenceQuotientSections` |
| How do compatible rows form graphs and survive substitution? | `FutureEvidenceGraph`, `FutureEvidenceGraphSubstitution` |
| How can free algebra maps be represented by relation matrices? | `FutureEvidenceMatrices`, `FutureEvidenceFreeHomAction` |
| Can common coefficient bounds support complete finite candidate search? | `FutureEvidenceCoefficientBounds`, `FutureEvidenceCoefficientSearch`, `FutureEvidenceCoefficientSearchBudget` |
| Can represented callable identities be normalized and solved together? | `FutureEvidenceCallableNormalization`, `FutureEvidenceCallableCandidate`, `FutureEvidenceSolvedProfile` |
| What do unrestricted callable displays and their iterations contain? | `FutureEvidencePolynomialCallable`, `FutureEvidencePolynomialTotality`, `FutureEvidencePolynomialIteration` |
| Does ordinary Kleisli pullback preserve free retained-support motives? | `FutureEvidenceSupportPullback` |
| When do witness assignments descend to actual receipt tables? | `ReceiptTablePullback` |
| When do canonical base-index comparisons identify chosen transport data? | `FutureEvidenceBaseIndices` |
| When is every complete profile a finite union of delayed births? | `FutureEvidencePrincipal`, `FutureEvidencePrincipalExamples` |
| When do nonunique covered future lifts reconstruct and compose exactly? | `FutureEvidenceCoveredProfiles`, `FutureEvidenceCoveredProfilesComposition` |
| For which world functors does restriction preserve the hereditary transparent core? | `FutureEvidenceCoveredCore` |
| Which condition on arrows and cosieves is exactly preservation of the hereditary core? | `FutureEvidenceCutTopology`, `FutureEvidenceCoreCriterion` |
| Does the action of a family on thin evidence satisfy the dependent sequencing laws? | `FutureEvidenceThinExtension` |
| When can a fixed display safely admit ambiguous rows? | `FutureEvidenceGateSeparation`, `FutureEvidenceGateSeparationExamples`, `FutureEvidenceGateSigned` |
| Which gate points are forced by actual receipt demand? | `ReceiptDemandGate` |
| Is the thin chart the largest chart that carries a lawful sequencing scheme? | `FutureEvidenceThinLargest` |
| Is the lawful thin extension unique, and which eta law does it meet? | `FutureEvidenceThinUnique` |
| How does the thin extension relate to the shipped signed extension at thin points? | `FutureEvidenceThinSigned`, `FutureEvidenceThinSignedAgree`, `FutureEvidenceThinSignedAssoc` |
| Which stage judgment admits exactly the thin terms on a preorder of worlds? | `FutureEvidenceThinStage`, `FutureEvidenceThinStageExamples` |
| How do thin profiles classify partial maps, and what is the free algebra on one? | `ProfilePartialElements`, `ProfileClassifier` |
| Can release and later cleanup be observed by genuine maps from a nonfree algebra? | `ProfileOrderedTruth` |
| When does a fixed thin action extend on the same carrier with prescribed joins? | `ProfileExtension`, `FiniteProfileExtension` |
| What canonical section does a thin action supply along an epi? | `ProfileEpiLifts` |
| Which finite local tail rules construct a full action on the exact satisfying carrier? | `ProfileRelationalTails` |
| When does idempotent backward propagation need countable joins only in its fixed image? | `ProfileBackwardImage` |
| Which partial values are glued from compatible birth tuples, and which specifications descend? | `ProfileBirthSections` |
| Which finite overlap checks decide that a birth tuple is compatible at a merge? | `ProfileMergeSections` |
| Which controls bound exact finite observation and scope restriction of the Order observer? | `ProfileScopeRestrictionExamples` |
| When does a quotient of histories compare delayed profiles exactly? | `ProfileCosieveReflection` |
| When do finite box derivations decide two-counter backward bases exactly? | `TwoCounterBackwardBasis`, `TwoCounterBoxClosure` |
| How is the two-counter box closure computed exactly with no magnitude bound? | `TwoCounterMaxPlus`, `TwoCounterActivation` |
| When do box queries at all origins decide that every origin wins? | `TwoCounterUniversalOrigin` |
| How do box queries alone check a two-counter candidate basis exactly? | `TwoCounterChart` |
| How are two-counter coordinate minima computed with no coverability oracle? | `TwoCounterScalar` |
| Which start-independent path bound limits every minimal two-counter winning marking? | `TwoCounterPathBound` |
| Which linear ceiling limits every minimal winning marking of a width-two source? | `TwoCounterWidthBound` |
| How is a width-two backward basis synthesized and admitted by the chart checker? | `TwoCounterSynthesis` |
| When are box hits exact for width-two sources with any number of counters? | `VectorBoxInvariant`, `VectorNormalize` |
| When are box hits exact for compatible mixed sources? | `VectorBoxInvariant`, `VectorNormalize` |
| Which gap bound limits every exact basis point with any number of counters? | `VectorWidthBound` |
| When does the clipped predecessor closure give the exact winning sets? | `VectorClip` |
| When does an explicit omega-ideal list prove that a query loses? | `VectorIdealList` |
| Which literal lists does the transfer loop force to `k+1` points? | `VectorClipLiteral` |
| Why does Theorem C need a nonconvex separator, and what does guard splitting do to the cap? | `VectorClipConvex` |
| How do edge words give the backward requirements of a winning marking? | `VectorRun` |
| Under a run bound, which finite grid of exact predecessors gives the winning sets? | `VectorBackwardGrid` |
| Under a run bound, which bounded omega-ideal list passes the checker at every loser? | `VectorIdealComplete` |
| Which bound does the Lemma 18 run-length recurrence satisfy? | `VectorRunRecurrence` |
| Which added or split edges keep an exact family exact? | `VectorGuardEdge` |
| When is the clipped closure exact on sources whose cycles have zero effect? | `VectorRun`, `VectorClipAcyclic` |

The [library root](../Experiments.lean) lists aggregate imports. The glob also
builds direct control and example leaves. Search budgets count candidate validations, not total
machine work. Common-layout existence does not provide an executable inverse for
arbitrary semantic values. Infinite callable fibres are model results, not
runtime representations.

The retained-support pullback counterexample uses finite powerset at a terminal
world. The singleton kernel from Bool to Unit rules out every free retained-tail
family and constant carrier by cardinality. It requires no naturality premise;
it does not rule out general dependent-effect models or retained dependent
composition. Its twelve exact guards remain with the admitted leaf.

The base-index leaf derives six equality and heterogeneous-equality comparisons
from the canonical equality-induced maps in ordinary base substitution. Chosen
transport data is identified only under those carrier equalities. These results
reuse the current tail and program comparisons; they do not revive the earlier
strict tree-shape implementation or identify arbitrary isomorphic fibres.

Principal profiles require finite outgoing arrows, including parallel arrows to
the same target. They generate every complete profile from delayed witnesses,
and their finite square decomposition describes restriction. Context elements
preserve this hypothesis. The construction is noncomputable; finiteness does
not provide an executable future enumeration. The directly imported example
leaf distinguishes parallel births and an idempotent cycle with a collapsing
value map. Both leaves retain their eighteen exact guards and build through
the research glob; new examples are excluded from the aggregate import.

Covered future maps reconstruct exactly the profiles whose whole target-indexed
finite entries agree on equal future-map fibres. Finiteness is proved per
admitted profile; the all-profile world guards remain unchanged. Restriction and
reconstruction are inverse and natural in sources and coefficient maps.
Composition requires fibre constancy of the reconstructed intermediate profile;
three-stage associativity retains both intermediate admission premises. The
construction is noncomputable. The four owning leaves retain 86 exact guards,
with coherent duplicate-lift, receipt, identity-fibre, and second-stage rejection
controls. They build through the research glob; examples stay outside the aggregate.

`FutureEvidenceCoveredCore` asks which world functors preserve the hereditary
transparent core under restriction. Covered future arrows with exact hulls suffice for
cuts, core membership and the core isomorphism (`core_mem_restrict_iff_of_covered`,
`coreRestrictionIsoOfCovered`); invertible profile restriction is not needed. If
restriction sends the restricted core into the core for every algebra and display, every
future world of `J.obj d` is a retract of the image of a future world of `d`
(`retract_of_core_mem`). So for a functor with exact hulls into a partial order,
preservation is exactly coverage (`core_preserved_iff_covered`). The constant functor
from the two-element chain to the point preserves the core, does not have invertible
profile restriction, and is not a discrete opfibration after equivalences of its domain
and codomain (`Chain.preservation_not_opfibration`). The exact condition for a general
category of worlds is in `FutureEvidenceCoreCriterion`. The leaf has 24 exact guards and
builds through the research glob.

`FutureEvidenceCutTopology` and `FutureEvidenceCoreCriterion` give that condition
(register Q420, packet). The cosieves that fix the transports of one element of one
algebra form a Grothendieck topology on the futures of its world, written for cosieves
(`fixes_isTopology`), and every such topology is the fixing family of an element of an
algebra of closed relations (`fixes_point_iff`). The cut of a restricted algebra by the
arrows of a cosieve is the cut by the cosieve that its image arrows generate
(`restrict_cut_eq`). For one display, each inclusion between the core and the core of the
restriction is a covering statement between two generated families
(`restricted_le_core_iff`, `core_le_restricted_iff`). One display per cosieve
(`collapse`) removes the displays: for a functor with exact hulls, preservation for every
algebra and display holds exactly when the restrictions of every cosieve `M` at an image
world cover the cosieve generated by the image arrows of `M`, and the restricted tests of
every cosieve `M` at the end of a future `f` of an image world cover `M` at `f`
(`core_preserved_iff_arrows`, with one theorem for each inclusion). Cosieves generated by
their image arrows give the first inclusion and split coverage gives the second
(`core_le_restricted_of_image_eq`, `restricted_le_core_of_split`). The covering relation
is inductively generated, so the condition is a finite check for finite categories; that
reading is outside Lean. The leaves have 31 and 30 exact guards and build through the
research glob.

`FutureEvidenceCoreCriterionExamples` applies the criterion to the one-world category of
the natural numbers under addition and the functor `accel k` that multiplies every arrow
by `k` (packet). For `0 < k` its hulls are exact (`hull_accel`, `exact_accel`) and
both covering conditions hold (`covers_pulls`, `covers_imagePulls`), so restriction along
it preserves the core for every algebra and display (`preserves_accel`). The case `k = 0`
is excluded: its hulls are not finite, a remark outside Lean. For `2 ≤ k` it is not split
covered and the tail from `1` is not generated by its image arrows
(`not_splitCovered_accel`, `image_ne_accel`). So neither sufficient condition is
necessary, and preservation is weaker than openness of the induced geometric morphism
(`preservation_without_openness`). The leaf has 15 exact guards and builds through the
research glob.

`FutureEvidenceThinExtension` tests the dependent sequencing laws on thin profiles (register
Q356 (i), packet). The action of a family on its evidence profile (`extend`) satisfies
E1, E2, E3 and E6 of our reading A2 law template, with E4 and E5 as
consequences, for every small world category, every value diagram and every thin-algebra
family over the elements of the thin profiles (`extend_lawful`). E5 is substitution along
value maps, a case of E2 (`kleisli_of_value`). On a thin profile the evidence needs no
transport, because a thin profile with a value at an arrow restricts to the return of that
value (`restrict_eq_unit`). The witness-erasure instance that
`UnrestrictedAssociativity.no_associative_extension` refutes at the Boolean pair holds for
`extend` at every thin profile, by direct computation (`witness_erasure`). At one world each
thin profile is empty or a return, as in the maybe monad (`one_world_cases`). The template
has no context, no Beck-Chevalley condition and no signed variant, and `extend` is a separate
operator from the shipped `DependentExtension.extend`. The leaf builds on the thin monad of
the legacy `MinervaOrder.FutureEvidenceThinMonad`, not on that of `ProfilePartialElements`;
the two are not identified in Lean (register Q346). It has 71 exact guards and builds through
the research glob.

[`ReceiptTablePullback`](FutureEvidence/ReceiptTablePullback.lean) forms
natural tables over actual supported future receipts. Their witness
presentation requires a dependent equality on each image fibre. The
equivalence respects world transport and supported-subprofile restriction.
Receipt-tagged observations depend on the table field at the exact receipt.
The free family reuses the existing signed extension and Kleisli composition
laws. Collapsing preimages rejects an off-diagonal assignment. Distinct issued
keys still support distinct fields at equal scalar values.

For a fixed display, [gate separation](FutureEvidence/FutureEvidenceGateSeparation.lean)
characterizes when thin rows at selected worlds suffice for safe sequencing.
Every displayed value must remain distinct from each unequal future competitor
at some selected world reachable from that comparison. The converse uses finite
outgoing arrows. The [examples](FutureEvidence/FutureEvidenceGateSeparationExamples.lean)
separate harmless off-image merges from merges that erase a displayed distinction,
and exhibit a safe profile whose bind with a pure-valued kernel is unsafe.
Separation makes gate-thin profiles safe for this display. When every result of
a natural kernel is thin on the same gate, bind preserves gate thinness. Under
that hypothesis the [signed extension](FutureEvidence/FutureEvidenceGateSigned.lean)
proves composition on the gated source tail for a supplied positive family.

[`ReceiptDemandGate`](FutureEvidence/ReceiptDemandGate.lean) checks active
demand on the pure tail restricted from the actual signed point. At an active
row the restricted profile must be the exact return. With persistent demand
on a partial order with well-founded strict ascent, every gate-thin profile
with every tail is demand-safe exactly when the gate contains every forced
point. A forced point has a distinct pair that merges at every strict future
and a tail on that pair activating the displayed receipt. The controls
cover an active pure tail without a pair extension, disappearing demand, a
competitor born after first use, and safe individual kernel outputs with an
unsafe composite image.

[`RetiredDemandGate`](FutureEvidence/RetiredDemandGate.lean) allows demand to
retire or reappear. Delay a challenger to a maximal world where it still
differs and restrict the actual tail to that pair at the original use.
Well-founded strict ascent gives the least all-tail gate. Persistent demand
recovers the earlier gate.

[`SignedGateCoverage`](FutureEvidence/SignedGateCoverage.lean) retains the
actual activation and anchored receipt at the original use. A full-row check
detects a bad pair if their difference survives to its recorded cut.
Anchor-relative reflection justifies the reverse inference from a thin
endpoint to a covered earlier row. One path can diagnose its recorded uses.
Whole-frame authorization requires coverage for every original witness and
successful checks on the same declared family of admitted continuations.
The [controls](FutureEvidence/SignedGateCoverageExamples.lean) compare a
skipped collision window with a reached failing row, after demand retires.

[`DemandPhaseProgress`](FutureEvidence/DemandPhaseProgress.lean) proves
eventual coverage on the named path when every service step retains the
original debt or covers it, and an inherited well-founded rank eventually
decreases or the debt is covered. A uniform service delay and a natural
rank give the cumulative bound on the declared clock. The
[controls](FutureEvidence/DemandPhaseProgressExamples.lean) cover retry
resets, skipped cofinal gates and same-world service.
[`SignedPhaseCoverage`](FutureEvidence/SignedPhaseCoverage.lean) composes
progress with the actual typed comparison window. A natural rank and bounded
service delay give a deadline on the declared clock and a cutoff in its
represented cuts. The [control](FutureEvidence/SignedPhaseCoverageExamples.lean)
reaches the delayed competitor at tick and world one. Frame authorization
also requires successful checks on the independently admitted run family.

[`UnboundedDemandGate`](FutureEvidence/UnboundedDemandGate.lean) proves
that safe fixed gates are cofinal for constant Boolean receipts with unit
tails and demand at bottom. Each finite chain has a least gate, and the
natural-number chain has none. A challenger born just beyond any horizon
keeps every recorded row and the activation unchanged. A sound verdict
based only on that finite prefix cannot authorize the pure profile in
this class.

[`QuotientDemandGate`](FutureEvidence/QuotientDemandGate.lean) gives exact
uniform criteria for finite receipt and display fibres, unit tails, and
literally pulled-back demand. Assume well-founded strict ascent in the source.
Pointwise placement requires upward lifting and predecessor lifting below each
maximal fibre representative. For a surjection, exact gate image equality
requires upward lifting. Identifying both delayed gates as least all-tail
safe gates also requires well-founded strict ascent in the target. With actual
tails, compare attainable pure restrictions of the two delayed pairs at the
earlier use. The
[controls](FutureEvidence/QuotientDemandGateExamples.lean) include a rooted
quotient with equal gate images and a missed pointwise check, and compare
actual delayed tails when the pure fibres agree.

[`GrammarDemandGate`](FutureEvidence/GrammarDemandGate.lean) indexes admission
by the producer and its actual tail. A least gate exists precisely when the
worlds forced by singleton unsafe width sets meet all unsafe width sets.
Same-use extraction supplies such witnesses by delaying a challenger and
proving admission of the restricted signed pair. The finite scan counts the
supplied rows and tests exposure only at supported receipts with a wide future.
Separate proofs give complete futures, duplicate-free exact rows, and exposure
agreements. The late competitor table evaluates to false. The
[controls](FutureEvidence/GrammarDemandGateExamples.lean) exhibit a world-closed
grammar with two safe singleton gates and no least gate, a checking enlargement
with a least gate, and leastness without same-use extraction.
With the producer fixed, admitting an active tail changes the least gate
from empty to the challenger world.

[`BudgetedDependentClient`](FutureEvidence/BudgetedDependentClient.lean) checks
per-origin query bounds for a finite dependent client evaluated under one
fixed world of total sections. Pure let extends the telescope by a supplied
section. Sequential let extends it by the actual returned value and
concatenates the two traces. Simultaneous substitution maps both the pure
valuation and the compatible origin names, relabels the ordered trace and
weakens the inferred grade to the sum over preimages. Its
[controls](FutureEvidence/BudgetedDependentClientExamples.lean) distinguish
shared origins from independent selection in a mixed Bool and Fin 3 family.

[`CallableObservation`](FutureEvidence/CallableObservation.lean) uses a common
closed dialogue and matches exact typed replies. Forward coverage transfers
whole observations from a bounded source class. Reverse coverage transfers
the bound by matching the optional next argument after the first bounded
prefix. For result preservation across all subclasses of an admitted
universe, each profile must have an argument certificate within the budget.
The [controls](FutureEvidence/CallableObservationExamples.lean) include a
source-only bound, repeated queries and a zero-budget result certificate.

[`BudgetedClientObservation`](FutureEvidence/BudgetedClientObservation.lean)
closes the source client to a dialogue with tagged origin and argument keys.
Compilation preserves the ordered trace and the dependent result. The
summed origin grade bounds that trace. Source table clients realize the
separating tests, so bounded Boolean return inclusion is exactly directional
coverage when each reply fibre supplies equality.
[`ContractionGradePrecision`](FutureEvidence/ContractionGradePrecision.lean)
checks when the sum of separate maxima gives the exact merged bound for a
nonempty finite set of paths. One path must attain all maxima in the merged
fibre. Two families have identical coordinate maxima and different merged
bounds.
For a substituted client, supply the paths realized with the same section
at formal origins identified by the substitution. Independent selections
can introduce additional paths.

The [two-world source checker](FutureEvidence/FutureEvidenceGateSource.lean)
checks all five continuation rows for at most one result, agreement across
transport, and at most one transported producer label. The
[signed receipt](FutureEvidence/FutureEvidenceGateSourceReceipt.lean) uses that
checked table as its kernel. At a reachable display it yields the full ordered
sequence for the supplied bit. The [source controls](FutureEvidence/FutureEvidenceGateSourceExamples.lean)
check the two early alternatives that coalesce, the disjoint three-entry result,
and malformed unused rows on an empty producer.

The [origin calculus](FutureEvidence/FutureEvidenceGateSourceOrigin.lean) uses the
same checked tables for append operations. Dependent let gives its body the
producer's actual return and receipt witness in a lexical slot. A completed
run determines its ordered commits and splits at that lexical cut. A committed
return remains readable after a journal extension. Invocation names are ghost
inputs, and the evaluator allocates event slots within the supplied invocation.
The [interpreter](FutureEvidence/FutureEvidenceGateSourceOriginInterpreter.lean)
agrees with the evaluation relation and can refuse a receipt read of a pure or
invalid binding. A refusal retains the last journal and exact ordered commits
so far. The [origin controls](FutureEvidence/FutureEvidenceGateSourceOriginExamples.lean)
recover the signed readout at the capture of the actual first append, reject
reordered and replayed events, and separate the captured receipt from a latest
commit or from a lawful receipt with identical contents in a different run.

The [endpoint program](FutureEvidence/FutureEvidenceGateSourceOriginEndpoint.lean)
projects the first or last ordered field of the lexical return, appends that
Boolean, and reads the earlier record. For a short display the fields are
`[b, !b]`. The [native replay](../Verification/ReceiptEndpointReplay.lean)
links that projection to the pending append and its actual invocation. Two
retries at the original prefix limit preserve the cut. Raising the limit
commits slot one, and the final read still borrows the receipt from slot zero.

The [receipt relabeling experiment](FutureEvidence/FutureEvidenceGateSourceOriginQuotient.lean)
changes private invocation labels while keeping ordered slots and lexical
origins. Its [controls](FutureEvidence/FutureEvidenceGateSourceOriginQuotientExamples.lean)
exercise retained older receipts. They keep an independently designated public
anchor fixed through a private relabeling. A lawful foreign publication fails
the check against the original anchor and yields a different public observation
in the quotient. The native replay uses a separate correspondence.

The [reservation game](FutureEvidence/FutureEvidenceGateReservationGame.lean)
starts every policy with zero commits and no backing. `once` allows one grant
of up to three slots. `safeSplit` and `destructiveSplit` start with three slots
and cap each request at two. An oversized denial preserves capacity in the
first and spends it in the second. `retryTwice` starts with a counter of two,
and `initial_two_denials_then_grant` checks the first two denials and the third
grant at the empty cut for every choice of request sizes. A separate suffix
control preserves two prior writes across both denials. `never` grants nothing.

`mixed_pending_pending_rejected` checks two pending states that both complete
after the same commit. Their public answers differ, so the checker and bounded
judgment reject them as one current belief. The dependent-return controls count
the producer's two prefix writes as one action and a successful suffix
reservation or redemption with its write as another. These are opt-in source
controls. Native authority, plan construction and allocation effects use their
own boundary.

The opt-in [projection-space model](FutureEvidence/FutureEvidenceGateProjectionSpace.lean)
starts from a supplied realization of every `n`-bit input with signed receipt
fields. When configuration and side information are fixed, a late choice of
receipt and endpoint is exactly representable in `k` fixed-width bits iff
`n ≤ k`. Packing materializes the first fields of the realized receipts in a
`BitVec`, with zero padding for wider states. Late selection reads only that
value. Parity, varying side information and one shared backing block exercise
different cost contracts. The [issued Short instantiation](../Verification/IssuedProjectionSpace.lean)
applies the bound to the generated getter with explicit decoder access.

The opt-in [last-use analysis](FutureEvidence/FutureEvidenceGateLastUse.lean)
pulls demand for declared result and denial observations back through open
dependent lets. It tracks original receipt reads separately from endpoint
values, including reads available through child results and a finite
issuer-sensitive eliminator. Demand collection merges identical demands at
branch joins and when forwarding a let's requirements through an alias.
The alias-chain control checks that twenty forwarding lets leave a single
field demand. Materialization refuses if a demand requires original access to
the selected slot or the environment captures it. On success, the same
detached representation preserves the trace and terminal outcome for every
interaction allowed by the declared result and denial paths. The
[examples](FutureEvidence/FutureEvidenceGateLastUseExamples.lean) contrast
a scalar return with original access escaping through a denial or result.
The interpreter records the observed prefix and terminal outcome. In the
delayed-read example, the unchecked detached representation cannot supply the
late borrow after two denials, a commit, the result answer and one denial
answer. All five events remain in the trace. The original representation
supplies that borrow successfully.
A later denial without a reply preserves the most recent supplied reply
across requests. A later denial with a reply replaces it. The model holds
one saved reply, and the materialization theorem starts with that slot empty.
The source model pairs external choices and treats grant and commit as one step.
Runtime ownership and allocator effects need separate evidence.

[`ReceiptShareDischarge`](FutureEvidence/ReceiptShareDischarge.lean) models
one caller surrendering a symbolic ticket. The cut keeps older reply exports,
future denial exports, and framed packages, so the check accounts for all
their ticket dependencies and the outstanding loan registry. A successful
check retires that ticket, preserves independent owners, and preserves traces
and terminal outcomes of finite suffixes. The allocation provider and native
destructors require separate correspondence.
`World.historicalReceipt` resolves a unique origin and location in the
symbolic history. A successful read after surrender still refers to that
same record, with authority supplied by a live owner and registered loan.
`World.extendHistory` keeps existing history and adds compatible rows.
Its successful result preserves the owner and loan registries and every
`World.read` result, including failures.
Cross-execution provenance requires unique journal names and a history
populated by the source correspondence. The trace supplies the acting
recipient as trusted input, and the model routes by numeric recipient
equality. Authentication of that input belongs to the embedding.
`Cut.replace_borrowed_frame` proves a scoped replacement for one framed
root. An authenticated read and a successful surrender with the original
borrowed root justify replacing it with the copied scalar. Both versions
then yield the same model traces and terminal outcomes. The successful
original check requires the borrow to use an independent ticket.
The [examples](FutureEvidence/ReceiptShareDischargeExamples.lean) retain an
older exported child across a later reply and contrast equal scalar answers
with different ticket dependencies. Separate controls isolate ticket
dependencies in saved and framed packages, the pending operand, and a queued
reply. In a world with no loan on the retiring ticket, the pinned cuts reject
and their copy-only counterparts succeed. The quota control distinguishes
final release from release with an independent owner in the symbolic model.

`FutureEvidenceThinLargest` proves that the thin chart is the largest sequencing chart under
E6 for all algebra maps (register Q364 Theorem M). On a restriction-closed chart that
contains the returns, with full-algebra families, E3 and all-map E6 force every profile to be
thin (`thin_largest`). The witness is the return mask on the constant truth family
(`mask_hom`, `mask_fixes_iff_thin`). The thin chart with `extend` is an instance
(`extend_chartLawful`), so the bound is attained (`thin_chart_largest`). Two instances at each
profile suffice, E3 at the constant truth family and E6 at the mask (`thin_of_instances`), so
the A5 generated-family class is covered. The proof uses no display, so it holds for
every display; the merge profile of K13 and P2 are excluded and P3 is kept. The mask is not a
positive map, so the positive-only class stays open (Q374); E2 and E5
are not stated for charts, and families are full algebras only. The leaf has 42 exact guards
and builds through the research glob.

`FutureEvidenceThinUnique` proves the thin extension unique (register Q362 Theorem Q).
Every scheme with the unit law E1 and the map law E6 is `extend` (`eq_extend`); E6 is used only
along the free maps `bodyHom n`. E1 alone forces the extension of the witness body over the
free family on the exact returns at every thin profile (`witness_forced`), and every body is
the witness body followed by a free family map (`witness_bodyHom`). The eta law holds in stack
form (`stack_eta`, and `stack_eta_of` for every scheme with E3 and E6); eta for arbitrary
sections fails for `extend` for every nonempty world category (`section_eta_fails`). No
uniqueness is stated under a positive-only map class. The leaf has 15 exact guards.

`FutureEvidenceThinSigned`, `FutureEvidenceThinSignedAgree` and
`FutureEvidenceThinSignedAssoc` relate the thin extension to the shipped signed extension
(registers Q363 and Q365). At a thin point the positive transport and the negative-tail
restriction act as the identity, so the transport has no effect on the signed extension
(`extend_transport_free`); off the thin chart it has an effect
(`RightUnitPin.bottom_extension_ne_ordinary`). At the constant tail over the terminal context
the signed extension restricted to the thin points is the thin extension
(`signed_extend_eq_thin`), and every thin scheme with E1 and E6 is that restriction
(`scheme_eq_signed`). At thin points the signed extension commutes with every algebra map
(`extend_map_thin`), and the shipped tail and base substitution laws hold for every positive
family (`thin_extend_pull_tail`, `thin_extend_pull_base`); at the constant tail the thin
extension commutes with base substitution (`thin_extend_pull_base_const`). Signed E1 and E2
are the shipped `unit_law` and `NestedExtension.composition` (`signed_assoc`); signed E3 holds
at every point for the canonical positive family (`signed_agree_canonical`) and at thin points
for an arbitrary one (`signed_agree`). The thin-only content of the signed associativity leaf
is the agreement of the full and thin Kleisli maps on thin profiles (`kleisli_square`) and the
bridge to the thin E2 at the constant tail (`signed_assoc_const`, `signed_assoc_const_eq`).
Not claimed: an identification over a nontrivial context or at a non-constant tail, and a
contextual thin operator (Q404). The three leaves have 28, 13 and 13 exact guards. All four
leaves build through the research glob.

`FutureEvidenceThinStage` states the stage judgment on a preorder of worlds (register
O81). Terms are zero, return, seed, union, map along a natural map and bind with a
continuation record, denoted by the shipped profile operations. The compositional rule
`Admit` implies well-formedness (`admit_wf`) and is sound (`admit_thin`); the exact rule
`accept` holds exactly for well-formed terms with a thin denotation (`accept_iff`). On a
finite preorder every profile at an anchor is the denotation of its seed list
(`denote_reify`), the seed term of a thin profile is admitted (`reify_admit`), and every
accepted term has an admitted seed normal form (`accept_normal`): clause 2, clause 3 and
clause 4 at one anchor of Theorem FIN. A bind whose record reads a thin-valued natural map,
with a thin producer, is the thin extension of the constant body (`denote_bind_eq_extend`,
`reads_exists`). `FutureEvidenceThinStageExamples` admits P1 and P3, rejects P2 and the merge
profile by both rules, and separates the rules by the coalescing producer, which is well
formed, thin and not admitted (`coalesce_separates`). Not claimed: clause 1 of Theorem FIN (a
normalizer), completeness of `Admit` (Q405), kernel evaluation of `accept`, which uses
classical unions, records indexed by one anchor (Q408), and worlds that are not a preorder.
The two leaves have 50 and 45 exact guards and build through the research glob.

Shared ingredients remain in `MinervaOrder`, including coefficient validation,
native interpretation, polynomial loci, and callable transformations used by
`DependentPayload` and `SemanticBridge`. Those consumers justify retaining their
dependencies for now; they do not establish that the entire surrounding research
programme is necessary for concurrency.

The profile-classifier comparison reuses `Behavior.Sub` and the existing cosieve
carrier. `ProfilePartialElements` packages all thin profiles as a submonad of
the fixed complete-profile monad, including empty and delayed partial values.
Its compatible partial values have a cosieve domain and natural values on that
domain. Its `subIso_unit` law identifies the new unit with the existing
currently inhabited thin-profile isomorphism followed by forgetting inhabitation.
`ProfileClassifier` proves the pullback and uniqueness property for
every monic partial-map span, the total-element/domain pullback, the cosieve
subobject classifier, and the full-algebra isomorphism from the free algebra on
one. Multiplication still reads only the current component of each inner
profile. The opt-in `ProfilePartialElementsExamples` admits the current return
and genuinely delayed injection profiles, rejects the binary-future profile,
and pins delayed truth and multiplication. These results assume arbitrary
small worlds, with no finite-future, pushout, or internal-choice premise; they
provide no executable witness selection or native interpretation. These new
leaves use their owning `Minerva.Experiments.FutureEvidence` namespaces.

`ProfileOrderedTruth` forms the full subalgebra of two cosieves whose cleanup
domain is included in the release domain. Restriction and the existing full
profile action preserve that implication. Both projections are full algebra
maps and satisfy derived current prime laws. Its carrier at a terminal world
has exactly three elements. At a greatest world of a poset, a free profile
carrier is a finite-powerset carrier, so this ordered truth algebra is nonfree.
The greatest-world premise is essential to that free-carrier comparison; it
is not inferred for an arbitrary terminal object. The implication supplies the
semantic constraint, rather than adding an unrelated factor for nonfreeness.
Actual generated returns use this algebra in the separate
`Verification.DependentPayload.WriterRestorationObservation` adapter.

`ProfileExtension` fixes the given thin action, carrier and world transports.
It proves thin reconstruction for arbitrary small worlds and cut adjunction
under explicit natural bounded joins and cut compatibility. Preserving those
joins is equivalent to inducing exactly their order. The finite theorem's
`fixedEquiv` treats prescribed joins; `nonempty_extension_iff` separately
quantifies over join choices on the same diagram.

`FiniteProfileExtension` reuses `FiniteFutures`, existing principal profiles and
`FutureSquare`. Its criterion supplies cut compatibility, least lifts through
transport and the full common-square equation, including empty families and
parallel arrows. Finite evaluation derives stable suprema and the unchanged
endpoint-current action; recovery gives the converse. The hypothesis bounds
all outgoing arrows with their targets, rather than each hom-set alone.
For chosen natural bounded joins over all-epi finite futures, cut compatibility
is the exact extension criterion.

The opt-in `FiniteProfileExtensionExamples` recovers data from the existing
full ordered truth algebra on `Fin 5` and reconstructs exactly its action,
algebra, order and prime observation laws. This is a roundtrip from the full
algebra, rather than an independent extension from thin data.
`ProfileExtensionExamples` separates distinct one-world extensions and the
swapping pointed action's no-go. `ProfileExtensionControls` covers a nonthin
idempotent principal, empty parallel squares and a valid thin action whose
prescribed chain order has least bounds but fails stability.
`ProfileExtensionMultiplicationControls` proves that a natural evaluator
preserving bottom, returns, unions and the thin action can still fail
multiplication, with results 3 and 2. These four control leaves remain outside
public umbrellas and build through the existing research glob.

The six extension leaves retain 139 exact public-root guards in
[`profile-extension-guard-counts.tsv`](FutureEvidence/profile-extension-guard-counts.tsv)
and [`profile-extension-axioms.tsv`](FutureEvidence/profile-extension-axioms.tsv).
Their axioms are limited to `propext`, `Classical.choice` and `Quot.sound`.
These six leaves establish no general infinite-future criterion, executable
selection or new native interpretation; no Rust or generated-return contract
changes.

`ProfileAdmissible` constructs principal profiles from finite factorization
images, without requiring finite outgoing-arrow types. Every actual occurrence
is admissible. Principal membership, minimality and restriction retain all
parallel square witnesses before finite sets merge equal endpoint values.

`ProfileEpiLifts` uses only `ProfileAdmissible`. Epi cancellation makes each
factorization trace subsingleton, hence finite, so the existing principal is
admissible and thin without `FiniteFutures`. Its value under the given thin
action is a canonical section of transport, proving surjectivity and an
injective lift from the bare thin algebra. Prescribed natural joins and
`CutCompatible` additionally make this lift left adjoint to transport; it is
then an order embedding preserving bottom and binary joins, and composes along
epi arrows. These hypotheses and conclusions concern the unchanged carriers,
transports and complete thin action. They supply no full-profile extension or
natural-number-chain stability theorem.

The opt-in `ProfileEpiLiftsExamples` reuses the infinite-outgoing trivial ℤ
action on `(ℕ, max, 0)` and proves its lift is identity. Its actual two-stage
`Bool × Bool → Bool` diagram has a diagonal thin action, with unit and all
endpoint-current multiplication cases proved. The diagonal is a section
preserving bottom and binary joins, but its future-only cut sends
`(false, true)` to `(true, true)`. This refutes cut compatibility and extension
with the prescribed product order; it does not rule out another join choice.
The finite comparison identifies the new lift with the existing `epiDelta`
downstream. Together, the two leaves have 38 exact public-root axiom guards, limited to the
standard three axioms or smaller footprints. Examples remain outside public
umbrellas. Mathematical finite traces and noncomputable sections provide no
executable search, native authority or translation adequacy.

`ProfileRelationalTails` constructs the exact subtype of natural-number tails
satisfying arbitrary families of finite scoped rules. Each scope contains its
anchor and no earlier coordinate; the rule is join-closed and holds when its
anchor is bottom. These laws prove pointwise joins, tail restriction and zero
extension. Finite prefix joins stabilize at each coordinate. A sufficiently
late prefix agrees on a rule's whole finite scope, proving that the assembled
coordinate tuple belongs to the actual carrier. The result uses only finite
current-component joins, without infinite joins in the coordinate orders.

Upperness, leastness and direct restriction stability feed the existing
`StableSuprema.algebra`, with the unchanged endpoint-current multiplication.
`fixedExtension` preserves an independently given thin action and prescribed
joins under `CutCompatible`. Its abstract application contract is a natural
isomorphism onto the whole satisfying subtype and pointwise order equivalence.
An injection or necessary constraints alone cannot supply that inverse.

The opt-in `ProfileRelationalTailsExamples` checks the overlapping rule
`x_i ≤ max(x_(i+1), x_(i+2))`; cumulative constant births yield the unbounded
staircase `x(k)=k`. The isolated ambient unit has two valid majorants but no
least one, so the construction needs no total ambient reflection. Separate
controls show that nonincreasing tails have split transports but fail the
zero-anchor law and have unbounded late births, while per-value-bounded tails
inject naturally and reflect order into an empty-rule carrier but omit the
required staircase.
Both negatives have profiles with no future bound. Together the two leaves
have 71 exact public-root guards, limited to the standard three axioms or
smaller footprints, and the examples stay outside public umbrellas.

The finite rule scopes need not bound the number of rules or future endpoints.
No decidable membership, bounded whole-value constructor, executable inverse
or source-derived native refinement follows. The generic Nat stability bridge,
the sharper stabilization converse and independent persistent-factor results
remain separate from this slice.

`ProfileBackwardImage` defines the exact subtype of tails satisfying
`φ(x(k+1)) ≤ x(k)` for a bottom- and binary-join-preserving idempotent `φ`.
Its order, joins and suffix transports remain pointwise in the original carrier.
The only countable completeness premise is ordinary least upper bounds of
increasing natural-number sequences in the actual fixed-image subtype, with
the inherited order. Finite prefix joins derive arbitrary countable image joins.
The constructed least admissible majorant is
`d(k) ⊔ sup_image {φ(d(k+1+n)) | n : Nat}`. Leastness bounds this image join by
`φ(x(k+1))`, itself below an admissible majorant's current coordinate; it never
assumes that coordinate belongs to the image or that ambient countable joins exist.

Persistence proves that finite current-coordinate constraints characterize
whole-profile upper bounds. The suffix-local formula gives restriction stability,
then the existing `StableSuprema.algebra` supplies endpoint-current multiplication.
Conversely, cumulative fixed-value births recover image sequence suprema from
any stable profile-supremum structure in this pointwise order. Thus
`nonempty_suprema_iff` is an exact criterion for these stable suprema.
`fixedExtension` additionally retains an independently given entire thin action
and chosen joins under `CutCompatible`, a natural isomorphism onto all satisfying
tails, and pointwise order equivalence. Compatibility is an input to that bridge.

The opt-in examples retain an unbounded ambient Nat component with a two-value
surviving image, the explicit projection formula, arbitrarily late influence
despite agreement on each finite prefix, and identity-on-Nat births with no
upper bound. The delayed multiplication control observes a current outer
singleton and an empty flattened current component before comparing both action
routes. The two leaves have 69 exact public-root guards in
`profile-backward-image-guard-counts.tsv` and `profile-backward-image-axioms.tsv`,
limited to the standard three axioms or smaller footprints. Their core imports
only `ProfileExtension`; examples import only their core and remain outside
aggregate imports. The finite-stage automorphism criterion and independently
constructing the prescribed thin prefix-fill action remain follow-up work.
No finite query bound, runtime solver, source-derived native refinement,
allocation contract or new resource authority follows.

`ProfileBirthSections` states D1 and D3 intake. A birth tuple is
compatible when every two births, the same birth included, agree on every
common future (`BirthsCompatible`, by the landed `BirthsAgree`). `birthEquiv`
is a bijection between compatible tuples and the `PartialValue`s whose domain
is the birth cosieve. It needs no epimorphism. For finitely many epi births the
glued profile is the union of the delayed singletons (`birthEquiv_toProfile`),
and that union is thin exactly when the tuple is compatible
(`unionDelayed_sub_iff`, the finite-family form of `union_delayed_sub_iff`).
A specification is a predicate on sections: a predicate on assignments
descends along an observation exactly when it is saturated
(`spec_factors_iff`, Mathlib's `Function.FactorsThrough`), and the factor is
unique on the image.

The opt-in examples pin three bounds. On the diamond of subsets of `Fin 2`,
epi births `false` and `true` meet at the top, so no partial value extends both
(`diamond_no_section`). The empty birth family has one section, so neither
`· = false` nor `· = true` on an unresolved Boolean descends
(`empty_support_unique`). On the walking span, `p = q` and `p ≠ q` have equal
per-birth marginals (`marginals_not_injective`). The two leaves have 36 exact
public-root guards in `profile-birth-sections-guard-counts.tsv` and
`profile-birth-sections-axioms.tsv`, limited to the standard three axioms or
smaller footprints. The core imports only `ProfilePartialElements` and
`FutureEvidenceDelayedBirth`; the examples import only their core and remain
outside aggregate imports. Merge coherence, infinite runs and a consumer event
correspondence are not modeled.

`ProfileMergeSections` states G2 (`R:402-417`). An overlap of two
births `f₁`, `f₂` is a pair of continuations `k₁`, `k₂` with
`f₁ ≫ k₁ = f₂ ≫ k₂`. A family of overlaps is a basis (`OverlapBasis`) when
every overlap factors through one member; the factorization need not be
unique. On a basis, `BirthsAgree` is equivalent to equality of the transported
values at the members (`birthsAgree_iff_of_overlapBasis`). With a basis for
every pair, self-pairs included, `BirthsCompatible` is equivalent to the basis
equations (`birthsCompatible_iff_of_overlapBasis`). In a join semilattice the
join of the two targets is a basis with one member (`OverlapBasis.ofSup`). The
world-level law is an admission invariant: an adapter admits only compatible
tuples, and gluing stays `birthEquiv` and `unionDelayed_sub_iff`. Kernel descent
(K1, `R:469-485`) is independent of G2 and is not in the module.

The opt-in examples pin three controls. On C2 of `ProfileBirthSectionsExamples`
the one basis member is the merge, and the seeds `false` and `true` are refused
there (`c2Basis_obj`, `c2_refused`). On the poset `∅ < {0}, {1} < {0, 1, 2},
{0, 1, 3}` the seeds agree at the nominated merge `{0, 1, 2}` and differ at
`{0, 1, 3}` (`nominated_merge_insufficient`); the two minimal common futures
are a basis and refuse the pair (`mergeBasis`, `two_merges_refuse`). In the
three-object category with two parallel epi births equalized by one arrow, the
one overlap refuses constant Boolean seeds (`equalizer_refused`). The two
leaves have 31 exact public-root guards in
`profile-merge-sections-guard-counts.tsv` and
`profile-merge-sections-axioms.tsv`, limited to the standard three axioms or
smaller footprints. The core imports only `ProfileBirthSections` and
`FutureEvidenceDelayedBirth`; the examples import only their core and
`ProfileBirthSectionsExamples` and remain outside aggregate imports. No
construction of a basis from a category presentation is stated.

`ProfileScopeRestrictionExamples` pins the controls for the Order
foundation `Lupum.Order.PrefixObservation`. Persistence without emission is
not exact (`persistence_not_exact`), and emission can repair a profile where the
declared births fail A1 (`a1_not_necessary`) or a transport drops a witness
(`a4_not_necessary`). The edge criterion fails in both directions without exact
transport (`l2_needs_exact_transport`). A constant input with two targets has no
exact observer (`endpoint_projection`). A scope that grows without replay misses
a witness (`growth_needs_backfill`), and a transport that changes identities
breaks the scope law (`identity_change_breaks_s1`). The ladder pins separate
finite prefixes, sections, paths and strategies (`never_not_finite`,
`upper_no_section`, `k1_chain`, `decreasing_no_path`,
`alternatives_section_no_run`, `waiting_limit_excluded`,
`per_run_not_strategy`). On a collapsed history the factorization lift fails
(`collapsed_not_lift`); compatible seeds agree (`collapsed_compatible_agree`)
and incompatible seeds differ (`collapsed_incompatible_differs`). The leaf has
54 exact guards in `profile-scope-restriction-guard-counts.tsv` and
`profile-scope-restriction-axioms.tsv`, limited to the standard three axioms or
smaller footprints. It imports only the Order foundation,
`ProfileBirthSections`, `FutureEvidenceHistoryLift` and Mathlib
`CategoryTheory.CofilteredSystem`, and it remains outside aggregate imports.

`ProfileCosieveReflection` answers Q94 (raised;
 H2). A functor `J: T ⥤ C`
reads histories in a quotient, and `b` is a finite birth family in `T` with
seeds at the images. `Compare J b v` is the landed comparison: the image
profile read along `J` is the history profile. `Reflect J b` says that the
preimage under `J` of the image birth cosieve is in the history birth cosieve.
Under `BirthsCompatible` on the quotient, `Compare` is equivalent to `Reflect`
(`compare_iff_reflect`). `Compare` gives `Reflect` for every seed family
(`reflect_of_compare`), the same equivalence holds for set supports with no
epimorphism (`supportC_eq_iff_reflect`), and `FactorizationLift` at every
birth gives both (`reflect_of_lift`, `compare_of_lift`). The pins show that the
collapsed chain has `Reflect` but not the lift, that quotient compatibility
cannot be dropped from the sufficiency direction (`collapsed_incompatible`) and
that history compatibility does not replace it (`merged_history_compatible`). The conflicting-birth diamond fails
`Reflect` (`c2_not_reflect`), `Compare` for every family with no seeds does not
give `Reflect` (`c2_empty_seeds`), and compatibility is not necessary under the
lift (`compatibility_not_necessary`). The leaf has 35 exact guards in
`profile-cosieve-reflection-guard-counts.tsv` and
`profile-cosieve-reflection-axioms.tsv`, limited to the standard three axioms or
smaller footprints. It imports only `ProfileBirthSections` and
`FutureEvidenceHistoryLift` and remains outside aggregate imports.

`TwoCounterBackwardBasis` (4 November 2026 kernel) is a new carrier with
`Fin n` controls, an ordered edge list and seed lists over `Nat × Nat`. An edge
`v → w` moves `(v, x)` to `(w, x - a + b)` exactly when `a ≤ x`. `Win v x`
means that some finite enabled path, possibly empty, covers an actual seed. Path
lifting gives monotonicity. `W2At` has at most two generators as a set equation,
with no cardinality and no Dickson lemma. Theorem C, `win_normalize_iff`,
assumes only that `l v` is below every winning marking at `v`. The normalized
consume and produce are truncated `Nat` vectors; `normConsume_int` and
`normProduce_int` prove that they equal the integer formulas of the report.
Under `IsMinima` at a coreachable control, `w2At_iff_maxClosed` and
`maxClosed_iff_box` prove that width two, a max-closed normalized losing set and
a finite box are equivalent. The box follows from axis thresholds; the
three-generator converse needs no separate argument. Non-coreachable controls
lose everywhere. `Deriv` has finite labels only: start, enabled transfer and join.
`hit_of_win` is complete without promises. `win_of_hit` is sound when the losing
sets on the graph-forward cone of the query are max-closed. Theorem D,
`win_normalize_iff_hit`, therefore needs width two only on that forward cone;
`win_iff_hit_of_w2` is the all-control form. The opt-in examples pin the
two-seed box `[0,3) × [0,3)`, the interior seed `(1,1)` that breaks max-closure
and width two, the cancelling guard `(3,3)` with its unguarded control, and a
guarded self-loop. The two leaves have 73 exact public-root guards in
`two-counter-backward-basis-guard-counts.tsv` and
`two-counter-backward-basis-axioms.tsv`, limited to the standard three axioms or
smaller footprints. The core imports five Mathlib leaves only; the examples
import only the core, and both stay outside aggregate imports. Scalar minima,
activation closure (Theorem E), the path bound (Theorem B), endpoint recovery
and EXACT2 remain unmechanized. No algorithm, bit-cost bound, runtime solver or
resource authority follows.

`TwoCounterBoxClosure` (4 November 2026, B1) constructs coordinate
minima by `Nat.find`, so `theoremD_of_w2` and `theoremD_of_cone` need no supplied
`IsMinima` premise. `deriv_closed` and `deriv_le_closed` make `Deriv` the least
`Closed` family. The capped closure uses `Option` labels, one synchronous `step`
and fuel `n * (2 * cap + 1) + 1`. Each round is stored as a label list
(`rounds`), so it is evaluated once. A label potential proves `closure_stable`, and
`closure_le` proves leastness among `CappedClosed` families. `hit_of_cappedHit`
holds for every cap. `cappedHit_iff_of_bounded` needs every derivable label below
`(cap, cap)`. A cap above the consumes and the seeds only is not sufficient:
`dropSrc_cap_insufficient` clamps the start `(2, 0)` to `(1, 0)` before a
decreasing edge and loses a real hit. Under the forward-cone promise,
`win_of_cappedHit_normalize` makes positive capped answers exact for every cap.
The examples evaluate `cappedHit` by `decide` on the earlier fixtures. They pin
the unnormalized join false hit, the guards `(0, 1)` and `(1, 0)` after
normalization by the proved minima, and its absence there; a cap-20 self-loop
pin checks evaluation cost. The two leaves add 37 and 16 guards to the family
inventories. A complete cap or infinity tags
(Theorem E) and computed minima remain open.

`TwoCounterMaxPlus` and `TwoCounterActivation` (4 November 2026, B2)
mechanize Theorem E. A label is bottom or a pair over `Nat ∪ {∞}` (`Ext`); `Den`
is the set of markings below it. `maxPlus` runs `n` synchronous rounds over a
fixed edge list with no guard test. Bottom is the shared reach flag, and each
round is stored as a list (`layers`). A coordinate that changes in round `n`
becomes `∞` at every control that the changed controls reach (`tagged`, `n` flag
rounds). `move_le_maxPlus` proves closure under every listed edge.
`den_maxPlus_subset` proves that every label, tags included, lies below a family
that contains the start and is closed under join and guarded transfer, when every
listed edge is enabled at the start. The tag proof applies the pigeonhole
principle to an improvement chain of `n + 1` controls and pumps the positive cycle
that it finds. `activate` starts with `z` at `r` and no active edge. Each pass
activates every edge whose whole consume vector is below its source label, then
runs `maxPlus`. The fuel is `m + 1` passes; no cap, start or consume bounds a
loop. `den_activate` proves that the result denotes exactly the markings below
some `Deriv` label; `den_activate_least` proves that it is the least
downward-closed `Closed` family. `activatedHit_iff` decides `Hit` with no bound
premise, and `win_iff_activatedHit` decides `Win` under the forward-cone promise.
This closes the Theorem E item above. The examples pin the earlier fixtures, a
unit loop before a `(100, 0)` guard that cap 99 misses, the same loop with a
`(10^12, 0)` guard, the guard-erasure loop `(100, 100)` with displacement
`(1, -1)`, and a hidden internal front where `Hit` holds and `Win` fails outside
W2. The three leaves add 52, 18 and 17 guards to the family inventories. Scalar
minima, endpoint recovery, the path bound and EXACT2 remain unmechanized. No
bit-cost bound, runtime solver or resource authority follows.

A later change on 4 November 2026 stores each `maxPlus` call as one list (`table`):
rounds `n - 1` and `n`, the improvement flags and the tag marks are each evaluated
once, and a control reads its label by lookup (`maxPlus_apply` gives the per-control
form, so every statement stays the same). `activatedHit` runs the loop once
(`activated`). Interpreted evaluation of `activatedHit` on chain sources with 6, 9
and 12 edges fell from about 0.7 s, 7 s and 25 s to below 10 ms. Kernel evaluation
by `decide` is unchanged, because the kernel already caches equal reductions. The
examples pin `activatedHit` on a 12-edge `chain` and `winB` on a 4-edge chain; the
three B2 leaves now carry 58, 19 and 19 guards, and the scalar examples 24.

`TwoCounterUniversalOrigin` (4 November 2026, C1) mechanizes the
universal-origin lemma. `allOrigins_iff` proves that every origin
`(v, (0, 0))` wins exactly when every origin `Hit` holds, for every source: no
width promise and no normalization. `allOrigins_iff_activated` and
`allOriginsHit_iff` give the decision form on `activatedHit`, one query per
control. `step_lift_add` and `path_lift_add` replay a run with an extra vector
`p` and end at the former result plus `p`. `OReach` (some run from the origin
at `v` arrives at `w`) is a preorder, and `win_of_oreach` keeps losing origins
forward closed. `exists_sink` takes a losing control with the least forward set:
each control that its origin reaches returns to it. There `reach0_directed`
puts two arrivals `x` and `y` below the arrival `x + r + y`, so the downward
covers form a `Closed` family (`cov_closed`) and `deriv_le_closed` makes a hit
from that origin a win. The sink hypothesis of `reach0_directed` and
`exists_sink` is the control-return condition that the unrestricted multi-control
zero-origin lemma lacks: gives a two-control counterexample, with parallel
edges from the root that produce `(1,0)` and `(0,1)`. The mechanized lemma is
unaffected. The sink class occurs only in the proof; no algorithm
computes it. One origin query can be a false hit: the examples pin the join and
the hidden front, where the query at control `0` hits, the origin loses, and the
query at the sink control `1` fails. The two leaves add 17 and 12 guards to the
family inventories. The chart source and the exact-candidate checker that retire
EXACT2 remain unmechanized.

`TwoCounterChart` (4 November 2026, C2) mechanizes the chart construction
of (EXACT2) form and closes the item above. A candidate
family `C` lists generators at every control; `Up` is their upward closure.
`UpperIncl` has two finite checks: every seed, and every predecessor
`pred e t = a + (t - b)` of a candidate `t` at the edge target, lies above a
candidate at the edge source. `win_mem_up` proves `WinSet ⊆ Up` from it;
`upperInclB_iff` decides it. `chart` has one control per listed pair `(v, c)`, in
list order (`nodes`). Each original edge and each pair of listed endpoints `c`,
`t` gives a chart edge that consumes `h = max(0, a - c, t + a - c - b)` and
produces `h + g`, with `g = c - a + b - t`; residual seeds are `s - c`.
`chart_step_iff` states the exact step: a chart step from `((v, c), z)` to
`((w, t), z')` is an original step from `c + z` that arrives at `t + z'`. Under
upper inclusion, `win_chart_iff` proves that a chart origin wins exactly when
its candidate wins. `exact_iff` proves that upper inclusion with every chart
origin winning is `WinSet = Up` at every control. `exactCandidate` runs
`upperInclB`, then `allOriginsHit` on the chart, and `exactCandidate_iff` proves
that it decides `WinSet = Up` for every source and every finite family: no
width promise, no support layers (Theorem F) and no magnitude bound.
`canonicalB` is a separate check (`canonical_iff`: strict lexicographic order
and no comparable pair). The examples accept the true bases of the fixtures and
of the hidden front, whose winning sets then follow from the checker alone. The
exchange and amplifier sources and a source with no seed have false
candidates that pass `upperInclB` and fail only at the chart origins. The two
leaves add 33 and 18 guards to the family inventories. Scalar minima, endpoint
recovery and the path bound remain unmechanized. No bit-cost bound, runtime
solver or resource authority follows.

`TwoCounterScalar` (4 November 2026, B3) computes the coordinate minima of
 and closes the scalar-minima item above. `proj₁` keeps the control graph and
the first coordinate of every consume, produce and seed; `proj₂` is `proj₁` of the
coordinate `swap`. `win_proj_of_win` projects a winning path. `win_of_win_proj`
lifts a projected win: the second coordinate is chosen backwards along the path,
one consume per edge. In a projected source every `Deriv` label is a reachable
marking, so `scalarWins_iff` decides projected winning by `activatedHit` with no
width promise and no minima premise. `win_proj_of_bound` proves that a coreachable
control wins at `bound S = T + n * M`; the pigeonhole principle makes the reach
rounds stable after `n` rounds. `search` bisects `[0, bound S]` with fuel
`Nat.log2 (bound S) + 1` and one `activatedHit` per probe (`search_spec`).
`threshold₁_spec` gives the least projected threshold; `threshold₁_none_iff` gives
`none` exactly off the coreachable controls, and `coreachableB_iff` decides
`Coreachable`. `minima` is stored as a list (`minimaTable`). `isMinima_minima`
proves `IsMinima` at every control, so the classical `exists_minima` is not
necessary. `winB` returns `false` below the minima and else the activated hit of
`normalize S (minima S)`; `winB_iff` decides `Win` under the forward-cone promise.
`theoremD_computed` states Theorem D with computed minima. The examples evaluate
the minima by `decide` and match the proved minima of the fixtures, `joinBase`
included. They pin a control with no reachable seed, queries below the minima,
`dropSrc`, the pump with a `10^12` guard, and a false `winB` hit on the hidden
front, where the cone premise fails. The two leaves add 48 and 23 guards to the
family inventories. Endpoint recovery and the path bound remain unmechanized. No
bit-cost bound, runtime solver or resource authority follows.

`TwoCounterPathBound` (4 November 2026, B4a) mechanizes Theorem B
in the audited form and closes the path-bound item above. With
`M = maxStep S`, `T = maxSeed S` and `n` controls, the recurrence is `F₀ = n - 1`,
`Q₁ = T + M F₀`, `F₁ = n Q₁ + F₀`, `Q₂ = T + M F₁` and `F₂ = n Q₂ Q₂ + F₁`. The
edges are not split: one step lowers a coordinate by at most `M`. `Within step G k c`
says that some path of at most `k` steps reaches `G`. `within_le` is the pigeonhole
step: a path is cut at its first configuration that covers or leaves a finite box,
and repeated configurations inside the box are removed. Level 0 is the control
graph (`graph_short`, `n - 1` edges); level 1 is `proj₁ S` (`within_F₁`); level 2
is `S` (`within_F₂`). Outside the box the large coordinate is dropped, and the short
path of the level below lifts by `lift_graph`, `lift_fst` and `lift_snd`.
`exists_short_run` states Theorem B for edge words (`Run`): every winning marking,
of any magnitude, has a covering word of at most `F₂ S` edges. `theta w s` is the
least marking from which `w` is enabled and ends above `s` (`theta_le_of_run`,
`run_theta`), and `theta_le_H` bounds it by `T + M R` for words of at most `R`
edges. `minWin_le_H` bounds every minimal winning marking by `(H S, H S)` with
`H S = T + M F₂`; no width promise is used. The constant `12 M^5 n^5` is
not mechanized. The examples evaluate `F₂` and `H` by `decide`, give a one-edge
covering word for the pump from `(10^12, 0)` and its threshold `(100, 0)`, and
bound the minimal markings of `twoSeeds`, `threeSeeds` and `selfLoop`. The two
leaves add 44 and 14 guards to the family inventories. Endpoint recovery and
synthesis remain unmechanized. No bit-cost bound, runtime solver or resource
authority follows.

`TwoCounterSynthesis` (4 November 2026, B4b) mechanizes the synthesis and
admission contract and and closes the endpoint-recovery item above.
`normal S` normalizes the source by the computed minima, and `H' S = H (normal S)`
is its own path bound. `axisP S v` and `axisQ S v` bisect `[0, H' S]` for the least
activated hit at `(x, 0)` and at `(0, y)`. Under the all-control W2 promise
`hit_iff` makes every probe exact, `axis_shape` gives the normalized winning set
`{z | P ≤ z.1 ∨ Q ≤ z.2}`, `minWin_le_H` on `normal S` puts both thresholds below
`H' S`, and `axisP_spec`, `axisQ_spec` state that the searches return the least axis
points. `candidate S` lists no point off the coreachable controls, the minima alone
when `axisP S v = 0`, and else `minima + (0, Q)` and `minima + (P, 0)`; the table is
built once inside `admit` (`candidateTable`), and both checks and the result read
that one table. `synthesis_exact` and `synthesis_canonical` prove
that under W2 it is the exact canonical basis. `admit S` returns the candidate only
when `exactCandidate` and `canonicalB` accept it. `admit_iff` proves that `admit S`
returns a basis exactly when every control is W2; `admit_eq_some_iff` names the
basis, and `admit_sound` proves that a returned basis is exact and canonical with no
promise. Every loop has a proved clock: per control one coreachability probe and two
searches of at most `Nat.log2 (H' S) + 1` probes, plus the chart check; no loop is
bounded by a magnitude. The examples evaluate `admit` by `decide` on the fixtures:
`twoSeeds`, `selfLoop`, `joinSrc`, `cancelling`, `dropSrc`, the pump
(`H' = 80802020100`, 37 probes per axis) and a four-edge chain return their bases;
`threeSeeds`, the hidden front, `exchange` and `amplifier` return `none`. The pins
derive W2 and the exact winning sets of `joinSrc` from the checker alone. The two
leaves add 22 and 15 guards to the family inventories. No bit-cost bound, runtime
solver or resource authority follows. `minWin_normal_le_H` ( T1, one more
guard) proves that raw `H S` also bounds every minimal winning marking of
`normal S`: `minima S v + z` is then minimal for `S`. So a port may search below
raw `H S` in place of `H' S`.

`TwoCounterWidthBound` (4 November 2026 G1) proves the gap lemma
(report lines 121-202) and the consume form of audit E10. `deriv_add` replays a
finite `Deriv` with `p` added to the start and to every label, so `hit_mono` and
`activatedHit_mono` hold on every source and `search_spec` applies off the promise.
`le_gap_consume` bounds every point of an exact canonical family by
`T + (K C - 1) A`, with `K C` the total number of listed points and `A` the
largest consume coordinate (`maxConsume`); `le_gap` is the form with `M`. The proof
raises the points at or above a gap, keeps upper inclusion under `pred`, and uses the
leastness of `win_mem_up`; the second coordinate comes through the swap. Under the
all-control W2 promise `minWin_le_width` bounds every minimal winning marking by
`T + (2 n - 1) M`, from the minimal points of `W2At` and not from the producer, and
`minWin_normal_le_width` (in `TwoCounterSynthesis`) does the same for `normal S`.
Under `T = M` and `R = n M` the ceiling is `2 R`, which fits u64 to `R = 2^63 - 1`.
`loop_attains` proves that the one-control loop with basis `{(M, M), (2 M, 0)}`
attains the ceiling at `n = 1`.
`cycle_attains` proves the ceiling sharp for every `n ≥ 1`. The
source `cycle n M T` has one directed cycle of `n` controls; each edge consumes
`(M, 0)` and produces `(0, M)`, and the sole seed is `(T, n M)` at control `0`.
Every control is W2, with the exact basis `{(T + j M, (n - j) M), (T + (n + j) M, 0)}`
at control `j`. The point `(T + (2 n - 1) M, 0)` is minimal at control `n - 1`, and
under `n M ≤ T` it meets `maxSeed + (2 n - 1) maxStep`. The leaf adds 15 guards to the
family inventories and imports `TwoCounterPathBound` and `TwoCounterChart` only;
`TwoCounterSynthesis` now imports it and adds one guard. The Wk form of the report
(ceiling `T + (n k - 1) M`) is not mechanized: the lane has no Wk ceiling theorem.
After G2, `axisP` and `axisQ` bisect `[0, T + (2 n - 1) M]` in place of
`[0, H' S]`; `axisP_spec` and `axisQ_spec` take the ceiling from
`minWin_normal_le_width`, and the statements of `admit_iff`, `admit_sound` and
`admit_eq_none_iff` did not change. The pump now makes 9 probes per axis, not 37.

`VectorBoxInvariant` (4 November 2026 V1) is the dimension-generic member
of the family. Markings are `Vec d = Fin d → Nat` with the pointwise order; `Edge`,
`Source`, `Win`, `Reach`, `Deriv`, `Hit` and `Closed` (start, transfer, join) have
the two-counter shape. `NormW2At S v` states that the winning set is empty,
everything, or `Set.Ici p ∪ Set.Ici q` with `p ⊓ q = 0`. `pairSet S i j v` is the
set of markings whose `i` and `j` coordinates no winning marking at `v` has; it
takes no choice of generators. `pairSet_step` proves with no promise that an
enabled edge maps a pair set into the pair set of its target on the same
coordinates. Under the promise each pair set is max-closed (`maxClosed_pairSet`)
and every losing marking lies in one (`lose_iff_exists_pairSet`, for `2 ≤ d`).
`closed_pairFamily` gives a closed losing family per losing query, and
`win_of_hit_of_closed` replaces the max-closed premise of `win_of_hit`.
`win_iff_hit_of_normW2` is the exactness theorem on the forward cone. `pred_inf`
proves that the predecessor `a + (y - b)` preserves meets. Exactness is per query,
not per control, and concerns Boolean seed hits only. The examples pin the
acyclic source report lines 224-240, whose reachable cover is not
directed and whose box join `(1,1,0)` loses, and the false hit of report lines
592-596: a max-closed root with the three unit vectors as basis and a width-two
target. So the two promises are never mixed per control without a direction rule.
`win_iff_hit_of_compatible` mixes the two promises under a one-way
rule: tagged controls are normalized W2, untagged controls have max-closed losing
sets, and no edge goes from an untagged to a tagged control. One family carries the
root pair set at tagged controls and the losing set at untagged controls;
`pairSet_step` needs no promise, and `lose_step` keeps a losing set along an edge.
The rule is sufficient, not necessary. `mixed_false_hit_violates_dir` proves that
every tag of the false hit that meets the local premises has an edge from an
untagged to a tagged control.
`mixed_scc_false_hit` adds to the false hit a return edge from the
target to the root that consumes `(1,0,0)`. The control graph is strongly connected,
both bases stay the same, the root stays max-closed only and the target width two
only, and the false hit stays. So a Mixed source need not have homogeneous strongly
connected components. The two leaves add 43
and 31 guards to the family inventories and import four Mathlib leaves and the
core only. Normalization by coordinate minima, activation, the chart checker,
the path bound and a producer in `d` dimensions remain unmechanized.

`VectorNormalize` (4 November 2026 V2) states Theorem C with `d` counters:
`win_normalize_iff` assumes only that `l v` is below every winning marking, as in
the two-counter kernel. `IsMinima` asks for one attaining winning marking per
coordinate, and `exists_minima` constructs such minima. `W2At` is width two as a
set equation. `w2At_supports_disjoint` proves that the translated generators of a
width-two control have disjoint supports, so `normW2At_normalize` makes the
normalized source `NormW2At`. `win_iff_hit_of_w2_dim` is Theorem D in original
coordinates with width two on the forward cone of the query, for `2 ≤ d`. Exactness
is per query, not per control, and concerns Boolean seed hits only.
`win_iff_hit_of_compatible_dim` is the compatible rule in original coordinates:
`maxClosed_lose_normalize` keeps a max-closed losing set under translation by a lower
bound, and `hit_normalize_zero` proves that translation by zero keeps every hit. The
leaf adds 17 guards to the family inventories and imports `Mathlib.Data.Nat.Find` and
`VectorBoxInvariant` only. The minima search, activation, the chart checker, the
path bound and a producer in `d` dimensions remain unmechanized.

`VectorNormalizeExamples` pins a strict compatible source with three
counters. The root has the basis `{(1,0,0), (0,1,1)}`: it is W2 and its losing set is
not max-closed. The target has the three unit vectors as basis: its losing set is
`{0}` and it is not W2. The only edge goes from the root to the target. The minima are
zero, so `feed_exact` proves `Win ↔ Hit` at the root for every start. The leaf adds 9
guards to the family inventories and imports `VectorBoxInvariantExamples` and
`VectorNormalize` only.

`VectorWidthBound` is the gap bound with `d` counters. For an
exact antichain family `C` with `K C` points, every point is at most
`T + (K C - 1) A` in every coordinate, with `T` the largest seed coordinate and `A`
the largest consume coordinate (`minWin_le_gap_dim`). The proof is the proof of
`le_gap_consume` on one coordinate at a time. With at most `k` points at every
control, `K C ≤ n k` (`le_gap_widthK`). The source of report line 419 attains the
bound, and the `K C - 2` form is false there (`not_le_gap_two`). The leaf adds 20
guards to the family inventories and imports `VectorBoxInvariant` only.

`VectorClip` clips markings at a scalar cap `c`.
If every minimal winning marking is at most `c`, clipping keeps the winning sets
(`win_clip_iff`). The clipped closure `Clip S c` holds the seeds and the clipped
predecessors of its members. Every winning marking is above a member with no
hypothesis (`clip_sound`); under the cap every member wins (`clipped_exact`). With
at most `k` points at every control, the cap of `le_gap_widthK` makes the closure
exact (`win_iff_clip_widthK`). On the source of report line 419 with `c = 1`, the
closure holds `(1,0)` and `(1,0)` loses (`clip_pin`). No complexity claim is made.
The leaf adds 11 guards to the family inventories and imports `VectorWidthBound`
only.

`VectorIdealList` reads ideals as endpoints
`Fin d → Option Nat`, with `none` as ω. Membership, endpoint inclusion (`leI_iff`) and
the image endpoint are coordinatewise; the image lemma holds in both directions
(`img_mem`, `img_dom`, `not_enabled`), and an ideal inside a finite union of ideals is
inside one member (`single_dest`). `lose_of_forward_closed` puts every seed-avoiding,
forward-closed family in `Lose`, with no hypothesis on the source and with the guard
present. The checker `checkB` tests Initial, Avoid and Closed on an explicit record list;
`checkB_iff` gives the three semantic conditions on the record family, and
`checkB_sound` gives `¬ Win` on every source. On the Theorem C source `thmC` the records
`(1,ω)`, `(3,1)`, `(ω,0)` pass at `(2,1)` and two mutant lists fail (`thmC_accept`,
`thmC_reject`, `thmC_lose`). Completeness and the index-stream variant are not part of
the leaf. No complexity claim is made. The leaf adds 34 guards to the family inventories
and imports `VectorWidthBound` only.

`VectorClipLiteral` is about the
transfer loop: one control, seed `t`, one loop that consumes `(1,0)` and produces
`(0,1)`. `transfer_win` proves `Win ↔ t 0 ≤ x 0 ∧ t 0 + t 1 ≤ x 0 + x 1` by induction on
`Step` paths (`reach_iff`). With seed `(k,k)` (`win_L`) and `1 ≤ k`, the query `(2k-1, 0)`
loses (`lose_L`), also through the separator `x 0 + x 1 ≤ 2k-1` and
`lose_of_forward_closed` (`separator_L`). The minimal winners are the `k+1` points
`(k+i, k-i)` (`minWin_L`); every upward-generator list exact for `Win` has at least `k+1`
entries for every `k` (`generators_L`), and for `1 ≤ k` every ideal list exact for `Lose`
has at least `k+1` members (`ideals_L`); at `k = 0` every marking wins. With seed `(0,K)` the
minimal winners are the points `(i, K-i)` (`minWin_sep`). From `(s,0)` the reachable set
is the `s+1` points `(s-j, j)`, and every ideal list for its downward closure has at
least `s+1` members (`reach_DII`, `ideals_DII`). No complexity claim is made. The leaf
adds 26 guards to the family inventories and imports `VectorClip` and
`VectorIdealList` only.

`VectorClipConvex` uses `thmC` of `VectorIdealList`.
A forward-closed set that holds `(2,1)` and is closed under integer midpoints holds the
seed `(2,2)` (`midpoint_pin`, `no_convex_separator`), so convex and conjunctive linear
separators fail. The two-atom modular set `x 0 + x 1 ≤ 4`, `x 0 + 2 x 1 ≡ 0 (mod 4)` is
the five points and separates (`modI_points`, `modI_lose`). The exact
basis is `{(2,2), (4,1)}` and the losing set is the ideals `(1,ω)`, `(3,1)`, `(ω,0)`
(`minWin_thmC`, `thmC_lose_iff`). Guard splitting through two private controls moves the
cap of `le_gap_widthK` at `k = 1` from 2 to 6 and keeps the original winning set
(`split_cap`, `split_same`); at cap 2 the clipped closure of `thmC` holds a loser
(`clip_two`), and at cap 6 the clipped closure of the split source is exact with the
two-point basis (`clip_six`, `minWin_split`). `h5_pin` is the H5 counterexample: zero is
the minimal winner, but the unclipped predecessor chain inside the unit box does not
reach it. The leaf adds 22 guards to the family inventories and imports
`VectorClipLiteral` only.

`VectorRun` ( G11 run layer; `C_run(p)`; G6) is the shared layer of edge
words. `Path S v w u` chains the word `w` from `v` to `u` through edges of the source,
with no guards. `theta w s` iterates the exact predecessor along `w`, last edge first.
Each edge adds at most `A = maxConsume S` to each coordinate, so a seed bounded by `T`
gives a requirement bounded by `T + A |w|` (`theta_le`); production does not enter the
bound. A requirement wins at the start of its path (`win_of_path`), and every winning
marking lies above the requirement of some path to a seed (`exists_path_of_win`).
`path_append` and `path_split` join and split paths at a control. The leaf adds 12
guards to the family inventories and imports `VectorClip` only.

`VectorBackwardGrid` states the run bound as the
hypothesis `RunBound S L`: every winning marking lies above the requirement of a path of
length at most `L` to a seed. The geometric-dimension theorem supplies
`L = B*^(2^(g+1)-1)` with `B* = 2(n+m)d(M+T+1)`, from Theorem 14 through guard splitting
(our transfer); the original run length is at most the split run length, so no factor 2
is necessary. That theorem is not mechanized; it stays this hypothesis. With
`Rg S L = T + A L` (ours), every minimal winner is
the requirement of its short path (`minWin_eq_theta`) and is at most `Rg` in each
coordinate (`minWin_le_Rg`); each suffix requirement is at most `T + A j` for a suffix of
length `j` (`theta_suffix_le`). `Grid S R` holds the seeds and each exact predecessor
of a member that is at most `R` in each coordinate; an out-of-box predecessor is omitted,
never clipped. Every member wins with no hypothesis (`grid_sound`). Under the run bound
the upward closure of `Grid S (Rg S L)` is the winning set on the whole orthant
(`win_iff_grid`) and its minimal members are the minimal winners (`min_grid_eq_basis`).
No complexity claim is made. The leaf adds 14 guards to the family inventories and
imports `VectorRun` only.

`VectorIdealComplete` is
the converse of `checkB_sound` under `RunBound S L`. With `R = Rg S L`, a bounded endpoint
has each finite coordinate below `R`, so its coordinates are in the alphabet
`coords R = {ω, 0, ..., R - 1}` and each needs ⌈log₂(R+1)⌉ bits; `allEndpoints R d` lists all `(R + 1)^d` of them
(`card_bounded`, `mem_allEndpoints`). Clipping at `R` keeps every winning set
(`clip_win`). `capE R` replaces finite coordinates at least `R` by ω and keeps a losing
ideal losing (`lose_capE`); `omegaOf R x` puts each loser `x` in a bounded losing ideal
(`mem_omegaOf`, `lose_omegaOf`, `lose_in_bounded_ideal`). The record list `records S L`
holds, at each control, the bounded endpoints whose ideals lose, at most `(R + 1)^d` per
control (`records_length_le`). That theorem bounds the count only: the explicit list of
`n (R + 1)^d` records can be exponential in the input size, and record size, index length
and record count are separate quantities. Its family is the losing set (`fam_records`), so it
avoids the seeds and is forward closed (`records_forward_closed`), and it passes the
checker at every loser (`checkB_complete`, `checkB_exact`). The construction is
classical. On `thmC` the run bound holds at `L = 1`, so `R = 4`; the three records of
`thmC_accept` are bounded at `R = 4`, and the complete list passes at `(2,1)`
(`thmC_runBound`, `thmC_records_bounded`, `thmC_complete`). No complexity claim is made.
The leaf adds 32 guards to the family inventories and imports `VectorBackwardGrid` and
`VectorIdealList` only.

`VectorRunRecurrence` is arithmetic only. Its source is
the 2026 geometric-dimension paper: arXiv 2602.15483v1 (Lemma 18 pp. 12-13, Theorem 14
p. 11) and ICALP 2026, LIPIcs 374:177 (177:12-13, 177:11). It states the Lemma 18
recurrence `K 0 = n' - 1`, `K i = n' d^i ∏ (j < i) (Y + M K j) + K (i - 1)` and proves
`K i ≤ B ^ h i` with `B = 2 n' d (M + Y + 1)` and `h i = 2^(i+1) - 1` for `1 ≤ n'` and
`1 ≤ d` by direct induction (`K_le_pow`); `M` and `Y` can be zero, and `d = 0` breaks
the bound. This exact-base statement is ours; it implies Theorem 14 and the
polynomial-base Claim 19 of the paper, whose printed proof has slips. The explicit
constant `A = 4ndM(Y+1)` occurs in the arXiv proof, not in the Claim 19 statement, and
holds for `M ≥ 1`. Three pins record slips of the text. Thresholds `(1, 2)` with no fixed
coordinate order bound three vectors, not two (slip 1, the Claim 16 count;'s
C-bounded, its report lines 1974-1982, is equivalent to `orderedBounded`). This slip is in
the proof in both versions; the printed statement survives through the `d^g` slack.
`a + b ≤ 2 a b` fails at `(0, 1)` (slip 4), and the exponent of `∏ (j < g) A^(2^(j+1))`
is `2^(g+1) - 2` (slip 5); these two are in the arXiv v1 proof only, since the ICALP
version omits the Claim 19 proof. The leaf adds 15 guards
to the family inventories and imports nothing.

`VectorGuardEdge` adds edges to a source.
If `C` is exact and the predecessor of every listed point at the target of each new
edge is above a listed point at its source, `C` stays exact and no winning set changes
(`exact_extend`, `winSet_extend`). An edge that consumes `H = max C₀ 1 + 1` in every
coordinate under the width-`k` cap `C₀` is such an edge (`exact_highGuard_widthK`).
Guard splitting replaces an edge by a consume-only edge to a private control and a
produce-only edge from it; with the private list `(C w).map (· - e.b)` the family stays
exact and each original winning set is unchanged (`split_exact`, `winSet_split`;
N10). The leaf adds 16 guards to the family inventories and imports `VectorWidthBound`
only.

`VectorClipAcyclic` adds enabled runs of edge words and their
integer effect (`run_effect`). `ZeroCycles S` says that every closed path has zero
effect. Under it a closed segment of a run can be deleted, so every run has a run with
the same endpoints and length at most `n - 1` (`simple_run`), and every minimal winner is
at most `H0 = T + A (n - 1)` (`minWin_le_H0`). Cycle deletion keeps the original `n`
controls (ours). `H0` is the `g = 0` instance of `K_0 = n - 1` and matches the plain
graph-reachability bound `n - 1`. So the clipped closure is exact at `H0`
and at the width-`k` cap for every `k ≥ 1` (`clip_rankZero_exact`); a rank that
decreases along every edge gives `clip_acyclic_exact`. A two-control chain attains the
cap, and a zero-effect loop satisfies `ZeroCycles` with no decreasing rank. No
complexity claim is made. The leaf adds 20 guards to the family inventories and imports
`VectorRun` only.

`ProfileCofinalExtension` selects finitely many actual outgoing arrows at each
world. A factor continuation must reflect the chosen join order: persistence
then makes the selected components detect every future upper bound. Selected
adjoints supply a finite least-bound evaluator; selected square equations
separately prove stability. The criterion has no arbitrary-profile evaluator or
stability field, and the general leaf has no `FiniteFutures` premise.

The cofinal certificate is indexed by J. `fixedEquiv` identifies the criterion
with `FixedExtension` for those prescribed joins, with exact induced order and
actual-action recovery. `exists_fixedExtension_iff` requires coverage only for
the join choice it witnesses. The stronger uniform-cover and injective-factor
corollaries are separate. Injectivity reflects the order here because transports
preserve joins; an arbitrary injective monotone map need not reflect order.
The downstream `ProfileCofinalExtensionFinite` selects all outgoing arrows with
identity continuations and identifies both the existing finite criterion and
its actual action. The landed six mathematical bodies remain unchanged.

The opt-in `ProfileCofinalExtensionExamples` constructs identity lifts and
singleton square values for the trivial ℤ action on `(ℕ, max, 0)` before deriving
its full and thin actions. Evaluation is exactly the current finite maximum.
Outgoing arrows are infinite and the value order has an infinite ascending
chain. `ProfileCofinalExtensionControls` shows that deleting reflection breaks
selected detection and unit reconstruction on the existing idempotent action;
this control does not satisfy all the other square hypotheses. It also checks
empty parallel square values and reuses the existing distinct parallel births,
unstable prescribed chain and multiplication results 3 versus 2. Both control
leaves remain outside public umbrellas and the three mathematical leaves.

These five new leaves have 106 exact public-root guards in
[`profile-cofinal-extension-guard-counts.tsv`](FutureEvidence/profile-cofinal-extension-guard-counts.tsv)
and [`profile-cofinal-extension-axioms.tsv`](FutureEvidence/profile-cofinal-extension-axioms.tsv),
limited to the same standard three axioms or smaller footprints. Their isolated
focused checks do not constitute shared verifier enrollment or an integration
gate. Finite bound detection is not finite principal presentation or an
executable factor/square enumeration. No native authority, physical capacity,
runtime choice or translation adequacy follows.

## Fixed aliases after late delivery

`FixedAliasPublication` checks one choice at each delivered publication prefix
before testing every listed successor. The executable viability recurrence
synthesizes a policy and is equivalent to acceptance by the finite policy
checker. Synthesis retains the successful child plans in source order. Policy
queries walk that plan. The checker visits siblings in one pass, carrying
their original ordinals. The two-key fork has a matching on each completed path and no
single strategy. A permitted spare key or an earlier distinguishing delivery
makes a concrete control viable.

`FixedAliasPublicationReplay` compiles mandatory replays within each
first-publication cone. The first list is restricted by all its replay lists,
and every replay keeps its place as a delivered event. The same policy passes
the original and compiled checks when already fixed keys pass their replay
restrictions. The contract presumes authenticated subjects, a valid initial
assignment and a complete delivery tree whose eligibility is independent of
the chosen keys. The default `MinervaExperiments` target builds the modules.
Consumers import the specific modules they use. Rust history admission and
live authorization are separate decisions.

## Observations and retained field outcomes

`Minerva.Experiments.Navier` contains five mathematical leaves about closed
descriptions, observation tests, and retained computational outcomes. Declaration
names remain `Minerva.Navier.*`; there are no old-path forwarding modules.

`ClosedDescription` packages finite real coefficients, a closed information
element, and a supplied boundary. `ObservationClosure` saturates sets of complete
states under a selected test family: adding tests gives a smaller closure, but
applying that closure to an already coarse-saturated set retains the lost
alternatives. Its packet example separates present observations from intervention
readouts.

`OperationalOutcome` keeps the returned index, payload, and successor together,
including refusal successors. Its sequencing laws require coverage of the actual
first outcome and use that complete return in the continuation. Protocol soundness
also requires a permitted request, a retained successor, and a sound prediction.
The packet examples distinguish cold and warm budgets, successful continuation,
and charged and uncharged refusals.

`ModeEvolution` proves exact real exponential identities and conservation for a
supplied finite permutation of paired fluxes. `SupportedEvolution` instantiates
existing supported sequencing: equal present observations can select different
next requests and exact mode values. It is an example and stays outside the
aggregate import.

These are checked experimental models. They establish no theorem about an actual
solver, floating-point error, FFT or wavelet adequacy, continuum limits, native
resource custody, termination, or Aeneas failure and divergence. The five leaves
retain all 31 exact axiom guards and build through the existing research glob.

From `proofs/`, run `./verify-lean.sh MinervaExperiments`. No native Navier checkout,
generated Navier model, or extraction target is required.

## Routable point layouts

`Minerva.Experiments.Deadlock` holds research that arose from deadlock reachability for three
lock words (Q449) but is not yet a statement about lock programs. Its leaf `LeadLayout` is about
finite point sets and imports four Mathlib modules only.

Points of a finite linear order carry coordinates `x` and `y` in a linearly ordered abelian
group, with sum `s = x + y`. A pair `(u, v)` is `Routable` when `x` does not fall from `u` to
`v` or no point has its `x` strictly between, the same for `y`, and `s` does not rise or no
point has its `s` strictly between; the witness ranges over all points, earlier or later than
both ends. `card_le_four`: distinct points with every forward pair routable number at most four.
`card_le_two`: if `x`, `y` and `s` are each injective, at most two. `four_attained`: four is
attained over `ℤ` by `(0, 0)`, `(-4, -4)`, `(-4, 0)`, `(0, -4)` in this order.
`routable_layers`: with `B` points per layer, point `r` of layer `l` at `(-2 B l, B l + r)`,
every pair from layer `l` to layer `l + 1` is routable among all the points. The proof writes
`x`, `y` and `-s` as three coordinates with sum zero: of two distinct points one of them
strictly falls, a falling coordinate takes only two values when every forward pair skips in it,
and each of its level sets has at most two points.

Not claimed: anything about lock programs, threads, crossings or connectors. The premise
`hinj` of `card_le_four` cannot be dropped (copies of one point make every pair routable), and
that instance is not pinned. Routability survives deleting points, so the routable pairs contain
no five-clique; the Turán counts that follow, the bound `3 (n - 1)` without repeated
coordinates, and the reading of `routable_layers` as layered reachability are paper statements,
not theorems here, and `routable_layers` is stated for consecutive layers only. `card_le_four`
and `card_le_two` are Theorem L1 and Corollary L2 report. The leaf has 4 exact
axiom guards and builds through the research glob.

## Residue windows

`Minerva.Experiments.ResidueWindow` checks the lower half window bound (register
O132). Its leaf `ResidueWindow` imports four Mathlib modules only.

A program appends bits to a word whose length modulo `μ` is the start `c`. The first stage
writes one bit, a literal or one input coordinate, and reads no residue. Each later stage
selects a width, one or two, from a window of its recent receipts, and a block of that many bits
from the window and the immutable input `x : Fin m → Bool`; a stage that succeeds returns the
new length modulo `μ` as its receipt. Every write spends one unit of allowance. Two programs are
equivalent when they append the same word and end with the same tag from every start, input and
allowance. `Saturates μ m v`: every program of arity `m`, read with full history, has a
window-`v` equivalent. A width table sees the window, at most `v` receipts, and its stage index,
and a bit table also sees `x`; tables are arbitrary functions, and none sees the start before
the first receipt, the allowance, earlier bits, expired receipts or a register. The report
proves on paper that the least saturating window is `max(2, ⌈log₂ μ⌉)`.

`not_saturates_one`: window one fails for every `μ ≥ 2`. `not_saturates_two`: window two fails
for every `μ ≥ 5`. Both hold at every arity. `not_saturates_of_lt`: every window with
`2 ^ v < μ` fails at every arity with `μ ≤ 2 ^ 2 ^ m`. Along the way: every allowance observes
the cut of the full-allowance run (`run_cut`); the rest of a run depends on the receipts only
through the window (`merge_absorbing`); wider windows saturate when narrower ones do
(`Saturates.mono`); rows of `μ - 1` stages with `μ - 1 - c` doubles on start `c` do not identify
the starts when `2 ^ v < μ` (`not_identifies_endpoint`); a program whose widths are all one has
a window-one equivalent (`unit_window_one`). The proofs follow the report's absorbing merge
(Lemma 1), common-endpoint witness (Theorem 6), immediate-scope control and five-start
literal-bit obstruction.

Not claimed: the upper half (`identifies_sharp`, `saturates_sharp`, `saturates_iff`), the
backward router and the finite core of Theorem 4; nothing here says that `max(2, ⌈log₂ μ⌉)`
receipts suffice. Below the arity `μ ≤ 2 ^ 2 ^ m` only windows one and two are excluded; the
fixed-arity values beyond `μ = 8` are open (Q453). No claim about shipped code: the shipped cell
is `μ = 2`, width one, window one, where `runHistory_eq` of
`Minerva.Verification.Vave.SequenceReadout` shows that windows collapse. This leaf does not
import it, `unit_window_one` is stated in the pure model only, and no bridge to `runHistory_eq`
is stated. The leaf has 8 exact axiom guards and builds through the research glob.

## Weighted frames

`Minerva.Experiments.WeightedFrames` asks when a weighted resource frame has finitely many full
intuitionistic theories, and how many (registers Q497, Q508 and Q514). Its classification and
counting leaves are `CreditIndex`, `Ladder`, `CheapAtom`, `Classification`, `SubsetGap`,
`PrincipalChain` and `TheoryCount`. The residual witness adds `ResidualObservation`,
`ResidualRow`, `ResidualIndex`, `ResidualProgression` and `ResidualWitness`. These leaves use
the landed definitions of `Minerva.Intuit.WeightedObserver` and `Minerva.Intuit.TheoryReduction`,
with imports of `WeightedObserver.NeutralSpending` and `WeightedObserver.GlobalMenuExamples`
outside the public Intuit umbrella.

The setting is a complete-return execution `e` with `e.GlobalMenu w menu`, `e.Uniform w` and,
where needed, `e.ReadbackComplete`, whose reachable frame is F(w, D)
(`MenuReachability.realize_coordinates_iff`). "Finitely many theories" is
`(Set.range (theory (e.model w policy.covered))).Finite`. The criteria are `Menu.Principal`
(every demand a multiple of the least demand `g = menu.minimum nonempty`) and
`g ≤ w.minimumGap`.

`infinite_of_cheap_atom`: over any finite atom type, if some atom costs less than `g` and the
menu is not principal, there are infinitely many theories; `one_atom_infinite` is its case
`Unit`. `finite_of_criterion`: over a nonempty finite atom type, a principal menu or
`g ≤ w.minimumGap` gives finitely many theories, assembled from the landed
`Principal.Execution.forces_exact` and `Execution.forces_exact_of_menu_gap`.
`one_atom_classification`: for one atom, finitely many theories iff the menu is principal or
`g` is at most the weight (`minimumGap_unit`). `menu_execution_classification` is the same on
`GlobalMenuExamples.execution`, and `weight_one_two_three_infinite` reads the parameters of
`NeutralSpending` (weight one, demands two and three) on it. The proof indexes missing credits by
a Rieger-Nishimura recursion (`index` in `CreditIndex`, its cone law, the row lemma
`index_add_minimum`: one step of `g` raises the index by 0 or 2, its parity, and the zigzag
`zigzag_strictMono`), and `LadderIndex` (in `Ladder`) turns a forth-and-back index on an
up-closed set of worlds into the truth of the ladder `rnAt`, so equal theories give equal
indices.

The classification is proved for every nonempty finite atom type in `SubsetGap`, which removes
the restriction to one cheap atom. `infinite_of_close_sums`: if two subset sums
`w.sum B < w.sum B'` differ by less than `g` and the menu is not principal, there are infinitely
many theories, whatever the single weights. `infinite_of_gap_lt` is its form with
`w.minimumGap < g` (register Q508), and `weighted_frame_classification` joins it with
`finite_of_criterion`: over every nonempty finite atom type, finitely many theories iff the
menu is principal or `g ≤ w.minimumGap` (register Q497; its type is that of the conjecture as
fixed before the proof). `menu_execution_weighted_classification` is the same on
`GlobalMenuExamples.execution`; `weights_two_three_infinite` pins two atoms of weights two and
three with demands two and three, where no single atom is cheap; and `finite_observer_iff`
reads the classification, for an execution whose worlds have finite cones, as the existence of
a finite exact observer, with its instance `menu_execution_finite_observer_iff` on the menu
execution (`menu_execution_finite_cones`). The proof reuses the one-atom index on the worlds
with nothing acquired and credit at least `w.sum B` (`Bottom`, `bottomIndex`), with the ladder
started from `¬ allOf B` and `¬ allOf B'` (`relAt`, `RelativeIndex`).

`PrincipalChain` and `TheoryCount` say which states share a theory and count the theories
(register Q514). The options of a state are the sets of atoms it can afford together, and its
chain is the set of option sets of the reachable states with the same mask.
`theory_eq_iff_chain`: under the finiteness criterion two states have the same theory iff they
have the same mask and the same chain; `chain_complete_iff`: with complete readback, mask and
chain determine the theory only under the criterion. `theory_count_of_gap`: if
`g ≤ w.minimumGap`, the number of theories is `∑ S, (w.critical S).card`, one for each mask `S`
and each subset sum of the atoms missing from it; that is at most `3 ^ n` for `n` atoms
(`theory_count_le`), and exactly `3 ^ n` when distinct sets of atoms have distinct sums
(`theory_count_of_distinct_sums`). `theory_count_of_principal`: for a principal menu, the number
of theories is the number of pairs of a mask and a chain on the principal frame
`Principal.World`, whose worlds share a theory exactly when they share mask and chain
(`PrincipalChain.sameTheory_iff_chain`). For one atom there are three theories when `g` is at
most the weight (`one_atom_count_of_gap`) and four when the menu is principal and the weight is
below `g` (`one_atom_count_of_principal`).

On the canonical `Fin 3` execution, `ResidualWitness.infinite_theories_on_progression`
uses the fixed formula `¬c ∧ ((a ∨ b) ∨ ¬(a ∧ b))` as the variable in the ordinary
Rieger-Nishimura ladder, with the original bottom and forcing order. It gives infinitely many
full theories along one empty-mask credit progression when
`g ≤ w(a) ≤ w(b)`, `w(a) + w(b) < w(c) < w(a) + w(b) + g`, and a listed demand is
not a multiple of `g`.

For demands `{2, 3}`, a false empty world sees the empty row up to two potentials earlier.
`DelayedMex` proves when this one-step delay gives consecutive unbounded indices once the
nonempty future indices have stabilized. `DelayedLedger` checks the two successive inputs
needed to start growth before stabilization. Its two first-arrival tables yield indices
`q - 29` from potential 38 and `q - 11` from potential 20. `DelayedLedgerObservation` gives
the five- and eight-term original formulas. Applying those tables to the formulas requires
an exact ladder index and agreement with every nonempty future. The same leaf constructs
the original disjunction of all atoms on the primary frame, where the first three empty
indices `2, 2, 4` refute a launch test that checks only the first input.
`DelayedHighIndex` proves that a rank of at least `M + 4` then grows by one at every
subsequent potential if nonempty future ranks are bounded by `M` and their arrival sets
are exact and monotone. The six-atom corollary requires a verified bound of 64.

`RelativePair` proves the obstruction for the spending menu `{2, 3}`.
When `w.sum C = w.sum B + 1`, the pair `β = V ∨ ¬P_B`, `χ = β ∨ ¬P_C` generates infinitely
many original truth sets. Its `n`th ladder term holds on the empty row exactly through
potential `w.sum B + n` (`forces_pairLadder_iff`, `pair_generated_infinite`). The bound of
three ordinary unary truth sets holds uniformly over the pair's algebra exactly when `B`
is nonempty (`pair_unary_bound_iff`). The common lower bound `β` is then dense. When `B`
is empty, `χ` denotes the original excluded middle of `β`, and the ordinary unary
fragment of `β` is infinite (`empty_lower_unary_infinite`). Ordinary unary substitution, the
shared `MinervaOrder.Intuitionistic.substitute` of `MinervaOrder.IntuitionisticRenaming` with
one parameter, agrees with `ResidualObservation.instantiate`.

`RelativePairExamples` verifies the unique unit comparison of the repeated weights
`(2, 2, 16, 7, 7, 7)` and checks that the relative second disjunction holds at empty
potential 21 while its ordinary unary counterpart fails there. The weights `(1, 2)`
give a dense lower formula with cutoff one, and the singleton weight `1` with the
empty lower mask witnesses failure of the unary bound at cutoff zero. The smaller
frames compare density hypotheses outside the eligible six-atom class. The general
replacement question still allows a fresh coloring from outside the pair's algebra.

Whether one fixed formula suffices under the general close-subset-sum criterion remains open.
Outside the finiteness criterion the infinite theories remain unclassified, as do the other
one-atom formulas. The principal count is given by the census of mask and chain. The observer
form assumes finite cones, established here for the menu execution. The results concern pure
frames. The eighteen leaves have 153 exact axiom guards and build through the research glob.

## Recognition: convex dimension

`Minerva.Experiments.Recognition` holds query lower bounds for recognizing antimatroid classes
from an enabling oracle (register Q499). Its leaf `ConvexDimension` imports
`Minerva.Order.PosetRecognitionMembership` only and reuses that family's query model: `Query`
algorithms, the gate oracle `oracle`, least gates `IsLeastGate` and the membership oracle
`memOracle`.

`ConvexDimLe G k`: some `k` basic words, each with distinct letters and exactly the live
letters, realize the reachable family of `G`, whose members are then exactly the unions of one
prefix of each word (`Realizes`). This is the definition prompt; words with
distinct letters suffice (`convexDimLe_iff_exists_realizes`). `DecidesCdim k`,
`DecidesCdimLeast k` and `DecidesCdimMem k`: an algorithm answers whether the convex dimension
is at most `k` against the gate oracle of every monotone gate, against that of every least
gate, and against the membership oracle of every monotone gate.

The reference `blockGate t` lives on `r` blocks of lengths `t i` and one further letter `y`. A
block letter needs every earlier or every later letter of its block, and `y` needs a complete
block. Each block forward and each block backward, followed by `y`, realize its family, so its
convex dimension is at most `2 r` (`convexDimLe_blockGate`). An interior tuple `a` picks one
letter of each block, neither the first nor the last. The alternative `altGate t a` also
enables `y` at the set `Sa t a` of the other block letters. Its family is the reference family
with the one set `Qa t a` added (`reachable_altGate_iff`). The prefix and the suffix of each
block through `a i`, with `Qa t a`, are `2 r + 1` pairwise incomparable paths, so its convex
dimension is not at most `2 r` (`not_convexDimLe_altGate`). That step uses only the antichain
bound `not_convexDimLe_of_antichain`, not Dilworth's theorem. All these gates are least gates
(`isLeastGate_blockGate`, `isLeastGate_altGate`). The gate oracles differ only about `y` at
`Sa t a` and `Qa t a`, and the membership oracles only at `Qa t a` (`oracle_altGate_ne_iff`,
`memOracle_altGate_ne_iff`). The adversary count `cost_ge_of_separated` holds for any oracle
model: if each query separates the reference from at most one alternative, and the algorithm
returns a different value on each alternative, it asks at least as many queries against the
reference as there are alternatives.

`prod_le_cost_of_decidesCdim`, `prod_le_cost_of_decidesCdimLeast` and
`prod_le_cost_of_decidesCdimMem`: an algorithm that decides convex dimension at most `2 r` asks
at least `∏ i, (t i - 2)` queries against the reference, in each of the three models. For `r`
blocks of length `m` that is `(m - 2) ^ r` on `r m + 1` letters (`pow_le_cost_of_decidesCdim`
and its two companions), and `2 ^ r` on `4 r + 1` letters (`two_pow_le_cost_of_decidesCdim` and
its two companions). No side condition on `t` is needed: when some block has length at most
two there is no interior tuple, and the bound is zero.

Not claimed: the bound is proved for even thresholds `k = 2 r` only, and the staged
construction for odd `k` is not formalized. It is proved on the block alphabet of
`1 + ∑ i, t i` letters only, so `Ω(n ^ ⌈k / 2⌉)` at every `k` and every number `n` of letters
is not a theorem here. It bounds deterministic algorithms on one fixed reference input and says
nothing about randomized or average cost. On the block lists the intake explorer checked,
the reference has convex dimension exactly `2 r` and each alternative exactly `2 r + 1`; that is
a finite check, not a theorem, and it is false for short blocks (one block of one letter has
dimension `1`). In general only "at most `2 r`" is proved for the reference. Upper bounds,
certificates, chains, the closure, rank and extreme-point oracles, and
Enright's layered graph-search bound are not stated. The leaf has 28 exact axiom guards and
builds through the research glob.

## Run Koszul complexes

`Minerva.Experiments.RunKoszul` proves Statement T (register Q527): under Droste's
forward cube axiom the Koszul complexes of a vector system's runs are contractible over `ℤ`. Its
leaf `RunKoszul` imports `Minerva.Process.Cubes.StartCount`, `Minerva.Process.Cubes.Chordal` and
six Mathlib modules, and is stated over the landed `VSys`, `IsRun`, `Flips`, `Class`,
`StartCube`, `BeginsWith` and `ForwardCube`.

`firstCube_of_forward` (F7): under `ForwardCube S`, every finite set of first letters of the
class of a run spans a legal start cube with which the class begins. The leaf proves this
first-cube statement itself; no `StartForward` leaf (O292) is on the trunk.
`begins_iff_first_of_forward`: the start complex of a class is the full simplex on its first
letters, and with finitely many directions `J2Local_of_forward` gives `J2Local`. `tail_unique`
(P4): a class has one tail, up to flips, after each order of a legal start cube that begins it.

`sbd` is the augmented boundary on labelled simplices over `ℤ` and `scon v` the cone on a vertex;
`simplex_contract`: on a nonempty simplex the cone on the least vertex is a contraction. A cell
of `KCell S t` is a legal start cube `A`, with `t` positive on `A`, and a class from `1_A` to
`t`; `kbd` is the differential (`kbd_kbd`). `kbd_filter` (P5): the complex is the direct sum of
the subcomplexes of the classes. `key_injective` and `range_key` (P6): under the axiom the cells
of a class `κ` are the faces of the simplex on `firsts κ`. `koszul_contractible`: under
`ForwardCube S`, for `t ≠ 0`, `K(0, t)` has an integer homotopy `H` with
`kbd (H z) + H (kbd z) = z`, the cone on the least first letter. `koszul_exact` and
`koszul_exact_at`: every cycle is a boundary; the second is `K(x, x + t)` for every legal `x` and
`t ≠ 0`, when the axiom holds at every legal point.

The dual: `dmul` is an associative product (`dmul_assoc`) on chains over all pairs of a point and
a direction set, and vanishes off legal cubes. The signed cube algebra `D` is the submodule
`dLegal` of chains on legal cubes; every product lies in it (`dmul_mem_dLegal`), and its vertex
`ω(x, ∅)`, a left identity on the legal cubes starting at `x` and a right identity on those
ending at `x`, lies in it iff `x` is legal (`vertex_mem_dLegal_iff`). `omegaWord` reads a word
in `D` (`omegaWord_mem_dLegal`); it is multiplicative, kills the dual relations, and the word
values span `D` (`span_omegaWord`).
`dual_word_zero` and `dual_word_sign`: a run that is not an ordering of a legal start cube
reaches an adjacent pair that is not a legal square, and an ordering `w` of one equals
`(-1) ^ winv w` times its increasing order. So, word by word, the run letters under the dual
relations, multiplied chronologically, give `D`.

Not claimed: no run category, path algebra, quadratic dual, Ext group or Koszul predicate is
defined; Mathlib has none. Over `ℤ` the name is an integral linear resolution, never "Koszul
over `ℤ`", and assembling the complexes into resolutions of the vertex modules is not formalized
. Koszul over every field follows only from a cited result, Theorem 2.6.1 of
Beilinson, Ginzburg and Soergel or Definition 2.14 of Gan and Li, and neither is proved here.
That, for finitely many legal points, the quadratic dual is `D^op` and the left Ext algebra is
`D`, with left duals and chronological products, is prose; with infinitely many nothing of the
kind is claimed. T is proved from `ForwardCube S` at the base, the axiom at the points
reached from it. The leaf has 94 exact axiom guards and builds through the research glob.

## Run Koszul complexes: the missing-type theorem

Six further modules of `Minerva.Experiments.RunKoszul` prove, for three directions, the
missing-type theorem packet, whose statements and hand proof they follow. They
import only modules of the subject: `ForwardFailures` imports `RunKoszul`;
`FirstStepCancellation`, `TwoStageHomotopy` and `MissingTypeExhibits` import `ForwardFailures`;
`MissingTypeCells` imports the first two of these, and `MissingType` imports `MissingTypeCells`.
`K(x, x + t)` is `K(0, t)` of `S.shift x`. The packet's T1, T2 and T3 are
`koszulContractible_shift_of_type_missing`, `every_type_at_three_bases_of_not_koszulExact` and
`koszulContractible_shift_of_two_bases`.

Definitions (`ForwardFailures`). `FwdFailure S x a b c`: `a`, `b`, `c` are distinct, and every
vertex of the unit cube at `x` on `{a, b, c}` is legal except `x + e a + e c`, which is illegal;
its type is `{a, c}`. `NoType S a c`: no forward failure of type `{a, c}` at a point reached
from the origin. `FailureBase S x`: some forward failure is at `x`. `ThreeDirections i j k`:
`i`, `j`, `k` are distinct and are all the directions. `CancelDir S a`: if `a :: u` and
`a :: v` are flip-related, so are `u` and `v` seen from `e a`. `FirstLetter S r a`: some word
flip-related to `r` begins with `a`. `KoszulExact S t`: every integral cycle of `K(0, t)` is a
boundary. `KoszulContractible S t`: a `ℤ`-linear `H` on the chains of `K(0, t)` has
`kbd (H z) + H (kbd z) = z` for every `z`.

Words (`FirstStepCancellation`), with `ThreeDirections i j k`. `forwardCube_iff_forall_noType`:
`ForwardCube S` iff `NoType S a c` for all `a`, `c`. `transport` (the packet's Lemma 4.2), with
no hypothesis on failures: if `j` and `k` are first letters of the class of a run `r` and no
word of the class begins with `j :: k`, then for some `n` a word of the class begins with `n`
letters `i`, there is a forward failure of type `{j, k}` with third direction `i` at
`x = vec (List.replicate n i)`, and `up x {i, j, k} ≤ vec r`. `pair_prefix` (Corollary 4.3):
with `NoType S j k`, if `j` and `k` are first letters of the class of a run, a word of the class
begins with `j :: k`. `cancel_absent` (Theorem 4.1, cancellation part): with `NoType S j k`,
`CancelDir S j` and `CancelDir S k`; `cancelDir_shift_of_noType` (in `MissingType`): the same
for `S.shift (vec z)`, for every run `z`. `leftCancel_of_two_absent` (in `MissingType`): with
`NoType S j k` and `NoType S i k`, `LeftCancel S`.

The homotopy (`TwoStageHomotopy`, `MissingTypeCells`). With a direction `V κ` for each class
`κ`: `ExtendsBy v b b'` says that `v ∈ b'.A` and the `v`-face of `b'` is `b`;
`ContainsOrExtends V b`, that `b` contains the direction of its class or extends by it;
`UniqueExtensions V`, that two cells of one class that contain its direction and have the same
face there are equal; `containsOrExtendsSpan V` is the span of the cells with
`ContainsOrExtends V`. `coneMap V` sends a cell that lacks its direction and has an extension by
it to a chosen such extension, with a sign, and every other cell to `0`: one that contains its
direction, and one that lacks it and has no extension. `coneMap_contract`: under
`UniqueExtensions V`, `kbd (coneMap V z) + coneMap V (kbd z) = z` for every
`z ∈ containsOrExtendsSpan V`.
`twoStageHomotopy V₁ V₂ = coneMap V₁ + coneMap V₂ ∘ (1 - kbd ∘ coneMap V₁ - coneMap V₁ ∘ kbd)`;
`twoStageHomotopy_contract`: under `UniqueExtensions V₂`, if
`1 - kbd ∘ coneMap V₁ - coneMap V₁ ∘ kbd` sends every cell into `containsOrExtendsSpan V₂`, then
`twoStageHomotopy V₁ V₂` is a contracting homotopy of `K(0, t)`. `dir₁ i j k κ` is `j` if `j` is
a first letter of `κ`, else `k` if `k` is, else `i`; `dir₂ i j k κ` is `k` if `j` is a first
letter of `κ`, else `dir₁ i j k κ`. With `ThreeDirections i j k` and `NoType S j k`:
`uniqueExtensions_dir₁` and `uniqueExtensions_dir₂` give `UniqueExtensions`; for `t ≠ 0`,
`bad_structure` (a cell without `ContainsOrExtends dir₁` has `ContainsOrExtends dir₂`, and so
does every extension by `dir₁` of each of its faces) and `defect_mem` (the hypothesis of
`twoStageHomotopy_contract` for `dir₁`, `dir₂`). `cell_eq_of_comp_eq_of_not_mem` (in
`MissingType`), with the same two hypotheses: two cells without `i` with the same cube and the
same composite are equal.

Theorems (`MissingType`). `koszulContractible_of_noType`: with `ThreeDirections i j k` and
`NoType S j k`, `K(0, t)` is contractible over `ℤ` for every `t ≠ 0`; the homotopy is
`twoStageHomotopy (dir₁ i j k) (dir₂ i j k)`, by `twoStageHomotopy_contract`,
`uniqueExtensions_dir₂` and `defect_mem`. `koszulContractible_shift_of_type_missing`: with
exactly three directions (`Fintype.card Θ = 3`), if `j ≠ k` and there is no forward failure of
type `{j, k}` at any point, then `K(x, x + t)` is contractible over `ℤ` for every legal `x` and
every `t ≠ 0`. `koszul_contractible_three`: with `ThreeDirections i j k` and `ForwardCube S`,
`K(0, t)` is contractible over `ℤ` for every `t ≠ 0`. `fwdFailure_type_eq`: with
`ThreeDirections i j k`, two forward failures at one point have the same type.
`every_type_at_three_bases_of_not_koszulExact`: with exactly three directions, if
`K(x, x + t)` is not exact for some legal `x` and some `t ≠ 0`, then for all `j ≠ k` there is a
forward failure of type `{j, k}`, and there are three distinct failure bases.
`koszulContractible_shift_of_two_bases`: with exactly three directions, if every failure base is
one of two points, then `K(x, x + t)` is contractible over `ℤ` for every legal `x` and every
`t ≠ 0`.

Lemmas. `ThreeDirections.swap`: `ThreeDirections i j k` gives `ThreeDirections i k j`.
`fwdFailure_comm`: `FwdFailure S x a b c ↔ FwdFailure S x c b a`; `noType_comm`:
`NoType S a c ↔ NoType S c a`; `noType_shift`: `NoType S j k` gives
`NoType (S.shift (vec z)) j k` for every run `z`; `fwdFailure_shift`:
`FwdFailure (S.shift x) y a b c ↔ FwdFailure S (x + y) a b c`.
`exists_front_swap_of_flips_of_head_ne`: if `d :: u` is flip-related to a word not beginning
with `d`, then `u` seen from `e d` is flip-related to some `e :: y`, `e ≠ d`, with
`d :: e :: y` and `e :: d :: y` runs. `flips_tail_of_only_first`: if `d :: u` and `d :: v` are
flip-related and every word flip-related to `d :: u` begins with `d`, then `u` and `v` are
flip-related seen from `e d`. `flips_cancel_prefix_of_noType`: with `ThreeDirections i j k` and
`NoType S j k`, a common prefix `z` of letters `j` and `k` cancels: if `z ++ u` is a run
flip-related to `z ++ v`, then `u` and `v` are flip-related seen from `vec z`.
`KCell.eq_of_face`: two cells containing `a` with the same `a`-face are equal when `CancelDir`
holds for `a` seen from the top of the face's cube. `coneCell_mem_containsOrExtendsSpan`: the
cone of a cell lies in `containsOrExtendsSpan W` when every extension of the cell by its
direction has `ContainsOrExtends W`. `koszulExact_of_koszulContractible`:
`KoszulContractible S t` gives `KoszulExact S t`. `exists_threeDirections_of_ne`: with exactly
three directions and `j ≠ k`, some `i` has `ThreeDirections i j k`;
`exists_threeDirections_of_card`: with exactly three directions, some `p`, `q`, `r` have
`ThreeDirections p q r`. `exists_missing_type_or_every_type`: with `ThreeDirections p q r`,
either some type `{j, k}`, `j ≠ k`, has no forward failure at any point, or there are forward
failures of the types `{q, r}`, `{p, r}` and `{p, q}`; `distinct_bases_of_three_types`: such
failures are at three distinct points.

Exhibits (`MissingTypeExhibits`), on `Fin 3`, with finite checks by `decide`.
`box332Without121And211` is the set of points with `x 0 ≤ 3`, `x 1 ≤ 3`, `x 2 ≤ 2` other than
`121` and `211`; `legal_origin_cube_not_koszulExact`: in it, every vertex of the unit cube at
the origin is legal, the failure bases are exactly `011`, `020`, `101`, `200`, and `K(0, 332)`
is not exact. `box222Without111` is the set of points with `x 0 ≤ 2`, `x 1 ≤ 2`, `x 2 ≤ 2`
other than `111` (Example D); `three_bases_one_per_type_not_koszulExact`: in it, the failure
bases are exactly `001`, `010`, `100`, with forward failures of types `{0, 1}`, `{0, 2}` and
`{1, 2}` there, and `K(0, 222)` is not exact.

Not claimed: anything for more than three directions. Of the exhibits only non-exactness is
proved; their homology is not computed. `koszulContractible_shift_of_type_missing` excludes the
type at every point and `koszulContractible_of_noType` at the points reached from the origin; a
form with failures counted only in the box below `t` is not proved. The six modules have 36
exact axiom guards and build through the research glob.

## Declarations along a common three-cycle

[`CommonCycleDeclarations.lean`](RunKoszul/CommonCycleDeclarations.lean) uses the
reachable inverse cube law. Suppose two events follow the same three-cycle and
are declared with each other at every reachable state. If a third event can
exchange with each of them somewhere, both exchanges are declared everywhere
on that cycle. The two witnesses may start at different states.

[`CommonCycleExamples.lean`](RunKoszul/CommonCycleExamples.lean) tests the
common orientation and the three-state bound. With opposite cycles, two events
can each start the same run class and be declared with each other everywhere,
yet neither order of the pair can start that class. On a four-cycle, a third
event's declarations with two events following the same cycle can stay at
opposite states.

## Ending cells of runs with declared exchanges

[`RunKoszul/EndingCells.lean`](RunKoszul/EndingCells.lean) treats deterministic partial
event automata with a separate declaration for each permitted square at its base.
An ending cell records the prefix class and final event of a fixed run class.
An ending edge records the earlier class at which the final two events exchange.
Every declared flip either preserves the ending cell or traverses one edge, so
the ending graph is connected at arbitrary run lengths. Its vertices exist
exactly when the class has positive length, including for runs returning to
their source.

[`RunKoszul/InverseEndings.lean`](RunKoszul/InverseEndings.lean) imposes the inverse
cube law at the targets of runs from the fixed source. `inverse_endings` proves
that each event labels at most one ending cell and that every pair of distinct
cells is joined by a declared square. The induction on length shortens a
two-edge walk through a middle cell using the two properties for its prefix
class. `snoc_right_cancel` recovers equality of heads after appending the
same event into the same class. The passage from ending squares to higher
ending cubes and the integral transfer to starting chains remain open in Lean.

[`RunKoszul/EndingCellsExamples.lean`](RunKoszul/EndingCellsExamples.lean) checks the
four-state example. The heads `bc` and `cb` are distinct classes ending at
state 2. Both extend along the same `a` transition to state 3 in the same total
class. Adding the missing `bc` declaration identifies the heads while keeping
every transition fixed. A second example has two states and injective partial
event maps. Its distinct heads are positive-length loops and still admit the
same actual final transition in one class.

### Hiding one occurrence from a live history

[`OccurrenceCuts.lean`](RunKoszul/OccurrenceCuts.lean) distinguishes seed
occurrences even when their raw labels agree. Under the reachable inverse
cube law, each actual cut determines its prefix class. Adding one name
between cuts witnesses an append in that class.

[`LiveHiding.lean`](RunKoszul/LiveHiding.lean) treats a terminally removable
occurrence `e` under that same reachable inverse law. For each residual
cut `Y`, ask whether `Y ∪ {e}` also occurs
in the concrete history. Hiding `e` preserves every named append and undo
exactly when this condition persists under visible appends. Each visible
append then lifts directly. An undo may first undo `e`. A residual readout
exists exactly when the concrete readout agrees on both members of every
two-member fiber. A supplied residual readout must agree with the concrete
one at the projection of every actual cut.

In the [examples](RunKoszul/LiveHidingExamples.lean), hiding `b` in
`cdab` fails at source zero. The residual can append `a` at the empty
cut, but the concrete cut `{b}` cannot append `a`. At source two the
same table and word preserve all named moves. An observer of original
completion can still distinguish two cuts with the same projection.

[`LiveCutWorlds.lean`](RunKoszul/LiveCutWorlds.lean) orders actual cuts by
inclusion. An arrow witnesses reachability by visible or hidden appends.
Erasure is safe exactly when every residual future lifts from each concrete
cut over its source. Under safety, two concrete futures below the same
residual target have a common lift over that target. This gives an exact
profile hull. A profile over pulled-back values descends precisely when its
entries agree on futures with the same projection. The last hidden append
and the identity give distinct lifts of one residual identity. A singleton
first observed after that append gives a concrete profile that cannot descend.

[`LiveHidingPayload.lean`](RunKoszul/LiveHidingPayload.lean) indexes a tuple
by the number of retained occurrences. A hidden append preserves every entry.
In [`LiveHidingRecords.lean`](RunKoszul/LiveHidingRecords.lean), each witness
remembers its visible origin cut. The cardinality of that origin determines
the length of its child record, even when the witness moves to a larger cut.
For the chosen filling body, safe projection commutes with extension on
profiles whose entries agree over the same residual arrow. The equation also
holds after a natural substitution of witnesses with the induced lengths.

The [two-event control](RunKoszul/LiveHidingPayloadExamples.lean) drops a
Boolean label by substitution. An empty record and a singleton `false` record
survive. Changing the singleton to `true` fails membership, and the original
completion flag distinguishes the two lifts. The [replay proof](../Verification/LiveCutPayload.lean)
constructs that singleton from the first append's snapshot. At the native
limits, successful reservations let the generated factory prepare the append.
Its commit yields the same receipt and store. The second append reaches
`PrefixLimit` with that store and the provider intact.

[`LiveSquare.lean`](RunKoszul/LiveSquare.lean) proves the actual-square criterion from
. Safety is equivalent to preserving each visible declaration after the hidden
step at a residual square whose four cuts are actual and whose base admits the
hidden occurrence. A lost declaration gives a failed named append on one of three
edges of that square. The converse uses witnessed division and induction on cut
intervals. Global preservation of retained-pair declarations suffices, including
when the hidden transition is the identity wherever it executes. The
[controls](RunKoszul/LiveSquareExamples.lean) give a lost square at source zero,
the same raw declaration loss with safe hiding at source two, and an unsafe
saturating advance that becomes a reset after two steps. The packet's polynomial
bound also uses simultaneous context closure and a two-generator state bound.
Those algorithmic results remain outside this Lean formalization.

### Bounded generators for six-state cyclic losses

[`MinimalLoss.lean`](RunKoszul/MinimalLoss.lean) minimizes a lost-square base
across all retained pairs. Erasure is safe inside the raised prefix of this
base. Feasible contexts below the base admit extension paths, and the removable
names form the least generating set for the simultaneous context closure.
Every subset of those names can be deleted while preserving feasibility.

[`CyclicLoss.lean`](RunKoszul/CyclicLoss.lean) identifies actual prefix states
with sums of their named translation weights. At a globally minimal loss, a
nonempty deletion of removable names avoids both zero and the negative of the
hidden weight. [`LossResidues.lean`](RunKoszul/LossResidues.lean) proves the
finite arithmetic bound and its subset-sum sharpness. For hidden translations
1 through 5 modulo six, the resulting generator caps are 4, 3, 2, 3, and 4.
A zero translation preserves all named moves. The bounded closure criterion
provides an actual losing pair and prefix states whenever hiding is unsafe.
It ranges across pairs, and a small generating set can close to a large base.

[`MinimalLossExamples.lean`](RunKoszul/MinimalLossExamples.lean) realizes the
four-generator lower bound with seven names and hidden translation one. Its
all-pairs calculation proves that every losing closure requires four names.
[`CyclicLossExamples.lean`](RunKoszul/CyclicLossExamples.lean) checks all six
states are reachable and gives a zero translation with safe moves and equal
completed endpoints. The original completion flag distinguishes the concrete
cuts before and after that hidden step.

### A prescribed pair below a losing reference

For a hidden translation of two modulo six and a fixed pair declared except
at residue two, [`PrescribedLoss.lean`](RunKoszul/PrescribedLoss.lean) gives a
seed of at most three names. Its least feasible superset lies inside the
supplied losing reference, preserves the pair and base residue, and gives a
named residual append whose concrete lift fails. Every inclusion-minimal
feasible zero-state context below the reference has such a seed.

[`PairFaceEnvelope.lean`](RunKoszul/PairFaceEnvelope.lean) obtains the base
square from the actual pair-top cut and the reference sides. Comparable
pair-tops permit one-name deletions even when the corresponding feasible
contexts have gaps. [`SixStateParity.lean`](RunKoszul/SixStateParity.lean)
proves that a deletion cube avoiding two has an even number of zero
vertices in dimension four and above.
[`ClosureInterpolation.lean`](RunKoszul/ClosureInterpolation.lean) converts
vanishing high-degree coefficients on this larger family into a bounded
generator in the feasible family.

The [marker history](RunKoszul/PrescribedLossSharpness.lean) needs all
three names and identifies the failed append. The
[arithmetic controls](RunKoszul/PrescribedLossExamples.lean) exhibit odd
parity in dimension three, odd parity when two is reachable in dimension
four, and four distinct zero vertices with repeated weights. In a five-name
history, both singleton contexts between the empty and full reference
are infeasible, yet a singleton generates the full reference.

From `proofs/`, build the theorem and both controls with the following command.

```sh
lake build +Minerva.Experiments.RunKoszul.PrescribedLoss \
  +Minerva.Experiments.RunKoszul.PrescribedLossExamples \
  +Minerva.Experiments.RunKoszul.PrescribedLossSharpness
```

### A prescribed unit-shift loss

[`PrescribedUnitLoss.lean`](RunKoszul/PrescribedUnitLoss.lean) fixes a pair
declared everywhere except residue one and an endable hidden occurrence of
weight one. Below a feasible reference, each inclusion-minimal feasible
zero-state loss `K` has a seed whose least feasible superset is `K` in the
original history. Write `e` for the number of names of weight two or four
in `K` and `t` for the number of names of weight three. The seed has at most
`min(|K|, max(4, min(e, t + 1)))` names. The losing square yields a named
residual append blocked after the hidden occurrence.

[`UnitShiftCubes.lean`](RunKoszul/UnitShiftCubes.lean) checks which
five-axis faces can have nonzero signed coefficients over `ZMod 2` and
`ZMod 3`, then lifts the vanishing results to higher dimensions.
[`ClosureInterpolation.lean`](RunKoszul/ClosureInterpolation.lean) converts
the two coefficient bounds into generators for the same loss. The two
fields can select different seeds. Eight weight-two axes and five
weight-three axes witness the limits of using either field alone.

The [size bound](RunKoszul/PrescribedUnitLossFrontier.lean) proves that a
minimal loss requiring at least `r > 4` generators has at least `2*r`
contextual names. If their weights lie in `{0, 2, 3, 4}`, strictly more than
`r` of them have weight two or four. The proof uses a generating removable
cube, its path of actual pair tops, and intersections of feasible contexts.
For any feasible zero reference with at most nine names it returns a
four-name-or-smaller seed, its global closure, and a blocked named append.
The [marker example](RunKoszul/PrescribedUnitLossExamples.lean) requires
all four. A uniform bound at arbitrary context sizes remains open.

A hypothetical five-generator loss on ten names gives a union-closed family
of deletions. Every six-name set contains a nonempty deletion, and every
nonempty deletion has weight different from zero and five modulo six.
The [profile proof](RunKoszul/PrescribedUnitLossTenProfiles.lean) renames the
ten coordinates into one of 31 weight lists. The [Rust producer](RunKoszul/ten-name/produce.rs)
chooses six-name targets and emits a refutation for each list. The
[symmetry proof](RunKoszul/PrescribedUnitLossDeletionSymmetry.lean) justifies
exchanging equal-weight coordinates with the same membership in the target
and in earlier deletions. The [checker](RunKoszul/PrescribedUnitLossTenChecker.lean)
reconstructs the viable deletions for each target. The
[corpus proof](RunKoszul/PrescribedUnitLossTenVerified.lean) checks every trace
and compares the raw weight keys with the independently enumerated list.
The evaluator proposes intermediate stacks of pending branches. The kernel
checks each stack against the preceding one and requires an empty final stack.
The [ten-name theorem](RunKoszul/PrescribedUnitLossTen.lean) returns a seed of
at most four names and a blocked named append for any feasible zero reference
of size at most ten.

On eleven names, a loss requiring five generators would give a deletion
family hitting every seven-name set. If a contextual name has weight zero,
the [bridge](RunKoszul/PrescribedUnitLossElevenBridge.lean) erases it from
each deletion, preserving union closure and deletion weights. The projected
family hits every six-name set on the other ten names. Reindexing that
family gives a ten-name relaxation ruled out by
[`TenDeletion.profiles_excluded`](RunKoszul/PrescribedUnitLossTenVerified.lean).
The projection changes the deletion family while keeping the original
history, with any additional occurrences, fixed.

The [eleven-name profile proof](RunKoszul/PrescribedUnitLossElevenProfiles.lean)
leaves 59 zero-free weight multisets. The [Rust producer](RunKoszul/eleven-name/produce.rs)
refutes all 59 in 58,925 target decisions. The
[Lean corpus proof](RunKoszul/PrescribedUnitLossElevenVerified.lean) matches
the raw keys to its own enumeration and checks every branch. Its eight
replay modules build in sequence to bound concurrent memory use. No deletion
family survives for realization in a single history. The
[eleven-name theorem](RunKoszul/PrescribedUnitLossEleven.lean) extends the
four-name seed and named blocked append to every feasible zero reference
on at most eleven names.

The [sharpness example](RunKoszul/PrescribedUnitLossElevenSharpness.lean)
places seven immovable zero-weight names before the marker history. Every
feasible enclosure contains the prefix, and each of the four unit names
must occur in a generator. Their set generates the full eleven-name
reference even though it is itself infeasible.

The [gap and nonunion examples](RunKoszul/PrescribedUnitLossFrontierExamples.lean)
explain why the proof takes its path in the pair-top family and intersects
the five-face contexts. Comparable feasible contexts can lack a feasible
one-name path. Even below a minimal loss, two feasible singletons can have
an infeasible union.

```sh
cd ./proofs
lake build +Minerva.Experiments.RunKoszul.PrescribedUnitLossEleven \
  +Minerva.Experiments.RunKoszul.PrescribedUnitLossElevenSharpness \
  +Minerva.Experiments.RunKoszul.PrescribedUnitLossExamples \
  +Minerva.Experiments.RunKoszul.PrescribedUnitLossFrontierExamples
```

To reproduce both certificates from `proofs/`, compare each standalone
producer's output with its checked input.

```sh
(
  set -eu
  subject=Minerva/Minerva/Experiments/RunKoszul
  scratch=$(mktemp -d)
  trap 'rm -rf "$scratch"' EXIT
  for width in Ten Eleven; do
    dir=$(echo "$width" | tr '[:upper:]' '[:lower:]')
    rustc --edition 2024 -O "$subject/$dir-name/produce.rs" -o "$scratch/produce"
    "$scratch/produce" > "$scratch/certificates.lean"
    cmp "$scratch/certificates.lean" "$subject/PrescribedUnitLoss${width}CertificateData.lean"
  done
)
```

### Checking whether a chosen occurrence can end a run

[`TerminalSweep.lean`](RunKoszul/TerminalSweep.lean) scans the suffix after a
chosen occurrence. Each exchange uses the declaration at the state reached
after the preceding crossings. A successful scan returns the residual endpoint.
Its soundness theorem constructs the concrete residual run.
Under the reachable inverse cube law, failure rules out every representative
ending in that occurrence. A label and its zero-based ordinal identify the
occurrence across flips.

[`TerminalSweepExamples.lean`](RunKoszul/TerminalSweepExamples.lean) gives
counterexamples to checking the cube only at the source, comparing the
endpoint after erasure, and identifying repeated occurrences by label alone.
[`TerminalSweepSharpness.lean`](RunKoszul/TerminalSweepSharpness.lean) gives
a three-state class where each pair from `a,b,c` can start a representative.
The triple is coherent. None of its six orders can start a representative
because the remaining occurrence `d` cannot cross the last event at state two.

### Forward cube failures and live hiding

[`SparseHiding.lean`](RunKoszul/SparseHiding.lean) proves the named move
lemmas. Under the reachable inverse cube law, a visible append
from a hidden-present cut lifts if either name has a raw label with no
outer-role forward failure. Consequently a terminally removable occurrence
with such a label is safe to hide. Above the least cut that enables the
hidden occurrence, an append whose label has no middle-role forward failure
cannot restore a missing hidden-present cut. The proofs allow partial maps
and repeated raw labels.

[`SparseHidingCriteria.lean`](RunKoszul/SparseHidingCriteria.lean) uses the
least-cut and ordinal lemmas in [`SparseHidingSlices.lean`](RunKoszul/SparseHidingSlices.lean).
Group the residual cuts containing the hidden minimum by the retained counts
of labels in outer-role failures. Hiding is safe exactly when the least cut
of each nonempty group admits the hidden occurrence. Including all failed-cube
labels gives constancy throughout each slice above the hidden minimum. A lost
actual square forces an outer-role failure for the hidden label and for at
least one visible side. These criteria use the least-cut specification.
The report gives the XP enumeration
bound and leaves fixed-parameter tractability in the number of failed-cube
labels open.

The slice module exhibits a guard that repairs an actual failed lift within
one outer-count slice. In [`SparseHidingExamples.lean`](RunKoszul/SparseHidingExamples.lean),
the later of two equal-label occurrences can be hidden safely, but the earlier
occurrence remains its prerequisite even with no failed seed cubes.

### Exact prefixes for a common noninjective map

[`TerminalPrefixes.lean`](RunKoszul/TerminalPrefixes.lean) defines a witnessed
prefix as a representative starting with exactly the selected labels, each
once. Its terminal-erasure lemmas preserve that distinction for repeated
labels in the rest of the word.

[`CommonNoninjective.lean`](RunKoszul/CommonNoninjective.lean) treats labels that
all send 0 to 1, 1 to 2, and 2 to 1. Suppose at least three such labels are
pairwise declared at every state and deleting any one gives a witnessed prefix
of the same class. Under the reachable inverse cube law, the whole set is a
witnessed prefix. [The declaration lemma](RunKoszul/CommonNoninjectiveDeclarations.lean)
compares successful sweeps across the same outside word.
With four or more selected labels, coherence supplies all three states for
each pair. The same prefix conclusion then follows from coherence and the
witnesses for the one-label deletions.

[`CommonMapSharpness.lean`](RunKoszul/CommonMapSharpness.lean) uses the same
noninjective map with three selected labels. All three pairs can start, and
the triple is coherent. The missing declaration at state two keeps the triple
from starting. The specified label `a` passes every singleton extension test
and fails the extension of `{b,c}`.

### Activation and credit for appended helpers

[`ResourceProfile`](RunKoszul/ResourceProfile.lean) gives exact two-resource
prefix load, peak admission, and the peak law for concatenating signed words.
[`CreditSummary`](RunKoszul/CreditSummary.lean) checks the semantics of a
dominance cover. Every retained point comes from its indexed prefix and every
actual prefix is covered. Concatenation reads the stored totals and peaks and
shifts the right indices. The [controls](RunKoszul/CreditSummaryExamples.lean)
give equal decision summaries whose concatenations differ without the total.

[`TwoJobCredit`](RunKoszul/TwoJobCredit.lean) records a strict order of the
four base names and each named helper event. Its cuts are exactly the prefixes
of those orders. A route reversing the two jobs must cross the reserves.
Earlier return crossings force activation of the same prefix that pays for
the reserve crossing. Parking, exchanging the jobs, and restoring the helper
give the converse. The [examples](RunKoszul/TwoJobCreditExamples.lean) include
delayed joint credit, a positive but affordable activation, and separated
coordinate credit. [`TwoJobCreditQuery`](RunKoszul/TwoJobCreditQuery.lean)
binds the numeric summary query to the named theorem and reports the common
endpoint refusal, disconnection, or a real witness index.

[`CreditPhases`](RunKoszul/CreditPhases.lean) locates a required named crossing
in a checked trace. The [controls](RunKoszul/CreditPhasesExamples.lean)
establish a 40-swap route whose two reserve exchanges require different helper
indices in every route. A separate zero-floor control keeps both endpoints
admitted and blocks an upper-only route. Physical custody of released
inventory remains a separate native obligation.

[`AdmissionTrade`](RunKoszul/AdmissionTrade.lean) verifies opposite admissions
with matching coordinate marginals. The [examples](RunKoszul/AdmissionTradeExamples.lean)
exhibit a table realized by two monotone resources. A three-row trade excludes a
scalar additive model even though every two-row trade check misses the conflict.
The leaves build through the existing research glob.

### Ordered stages with a signed helper

[`HelperCreditFront.lean`](RunKoszul/HelperCreditFront.lean) keeps the running
peak and load of the same original prefix together. Checked coverage preserves
joint threshold queries. It composes under ordered concatenation by shifting
the second helper's values by the first helper's total and full peak.
[`HelperCreditFrontExamples.lean`](RunKoszul/HelperCreditFrontExamples.lean)
checks missing full-peak information, incompatible coordinate witnesses, and
equal bidirectional fronts with different fixed-slack interior intervals.

[`OrderedStageCredit.lean`](RunKoszul/OrderedStageCredit.lean) uses named
reserve-return jobs and checks both coordinates on every prefix of the edited
word. For a changed stage the same helper prefix must fit the entire suffix
activation budget and the two simultaneous reserves. The constructive route
returns the helper to its original appended position before the next stage.
[`OrderedStageCreditFront.lean`](RunKoszul/OrderedStageCreditFront.lean) binds
the exact connectivity criterion to the compact scans using their actual
prefix peaks and sums. [The route controls](RunKoszul/OrderedStageCreditExamples.lean)
show that an unchanged suffix can block a stage and that two changed stages
can use distinct helper prefixes.
These leaves build through the research glob with opt-in imports.

### Prefix certificates without an inverse cube law

[`PrefixReachability.lean`](RunKoszul/PrefixReachability.lean) checks each swap
at the state reached by its actual prefix. An accepted trace reaches a target
representative of the seed class. To certify absence, a region must contain
the seed. Every word in it must execute from the seed's source, miss the
target, and have every legal neighbor in the region. `checkRegionWords`
accepts a submitted list with repeated words. `checkClosedRegion` uses the
same check for a `Finset`. The checker builds its lookup tree on the first
legal swap and stops at the first missing neighbor. Both the checker and
bounded search compare words lexicographically using the caller's lawful
event order. The search tests the seed first and collects each new layer in
the same scan that checks it for a witness.
Fuel bounds the length of the witness trace. When the last allowed layer
misses the target, the search checks its outgoing neighbors. An unvisited
neighbor yields `inconclusive`. A closed region yields `absent`.
For a seed of length `n`, `n! - 1` rounds suffice for the whole class.

[`PrefixReachabilityTargets.lean`](RunKoszul/PrefixReachabilityTargets.lean)
relates the unordered prefix test to `RunClass.HasDistinctPrefix`.
In the [examples](RunKoszul/PrefixReachabilityExamples.lean), the direct
sweep of `c` in `cba` fails, yet three swaps reach `abc` and no shorter
trace starts with the pair `{a,b}`. The seed `bca` in the same table has a
closed one-word component. A seven-state table with injective partial
steps and every possible square declared still fails the inverse cube law.
Seven freely commuting labels give an exhaustive search miss and a
checked absence certificate over all 5,040 permutations. Another
certificate checks 2,500 disconnected commuting pairs with distinct labels.

[`FlipCuts.lean`](RunKoszul/FlipCuts.lean) proves that after a declared swap
at position `i`, only cut `i + 1` can change. One array update reconstructs
the entire prefix-state cache. A two-state example accepts an undeclared
second swap if it reads the old cut.

### Charged schedules and reusable prefix labels

[`ChargedSchedules.lean`](RunKoszul/ChargedSchedules.lean) uses signed words
on three chains in the declared-exchange automaton. A successful step checks
the next named ordinal and both endpoint charges. A declared swap checks
both orders from the actual prefix. A marker separator checks closure under
each incident square. The [controls](RunKoszul/ChargedSchedulesExamples.lean)
separate two legal complete orders at capacity four despite all 84 cross-chain
pairs admitting complete exchanges. Monotonicity extends the separation to
smaller caps. A checked 39-swap route at five completes the minimum proof.

[`LabelExtension.lean`](RunKoszul/LabelExtension.lean) preserves successful
steps and declared squares under enlargement. On the enlarged run classes,
generate equality from equal old labels at one concrete state and close it
under common named continuations. The quotient supplies a deterministic
observation precisely when the closure preserves every old distinction at
that state. The [controls](RunKoszul/LabelExtensionExamples.lean) separate
a direct forced merge from a conflict that needs a newly legal continuation.
A forced label merge can hold between distinct run classes.

[`MarkerLifting.lean`](RunKoszul/MarkerLifting.lean) checks a complete starting
word even for an empty walk. Each edge has its own complete flip witness.
The [controls](RunKoszul/MarkerLiftingExamples.lean)
exhibit a saturated induced grid with distinct history components and equal
context components at every marker. For each marker, at least one of two
representatives in a single class matches the isolated run's exact context.
No representative of that class matches every marker at once. The two deleted
vertices and two admitted vertices rule out an additive-capacity realization.

[`TwoHillPlacement.lean`](RunKoszul/TwoHillPlacement.lean) gives the exact
interval and common-gap gate criterion for the compact two-hill graph.
The [controls](RunKoszul/TwoHillPlacementExamples.lean) exercise a reversal,
overlap without an exchange gate, and a missing intermediate gap. Applying
the criterion to schedules requires a connected normalization fiber, a
projection of each original flip, and a named-swap lift of each placement
move. The leaves build through the existing research glob.

### Additive caps and projected exchanges

[`AdditiveSchedule.lean`](RunKoszul/AdditiveSchedule.lean) admits three finite
nonempty unit-effect profiles with nonnegative balanced heights. It uses
`EndingCells` with the full four-corner square test. Adjacent viable marker
contexts are exactly witnessed projection edges in
[`AdditiveMarker.lean`](RunKoszul/AdditiveMarker.lean). Its walk checker replays a
complete schedule for each proposed context. Every complete route preserves all
marker components.

[`AdditiveCounterexample.lean`](RunKoszul/AdditiveCounterexample.lean) checks
the 22-event schedules. Every marker component agrees at cap four. A
closed sector excludes the second schedule. Cap five is the least connecting
cap, and the literal 16-swap route attains the lower bound from named pairs.
In a separate ten-event control, the two moving peaks fit the cap by
themselves. The third axis is confined between two peaks and keeps at least one
live unit, forcing a disconnection.

[`AdditiveHills.lean`](RunKoszul/AdditiveHills.lean) serializes admitted
rise-then-fall packets by their original peak order using at most the number of
inversions in literal swaps. The exact rectangle budget includes the third
axis's current height, and a rectangle expands to the product of the two packet
lengths. A literal peak swap pays at least the serialized rectangle load. An
exact coarse history graph also needs a proof relating successive peak words.
[Controls](RunKoszul/AdditiveHillsExamples.lean)

[`ReplayRefinement.lean`](RunKoszul/ReplayRefinement.lean) separates projecting
native exchanges from lifting model exchanges. A lift needs a declared square
at the concrete cut reached by the current prefix. Its
[examples](RunKoszul/ReplayRefinementExamples.lean) exercise existential
witnesses at the wrong cut, distinct owners with a common projection, and a
model refusal that omits a real concrete move. The separate
[allocation control](../Verification/AllocationReplayRefinement.lean) uses
generated allocation steps and exhibits equal counts with different claim keys.
These leaves build through their library globs without adding aggregate imports.

## Chain contraction and connected supports

At a fixed contraction checkpoint, the red graph records mixed adjacency in
the original gap relation. Its structural catalogue contains all connected
sets of current bags up to the size cutoff.

[CoreBoundary](ChainContraction/CoreBoundary.lean) encodes a connected support
meeting a core by its core vertices and its residual components. Each component
has a distinct least boundary vertex. The selected core vertices and all
residual components together reconstruct the support.
The catalogue bound takes an explicit bound on the number of connected
residual sets of each size rooted at a vertex.

[Ladder](ChainContraction/Ladder.lean) computes the red graph of an interval
partition of a threshold star. Every bag has at most two red neighbors on
each other chain. With `p = 2h` leaves, choosing one bridge for each of the
`h` segments gives at least `p^h` connected supports of size `2h+1`.
These supports contain several bags of the same center chain when `h > 0`.
An exact-weight procedure that requires distinct chain owners can prune them.
Optimizing the structural catalogue over forest contraction orders remains open.

[PrefixLag](ChainContraction/PrefixLag.lean) counts occurrences that are unready
and mixed on at least one of the two center prefixes. Its bottleneck is the
least peak count over monotone unit grid paths at the chosen common cut. For
valid endpoint pairs `(L,U)`, it is zero exactly when the pairs with `0 < L`
and `cut < U` form a coordinatewise chain. This includes `U = limit` when
`cut < limit`. The executable pairwise test decides this condition. The
[barrier theorem](ChainContraction/PrefixLagExamples.lean) gives exact grid
bottleneck `p * r` for its repeated endpoint occurrences on distinct leaves.

These modules depend only on Lean, Mathlib and this experiment. From
`proofs/`, run `lake build +Minerva.Experiments.ChainContraction.CoreBoundary`, `lake build +Minerva.Experiments.ChainContraction.Ladder`,
and `lake build +Minerva.Experiments.ChainContraction.PrefixLagExamples`.

## Additive cap certificates on three axes

[`AdditiveCapCertificates.lean`](AdditiveCapCertificates.lean) replays exact
integer cap vectors against a finite cell table and checks compressed
marginal trades. An exact cover assigns every refusal a rejecting cap, and
the support of a checked trade cannot be monochromatic under that assignment.
[`AdditiveCapCertificateExamples.lean`](AdditiveCapCertificateExamples.lean)
contains finite controls for caps and trades.

[`AdditiveCapRefutations.lean`](AdditiveCapRefutations.lean) checks both
assignments at each split and verifies the monochromatic trade at each leaf.
A checked tree proves that every exact cover uses at least three integer
caps. An anchored tree fixes the color of one checked refusal by symmetry.
[`AdditiveCapRefutationExamples.lean`](AdditiveCapRefutationExamples.lean)
certifies the 343-cell exact-three table and checks a legal coloring of every
single-omission trade catalog. On a separate 125-cell table it identifies
the unique minimal infeasible class even though all triples are feasible.

[`AdditiveCapTradeChoices.lean`](AdditiveCapTradeChoices.lean) characterizes
colorability of a supplied catalog by one compatible choice of opposite-color
witnesses for each support.
[`AdditiveCapMarginalObservation.lean`](AdditiveCapMarginalObservation.lean)
recovers multiplicity buckets from monotone probes. Its binary-cube control
has matching axis images on both sides of a checked one-cap separator.
[`AdditiveCapMarkedBox.lean`](AdditiveCapMarkedBox.lean) relates checked caps
to a dense vector system in native axis order and preserves its unit-step
reachability. [The transposition control](AdditiveCapMarkedBoxExamples.lean)
separates the two input orders.

[`AdditiveCapPalette.lean`](AdditiveCapPalette.lean) gives the least palette for
three demands when a color can serve at most two regions.
[`AdditiveCapComposition.lean`](AdditiveCapComposition.lean) applies the
palette bound to caps active in three regions whose coordinate recombinations
are admitted. The modules build through the research glob with opt-in imports.

### Six-block cap composition

[`AdditiveCapSixB.lean`](AdditiveCapSixB.lean) checks the complete coarse
table, the eight marginal trades and their coverage of every four-subset,
and the two complementary gluing margins. A repeated valid trade leaves one
four-subset uncovered.

[`AdditiveCapFiberLift.lean`](AdditiveCapFiberLift.lean) projects an additive
cap by taking the maximum suffix value on each axis. It relates this coarse
cap to all fine suffixes, restricts the active caps to each child, and counts
their incidences. [`AdditiveCapSixBLower.lean`](AdditiveCapSixBLower.lean)
instantiates the bound at capacity three and checks why sampling zero suffixes
does not establish it.

[`AdditiveCapBlockMargins.lean`](AdditiveCapBlockMargins.lean) proves the
monotonicity and acceptance laws for scaled leading profiles with bounded
suffix offsets. A selected threshold block keeps the child's comparison.
The same construction refuses higher blocks using strict leading increments.
[`AdditiveCapSixBSubstitution.lean`](AdditiveCapSixBSubstitution.lean)
checks the factor of two for repeating one proper child at all six seeds.
[`AdditiveCapSixBFamily.lean`](AdditiveCapSixBFamily.lean) iterates this
identity and proves exact integer cap dimension at every depth.

[`AdditiveCapSixBExamples.lean`](AdditiveCapSixBExamples.lean) checks an
off-template minimal refusal and the failure of zero demand for full children.
[`AdditiveCapMajorityCounterexample.lean`](AdditiveCapMajorityCounterexample.lean)
checks a majority cycle whose three vertices one cap can reject together.

### Counted marginal trades

`Trade.Valid.on_weak_face` in
[`AdditiveCapCertificates.lean`](AdditiveCapCertificates.lean) confines every
entry to threshold equality when a weak separator has the required signs on
admissions and the assigned refusals. A minimum claim must consider all tied
cells in this domain. [`AdditiveCapEqualityFace.lean`](AdditiveCapEqualityFace.lean)
derives integer scaling from proportional counts on that complete face and a
unit generator coordinate. Its length-five sample has one ray on its written
support and a length-three competitor on the same full table.

[`AdditiveCapTradeRecurrence.lean`](AdditiveCapTradeRecurrence.lean) checks
the local fragment incidence rows and derives doubling when the shared start
and internal first-axis rows cancel. For balanced paths with `n` fragments
each, a unit anchor gives length `9 * (2^n - 1)`. The complete equality-face
classification for arbitrary depth is a separate obligation.
[`AdditiveCapTradeDepthTwo.lean`](AdditiveCapTradeDepthTwo.lean)
checks the full depth-two face and uses a unit pivot replay to prove the
minimum of 27. After removing one cell from the essential assignment, the
reduced cap accepts every original admission and rejects all 17 retained
refusals.

[`AdditiveCapTradeExpansion.lean`](AdditiveCapTradeExpansion.lean) budgets
occurrences and weighted output bytes before expanding counts. The caller
supplies the per-record width, including its side tag and fixed delimiters.
Stream framing and position-dependent separators need separate byte accounting.
Successful expansion preserves lengths and coordinate histograms.

## Cut frames and intermediate logics

`Minerva.Experiments.CutLogic` asks which intuitionistic formulas are forced over the frames
whose worlds are the cuts of a finite causal history, ordered by inclusion. It reuses
the formulas, forcing and persistence of `MinervaOrder.Intuitionistic`, the pullback along a
p-morphism of `MinervaOrder.IntuitionisticTransport`, `forcingExact_of_atoms_uplift` of
`Minerva.Intuit.FiniteFuture`, the substitution `substitute` and its forcing lemma
`Model.forces_substitute` of `MinervaOrder.IntuitionisticRenaming`, the families, antimatroids
and the family `disjunctive` of `MinervaOrder.FloorFamily`, and Mathlib's `LowerSet E` as the
cut frame `J(E)`, `OrderHom.Subtype.val` as the inclusion of a subframe and `Antisymmetrization`
as the quotient of a preorder. The filtration reuses `Formula.subformulas` of
`MinervaOrder.IntuitionisticFiniteCompletion`.

`Frames` defines validity on a frame (`Valid`), where a frame is any preorder, and proves the
preservation facts: truth sets, the denotations `Model.denote M φ` read as sets of worlds
(`truthSet`, `mem_truthSet`), are up-sets (`isUpperSet_truthSet`), surjective p-morphisms
carry validity to their images (`Valid.of_isImage`), the subframe on any up-set inherits it
and a frame is valid exactly when all its cones are (`Valid.restrict`, `valid_iff_cones`), and
validity on a frame is closed under the shared substitution (`Valid.subst`). Forcing on an
enumerable finite frame with a decidable order and decidable atomic forcing is decidable
(`decidableForces`), so such finite countermodels are replayed by `decide` in the kernel.
`Cuts` names the frame shapes: `LowerSet E`, `Punctured L` (a frame without its greatest
world), `Feasible A` and `FeasiblePunctured A` for a family of feasible sets, `FiniteCuts E`,
`Independent ι` (events with no causal order) and `Medvedev ι`. It also names the five class
logics with the brief's side conditions: `cutLogic` (F1, finite posets), `antimatroidLogic`
(F2, rooted antimatroids), `puncturedCutLogic` (F3d, finite nonempty posets),
`puncturedAntimatroidLogic` (F3j, rooted antimatroids with at least two members) and
`finiteCutLogic` (F4, countably infinite posets whose events have finitely many predecessors).

`WeakExcludedMiddle` proves the brief's facts on `WEM = ¬p ∨ ¬¬p`. A preorder whose cones are
directed, in the sense of Mathlib's `DirectedOn` on every `Set.Ici w`, validates `¬φ ∨ ¬¬φ`
for every formula `φ` (`valid_wem_of_coneDirected`), so
`¬φ ∨ ¬¬φ` lies in `Log(F1)`, `Log(F2)` and `Log(F4)` (`wem_mem_cutLogic`,
`wem_mem_antimatroidLogic`, `wem_mem_finiteCutLogic`); the cut frame of every preorder, finite
or not, validates it (`valid_wem_lowerSet`). A finite rooted preorder validates `¬p ∨ ¬¬p` for
an atom `p` exactly when it has a greatest world (`valid_wem_iff_exists_greatest`). For a
finite nonempty poset `E`, `J(E) - {E}` validates `¬p ∨ ¬¬p` for an atom `p` exactly when `E`
has a greatest event (`valid_wem_punctured_iff`), so the fork of two independent events
refutes it for every atom (`not_valid_wem_fork`, `wem_not_mem_puncturedCutLogic`). A formula in
which `⊥` occurs only inside `⊤ = ⊥ → ⊥` (`NegFree`) is valid on every finite preorder with a
greatest world exactly when it is valid on every finite preorder (`negFree_valid_iff_topped`):
the semantic part of the conservativity of `KC` over `IPC` without `⊥`. The syntactic
statement would further need that every theorem of `KC` is valid on finite frames with a
greatest world and that `IPC` is complete for finite frames. Neither is proved or cited here,
and no proof calculus is defined.

`Antimatroids` orders the classes. For a finite poset `E` with a `Fintype` enumeration,
decidable equality and a decidable order, `J(E)` is isomorphic to the frame of the rooted
antimatroid `cutFamily E`, and `J(E) - {E}` to its punctured frame (`cutFamilyIso`,
`puncturedCutFamilyIso`); for every preorder `E`, `J(E)` is isomorphic to `J(E + x) - {E + x}`
for a new greatest event `x` (`withTopIso`). So `Log(F2) ⊆ Log(F1)`,
`Log(F3j) ⊆ Log(F3d)` and `Log(F3d) ⊆ Log(F1)` (`antimatroidLogic_subset_cutLogic`,
`puncturedAntimatroidLogic_subset_puncturedCutLogic`, `puncturedCutLogic_subset_cutLogic`). It
also fixes `A0`, the family `disjunctive` on `Fin 3`, where `e` needs `a` or `b`: a rooted
antimatroid that is not intersection closed (`a0_eq`, `a0_rooted`, `a0_antimatroid`,
`a0_not_interClosed`). `Medvedev` proves that complementation is an isomorphism from
`J(E) - {E}` for a finite set of independent events, given by a `Fintype` with decidable
equality, onto the Medvedev frame (`medvedevIso`). So `Log(F3d) ⊆ ML`
(`puncturedCutLogic_subset_medvedevLogic`), with `ML` taken as the logic of the frames
`Medvedev (Fin n)` (`medvedevLogic`). Its agreement with Medvedev's logic in the literature,
where the logic is presented through these frames, is taken as definitional and is not proved
here; nothing about finite problems is proved.

`KreiselPutnam` proves `KP = (¬p → q ∨ r) → (¬p → q) ∨ (¬p → r)`, for arbitrary formulas,
valid on `J(E) - {E}` for every preorder `E`, finite or not (`valid_kp_punctured`): if two
proper cuts force `¬φ`, so does their intersection (`forces_neg_inf`), because a proper cut
above the intersection misses some event `x`, and the proper cut of the events not above `x`
contains it and one of the two cuts. No maximal worlds are needed. `KP` is also valid on every
preorder with a greatest world (`valid_kp_of_orderTop`). On `A0 - {{a,b,e}}` with `p` true
only at `{a,b}`, `q` only at `{a,e}` and `r` only at `{b,e}`, the empty cut refutes `KP`
(`a0_refutes_kp`, checked by `decide`). So `KP ∉ Log(F3j)` for three pairwise distinct atoms
(`kp_not_mem_puncturedAntimatroidLogic`), and over an atom type with three pairwise distinct
atoms `Log(F3j) ≠ Log(F3d)` and `Log(F3j) ⊊ ML`
(`puncturedAntimatroidLogic_ne_puncturedCutLogic`,
`puncturedAntimatroidLogic_ssubset_medvedevLogic`).

`EventAtoms` states the valuation regimes for worlds that carry event sets: `occOf`, `ConjOf`
(V-conj), `EventOf` (V-event) and `ValidUnder`. Under V-event, `¬¬p` for an atom `p` is valid on the
cut frame of every preorder, finite or not, on the frame of every union-closed family whose union
contains every event of the type, and on the finite cuts of every preorder whose events have
finitely many predecessors (`negneg_validUnder_cuts`, `negneg_validUnder_feasible`,
`negneg_validUnder_finiteCuts`). Its instance `¬¬¬q` is not V-event valid on the cut frame of any
preorder with at least one event `e`: the countermodel makes every atom `occ(e)` and refutes `¬¬¬q`
at the empty cut (`negnegneg_not_validUnder_cuts`). So, over a nonempty atom type, the event-valid
set of F1 is not closed under substitution (`eventCutLogic_not_subst_closed`). Over a finite poset,
a set of cuts is a V-event valuation exactly when it is an up-set that contains the complete cut and
omits the empty one (`eventOf_cuts_iff`). Write `split φ ψ χ` for `(φ → ψ ∨ χ) → (φ → ψ) ∨ (φ → χ)`.
At a world where the futures forcing `φ` have a least element whenever they are nonempty,
`φ → ψ ∨ χ` gives `(φ → ψ) ∨ (φ → χ)` (`forces_split_of_least`), so `split φ ψ χ` is forced
everywhere when every world has that property (`forces_split`). If every atom denotes some `occ(S)`,
a formula without disjunction (`OrFree`) denotes in `J(E)` the empty set or the cuts above one cut,
and in `J(E) - {E}` the proper cuts above one cut, possibly none, for every preorder `E`
(`truthSet_cuts_of_orFree`, `truthSet_punctured_of_orFree`). Such truth sets give least futures, so
under V-conj the split of a formula without disjunction is valid on both frames for arbitrary `ψ`,
`χ` (`split_validUnder_cuts`, `split_validUnder_punctured`);
`SplitAt = (p → q ∨ r) → (p → q) ∨ (p → r)` is the case of an atom (`splitAt_validUnder_cuts`,
`splitAt_validUnder_punctured`). The restriction to formulas without disjunction is needed: for
distinct atoms `p`, `q`, the split of `p ∨ q` into `p` and `q` is not valid under V-conj on `J(E)`
whenever `E` has two incomparable events (`split_or_not_validUnder_conj_cuts`), in particular on two
independent events (`split_or_not_validUnder_conj_pair`, `split_or_not_mem_conjCutLogic`). `SplitAt`
fails on `A0` with `p = occ(e)`, `q = occ(a)`, `r = occ(b)` (`a0_refutes_splitAt`), so for three
pairwise distinct atoms V-conj separates F1 from F2 (`splitAt_mem_conjCutLogic`,
`splitAt_not_mem_conjAntimatroidLogic`). Under V-event, for three pairwise distinct atoms `p`, `q`,
`r`, `SplitAt` is not valid on `J(E)` whenever `E` has two incomparable events
(`splitAt_not_validUnder_event_cuts`). Distinctness is a hypothesis of that theorem: with `p = q`,
for instance, the consequent contains `p → p`.

`BooleanCover` ports the report's Theorem 1 from the audited scratch proof. For every
finite bounded poset `Q`, the cut frame of the independent events `Q` maps onto `Q` by a
surjective p-morphism that sends a cut whose labels form a chain together with `⊥` to its
greatest label and every other cut to `⊤` (`isImage_booleanCover`). So `Log(F1)` is
`boundedLogic`, the logic of finite bounded posets in `Type` (`cutLogic_eq_boundedLogic`), and
`Log(F2) = Log(F1)` (`antimatroidLogic_eq_cutLogic`). Without a greatest world the cover is
impossible: the fork is not a p-morphic image of the cut frame of any preorder of events,
finite or not (`not_isImage_lowerSet_fork`), and for every atom `p`, `¬p ∨ ¬¬p` lies in
`boundedLogic` but not in `Log(F3d)` (`boundedLogic_ne_puncturedCutLogic`). That
`boundedLogic` is `KC` is the completeness of `KC` for finite bounded posets, neither proved nor
cited from a source opened here; the intake locates it in Maksimova, Skvortsov and
Shehtman (1979), Corollary 1, as quoted in Xiao (2026), Theorem 3.3. `Quotient` reduces
preorders to partial orders: a preorder and its antisymmetrization validate the same formulas
(`valid_antisymmetrization_iff`), so a formula of `boundedLogic` is valid on every finite
preorder in `Type` with a greatest and a least world (`valid_of_mem_boundedLogic`). The module
records, without mechanizing it, why the reduction is needed: a preorder whose greatest worlds
form a two-world cluster is not a p-morphic image of any finite poset.

`Filtration` proves the inclusion of `Log(F1)` in the logics of infinite directed frames
without a completeness theorem. Filter a model on a preorder with directed cones (Mathlib's
`DirectedOn` on every `Set.Ici w`) through the subformulas of `φ`: the sets of subformulas
forced at the futures of a world, ordered by inclusion, form a finite poset (`Filtered`,
`finite_filtered`) whose least element is the set at that world and which directedness gives a
greatest element; its model forces each subformula exactly where the original does
(`forces_filteredModel_iff`). So, for atoms in `Type`, a formula of `boundedLogic` is valid on
every preorder with directed cones (`valid_of_mem_boundedLogic_of_directed`), and a formula of
`Log(F1)` on the cut frame of every preorder of events, finite or not
(`valid_lowerSet_of_mem_cutLogic`). `UnboundedFutures` projects the finite cuts of `E ⊕ P` onto
`J(E)` for every finite preorder `E` and every preorder `P` (`isImage_finiteCuts_sum`); padding
with the chain `ℕ` gives `Log(F4) ⊆ Log(F1)` (`finiteCutLogic_subset_cutLogic`), and with the
filtration, for atoms in `Type`, `Log(F4) = Log(F1)` (`finiteCutLogic_eq_cutLogic`). A single
infinite chain is enough as padding but not as a history: the finite cuts of `ℕ` validate
linearity `(φ → ψ) ∨ (ψ → φ)` for all formulas (`valid_linearity_finiteCuts_nat`), which for
two distinct atoms lies outside `Log(F1)` (`linearity_not_mem_cutLogic`,
`finiteCuts_nat_validates_outside_finiteCutLogic`).

`MedvedevCover` proves the converse of `puncturedCutLogic_subset_medvedevLogic`. For every finite
nonempty poset `E`, fix a maximal event above each event, its link (`maximalLink`). A nonempty set
`R` of events goes to the cut that omits the events whose up-set lies in `R` and the links of the
events of `R` (`medvedevCover`). With the links so chosen, this is a surjective p-morphism from the
Medvedev frame on `E` onto `J(E) - {E}` (`isImage_medvedev_punctured`); for a proper cut `Y` above
the image of `R`, the back witness keeps the events of `R` outside `Y` and those whose link lies
outside both `Y` and `R` (`coverRemoved_witness`). So `Log(F3d) = medvedevLogic`
(`puncturedCutLogic_eq_medvedevLogic`). The intake attributes the identification to Grilletti
(AiML 14, 2022, Theorem 3.1), checked bibliographically and through two citing papers but not opened
at the theorem; the proof here does not depend on it. `MedvedevRank` gives the controls, from
Mathlib's `Order.coheight`. A p-morphism never raises coheight (`coheight_apply_le_of_upLift`), a
set of `k` events has coheight at most `k - 1` in its Medvedev frame (`coheight_medvedev_le`), and
for a finite poset `E` the empty cut has coheight at least `|E|` in `J(E)`, and for a finite
nonempty `E`, where the empty cut is proper, at least `|E| - 1` in `J(E) - {E}`
(`card_sub_ncard_le_coheight`, `card_sub_one_sub_ncard_le_coheight`). Hence, for a
finite nonempty poset `E`, no p-morphism maps the Medvedev frame on `E` onto `J(E)`
(`not_isImage_medvedev_lowerSet`), and none maps the Medvedev frame on a finite type with fewer than
`|E|` elements onto `J(E) - {E}` (`not_isImage_medvedev_punctured_of_card_lt`).

`CoatomLoss` proves Lemma 2 report. For every antimatroid `A`, a cover of
`A - {⋃ A}` adds one element (`feasiblePunctured_covBy`, from the augmentation
`exists_insert_mem`), so the maximal futures it loses all omit that element and, having a
proper union, number at most one (`losesAtMostOneMaximal_feasiblePunctured`). The bound
`LosesAtMostOneMaximal` passes to the subframe on any up-set (`LosesAtMostOneMaximal.restrict`)
and, from a finite poset, to every p-morphic image that is a partial order
(`LosesAtMostOneMaximal.of_isImage`). The auditor's seven-world frame `C` (`coatomFrame`) has a
cover losing two maximal futures (`coatomFrame_cover_loses_two`, by `decide`), so it is not a
p-morphic image of any cone of the punctured frame of any antimatroid
(`not_isImage_cone_coatomFrame`). At formula level, the three-atom formula `χ₃` (`chi3`) is
valid on every finite poset with the bound (`valid_chi3_of_losesAtMostOneMaximal`), hence in
`Log(F3j)` for all formulas (`chi3_mem_puncturedAntimatroidLogic`), and the root of the
three-fork `o < a, b, c` refutes it (`threeFork_refutes_chi3`, by `decide`;
`chi3_separates_puncturedAntimatroidLogic` for three pairwise distinct atoms). So `Log(F3j)` is
not the logic of all finite frames; that this logic is `IPC` is the finite model property of
`IPC`, neither proved nor cited here. `χ₃` is the formula of the three-fork, not
of `C`: an exhaustive check outside Lean finds it true on `C` under all valuations of its
atoms, and no characteristic formula of `C` is built. As controls, the punctured frames
(`FeasiblePunctured`) of `A0`, of the full Boolean cube on three events (`cube3`) and of the
report's four-event antimatroid `A4` satisfy the bound, by `decide`
(`a0_losesAtMostOneMaximal`, `cube_losesAtMostOneMaximal`, `a4_losesAtMostOneMaximal`).

`Branching` treats bounded branching. `bb N` is the Gabbay-de Jongh formula on
the atoms of `Fin (N + 1)`, written with the list connectives `bigOr` and `bigAnd`.
`Branching N W` says that every world has at most `N` strict futures below which every strict
future passes, and on a preorder without infinite ascent it makes `bb N` valid (`valid_bb`).
`Directions N G` gives `N` monotone inflationary steps through which every strict future is
reached, which implies `Branching N` (`Directions.branching`). A finite poset with a chain cover
`chain : E → Fin N` (`ChainCover`), with any causal relations between the chains, has
directions on its cuts: step `d` adds the next event of chain `d` once its causes have occurred
(`historyDirections`). So `bb N` is valid on `J(E)` and on every cone of it
(`valid_bb_lowerSet`, `valid_bb_cone`), in particular on the cut frame of `N` independent
processes `Σ i, Fin (k i)` (`valid_bb_processes`). The fork with a top `r < a, b, c < t`
(`forkTop`) refutes `bb 2` at its root (`forkTop_refutes_bb2`, by `decide`), so it is not
`Branching 2` (`not_branching_forkTop`) and not a p-morphic image of any cone of the cut frame
of a finite poset covered by two chains (`not_isImage_cone_forkTop`). The chain cover is a
hypothesis: Mathlib at the pinned revision has no Dilworth theorem, so width at most `N` is not
converted into a chain cover. `valid_bb` assumes no infinite ascent; nothing is proved for the
finite cuts of an infinite history in which every event has finitely many predecessors (the F4
class), where ascent can be infinite.

`DirectionBudget` bounds the images of frames with directions. A climb is a list of
levels `(q, P)`, worlds `q` in increasing order, each with a set `P` of covers of `q` lying above no
exit of an earlier level (`Admissible`); `exits` counts the covers. For `N ≥ 1` and a monotone map
with the back condition from a frame with `Directions N` and no infinite ascent, every climb from an
image world has at most `N` exits (`budget`), because each exit owns a direction that is never
reused; `covers_le` and `two_level` are its one- and two-level cases. So for `N ≥ 1` every p-morphic
image of such a frame that is a partial order is `Budgeted N` (`budgeted_of_isImage`), in particular
every such image of a cone of the cut frame of a finite poset covered by `N` chains
(`budgeted_of_isImage_cone`, with `Directions.restrict`). A climb with `k` exits gives an antichain
of `k` worlds (`antichain_exits`), so in a partial order width at most `N` implies `Budgeted N`
(`budgeted_of_width`). The report's `Q₂` (`q2Frame`) has a greatest world and at most two covers per
world (`q2_top_and_two_covers`, by `decide`), but the climb `(r, {b}), (a, {c₁, c₂})` has three
exits (`not_budgeted_q2`), so it is no image of such a cone (`not_isImage_cone_q2`). The converse,
that every bounded `Budgeted N` frame is such an image, fails at `N = 2`. The crossing frame
`crossFrame`, `r < a, b`; `a < a', d`; `b < b', c`; `a' < c`; `b' < d`; `c, d < t`, is bounded and
of width two (`cross_bounded`, `cross_three`, by `decide`), hence `Budgeted 2` (`budgeted_cross`),
yet it is not a p-morphic image of any join-semilattice with two directions and no infinite ascent
(`not_isImage_cross`), hence not of the cut frame of a finite poset covered by two chains nor of any
cone of it (`budgeted_two_not_sufficient`, `not_isImage_cone_cross`). The invariant the budget
misses is crossing (`crossing`): in a join-semilattice with directions, the join of the steps `d`
and `d'` from a world lies below the step `d'` from any world above the step `d`, and below the step
`d` from any world above the step `d'`; in `crossFrame` the crossed steps must reach `c` and `d`,
and no world lies above `a` and `b` and below `c` and `d` (`cross_shape`, by `decide`). A search
outside Lean, not kernel-checked, compared all 407 bounded posets on at most eight points, up to
isomorphism, with the cut frames of all partial orders on at most eight events covered by two
chains: of the 128 `Budgeted 2` posets, 127 are images, and the exception is `crossFrame`; on at
most seven points all 46 are images. The report's `Q_N` for `N > 2` are not formalized.
The budget and crossing proofs here use the absence of infinite ascent.

The sixteen leaves have 219 exact axiom guards, all within `propext`, `Classical.choice` and
`Quot.sound`. The `A0`, `C`, three-fork, fork-with-top, `Q₂`, crossing-frame and control checks
use `decide`; the other countermodels are constructed in the proofs. There is no
`native_decide`. The leaves build through the research glob, outside the aggregate import. From
`proofs/`, run
`lake build +Minerva.Experiments.CutLogic.EventAtoms +Minerva.Experiments.CutLogic.KreiselPutnam`
and
`lake build +Minerva.Experiments.CutLogic.Quotient +Minerva.Experiments.CutLogic.UnboundedFutures`
and
`lake build +Minerva.Experiments.CutLogic.MedvedevRank +Minerva.Experiments.CutLogic.CoatomLoss`
and
`lake build +Minerva.Experiments.CutLogic.Branching +Minerva.Experiments.CutLogic.DirectionBudget`.

### Grid certificates and forced corners

`CausalClosure` restricts the causal order to the fibers of a chain cover. The cuts of that
disjoint sum form a product of prefix chains. Down-closure is onto and lifts each future cut via
its own tuple of prefixes. This gives `valid_chainCover_iff_valid_grids` at each fixed process
count, including empty fibers and zero processes. A cross-chain causal comparison can identify
two distinct prefix tuples.

`LocalTiles` checks a labeling between partial orders at source covers. Each target cover must
lie above the label of some immediate source neighbor, which can keep the current label.
When both orders are strongly atomic and source ascent is well founded (as for finite posets),
the local checks give back. A label at the target root gives surjectivity. `OccurrenceExamples` checks
the eight-point Y image, proves it has no two monotone target directions, and changes one cell to
exhibit a monotone surjection that loses a future from a particular occurrence.

`ForcedCorner` starts with a join-semilattice with two directions and well-founded ascent
(`WellFoundedGT`). Each fork in its p-morphic image has one common upper bound below all forced
exits from both branches. For a two-grid image the same witness also makes each branch outside
its future a chain. The existing
two-budgeted `crossFrame` fails the common corner condition. `ForcedCornerExamples` checks the
eleven-point shared-fork candidate, including its fifteen covers and the full futures of a 10×10
grid map. Sufficiency of budget and corner at arbitrary size and an effective grid bound are
open here.

The five leaves build through the research glob, with 31 additional exact axiom guards.
Imports use the existing cut-frame leaves and Mathlib. Run this command from `proofs/`.

```sh
lake build +Minerva.Experiments.CutLogic.CausalClosure \
  +Minerva.Experiments.CutLogic.LocalTiles +Minerva.Experiments.CutLogic.OccurrenceExamples \
  +Minerva.Experiments.CutLogic.ForcedCorner +Minerva.Experiments.CutLogic.ForcedCornerExamples
```

### Images of unfinished antimatroids

`EndpointBlocks` lifts each target cover from a maximal representative by a
distinct enabled event. The events omitted by source coatoms define disjoint
blocks for the target maxima. A maximum remains reachable exactly while at least
one event of its block is absent. Proper unions of selected events induce a
coherent cover cube, which is preserved by up-sets and finite p-morphic images.
`EndpointBlockExamples` checks D6, X6 and K6. Their respective obstructions are
failure of proper-cover amalgamation, two covers sharing a loss, and incompatible
pairs sharing a cover. The exclusions apply to up-sets of arbitrary finite
antimatroids.

`EnabledCapacity` starts from a maximal representative of a target fibre.
Every lift of a cover retains a distinct enabled event for each sibling. A maximal
representative of the five-world bowtie base enables at most three events, with
an exact residual profile at equality. Two bowties with shared middle labels
force capacity at most four at a maximal parent representative.
`EnabledCapacityExamples` checks attainment for both bounds. J5 satisfies
coherent cover cubes and the elementary degree and neighbor bounds, and the
sharpened capacity excludes it as an image of a whole punctured antimatroid.
A gated J4 witness starts from a nonmaximal root representative whose direct
cover lift retains one enabled event for three siblings.

`LayeredCapacityBoundary` checks the Boolean five-event cover of the twelve-world
frame with layers of sizes 1, 5, 2, 2, 2. It checks the entire principal future of
each of the 31 proper cuts and the singleton root fibre.

`BinaryLayerWitness` checks all principal futures of a Boolean six-event cover
of four binary layers, with a singleton root fibre. The strict sibling bound
and the capacity-four child bound give a universal upper bound of seven.
`H4ExactCapacity` sharpens it to six.

`AntimatroidReplayControls` projects the proper cuts of the disjunctive antimatroid
`A0` onto a four-world observation order. Two actual cuts have that same observation,
the same available decisions, and the same sets of reached observations. The
decisions pair with different reached observations, so a recorded refusal in the
quotient has no lift from one of the supplied cuts. A separate Boolean three-event
control has a proper common future for each pair of singleton cuts. The only
common future of all three in the full family is the deleted completion.

The seven leaves have 102 exact axiom guards. Run from `proofs/`.

```sh
lake build +Minerva.Experiments.CutLogic.EndpointBlocks \
  +Minerva.Experiments.CutLogic.EndpointBlockExamples +Minerva.Experiments.CutLogic.EnabledCapacity \
  +Minerva.Experiments.CutLogic.EnabledCapacityExamples +Minerva.Experiments.CutLogic.LayeredCapacityBoundary \
  +Minerva.Experiments.CutLogic.BinaryLayerWitness +Minerva.Experiments.CutLogic.AntimatroidReplayControls
```

### Sharp capacity and event-class compression

`H4Seven` assumes seven enabled events at a maximal root representative.
Every opposite pair of maximal first-layer lifts then shares a unique unit
lift of the same second-layer world.
`H4Rigidity` shows that four enabled events exhaust the residual carrier at
either child under that uniqueness premise. The full four-event union is a
proper cut only if a hidden event remains. `H4ExactCapacity` uses the common unit
and the two Boolean-three cones to force a proper cut above both second-layer
labels and below both third-layer labels. This proves the sharp bound six for
arbitrary finite carriers and checks attainment by the Boolean witness.

`HiddenReadiness` characterizes antimatroids with an initially enabled visible
cube by upper readiness rows, unions and accessibility. `FutureCompression`
proves exact back for an event image under saturated and endpoint witness
conditions. The induced label reads the largest feasible lift. Surviving old
labels and reaches from new cuts have separate conditions.
`CompressionControls` checks the five-event rigidity counterexample, failed
deletion and unqualified largest lifts, and a positive event merge.
`H2FiberWidth` injects an arbitrary nonempty hidden carrier into the maximal
representatives of either middle fibre of a fixed five-world future with two
initial enables. Identifying any two hidden events collapses two differently
labelled proper source cuts.

Run from `proofs/`.

```sh
lake build +Minerva.Experiments.CutLogic.H4ExactCapacity \
  +Minerva.Experiments.CutLogic.HiddenReadiness +Minerva.Experiments.CutLogic.CompressionControls \
  +Minerva.Experiments.CutLogic.H2FiberWidth
```

## Exact lifting of outcome-bearing continuations

`OutcomeLifting` uses the existing transition recordings and silent-label projection. Its
local back condition matches each requested label and reached image from the supplied actual
state. This is equivalent to lifting every finite record with its intermediate and final images.
If administrative steps preserve the image and are well founded, direct coverage at every
administrative normal form is sufficient and necessary. Two projections compose while retaining
both recordings.

`SwappedContinuations` has exact unlabeled futures and equal immediate label and destination sets.
An owner change swaps the label-to-destination pairing and makes a projected refusal/retry word
impossible. `RankedRetry` has a reachable representative for each fiber with every requested edge.
The actual refusal instead reaches an administrative normal form that can only return an outer
failure. A domain refusal is a normal returned result carrying a checkpoint.

The experiment has 25 exact axiom guards and builds with
`lake build +Minerva.Experiments.OutcomeLifting`. Its sole direct import is
`Minerva.Transition.RankedProjection`. Linking a real admission contact to the transition graphs,
and retaining the actual returned owner through the next call, remain correspondence obligations.

### Exact typed continuation evidence

`TypedContinuation` indexes requests by protocol and returns by the exact
request. The actual return selects the next node's protocol. Finite path
lifting from a related supplied cut is equivalent to exact local back with
the checked successor relation at the actual target. A path lift or trace
certifies its supplied source, including when empty. Lifting or certifying
an admitted edge requires a valid permitted silent record. From a source
satisfying `Related`, the mode certifies each operational transport of
that record and observation preservation at every reached cut. The mode
determines whether the endpoint must be normal. The observed-run validator
checks the initial boundary and actual records.
Executable replay requires a total executable normalizer and an outcome
selector for a supplied admitted edge. A silent trace that changes the
observation and then restores it cannot be certified.

`ContinuationNormalizationControls` tests pinned and universal normalization,
including different normal cuts compatible with the same continuation and
different binding transports to a single normal cut. A matching visible
outcome may coexist with an outer failure. The two-call replay produces exact
rows that the validator accepts. Changing the returned binding or the retry's
return tag causes rejection.

`ContinuationLifecycle` models sequential preparation and completion. An
issued owner is reserved by a pending occurrence. The actual refusal word
determines its retry. A cancellation request keeps the owner reserved for
that occurrence. Acknowledgment requires a recorded request for the exact
call. Ordinary completions remain possible while cancellation is requested.
Completion consumes the pending occurrence, which stays retired through later
validated steps. Terminal outcomes require disposition and provide no continuing
owner. The model assumes authoritative observations, issuance and disposition.

`ContinuationRefinement` proves that extension back gives a preorder of
classes and makes the projection lift old extensions. An existing observation
p-map descends on the same source region when it is constant on each class.
Exact visible-step back is a separate condition. A three-cut example
has exact matching for every visible transition and a hidden extension that
cannot lift from one member of the refined fibre.

Run from `proofs/`.

```sh
lake build +Minerva.Experiments.TypedContinuation \
  +Minerva.Experiments.ContinuationNormalizationControls +Minerva.Experiments.ContinuationLifecycle \
  +Minerva.Experiments.ContinuationRefinement
```

## Imports and maintenance

```lean
import Minerva.Experiments.FutureEvidence.FutureEvidenceCoefficientSearch
```

Sources share the existing `Minerva` source root, in its `Experiments/`
subdirectory. The Lake target is named `MinervaExperiments`; the import root is
`Minerva.Experiments`. These names need not coincide.

These are intentionally changed module paths. Declaration namespaces remain
`MinervaOrder` for moved future-evidence research and `Minerva.Navier` for the Navier
models, so the moves neither duplicate mathematical objects nor rewrite their
users' theorem expressions. There are no old-path forwarders: foundational
modules must not silently acquire a research dependency.

`verify-lean.sh` checks both trees. Research can import foundational mathematics,
Lean, and Mathlib; foundational modules cannot import research. Neither tree can
import generated models or verification adapters. Implementation correspondence
remains a separate layer.

From `proofs/`, run `./verify-lean.sh MinervaExperiments` for this branch, or
`./verify-lean.sh` for the complete maintained suite. Add a new research module
under this library; its glob ensures it is built even before an umbrella import
is added.

Promotion requires a concrete semantic operation or consumer and a clear account
of its assumptions. Extract only the reusable dependency closure needed for that
purpose. Do not promote a whole research branch to obtain one theorem.

The remaining `MinervaOrder` modules have not all been classified. Further
separation must consider causal meaning, actual dependencies, and independent
mathematical value. The concise specifications in `challenges/` stay in place.
