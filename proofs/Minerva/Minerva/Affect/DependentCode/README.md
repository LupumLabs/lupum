# Dependent-code formation and packet interpretation

This subject owns finite raw trees, scope validation, simultaneous substitution
and raw-indexed dependent formation. Its initial
signature contains ordinal and Boolean-vector families. The raw constructors
retain origin annotations, conversion endpoints and equality-plan endpoints.
Field references carry absolute levels; their families belong to declarations
and the typing judgment.

`FiniteNormalizers` is an independent opt-in algebra of unbounded `Nat` finite
codes: ordinals, sums and products. Its constructive chosen maps normalize to
`Fin (card code)` and give both round trips and representation-change identity,
composition and inverse laws, including empty codes. The right product factor
is the radix. `FiniteNormalizersExamples` checks that orientation and zero-size
cases. Neither leaf enters the public aggregate. Machine admission, allocation
and actual generated-operation correspondence belong to the separate optional
`Minerva.Verification.VavFinite` family.

`FiniteNormalizerMaps` adds typed bijection words over these codes. An `AtomKey` is
unindexed and has decidable equality. `StrEq` is the structural ledger only and has no
ledger parameter. `strEq_denote` makes it sound for the intended reading. `TypedWitness`
defines typed models, a first-order generic run over a tag transcript, and the soundness
theorem `tagWitness_sound`: a finished run that moves its start refutes `StrEq w (.id x)`.
`accepts_sound` is the Boolean form. `moves_not_strEq` is the model form. A refutation is
structural only: `TypedWitnessExamples` pins `swapKeys`, which a typed model moves and the
intended reading fixes. These leaves import no `Experiments` module and stay outside the
public aggregates.

`TypedWitnessSpecialization` proves the converse relative to typed models.
`moves_of_model_moves`: if one typed model moves a point of `w`, a finished run within the
call limit `w.visits` moves its start. `model_moves_iff_tagWitness` combines both
directions. The leaf also proves frame laws, prefix-freeness of finished transcripts and
`mem_complete_iff`, so `TypedWitnessExamples` pins the exact transcript sets of `cE` and
`c0` as theorems.

`MapLedger` puts `StrEq` at the bottom of a ledger order. `LedgerEq L` adds the gated
schemas `sp` and `se` (a swap followed by its reverse is the identity). A refutation by a
model that respects `L` descends to every smaller ledger, and an equality ascends to every
larger ledger (`refutation_valid_of_contains`, `equality_valid_of_contains`). For typed
models, respecting `invsw` is exactly the reversal constraint
(`respectsLedger_invsw_iff_reversal`). `refutation_does_not_ascend` shows that a
structural refutation does not refute at `invsw`. `MapLedgerExamples` pins these controls.

`TypedNormalForm` decides `StrEq`. `NF` is one plain inductive of signed atoms and lifts.
`normalize` is structural, and `strEq_iff_normalize_eq` makes the normal form a complete
invariant, so `instDecidableStrEq` is kernel-reducible. `Reifies` relates a typed word to
its normal form without casts. The leaf imports `FiniteNormalizerMaps` only and uses no
`Classical.choice`. `TypedCompletenessInterface` states the hypothesis `Realization` and
derives typed completeness and `not_strEq_iff` from it; `realization_iff` shows that the
hypothesis is equivalent to typed completeness. `TypedNormalFormExamples` pins the normal
forms and verdicts of the kernel words, and imports `TypedWitnessExamples` for them. Its
closure arm therefore admits example imports; the proof leaves do not.

`TypedCompleteness` proves `realization` by a level construction on reduced normal forms:
leaf labels pair a level with an identity from one counter, and the rows of each key
stay injective. Thus `typed_complete` and `not_strEq_iff` hold without premises: a word is
not a structural identity exactly when a finished run within `w.visits` calls moves its
start. `strEq_iff_none_accepted` and `decide_strEq_eq` show that the normal-form decision
and the tag-witness decision agree. `TypedCompletenessExamples` pins the constructed
witnesses and row counts; it imports `TypedNormalFormExamples` under the same control arm.

`Raw` defines the data only. The closed literal `Expr.ordinalConst descriptor child`
stores a `Tri` descriptor and a raw `Nat` child. `Tri.width` gives widths two,
three and four; `Has` and admission require `child < descriptor.width`.
`Scope` checks every reference, including references
inside annotations and equality plans, against a declared prefix width. Checked
scope wrappers preserve the underlying raw code. `Substitution` stores a root
image and a finite list containing exactly one scoped image per target field.
Every image is scoped in the source. Its public finite applications consume
checked scope wrappers and preserve that invariant.
Finite lookup requires an in-range index. The total raw image helper returns a
deliberately unscoped expression for an out-of-range reference.

The raw traversal helpers use a total image function for their metatheory.
Persistent substitution data contains no such callback. Identity, fusion and
composition traverse all annotations. Appending a binder preserves existing
absolute levels; lifting maps the fresh target level to the fresh source level.
Source and target widths may differ. Substitution and lifting retain both
coordinates of a closed ordinal literal.

`SubstitutionExamples` supplies unequal-width composition and lifting controls,
hidden-metadata scope refusals, complete endpoint traversal, prefix retention
and width-zero cases. It stays outside the public aggregate.

`Formation` defines Type-valued derivations indexed by raw operations or equality
plans and their statements. A field rule obtains its family and origin from the
declaration at its absolute level. Formation entails scope for the complete raw
node and statement, including result origins and equality endpoints. Adapters
retain the raw code in the checked scope wrappers. Lookup-preserving context
inclusion supports weakening without asserting that the target context is
formed. `CtxOK` checks each declaration origin in its preceding prefix; it makes
that origin derivation available in the full context and bounds its references
by the declaration's own level. Prefix restriction retains formation and the
declarations' original absolute levels.

`Admission` is opt-in and imports only formation. Its total operation and
equality inference return Type-valued certificates at the exact raw indices.
Expected-judgment checks compare full sorts, families, origins and endpoints;
they do not normalize away conversion plans or evaluate expressions. Structured
errors retain the outer-to-inner child path and the expected and found indices.
Context admission checks each origin before adding its field, including unused
declarations. Field inference then uses the formed context's origin evidence.
List prefix materialization can be quadratic; no native resource bound is claimed.
`AdmissionCompleteness` proves that inference and checks succeed exactly when
the corresponding formation is inhabited. `AdmissionExamples` exercises every
constructor, self and forward references, exact annotations and error paths.

`TypedSubstitution` attaches formation evidence to the existing finite scoped
table. Both source and target contexts are prefix-formed. Its root image is a
ternary read; each field image has the declaration's family at the substituted
origin. These certificates concern the stored raw images and do not select new
replacement code. Structural application preserves operation and equality-plan
derivations, including all statement origins and endpoints. Identity requires
context formation; composition applies the target map before the source map.
Their erased tables and checked applications obey the existing substitution
laws. Finite identity and fusion also agree on the raw node and statement
indices, including value origins and equality endpoints. Type-valued certificate
records are not identified by table equality.

Appending a declaration maps its origin before adding it to the source context.
Typed lifting uses the same finite table lift: old absolute levels stay fixed,
and the fresh target level maps to the fresh source level. The supplied target
origin derivation and its substituted source derivation form both extended
contexts. Equality casts account only for the appended context lengths.
`TypedSubstitutionExamples` checks computed dependent origins,
metadata traversal, unequal-width composition and lifting, and refusals that
scope checks alone cannot establish. It stays outside the public aggregate.

`Interpretation` is opt-in. Its concrete ordinal children have size determined
by the descriptor; Boolean-vector children have size determined by the actual
ordinal payload. Bare environments supply whole field packets before evaluation
is defined. Evaluation preserves those packets through packing and conversion.
The separate environment law requires field origins to agree with their
interpreted declarations. Evaluation coherence, equality soundness and value
origin soundness are derived from raw-tree size. Only then is a value projected
into its declared fibre, with exact packet reconstruction.

`InterpretationAgreement` proves that lookup-preserving weakening retains
evaluation when the root and whole source packets agree at the two environment
points. It requires neither field-origin laws nor formation of the target.
`CompletedContext` stores one whole packet per declaration and one immutable
logical root. Its lookup traversal defines the canonical environment.
`LawfulPackets` additionally certifies prefix formation and interpreted origins.
Append consumes a supplied packet, a formed origin in the old context, and
equality with that complete interpreted origin. It preserves old lookups and
evaluation; the fresh lookup returns exactly the supplied packet.

Prefix views retain the same root and packet data. Full-width recovery,
restriction after append, and repeated restriction concern data, independently
of certificate presentations. Fibre reconstruction retains the entire packet.
`CompletedContextExamples` covers a third field reading the first packet,
ordered distinct children, unavailable fields, wrong roots, equal widths with
different whole parents, and zero or oversized views. Structural append copies
the prefix, so repeated construction can be quadratic. These logical snapshots
do not certify producer occurrences, native ownership, or current permission.

`InterpretationExamples` checks prefix formation, actual payload retention,
different child widths over the same historical descriptor, alternative equality
plans, total construction, scope adapters and weakening, and two formation
refusals. A forward-reference control distinguishes individual derivability from
prefix context formation. It stays outside the public aggregate.

`InterpretationSubstitution` is opt-in. A typed table pulls back a bare
environment by evaluating its stored root and field images. Structural
evaluation commutation requires no environment laws; the target origin laws are
then derived from the source laws. Packing and conversion retain whole packets,
and equality endpoints commute separately. Value projection uses an explicit
cast along origin agreement before exact packet reconstruction. Pointwise
semantic identity and composition compare actual roots and packets, with the
complete raw node and statement indices retained.

`InterpretationSubstitutionExamples` distinguishes computed images from stored
fields, checks conversion and fibre reconstruction, exercises nonidentity
composition across widths 3, 2 and 1, and retains the supplied fresh packet under
unequal-width lifting. Identity and empty contexts are covered. An unlawful
packet origin remains unlawful after identity pullback. It stays outside the
public aggregate.

`OrdinalConstExamples` checks admission at every descriptor, maximum and interior
children, exact out-of-bounds errors and their nested paths, substitution and
lifting, whole ordinal packet interpretation, and typed substitution and
weakening. A literal can be scoped while its child is out of bounds; formation
and admission supply the separate bound. This example leaf remains opt-in.

The opt-in scheduled fragment adds finite packet-producing computations at one
fixed capture. `ScheduledSource` stores expression emissions, ordered choice,
absolute-time gates and captured source children. `Formed` requires every
emission to have the declared family and dependent origin; `Program` also
retains prefix context formation and the origin read. Its direct `queryDen`
uses the current endpoint for each child and does not invoke the compiler.

`ScheduledCompiler` constructs an ordered occurrence bank and proves equality
with that direct query at every natural endpoint. `ScheduledReplay` checks the
original expressions, including annotations and equality plans, child order,
timestamps and every intermediate bank. It imports no compiler. Its injective
packet encoding retains both dependent indices and every vector coordinate.
`ScheduledCertificate` synthesizes a replaying certificate for every admitted
program. `Program.certified` returns an accepted `Summary`; `query_sound`
exposes complete ordered answers rather than only their support.

`ScheduledSubstitution` traverses emitted expressions and result origins with
the existing typed finite table. Direct queries and complete compiled banks
commute with environment pullback. Captured entries remain ordered occurrences
even when substitution makes their source trees equal. First-match formation
recovery selects evidence only; derivation coherence preserves computation.
`ScheduledExamples` covers actual child-dependent widths, nonidentity capture
changes, syntax collisions, source-bound conversion plans, corrupted coordinates,
masked timing, duplicates, ordering, false-only evidence and arbitrary horizons.
These leaves remain outside the public aggregate.

`ScheduledAdmission` first admits the complete prefix context and declared origin,
then every emission and captured occurrence. Success retains the exact raw source;
refusal is equivalent to absence of a formed program at those supplied indices.
Empty or delayed source does not bypass admission. Captured error paths identify
list positions, independently of release times or repeated source trees.
`ScheduledAdmissionExamples` connects raw admission to accepted summary synthesis
and typed readmission after nonidentity substitution. It also checks ordered
duplicates, max timing, origin mismatches and nested occurrence diagnostics.

`ScheduledOccurrences` names each structural emission site, retaining a `Fin`
position for captured children even when two complete child trees are equal.
Canonical enumeration and release/evaluation at a site erase exactly to the
existing compiler bank and ordered endpoint query. Clock inclusions retain the
same sites, and earlier queried rows form an actual sublist of later rows.
`ScheduledOccurrenceSubstitution` transports these positions by the genuine
finite typed table, with explicit structural inverse, unchanged releases,
ordered bank/query commutation and identity/composition through the proved raw
source equalities. Syntax collisions do not merge positions.
The retained captured-list index sequence is preserved by that same explicit
site equivalence; it is an observation of a site, not its complete identity.

`NestedSource` adds finite lexical `done`/`call` trees. Each call declares an
ordinal or bits family, an origin, and a scheduled producer, then derives the
continuation's context by appending its whole packet. The lexical spine is fixed;
origins, captured projections and later packet data depend on earlier packets.
`NestedAdmission` checks that complete tree, including tails behind empty or
delayed producers, and retains the exact raw indices and refusal diagnostics.
`NestedSubstitution` lifts the existing typed finite table at every call. Exact
raw identity, composition and readmission require formed syntax, rather than
arbitrary malformed trees.

`NestedFormation` interprets the tree as complete ordered answer lists and
maximum-release occurrence banks. Its signed fold recursively forms each new
live assignment over the actual retained element base, inheriting the supplied
Nat clock. It constructs compatibility and chosen-extension preservation; no
desired signed law is supplied to admission. `NestedCoherence` ties every
accumulated projection to the actual remaining map, retaining all earlier
dictionaries on objects and arrows, including nonadjacent prefixes.

`NestedInterpretationSubstitution` reifies a typed environment pullback into the
existing lawful snapshot. Identity and composition compare the root and every
whole packet without identifying arbitrary formation-certificate presentations.
Whole-record composition retains the second table's selected target certificate.
Whole-record identity holds exactly when the snapshot's stored formation
certificate equals the one selected by the identity table.
Lifted substitution commutes strictly with constructor-derived whole-packet
snoc. The recursively lifted final table transports the complete ordered answer
list back to the original final context; compiler queries and signed endpoint
support follow separately. `NestedExamples` keeps constructive admission and
raw-substitution controls apart from the opt-in `NestedCoherenceExamples` signed
and semantic controls. These logical calls do not assert native producer calls,
custody, progress, general recursion or a full dCBPV language interpretation.

`NestedFinalTable` proves that final lifted tables compose and have units on every final
snapshot, not only on evaluated ones (`finalTable_comp_all`, `finalTable_id_all`). The two
sides differ by the raw-code equalities `Formed.subst_comp_raw` and `Formed.subst_id_raw`. The
route is syntactic: a typed table is determined by its data (`TypedSubst.eq_of_data`, from
`formation_unique` and `derivation_unique`), the data of a final table is the depth-fold lift
(`finalTable_data`), and lifts compose (`ScopedSubst.liftN_comp`). It imports only
`NestedInterpretationSubstitution`.

`NestedOccurrences` retains a structural trace of scheduled sites through every
existing `done`/`call` source. An occurrence fixes the actual formed tree and root
snapshot. Its prefix accessor constructs the selected whole prefix from those
inputs; it does not infer parentage from an erased final value. Exact bank and
query erasure recover the existing compiler and query, and increasing logical
clock queries retain the earlier ordered rows as a sublist. These identities are
relative to that fixed source and root, not globally fresh invocation names.

`NestedOccurrenceComposition` admits an independently supplied two-call inner
source table, indexed by the actual outer source site before querying. Each
chosen program is formed in the actual extended context. Compatibility compares
the whole prescribed continuation support at every Nat endpoint with the fixed
second annotation, then derives the complete signed behavior at the actual
inserted prefix and inherited current context. The canonical table is the body
already in the source and has exact ordered bank erasure. General compatible
tables retain their own order, multiplicities and parent association; complete
profile compatibility does not identify those refinements.

`NestedCompatibility` constructs that existing `InnerTable` from a finite check.
It compiles each supplied and prescribed row at the same exact whole prefix and
insertion annotation, then compares support through the existing injective
`Scheduled.Replay.packetEncoding` at every release breakpoint. Packet-support
equality reflects exactly the existing `HeadCompatible` snapshot condition at
that fixed prefix. It does not compare arbitrary formation-certificate records.
`checkSources` checks every structural outer site, including equal-valued or
delayed parents. `certify` returns `some` exactly when all rows are compatible,
retaining the supplied source Programs unchanged; `none` means incompatibility.

This check permits distinct source orders and duplicate children with equal
complete support. Query-profile equality does not establish exact event-bank or
source equality, even when ordered queries agree. Source-bound replay and native
producer calls require separate evidence. `NestedCompatibilityExamples` constructs
a table with equal parents and different child multiplicities, retains its exact
sources, derives the complete nested profile, rejects present-only agreement,
and detects a changed final coordinate of a dependent packet.

`NestedOccurrenceSubstitution` transports the full trace and each source-formed
lexical cut with the actual lifted typed table. It also transports supplied inner
tables, including their selected programs, parent positions, release times and
ordered banks. Identity and direct-versus-successive substitution compare raw
sources and actual position pairs. Their actual outer prefix and final valuation
have equal roots and all complete packet data after the derived context
reindexing. The proof recovers only the newly appended whole packets from the
actual lifted snoc equations; it never cancels arbitrary snapshot pullback.
Strict snapshot equality additionally requires the stated alignment of the
Type-valued formation certificates. Canonical whole Program-record recovery
likewise records the selected source-certificate condition.

`OccurrenceExamples` supplies the 3,1,3 release-order and maximum-clamp controls,
equal captured children with different positions, equal parents with different
compatible inner order, whole-prefix association, a present-only comparison
that fails at a later endpoint, and a genuine typed substitution collision.
These occurrence leaves are opt-in. They neither enumerate sources from a
profile nor grant native ownership or persistent permission.

`NestedSuppliedOccurrences` admits supplied witnesses over every finite
`done`/`call` spine. At each actual whole prefix it retains a scheduled Program
of the same context, family and origin, together with continuation witnesses for
every structural site before querying. The prescribed lexical annotations,
families, origins, continuation and call count remain fixed. Head compatibility
compares complete one-call snapshot support at every Nat endpoint through that
same annotation. Induction derives compatibility with the full prescribed
suffix and equality of complete signed behaviors at the actual current context;
neither conclusion is a witness field. No admission or query domain is narrowed.

Dependent tokens retain all selected sites and source records. Each lexical cut
computes its whole prefix from those actual inputs. A token is returned exactly
when its maximum ancestor release is reached. `Supplied.cut_release_le` bounds
every lexical cut's release by the complete token's release, so a released
complete token retains its actual cut token at the same endpoint. Canonical
witnesses use the producers already present in the formed source; their token
equivalence and ordered bank/query equations recover the existing trace and
compiler. The previous two-call `InnerTable` embeds with its chosen Programs,
parents, whole prefixes, release times and ordered banks unchanged and no
additional premise.
Type-valued program and formation evidence is retained, not identified by equal
raw syntax or equal packet values.

`NestedRowIsomorphism` compares two `InnerTable` dictionaries over the same outer
producer, annotations, prescribed inner program and lawful initial snapshot.
`RowIso` supplies a child-site equivalence for each fixed parent, equality of
ordered row queries at every Nat endpoint, and equality of whole interpreted
packets. Both row Programs are formed at that same actual parent prefix and
origin. The certificate derives trace and supplied-token transport, release
agreement and whole-prefix data agreement; it retains the two source Programs
and their formation certificates separately.

The concrete rewrite reassociates one top-level scheduled choice. Its site and
packet laws derive the rewritten dictionary's compatibility from the original
table. This is a sufficient row congruence, finer than observations after the
outer maximum release: that maximum can mask a difference between child release
times. It supplies no contextual-completeness theorem or native rewrite.

`NestedRowIsomorphismSubstitution` proves the structural reassociation/substitution
site square and its inverse. It constructs the actual reassociate-then-substitute
and substitute-then-reassociate dictionaries over the same transformed outer
producer, annotations and snapshot, then supplies a `RowIso` between them. The
input table is formed at the pulled snapshot. The trace square derives final
packet pullback. At the common transformed snapshot, `RowIso.supplied_prefix`
equates every lexical prefix of the two routes. Separately,
`reassociateSubst_supplied_prefix` pulls back prefixes of `Supplied.subst` through
the inverse token equivalence to the original context. These laws do not equate
whole Program or formation records or transport an arbitrary fixed-snapshot
`RowIso` to a new evaluation.

`NestedSuppliedOccurrenceComposition` compares both actual three-stage bank
traversals under the dependent pair associator. Both enumerate the same
recursive supplied witness. The comparison preserves every lexical parent,
the selected third Program record, all whole lexical prefixes and the final
snapshot, with maximum release and exact ordered-query equations. Binary bind
grouping creates no new lexical occurrence. These are source-relative logical
witnesses; no native execution, ongoing permission, general chosen-operation
lift or arbitrary dictionary comparison follows from this construction.

`NestedSuppliedOccurrenceSubstitution` transports every actual supplied Program
through typed substitution and its lifted tables. Structural token equivalences
preserve the ordered bank, endpoint queries, release times and every lexical
cut. Single-step equations compare whole prefix and final snapshots through the
actual lifted pullback. Identity and composition compare source-side roots and
all packet data at every prefix before pullback. Strict snapshot equality also
requires explicit alignment of the retained type-valued formation evidence.

`NestedSuppliedTransport` compares two `Supplied formed snapshot` values with
the same `Formed` witness and lawful initial snapshot. A `Transport` gives an
equivalence of tokens at every cut depth, exact ordered timed cut banks, whole
cut snapshots and naturality under every restriction between cuts. Restriction
has identity and composition laws, and includes cuts with no complete descendant.
The certificate derives the complete-token map, ordered queries, releases,
cut commutation, final snapshots and every whole lexical prefix. It does not
identify the retained source Program records.

`Transport.refl` supplies identity at every cut. `Transport.callCongr` lifts a
head-site equivalence and exact ordered timed head-bank equality through
transports between the actual stored child plans. The matched whole head
prefixes must agree; that equality casts the right stored plan into the left
prefix before its child transport is supplied. These premises cover every head
site before querying, including delayed parents and tails with no complete
token. `Supplied.headCutView` exposes a successor cut as its head site and actual
tail cut. `callCongr_cutEquiv_succ` and `callCongr_tokenEquiv` expose the exact
dependent-pair maps, including the snapshot casts. Shared snapshot-cast lemmas
live in this transport leaf; the concrete head-reassociation adapter retains its
existing public token and cut maps.

`Transport.trans` composes two certificates through the exact same middle
supplied witness and initial snapshot. `trans_cutEquiv` and `trans_tokenEquiv`
expose the first map followed by the second at every cut and on complete tokens.
The composition retains ordered timed banks, whole cut snapshots and restriction
naturality, including cuts with no complete descendant. Identity and
associativity laws compare these cut and complete-token maps.

`NestedSuppliedOwnerViews` keeps one original supplied witness, a typed table
and a lawful source snapshot in an `InstantiationFrame`. Each cut reference
retains its original coordinate; its current coordinate uses the existing
cut-pull equivalence and commutes with restriction. Whole cut snapshots and
ordinal packets pull back exactly, with explicit formation alignment for
identity. Parent vectors retain aliases and child-indexed lengths. Ordered timed
banks, every Nat endpoint query, releases, capture indices and actual selected
suffix plans follow the typed substitution and its two-stage comparison.
At arbitrary cuts, `identity_coordinate` compares through that same structural
equivalence; it does not identify whole supplied or formation records.
Opt-in controls retain equal-payload distinct parents, empty/repeated/dependent
parent vectors, noninjective pullback and live references before dead tails.
The identity control checks the actual current head site, fresh field and release
at such a live cut, even when the complete bank is empty.
These are mathematical owner laws; native owner association remains separate
integration work.

`NestedSuppliedOwnerHeadRewrites` gives that exact frame a concrete head
reassociation. Original/current references retain inverse and restriction laws,
ordered banks, all Nat queries, releases and whole snapshots. Current coordinates
agree with the actual head map followed by typed substitution; the proof does
not cancel a noninjective pullback. Actual capture positions and child-indexed
parent-vector lookups are retained. Selected suffixes agree only at successor
cuts, since cut zero changes the head. Its opt-in controls include opposite
captures, aliases, zero/dependent vectors and live cuts before dead tails.

`SharedSourceLayoutComposition` fixes two presentations of one supplied source
and anchors every endpoint map through that same source. Identity, composition,
inverse, all-cut bank/query/release/final and restriction laws follow. A concrete
backward-reference stage language checks exact middle layouts and derives its
endpoint without expanding shared compositions. Its opt-in examples cross
independent exponential source and stage depths and retain actual cuts and
captures. This is mathematical endpoint composition, not a runtime application,
encoding theorem or execution/storage bound.

`NestedSuppliedOrdinals` projects the actual supplied cut bank to a complete
`Nodup` token list and defines its semantic token/ordinal equivalence. Ordered
restriction fibers may be empty or have unequal sizes. Ordered all-cut
`Transport` preserves the exact fiber lists and their local ordinals; timed
transport proves releases separately. Generic `ScheduleBank.Bank` still permits
duplicates, and repeated public references do not repeat structural tokens.
The opt-in controls distinguish global/local ordinals, opposite captures,
repeated aliases, unsorted releases and zero/saturated/dead cuts. These
noncomputable enumerations do not implement a compact index, count/offset
synthesizer, codec or runtime fast path.

`NestedSuppliedTransportSubstitution` is a separate opt-in adapter for that same
certificate. `Transport.subst` fixes a typed substitution `σ`, a source snapshot
`γ` and the exact formed witness `f`. Both input witnesses are supplied at
`pullSnapshot σ γ`. It lifts their transport to the substituted witnesses at
that same `γ`, using the existing cut and complete-token pull equivalences.
`subst_cutEquiv` and `subst_tokenEquiv` expose those exact conjugated maps.
Ordered timed banks, whole cut snapshots and restriction naturality are retained
at every depth, including live cuts behind empty complete banks. This does not
assert that `pullSnapshot` is injective or cancel equal pulled snapshots.
The companion controls retain fields forgotten by substitution, exact occurrence
images and inverses, ordered queries and releases, and live dead-tail cuts.

`NestedSuppliedHeadRewrites` reassociates the actual supplied head above any
existing finite supplied body. The prescribed call, annotations, body and initial
snapshot stay fixed. Equality of the rewritten head's whole prefix with the old
inverse site's prefix permits retaining that site's exact stored `next` plan by
a cast; packet-value equality does not choose a replacement tail. The token
equivalence has explicit inverse and parent laws; cut equivalences commute with
restriction at every depth and preserve cut releases. Original positions,
releases, ordered banks and queries, final snapshots and every lexical prefix are
preserved. Source Programs and formation certificates remain separately retained;
this adds no generic provenance or descent framework.

`SelectedHeadExecution` isolates the finite captured-row profile
`((joinCaptured A + joinCaptured B) + joinCaptured C)`. Every captured child is
one emission. Its coordinates retain the original branch and finite capture
index. The two site encodings agree with the existing head associator.
`headToken` constructs a cut-1 token from a selected site without requiring a
complete descendant. Its transport equation and 0/1 restriction square use
`reassociateHeadTransport` itself; whole cut snapshots and releases remain exact.
The Rust correspondence is owned by `Verification.DependentPayload.Occurrence`.
This mathematical module does not interpret the semantic `Supplied` tree as a
finite runtime graph or extend execution coverage to deeper cuts.

`SharedSourceSyntax` defines finite reusable source schemas with emission slots,
node references, captured occurrence positions, lexical plans and explicit
coordinate routing. The raw data uses natural indices and retains ordered lists;
its total rendering derives scheduled code without a supplied evaluator.
`SharedSourceFormation` states seed, prefix typing, node, menu, plan and route
validity, including backward node edges. A valid seed supplies the exact whole
ordinal packet in the initial
lawful snapshot. Valid levels construct the existing scheduled Programs in their
actual prefix contexts. Head reassociation preserves ordered queries; swapping
two captured children preserves complete support. These laws derive the existing
`HeadCompatible` condition for every menu at every endpoint. This foundation
does not implement a source admission algorithm or establish generated execution,
native return linkage or resource bounds.

`SharedSourceDenotation` constructs the existing `Supplied` witness from each
valid source, concrete plan and route tables, full site-key history, and exact
lawful packet snapshots. `SharedSourceNavigation` gives concrete site and token
parsers, canonical address roundtrips at every cut, stable restriction words,
retained source-local history, and exact slot evaluation and whole extensions.
Its head transport uses the existing reassociation transport. These are
mathematical source and occurrence laws; generated execution correspondence
remains a separate verification boundary.

`SharedSourceFamilies` constructs valid sources `F n` with at most `28 * n + 5`
structural cells, exactly `2 ^ n` supplied tokens, and exactly
`2 ^ min depth n` tokens at each cut. `Source.cells` counts the stored
level/node/capture, plan/route and case-word structure defined in
`SharedSourceSyntax`; it is not a serialized-size or Rust execution bound.
For `D n j` with `j < n`, complete tokens and cuts past `j` are empty, while
cuts through `j` remain inhabited. Opt-in `SharedSourceExamples` exhibits equal
snapshots with distinct plan/capture identities, dependent packet widths, and
live cuts without complete descendants, including restriction and head transport.

`SharedSourceMultiplicity` proves every menu preserves the multiset of releases,
full multiplicity and endpoint-filtered multiplicity. Its variable per-level
products equal the actual supplied bank lengths at every cut, including cuts
beyond the source depth, arbitrary actual cursors and packet snapshots, and
an explicit incoming-release indicator. Equal counts do not identify payloads
or turn a live prefix before a dead tail into a complete token. Opt-in
`SharedSourceMultiplicityExamples` distinguishes swapped release orders,
reassociated words, duplicate emissions and capture uses, selected histories,
zero and saturated cuts, dead tails and incoming releases. These are scalar
cardinality laws, not execution, work, allocation or native-authority bounds.

`NestedSuppliedPrefix` follows a retained cut token through the original supplied
continuations. Its residual starts at that cut's exact whole final snapshot.
Structural attachment gives an equivalence with the actual restriction fiber,
preserves the whole final snapshot and combines releases by maximum. Complete
and timed cardinalities use the original complete `Nodup` token enumeration;
no complete descendant is required. The filtered target list retains its order;
no compact ordinal or ordered residual-list implementation is introduced.

`SharedSourcePrefixCounts` recovers the original cursor by its actual plan,
full site word, updated history, route and whole packet extension at every step.
The residual is exactly the existing source denotation at that cursor and
snapshot. For a retained anchor at stage `j`, target `s = min k levels.length`
has zero descendants when `s < j`; otherwise its full count is the suffix row
product. Endpoint counts additionally mask the anchor's actual release. At the
anchor's own cut the empty product is one, even before a later dead row.
Opt-in examples retain equal whole snapshots with different original plans and
histories, live anchors with no complete descendant, saturated and backwards
targets, and delayed prefix and later-row releases. Source formation and the
original anchor remain required even when the resulting cardinality is zero.

`NestedSuppliedHeadRewriteSubstitution` compares reassociate-then-substitute with
substitute-then-reassociate for a supplied witness at the pulled snapshot. Both
routes substitute the same original occurrence's stored `next` plan, with whole
parent-prefix equality providing the casts. Their structural token equivalence
has forward and inverse substitution squares and preserves parent incidence,
ordered banks and every Nat query, releases, cuts and cut releases, final
snapshots and every whole lexical prefix at the same transformed snapshot.
This concrete comparison does not identify whole Program or formation records
or establish stability under arbitrary reevaluation.

`reassociateHeadTransport` and `reassociateHeadSubstTransport` give these
rewrites the shared all-cut certificate. Their complete-token equivalences equal
the existing maps. The opt-in `NestedSuppliedTransportExamples` shows that equal
ordered cut banks and whole cut snapshots alone need not commute with
restriction. Complete observations can also hide an earlier cut-release
mismatch behind a later maximum. Positive controls retain dead-tail cuts,
delayed duplicate-parent incidence, and the difference between done and empty.
Call-congruence controls retain different stored child orders under equal whole
parents, check all six named complete-token images and the explicit cut and
dependent-pair maps, and retain live early and delayed cuts with inverse and
restriction laws behind empty complete banks.
Composition controls change both stored child rows in two nonidentity steps,
retain the exact middle witness and parent-tagged orders, and check all six
complete-token images. A four-parent dead-tail control composes two nonidentity
head rotations while retaining live early and delayed cuts, their releases,
inverse images and restriction naturality behind empty complete banks.

The opt-in `NestedSuppliedOccurrenceExamples` covers three independent sources,
equal whole prefixes with different third-source orders, staggered releases,
parent-preserving reassociation, typed substitution collisions and every-prefix
coherence. It also rejects present-only compatibility and distinguishes done's
administrative token from an empty supplied source.

The opt-in `Integration.DependentCodeDcbpvMinus` comparison interprets this exact
finite fragment in the chosen complete-profile minus model. It uses the existing
signed context, its snapshot value and actual comprehension, then transposes the
generic whole snapshot through the constructed free map. Typed substitution
commutes as full algebra maps on every complete profile and as computation terms
through the model's specified composition comparison. Selected signed extension
and each actual lexical prefix retain their existing dictionaries. Ordered
compiler/query equations precede the separate finite-set observation. This does
not define a raw-context category, erase certificates or strictify the model.

The exact import boundary is pure: `Raw` uses `Mathlib.Data.List.Defs`, `Scope`
uses `Raw`, and `Substitution` uses `Scope` and `Mathlib.Data.List.OfFn`.
`Formation` uses `Scope`. The public `DependentCode` aggregate imports
`Substitution`, `Formation` and `TypedSubstitution`. `TypedSubstitution` imports
`Formation` and `Substitution`; its examples import only `TypedSubstitution`.
`Interpretation` imports `Formation` and
`Mathlib.Data.Fin.Basic`; its examples import only `Interpretation`.
`InterpretationAgreement` imports `Interpretation`; `CompletedContext` imports
that agreement, and its examples import only `CompletedContext`.
`InterpretationSubstitution` imports `Interpretation` and `TypedSubstitution`;
its examples import only `InterpretationSubstitution`.
`Admission` imports only `Formation`; its completeness and example leaves import
their immediate predecessor. `OrdinalConstExamples` imports admission completeness
and interpretation substitution. `ScheduledAdmission` imports admission completeness
and scheduled source; its examples also import scheduled certificate and
substitution. Admission cannot depend on interpretation or compilation through
an intermediary.
`ScheduledSource` imports `Interpretation`; `ScheduledCompiler` imports that
source and `ScheduleBank.Basic`. `ScheduledReplay` imports that source,
`ScheduleBank.Basic` and `Mathlib.Data.List.OfFn`. `ScheduledCertificate` imports
compiler and replay; `ScheduledSubstitution` imports compiler and
`InterpretationSubstitution`. Their shared examples import certificate and
substitution. Pure leaves cannot depend transitively on implementation adapters.
`NestedSource` imports scheduled source; its admission imports scheduled
admission. Nested substitution imports nested admission, scheduled substitution
and typed substitution. Nested formation imports nested source, completed
context, scheduled compiler and `StableAppend.NestedAssignment`; coherence
imports only that formation. Semantic nested substitution imports nested
substitution, nested formation and interpretation substitution. The constructive
nested examples import only nested substitution; their signed and semantic
controls import coherence and semantic nested substitution directly.
Scheduled occurrences import scheduled compiler and `Mathlib.Data.List.FinRange`;
their substitution imports
scheduled occurrences and scheduled substitution. Nested occurrences import
nested formation and scheduled occurrences. The two-call composition imports
only nested occurrences. Occurrence substitution imports that composition,
scheduled occurrence substitution and semantic nested substitution; its examples
import only occurrence substitution.
Supplied occurrences import the two-call composition and `ScheduleBank.Dependent`;
their three-stage composition imports only supplied occurrences.
`NestedRowIsomorphism` imports only supplied occurrences.
`NestedRowIsomorphismSubstitution` imports that row leaf and supplied occurrence
substitution.
`NestedSuppliedTransport` imports only `NestedSuppliedOccurrences`; its examples
import only `NestedSuppliedHeadRewriteSubstitution` and exercise the ordinary
head adapter. The packet substitution examples exercise the common adapter.
`NestedSuppliedTransportSubstitution` imports exactly `NestedSuppliedTransport`
and `NestedSuppliedOccurrenceSubstitution`; its companion imports only that
adapter. Lower sources and Packet consumers cannot import the new adapter,
including through intermediates. Only the companion's direct edge reaches it;
dependency edges back into that companion are excluded.
`NestedSuppliedHeadRewrites` imports `NestedRowIsomorphism` and
`NestedSuppliedTransport`.
`SharedSourceSyntax` imports only `ScheduledOccurrences`.
`SharedSourceFormation` imports exactly that syntax, `NestedCompatibility` and
`NestedSuppliedHeadRewrites`. `SharedSourceDenotation` imports only Formation;
`SharedSourceNavigation` imports only Denotation. `SharedSourceFamilies` imports
Navigation and exactly `Mathlib.Data.Fin.Tuple.Basic`,
`Mathlib.SetTheory.Cardinal.Finite`, `Mathlib.Tactic.IntervalCases` and
`Mathlib.Tactic.FinCases`; its opt-in examples import only Families and stay
outside public aggregates. These five source leaves receive the matching
head-layer permission. Shared syntax and every previous lower root retain their
existing transitive restrictions. `SharedSourceMultiplicity` imports only
Denotation; its opt-in examples import exactly Multiplicity and Families. Both
inherit only the matching head-layer permission, with no substitution-adapter
permission and no public aggregate import.
`NestedSuppliedPrefix` imports only `NestedSuppliedOrdinals` and stays below the
head adapters. `SharedSourcePrefixCounts` imports exactly Multiplicity,
Navigation and that prefix core; its examples import it and Families. Both
source-specific leaves inherit only the matching ordinary head permission and
remain outside public aggregates. Their outputs are mathematical cardinalities,
not an executable product or a change to navigation's meter or refusal policy.
`NestedSuppliedHeadRewriteSubstitution` imports that head rewrite and
`NestedRowIsomorphismSubstitution`.
Supplied substitution imports supplied occurrences and nested occurrence
substitution.
`NestedSuppliedOwnerViews` imports exactly `NestedSuppliedTransport` and
`NestedSuppliedOccurrenceSubstitution`; its examples import only that owner leaf
and stay outside public aggregates. Both remain below the concrete head adapters
under the same transitive restrictions as the existing transport core.
`NestedSuppliedOwnerHeadRewrites` imports exactly `NestedSuppliedOwnerViews`
and `NestedSuppliedHeadRewriteSubstitution`; its examples import only that core.
`SharedSourceLayoutComposition` imports exactly `SharedSourceNavigation` and
that concrete owner-head core; its examples also import `SharedSourceFamilies`.
`NestedSuppliedOrdinals` imports only `NestedSuppliedTransport`; its examples
also opt into `NestedSuppliedOwnerViews` and `NestedSuppliedHeadRewrites`.
Only the matching owner-head and endpoint roots receive the head-substitution
permission. The ordinal example receives ordinary head permission; the ordinal
core stays below both adapters. New cores cannot enter lower roots through
intermediates, and the three example leaves cannot reenter proof closures.
All six remain outside public aggregates and use the existing Affect build glob.
Supplied examples import only their substitution and three-stage composition.
`NestedCompatibility` imports only `ScheduleBank.FiniteProfile`, scheduled replay
and supplied occurrences; its examples import only `NestedCompatibility`.
The verifier enrolls each leaf and checks imports and transitive ownership.
The transport core and lower DependentCode roots cannot reach the concrete head
adapters through permitted intermediates or cached replies. Each matching
adapter and packet consumer receives only its required head-layer permission;
the transport examples opt into both adapters and remain outside public umbrellas.
Public declarations have exact axiom guards recorded in
`module-guard-counts.tsv`. The existing Affect build glob includes all leaves.

From `proofs/`, run:

```sh
lake build Minerva.Affect.DependentCode.Substitution
lake build Minerva.Affect.DependentCode.SubstitutionExamples
lake build Minerva.Affect.DependentCode.Formation
lake build Minerva.Affect.DependentCode.TypedSubstitutionExamples
lake build Minerva.Affect.DependentCode.InterpretationExamples
lake build Minerva.Affect.DependentCode.CompletedContextExamples
lake build Minerva.Affect.DependentCode.InterpretationSubstitutionExamples
lake build Minerva.Affect.DependentCode.ScheduledExamples
lake build Minerva.Affect.DependentCode.AdmissionExamples
lake build Minerva.Affect.DependentCode.OrdinalConstExamples
lake build Minerva.Affect.DependentCode.ScheduledAdmissionExamples
lake build Minerva.Affect.DependentCode.NestedExamples
lake build Minerva.Affect.DependentCode.NestedCoherenceExamples
lake build Minerva.Affect.DependentCode.OccurrenceExamples
lake build Minerva.Affect.DependentCode.NestedCompatibility Minerva.Affect.DependentCode.NestedCompatibilityExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedOccurrences
lake build Minerva.Affect.DependentCode.NestedRowIsomorphism
lake build Minerva.Affect.DependentCode.NestedRowIsomorphismSubstitution
lake build Minerva.Affect.DependentCode.NestedSuppliedHeadRewrites
lake build Minerva.Affect.DependentCode.SelectedHeadExecution
lake build Minerva.Affect.DependentCode.SharedSourceSyntax
lake build Minerva.Affect.DependentCode.SharedSourceFormation
lake build Minerva.Affect.DependentCode.SharedSourceDenotation
lake build Minerva.Affect.DependentCode.SharedSourceNavigation
lake build Minerva.Affect.DependentCode.SharedSourceFamilies
lake build Minerva.Affect.DependentCode.SharedSourceExamples
lake build Minerva.Affect.DependentCode.SharedSourceMultiplicity
lake build Minerva.Affect.DependentCode.SharedSourceMultiplicityExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedPrefix
lake build Minerva.Affect.DependentCode.SharedSourcePrefixCounts
lake build Minerva.Affect.DependentCode.SharedSourcePrefixCountsExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedTransport
lake build Minerva.Affect.DependentCode.ScheduledOccurrenceSubstitution
lake build Minerva.Affect.DependentCode.NestedSuppliedOwnerViews
lake build Minerva.Affect.DependentCode.NestedSuppliedOwnerViewsExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedOwnerHeadRewrites
lake build Minerva.Affect.DependentCode.NestedSuppliedOwnerHeadRewritesExamples
lake build Minerva.Affect.DependentCode.SharedSourceLayoutComposition
lake build Minerva.Affect.DependentCode.SharedSourceLayoutCompositionExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedOrdinals
lake build Minerva.Affect.DependentCode.NestedSuppliedOrdinalsExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedTransportExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedTransportSubstitution
lake build Minerva.Affect.DependentCode.NestedSuppliedTransportSubstitutionExamples
lake build Minerva.Affect.DependentCode.NestedSuppliedHeadRewriteSubstitution
lake build Minerva.Affect.DependentCode.NestedSuppliedOccurrenceComposition
lake build Minerva.Affect.DependentCode.NestedSuppliedOccurrenceSubstitution
lake build Minerva.Affect.DependentCode.NestedSuppliedOccurrenceExamples
./verify-lean.sh Minerva
```

Scope establishes reference bounds only; formation supplies separate family and
sort evidence. Individual derivations do not certify prefix context formation.
Canonical snapshots interpret finite formed contexts over this fixed signature
from supplied whole packets and origin agreements. They do not infer packets
from formation or themselves construct signed maps. The finite lexical fold
above supplies a source rule for this concrete signature. A general stable-joint
context fold, recursive higher-profile elaboration and unrestricted dependent
bind require their own evidence. The separate
`Verification.DependentPayload.Sequential.PacketContinuation` adapter binds a
scheduled program to an actual retained generated return. Its
`CompletedPacketContext` adapter constructs the canonical snapshot from that
same packet and extends it with a supplied certified pure answer. Native authority,
partial-effect observation and operational progress remain separate. No generated model,
runtime contract or dependency pin changes in this boundary.
`RecursivePacketContinuation` retains that original packet beside every complete
snapshot of the finite lexical fold; its later packets remain logical answers.
