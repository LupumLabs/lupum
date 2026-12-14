# Potentia correspondence

This subject refines actual generated Potentia returns. It uses `Potentia.Funs`,
the pinned Aeneas carrier, `ResultModel.Dependent`, and the existing
`MinervaOrder.Spine` occurrence-path semantics. The public aggregate imports no
Kripke, Vav, process calculus, or directed-type-theory model. The optional
`KripkeBridge` leaf explicitly connects the two generated Potentia carriers;
`MapCompositionGuard` reuses the existing Kripke native carrier-identity contract.
Generated source lives in `MinervaExtract/Potentia` and replays through
`extract-potentia.sh`.

- `Admission` proves success iff exact input arrays are retained and every
  image length fits. `certifyImages` attaches that invariant to the actual
  generated success. Erasure preserves every result branch. `imageLength`
  exposes the actual stored length in `Fin (IMAGE + 1)`.
- `Length` proves that valid input occurrences with a representable full sum
  complete the generated preflight. Every successful preflight conversely
  validates all occurrences and reports the exact sum. Lengths add across
  concatenation; capacity refusal reports the full size before copying.
- `Expansion` proves the actual inner and outer copying loops return exactly
  the concatenated image prefixes. With admitted images, success exists iff
  every source occurrence is valid and the full word fits the output capacity.
  Successful returns retain the exact length, bounds, and meaningful prefix.
  The production accessor exposes that prefix.
- `Refinement` attaches `ExpansionWitness` to the actual generated output via
  `certifyExpansion`. Erasure preserves the complete result, including precise
  refusals, outer failure and divergence. `expansionEntry` reads the actual
  buffer through a `Fin` indexed by the mathematical expansion length; its
  value equals the corresponding concatenated image occurrence. The production
  accessor is a proved legal continuation of the refined return.
- `Examples` checks ignored padding, unadmittable images, repeated and erased
  occurrences, zero output capacity, unchanged capacity refusal, and dependent
  reads using constructor evidence. Raw generated records cannot be passed to
  the dependent consumers.

- `Quiver` proves `Quiv::new` success iff it retains the exact label and incidence
  arrays, sets its identity marker to zero, and both endpoints of every generator
  are in range. `certifyQuiver` attaches `QuiverValid` to the actual return;
  erasure preserves the complete constructor computation.
- `Path` proves successful admission and completion of bounded connected words
  against the direct Potentia generated functions. It retains the input carrier,
  numeric endpoints and complete occurrence word. The traversal proof establishes
  termination; no model callbacks are involved.
- `PathSegment` proves actual vertex access and trimming on admitted occurrence
  paths, including exact endpoints, meaningful subword, and retained carrier.
  `StoredPathValid` comes from path admission; quiver endpoint bounds separately
  establish that every selected object's index is in range. `pathObjectAt_subword`
  relates offsets in any admitted retained subword to the original occurrences.
- `SimplexMap` proves the actual Affectus constructor's complete admission and
  normal totality: nonempty vertex ordinals, bounded images, and monotonicity.
  Bounds retain precedence over order refusal. `certifySimplex` retains the
  returned image array and erases to the complete constructor computation.
- `NerveAdmission` characterizes complete cut admission and proves normal
  termination on every cut array. `certifyNerve` retains the entire supplied
  path and cuts, with dependent reads indexed by the actual returned length and
  vertex count. Cut admission does not establish incidence of arbitrary raw paths.
- `NerveReindex` combines those separate invariants to prove total production
  reindexing. Its witness retains the carrier, selected occurrence subword,
  endpoints, length, and every translated cut; it proves admitted output and
  nonincreasing total length. `certifyNerveReindex` refines the actual returned
  nerve with complete erasure. Padding is outside meaningful-word semantics.
- `NerveExamples` checks constructor-fed dependent reads, zero-capacity repeated
  cuts, singleton empty paths, loops distinct from identities, and exact refusals.
- `NerveReindexExamples` checks selected intervals, repeated vertices, and
  zero-capacity action through the actual generated operations and certificates.
- `NerveAction` proves identity and composition for actual generated reindexing
  returns. `SameNerveObservation` retains the complete generated carrier,
  endpoints, length, meaningful word and full cuts, excluding unused padding.
  Composition consumes admitted maps and the exact composed-image equation;
  it does not certify the native simplex identity or composition factories.
  Offset coherence uses the owning path-geometry theorem. Total corollaries
  supply all actual successful actions without increasing capacity.
- `NerveActionExamples` checks constructor-fed nested trimming with repeated cuts,
  zero-capacity actions, clearing raw-model padding, and different observations
  from an admitted map whose images do not match the requested composition.
- `MapNerve` proves the complete generated `map_nerve_checked` return: aggregate
  substitution, mapped endpoints and every cut's prefix expansion length. With
  admitted input and map, aligned carriers and explicit target `QuiverValid`,
  success is exactly an accepted guard and full aggregate fit. Representable
  oversized sums retain the precise capacity refusal. `certifyNerveMapping`
  refines the actual return and erases across all generated outcome channels.
- `MapNerveNaturality` consumes four actual mapping/reindexing returns and proves
  `SameNerveObservation`, including every translated cut and permitting different
  output capacities. Aggregate fit supplies completion of both routes. Erasure
  may repeat cuts; no injectivity premise is required. The examples retain a
  selected interval that fits after aggregate mapping refuses.
- `MapCutLift` relates an exact cut to the complete mapped occurrence prefix.
  A chosen source cut determines its intermediate cut and retains qualifications
  indexed by that prefix. Comparing actual staged and fused results uses the
  same intermediate and separate stage admission.
- `MapCutLiftOwnerContact` connects the prefix certificate to the existing
  generated result and native owner-contact witnesses. `MapCutLiftExamples`
  checks erased legs, expanding images and intermediate capacity. These leaves
  build separately from the public aggregate.
- `MapCheckpoint` ties exact rebased checkpoint replay to a selected occurrence
  of an actual reindex return and its exact image in the actual mapping return.
  Replay uses the supplied source model and original entry. The naturality
  control has two equal mapped coordinates across an erased leg with different
  source states and costs. The checkpoint law lives in the handwritten layer.
- `MapAdmission` proves exact vertex-image validation and generator-image
  validation between both mapped endpoints. `path_map_new_success_iff` assumes
  explicit `QuiverValid` source incidence bounds and `ImagesValid` prefix bounds;
  it characterizes the actual constructor's successful return and retained data.
  `certifyPathMap` consumes those invariants and refines the returned map.
- `Mapping` extends generator-image incidence along arbitrary complete words,
  proves exact `map_word` completion and successful returns, and characterizes
  its successful domain: source admission plus independent input/output capacity
  bounds. `certifyMapping` attaches this evidence to the actual path while
  preserving every generated result branch. `mappedTarget` exposes the stored
  endpoint as `Fin W` using the source admission and the map's vertex bounds.
- `MapExamples` checks composite images, repeated erasure, zero output capacity,
  refusal of erasure between distinct mapped endpoints, full-size expansion
  refusal, and a dependent target consumer. Actual quiver and image constructor
  certificates feed directly into the map constructor. A raw path cannot supply
  its evidence.
- `Composition` proves exact success conditions for the actual
  `WordSubstitution::then` used by native `PathMap::then`: every first image is a
  valid next input, and its complete expansion fits the chosen image capacity.
  Successful outputs retain the exact image substitution law, which extends to
  all valid source words. Actual successful compositions associate; an actual
  single expansion agrees with two expansions connected by the production
  accessor when both routes succeed. `certifyComposition` attaches the law to the
  actual return and erases to the original complete computation.
- `CompositionExamples` passes the certified result directly to the existing
  expansion consumer, including repeated doubling followed by erasure at zero
  output capacity. Controls retain the separate intermediate capacity refusal
  and reject invalid intermediate occurrences even when final capacity is zero.
- `MapComposition` proves the actual private helper called by native
  `PathMap::then`: a rejected carrier flag refuses first; accepted composition
  preserves every image error, computes the full vertex array, and admits the
  final incidence. For admitted maps with equal intermediate generated carriers,
  success is exactly an accepted flag and fitting complete generator images.
  Every success retains a `MapCompositionWitness`; applying the returned map
  computes both successive substitutions and both mapped endpoints on arbitrary
  admitted words. This application needs only its final word capacity.
  `certifyMapComposition` attaches evidence to the actual returned map and erases
  to the complete helper computation.
- `MapCompositionExamples` passes that returned certificate directly to
  `certifyMapping` and the existing `Fin` target consumer. Carrier refusal
  remains a refusal through refinement.
- `MapCompositionGuard` relates the actual helper's input flag to native owner
  identity under the existing `CarrierIdentity` validity and targeting premises.
  A shared owner snapshot grounds both intermediate generated payloads. Foreign
  owners refuse before expansion even if their payloads agree. This optional
  leaf stays outside the public aggregate and adds no native pointer axiom.
- `KripkeBridge` gives explicit reversible conversions for incidence arrays,
  quivers and paths. The actual quiver constructor and path admission agree
  across the two generated models on all inputs, including complete buffers,
  endpoint fields and exact first refusals. The existing result carriers preserve
  outer failure and divergence. The production path accessor and occurrence
  transition system commute with conversion. An actual Kripke quiver-constructor
  return supplies `QuiverValid` on its converted value.

Both source-quiver and image-prefix invariants now have direct generated
constructor proofs. `certifyPathMap` consumes those certified returns. The target
quiver is retained as supplied; the map theorems establish image/path incidence
and bounded mapped endpoints, not a global invariant for every target incidence
record. The bridge concerns generated values, not native pointer identity.

The owned composition kernel and map-composition helper are extracted. The
public native wrapper passes `ptr::eq(self.target, next.source)` to that helper.
The pinned translator rejects this reference-to-raw-pointer conversion with
`Unsupported operation: &raw const`; `extract-potentia.sh --probe-native-then`
reproduces the failure without adopting outputs. The conditional identity proof
does not discharge native validity, targeting, pointer-comparison adequacy or
payload fidelity. Nerve substitution naturality now concerns actual generated
returns; native tests also exercise the bounded laws. Native arbitrary-path
checks remain separate from their generated helper contracts.

### Selected LLBC owner contact

The normal replay additionally retains a separate Charon extraction rooted at
public `PathMap::then`. `emit-potentia-owner-contact.py` projects the selected
constructor, wrapper and helper into `Potentia.OwnerContact.Artifact`, checked
against compact source, declaration and metadata pins. It does not translate
raw pointers through Aeneas or add a pointer external model. The existing
`--probe-native-then` diagnostic still exercises the unsupported Aeneas path.

`Potentia.OwnerContact.Fragment` owns the bounded typed value observation.
Reference/dereference operations preserve abstract value snapshots; storage,
borrow and unwind annotations are retained without interpreting native memory
or cleanup. Generic roles and const dimensions are boxed, so compatibility of
an actual instantiation is a separate premise. Complete vertex arrays and word
substitutions retain their stored lengths and padding.

The optional `Minerva.Verification.Potentia.OwnerContact` leaf derives the
actual loaded comparison operands and forwarded Boolean from the decoded
wrapper prefix. The constructor theorem preserves complete normal errors,
outer failure and modeled divergence under framed validator contracts, and
successful construction retains both supplied references and complete buffers.
False carrier contact refuses before numerical calls. The base leaf derives
full helper/wrapper success for admitted numerical and validation rows, using
the actual returned callee data, and forwards every normally returned helper
`Result`, including its complete error.

`OwnerContactOutcomes` adds universal erased-event value equations for the actual
decoded helper and wrapper. For every explicit oracle, complete loaded map
record and additional fuel, `checked_value` equates helper execution at
`fuel + 512` with `lifted (checkedValue ...)`; `wrapper_value` equates wrapper
execution at `fuel + 527` with `lifted (wrapperValue ...)`. Both equations cover
both helper Boolean branches, complete typed `Err` payloads and the outer
failure and divergence channels produced by the oracle. The successful-result
theorems invert an actual successful `Exec`
to recover the comparison and numeric oracle rows, successful validations and
complete returned references, arrays, boxed dimensions, padding and lengths.
They do not assume that the rows succeed in advance. The bounded `admittedRows`
fixture remains only a modeled successful-row witness, not a general native
simulation. Ten controls exercise actual successful inversion, refusal
precedence, full error payloads and failure or divergence at the decoded calls.

These are value equations after event erasure. They do not prove universal
native traces, termination or resource bounds, pointer/borrow/unwind/framing or
role fidelity, source-to-LLBC or decoder fidelity, or native numeric-callee
behavior. References remain loaded value snapshots, and dimensions and generic
roles remain boxed. The owner-observation interpreter makes opaque calls explicit
through `Oracle` contracts; the equations are universal over those contracts,
not a proof that native callees satisfy them. No new normal-lane external
binding, pointer axiom, tool pin or public aggregate import is added.

`grounded_owner_contact` joins these decoded operations to the existing
`CarrierIdentity` contract and complete loaded-map relations. Source-to-LLBC
and decoder fidelity, live roots and borrow targeting, pointer-comparison
adequacy, native state-indexed payload/frame coherence, instantiation
compatibility and numeric-callee fidelity remain explicit obligations.
The observation adds no native pointer axiom, lifetime theorem, unwind theorem
or new production API. Examples include equal payloads at distinct roots and
supported mutations of comparison source, Boolean forwarding, final endpoint
and complete numeric data. Provenance rejection, unsupported instructions and
semantic counterexamples are separate checks.

The projector accepts explicit LLBC, pins, source and output paths. Its JSON
inputs are bounded to 16 MiB; duplicate keys/IDs and cyclic interning are
rejected. Replay controls cover metadata labels/signatures, source/declaration
drift, supported semantic mutants and irrelevant encoding changes. Exact
inventories enroll six optional leaves and 93 guards: 36 Fragment, 8 Artifact,
23 OwnerContact, 8 OwnerContactExamples, 8 OwnerContactOutcomes and 10
OwnerContactOutcomesExamples. The two new leaves import only the preceding
contact leaf and outcomes leaf, respectively. All six remain outside the public
proof aggregate.

### Selected nerve-wrapper contact

The replay keeps a distinct Charon root set for native `PathMap::map_nerve` and
both actual `Nerve::path` and `Path::quiv` accessors. The bounded projector emits
`Potentia.OwnerContact.NerveArtifact` from their selected typed instructions.
`NerveFragment` checks comparison operand origins, complete receiver/input and
Boolean forwarding, moves, and the whole helper result in the final return slot.
Source, resolved declarations, instantiated signatures and seven local source
files are pinned. The existing composition contact keeps its original root set.

This predicate observes the normal instruction path. It retains unwind nodes
without proving cleanup behavior; a supported cleanup-only change can preserve
normal contact under renewed test provenance, while stale production pins refuse
the changed artifact. The check establishes no native execution or helper-value
correspondence. Its finite instruction budget is not a native runtime bound.

The optional `NerveOwnerContact` relation retains complete map and nerve operand
snapshots, including buffers, lengths, endpoints and cuts. A faithful source
snapshot and the existing `CarrierIdentity` premises derive generated carrier
alignment and refine the actual helper guard. Equal payloads with different
owners still refuse. Live reference targeting, decoding, pointer comparison,
entry binding and frame preservation remain explicit premises. Its examples
use actual constructor evidence and reject a changed cut record actually loaded
by the mutant loader. These two leaves stay outside the public aggregate.

The private cuts helper returns the existing typed expansion error. Prefix
completion excludes this branch on admitted inputs after successful aggregate
mapping. A prefix-expansion error in a malformed private/generated state now
returns that error instead of calling a formatting panic; public valid outcomes
and refusal order are retained.

The normal Aeneas lane retains one external declaration, `Option::ok_or`, and
`FunsExternal.lean` imports its existing executable `OptionModel` implementation.
That count is scoped to the normal lane. The separate owner-observation
interpreter uses explicit `Oracle` contracts for decoded opaque calls and does
not establish their native fidelity. The extension adds no normal-lane external
binding, pointer axiom, translation repair or tool pin. Source claims remain
conditional on the existing translator and primitive-model trust boundary.
The separate Kripke extraction uses `minerva.potentia` carriers; the optional
bridge converts these explicitly to and from `potentia`. The pinned discriminator
attribute emits global anonymous instance names. Source `charon::rename`
annotations, enabled only by `potentia_direct_extraction` in the direct script,
give `Endpoint` and `PathError` distinct generated names so both modules can be
imported together. Native Rust names and the existing Kripke names are unchanged.
The direct lane also selects the production Affectus simplex constructor through
an extraction-only forwarding root. Aeneas otherwise filters this unreferenced
foreign top-level function. No constructor body is substituted or hand-edited.

`verify-lean.sh` checks the exact leaf inventory and imports, including generated
bindings. The existing `Minerva.Verification.*` glob builds the proof leaves;
the Potentia library builds generated definitions. Examples stay outside the
public proof aggregate. `module-guard-counts.tsv` and `proof_hygiene` enroll
the public proof statements and their guarded dependencies.

From the repository root:

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/MinervaExtract/extract-potentia.sh
cargo +1.98.0 test -p potentia --locked
cargo +1.98.0 test --test proof_hygiene --locked potentia
cd proofs
./verify-lean.sh Potentia Minerva.Verification.Potentia \
  Minerva.Verification.Potentia.Examples Minerva.Verification.Potentia.MapExamples \
  Minerva.Verification.Potentia.KripkeBridge Minerva.Verification.Potentia.CompositionExamples \
  Minerva.Verification.Potentia.MapCompositionGuard Minerva.Verification.Potentia.MapCompositionExamples \
  Minerva.Verification.Potentia.NerveExamples Minerva.Verification.Potentia.NerveReindexExamples \
  Minerva.Verification.Potentia.NerveActionExamples \
  Minerva.Verification.Potentia.MapNerveExamples \
  Minerva.Verification.Potentia.MapNerveNaturalityExamples \
  Minerva.Verification.Potentia.MapCutLiftExamples \
  Minerva.Verification.Potentia.MapCutLiftOwnerContact \
  Potentia.OwnerContact.NerveFragment Potentia.OwnerContact.NerveArtifact \
  Minerva.Verification.Potentia.NerveOwnerContact \
  Minerva.Verification.Potentia.NerveOwnerContactExamples \
  Potentia.OwnerContact.Fragment Potentia.OwnerContact.Artifact \
  Minerva.Verification.Potentia.OwnerContact \
  Minerva.Verification.Potentia.OwnerContactExamples \
  Minerva.Verification.Potentia.OwnerContactOutcomes \
  Minerva.Verification.Potentia.OwnerContactOutcomesExamples
```
