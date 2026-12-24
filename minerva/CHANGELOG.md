# Changelog

All notable changes to this crate are documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).
The crate does not yet promise SemVer stability: the public API can change at
any minor version until 1.0.0. The `Kairos` field layout and the version 1
wire frames are the load-bearing compatibility surfaces; a change to either
would be a wire-and-ordering break and would be called out as such.

## [Unreleased]

## [0.3.141] - 2026-12-24

This release makes inserting at a shared caret and deleting from a long
document cheaper. Nothing in the 0.3.14 public API is removed or changed, and
the version 1 wire frames and the `Kairos` layout are the same byte for byte.

### Added

- `metis::DotAgreement` finds the least dot carrying unequal values across
  borrowed `DotFun` stores. Independently checked batches can be combined
  without replaying their frames or cloning payloads.
- `metis::DisplayPolicy` keeps chosen pairs of starting states from being told
  apart by whether a key is shown. `DisplayPolicy::compile` takes the pairs and
  up to 16 dots, and a `DisplayMonitor` for each copy then refuses a delivery
  that would show a difference. The errors are `DisplayPolicyError` and
  `DisplayRefusal`. It covers that one bit only, not timing or other output.
- `HaveSetEncodeError::TooManyExceptions`: `DotSet::encode_v1` and
  `encoded_len` refuse a set whose exceptions no `HaveSetDecodeBudget` can
  count. Such a set was too large to build before.

### Changed

- `Rhapsody::anchor_for_visual_insert` and `Recension::anchor_for_visual_insert`
  take logarithmic time at a placed caret instead of following every earlier
  insertion at that caret, so two writers alternating at one caret no longer
  cost quadratic time. The anchors returned are the same.
- `Rhapsody::weave` looks at the last sibling before it runs a binary search for
  the new element's place, so weaving many siblings one at a time in their
  stored order takes less time. The order is the same.
- `DotSet` stores its out-of-order dots as runs instead of one by one, so
  deleting one dot from a long document no longer costs memory for every dot
  after it. A set of 100,000 dots with one deleted near the start takes about
  700 bytes instead of 2 MB. Merge, intersection, difference, coverage,
  encoding, decoding and the store merge take time by run instead of by dot,
  though `difference` still yields its dots one at a time.
  Results, order and wire bytes are the same, and `exceptions_len` and the
  decode budget still count dots. `Debug` text is the same too, except that
  more than 1,024 out-of-order dots in a row are shown as a range, because a
  small set can now hold almost every dot. Hashes of a `DotSet` differ from
  those of 0.3.14, so do not compare them with stored ones. A set of isolated
  dots, with no two adjacent, takes about 1.75 times the memory it did, and
  checking a few such dots against a much larger set takes two to four times as
  long. The runs are tested, not proved: the Lean theorems about `DotSet`, and
  about what rests on it such as the `DotFun` merge, are of the storage before.
- The package names its new repository, `https://github.com/LupumLabs/lupum`.
  API docs name an architecture note instead of linking to it, as those notes
  are not published.

## [0.3.14] - 2026-12-04

Versions 0.3.2 through 0.3.13 were not published.

### Breaking

- Requires `potentia` 0.2.0 and, through it, `affectus` 0.2.0.
  `minerva::presentation` re-exports potentia's `Endpoint`, `Incidence`,
  `Path`, `PathError`, `QuivError` and `Vertex` and uses them in its
  signatures; these are now the potentia 0.2.0 types, so a crate that also
  depends on `potentia` or `affectus` 0.0.x directly must move to 0.2.0.

### Changed

- Depends on `issy` 0.2.0, without its default features.
- The `metis` spoiler and bisimulation types are re-exports of
  `issy::bisimulation`. `SpoilerBudget::for_sizes` returns `None` when the
  reply bound does not fit in `usize`, as on 16-bit targets.
- The package no longer includes the workspace documentation: the `docs/` tree
  (138 files in 0.3.1), `DOCS.adoc`, `scripts/` and `todos.typ` are gone. It
  includes `docs/journey/first-document.typ`, which the `day_one` test reads,
  and the Typst template it imports, `docs/lib/document.typ`.
- The README describes Minerva alone and links to the Issy repository.

### Fixed

- `Recension::collate` no longer panics when a removed move had broken a cycle
  of woven elements anchored on each other; it rebuilds the view instead.

## [0.3.1] - 2026-10-26

### Added

- Actual DotFun pure and in-place merge now have source-derived Result equality,
  canonical normal outputs and exact payload laws, including keep-left conflicts
  and stale-replay removal. A separate pinned capture recipe and 75 exact Lean
  guards enroll this boundary; generic Clone effects and native realization
  remain explicit premises, and generic DotMap correspondence remains separate.

- Shared occurrence admission now has source-derived soundness, completeness and
  polynomial charged-validation proofs, with representable sufficient funding.
  Actual generated selection and encoding preserve whole dependent prefixes,
  restriction and head transport, with exact refusal output and tag charges.
  The cumulative navigation model and 196 public declaration guards are enrolled;
  whole-selection completeness, native authority and machine costs remain separate.

- Actual retained occurrence prefixes now have exact descendant-count proofs at
  every saturated cut, including live prefixes before a dead tail. Original
  cursor histories, whole snapshots and release masks stay attached to the
  prefix; successful same-source local DAG weights provide mathematical suffix
  factors under explicit validity. No executable product, new runtime query,
  native ownership or resource-adequacy claim is added.

- Ordinary prepared commits now have a pinned typed source recipe and conditional
  proofs of exact Receipt/Store field assignment and endpoint payload-capacity
  custody. Retained buffers and allocation lifetimes stay attached to their actual
  fields. Native primitive/entry realization remains explicit; preparation,
  exceptional cleanup, transient/peak memory and compiled adequacy stay separate.

- Shared source menus preserve release-filtered multiplicities and exact products
  at every cut, including live prefixes before a dead tail. A separate checked
  local DAG weight builder retains its exact source borrow, caller buffer and
  refusal prefix, with explicit overflow and an independent structural account.
  Generated construction refines the original full and endpoint-filtered banks
  under explicit source validity; refusals preserve their committed prefixes.
  Scalar counts do not replace occurrence owners, native authority or run meters.

- Retained occurrence frames now support concrete head actions and checked
  composition between two fixed source presentations. Ordered cut transports
  retain actual captures, parents, aliases and releases; semantic ordinals follow
  their restriction-fiber order. These opt-in mathematical laws add no runtime index, codec,
  generated/native execution or machine-cost claim.

- Finite affine certificates check rational residual observations along recorded
  control paths, with explicit offsets and mode-specific dimensions. Separate
  evidence covers literal interface descent and returned refinements; mathematical
  controls distinguish these contracts. Inference, minimality and native runtime
  correspondence remain separate work.

- The pinned shared extraction pipeline publishes the complete bootstrap model
  with explicit active metadata. Guarded correspondence maps the original native
  Completion to the same completed packet's lawful snapshot; later admission,
  navigation and resource proofs remain separate.

- Typed substitution now carries retained occurrence references, parent views and
  actual selected plans through cut coordinates, preserving ordered observations
  and dependent packet data. Mathematical controls cover aliases and live cuts
  before dead tails; runtime/native owner integration remains separate.

- Shared occurrence source families have linearly bounded structural cell counts
  and exact binary token/cut cardinalities. Mathematical controls retain distinct
  plan/capture identities at equal snapshots and live prefixes with no complete
  descendant; these bounds do not measure serialized size or Rust execution.

- Valid shared sources now construct concrete supplied continuations with exact
  packet snapshots and site-key histories. Mathematical navigation covers address
  roundtrips, restriction and head transport at every cut; generated execution
  correspondence remains separate verification work.

- A standalone shared-source contract checker validates a supplied whole generated
  pair against explicit bootstrap, admission or navigation inventories. Source
  anchors and mutation controls check generated shape; adopted models, translator
  invocation and semantic correctness remain separate verification work.

- The proof-local shared-source runtime binds an admitted source to a borrowed
  native completion with the same concrete seed. Runs, restricted and
  transported views, and scratch recovery retain that original association.
  Twenty-three standalone tests cover the core, adapter and existing producer;
  generated correctness and mathematical resource bounds remain separate work.

- A proof-local shared-source runtime admits owned finite schemas and selects
  dependent packet paths with concrete continuation routing. Borrowed cut views,
  reversible head coordinates and reusable scratch retain committed prefixes;
  work counters and typed refusals are explicit. Eleven standalone core tests
  cover the source implementation. Generated correspondence and mathematical
  resource bounds remain separate work.

- A shared occurrence source foundation defines finite reusable schemas and
  coordinate routes, with explicit validity conditions for seeds, typed
  prefixes, nodes, plans and menus. It constructs existing lawful packet
  snapshots and scheduled programs and proves menu compatibility. Generated
  admission, selected execution and native return linkage remain separate work.

- A proof-local selected occurrence kernel reassociates three captured head
  branches in both directions, retaining original whole records and checking
  flat paths, capture indices and structural budgets. Its source-derived Lean
  correspondence covers cuts 0 and 1 of the existing supplied transport,
  including a first cut with no complete descendant. Later cuts and composed
  execution profiles remain separate work.

## [0.3.0] - 2026-10-04

### Added

- `CheckedProducer` adds opt-in protection of the local allocation frontier for
  owned, borrowed and shared clocks. Both receipt methods refuse unallocated
  self-coordinate claims before reading the source or changing knowledge.
  `try_produce` retains the payload on counter exhaustion; receipt errors use
  non-exhaustive `ProducerObserveError`. Construction requires a fresh allocation
  plane and exclusive station allocation. Remote-history truth, restart recovery,
  and the clock's finite physical horizon remain caller obligations.

- Issy's bounded scalar observations admit Boolean negation and all six U32
  comparisons through typed Python, Lean and HOL interpretation. Operator-free
  wire bytes retain schema 1; operator-bearing roots, helpers and claims select
  schema 2 independently of one-cell or two-cell layout. The remote-reading
  caller retains both returned results and the final cell.

- The companion `helly` crate checks agreement of borrowed assignment families
  without allocation. Its outcomes distinguish agreement, the first conflicting
  pair, and exhausted pair-inspection budget. Owned Lean mathematics and generated
  correspondence retain the lawful, stable equality and scoped-key premises.

- Intuit's `DenseSaturation::produce_cases` returns borrowed complete coverage
  or a reconstructible first counterassignment, retaining the exact claim and
  saturation receipt. A single work budget and preflight capacity checks govern
  the allocation-free search; refusals grant neither outcome.

- Titania generates and verifies bounded RFC 9162 inclusion proofs for
  zero-based leaf indices, with typed index, path-shape and root refusals.
  One-leaf trees use empty paths. Callers still authenticate the expected head;
  ledger schemas and Minerva runtime behavior are unchanged.

- Internal `kripke` module (excluded from the public Rust API): bounded
  breadth-first invariant checking over caller-defined labelled
  state models. Results distinguish complete exploration, a violation with its
  exact action/state trace, and incomplete exploration. State, edge, work, and
  retained-parent budgets are explicit; expanded and terminal counts certify
  which rows were read to their end marker. The interface supports `no_std`
  with `alloc`. The search is extracted through Charon and Aeneas, and
  `MinervaExtract.Kripke` proves at the generated code that, for instances
  whose calls answer and whose equality is sound, the search answers and its
  complete and violation verdicts are sound for the enumerated rows
  (claim `KRIPKE-BOUNDED-EXPLORER-GENERATED-MODEL`). See
  [the model contract](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/kripke.adoc#_model_contract) for the completeness obligation that
  stays with the caller.

- The Lean threshold abstraction preserves confluence from each exact
  seed for explicit Boolean threshold guards. Normalized cells, guard and
  fixedness correspondence, unit-path projection and lifting, and boundary
  amplification are proved, with 70 exact axiom guards. Quotient label evidence
  transfers confluence; least closure and production evaluator correspondence
  remain separate obligations. An independent finite audit checks the original
  unit semantics against the quotient.

- Indexed execution certificates connect generated caller evaluations to unit
  or whole-target action families. The causal gate advance caller now has a
  full-box encoding, synthesized dependency certificate, and a proof that one
  covering word of fixed inputs reaches the exact canonical least endpoint.
  A small min/max expression fragment derives raw envelopes. Marcellus gains
  a print-only helper for preparing new, schema-checked claim records, and
  proof hygiene enforces axiom guards throughout the extracted envelope bridge.

- Proof interfaces distinguish raw signed dependencies from dependencies
  of canonical unit updates, with an exact characterization of the behaviors
  certified by this normalization. A generated-code bridge certifies fixed-input
  version-vector merge under an explicit full-box representation contract, with
  separate unit and jump guarantees. Exhaustive small-box audits cover the
  additional accepted targets and the limits of operational certification.

- `metis::Influence`: a reflexive influence relation over at most
  `INFLUENCE_MAX_STATIONS` (64) stations as one `u64` row per reader, with
  `identity`, `complete`, `connect`, `reads`, `reach`, `compose`, `product`,
  `is_complete`, `horizon`, `masked`, and `word`. `horizon` returns the exact
  worst-case number of coverage rounds a declared sequence of influence
  graphs needs before anti-entropy agrees for every seed and every covering
  firing order inside the rounds, and is proved at the generated code to be
  that time for the generated `merge` (S826).

- `metis::Influence::post`, `union`, `union_all`, and `is_strongly_connected`:
  the one-round reach set of a set of stations, the static union of a declared
  set of influence graphs, and the strong-connectivity test. Strong
  connectivity of the union is exactly the condition under which some word
  over the set agrees, within `2 n - 2` rounds; strong connectivity of every
  member is exactly the condition under which every word agrees, within
  `n - 1`; the decisions are proved at the generated code against the
  semantic layer (S827).

- `metis::SignedEnvelope` and `metis::Refusal`: the declared envelope of
  signed dependencies of a door set over at most `ENVELOPE_MAX_STATIONS`
  (64) stations, one `u64` row per head for the raises a tail may cause and
  one for the lowerings, with `empty`, `allow_positive`, `allow_negative`,
  `positive`, `negative`, `union`, `inhibited`, `retaining`, `admits`,
  `refusal`, and `is_monotone`. `admits` decides the exact universal law
  under unit updates: every inflationary network whose raw signed arcs lie
  inside the envelope reaches its least fixed point from every seed on every
  fair schedule, for every choice of positive heights, exactly when no
  station that may retain its value may be lowered by another station;
  `refusal` names the pair and is the two-station carrier that forks;
  `is_monotone` is the stricter law of the jump discipline. Proved at the
  generated code against `MinervaOrder.SignedEnvelope` (S834).

- The causal-closure witness `ClosedCut`: a `Cut` proven to be a down-set of
  one shared history, with the closed constructor set `bottom`,
  `delivered_by`, `meet`, and `merge` (no floor, no restriction, no door
  from a bare `Cut` or vector). The premise "one shared history" is
  caller-declared at the lattice closures (S378).

- The public causal history `CausalHistory` with `HistoryBudget`,
  `HistoryError`, `HistoryWalk`, `WalkError`, and `ScheduleBudgetExhausted`:
  one validated history interval above a `ClosedCut` base, with typed
  construction refusals, a derived witnessed tip, frontier traversal,
  antichain layers, the exact schedule-count preflight, budgeted schedule
  enumeration, and the stamp-least normal form. Read-only and process-local:
  no persistence, no codec, and no semantic commutation claim (S378).

### Changed

- `ConstantBackoff::new` and `ExponentialBackoff::new` now take the same
  `Option<u32>` jitter limit with and without `rand`. No-default callers that
  passed `(seed, max)` use `new_seeded` to preserve their deterministic sequence
  across feature unification. Automatic jitter uses thread entropy with `rand`
  and a fixed LCG seed without it.

- **Breaking:** Issy's twelve generic Lean evaluator declarations now require
  decidable equality and decidable strict/non-strict word order; the generic HOL
  evaluators require `linorder`. All concrete callers use the same interpretation.
  Existing theorem statements and exact guards remain unchanged; two comparison
  refinements add `[propext]` guards. The owning Issy guide lists the declarations.

- **Breaking:** `DotSet::dots` returns the public borrowed `DotSetIter` type.
  Traversal remains lazy and allocation-free, with unchanged item order and
  size hints, including counter-ceiling cases.

- **Breaking:** `minerva::kripke` is now private. The bounded explorer remains
  available to crate-local fixtures and proof extraction, with unchanged
  search behavior, resource limits, and verdicts. There is no replacement
  public interface for arbitrary labelled state models.

- **Breaking, assurance tooling only:** Horatio's validated rewrite and bridge
  outputs now expose reports through accessors and lossless `into_parts`
  methods instead of public fields. Charon type-node, function, and statement
  identifiers are distinct non-forgeable types, and recognized producer
  census values are nonzero by type. Differential validation now requires
  distinct `ProductionLean` and `ProbeLean` wrappers. `ArtifactKind` and
  `Refusal` are non-exhaustive; `Refusal` implements `std::error::Error`.
  Horatio's CLI, admitted graphs, output bytes, file layout, and refusal
  behavior are unchanged.

- **Breaking, assurance tooling only:** the unpublished `historia` workspace
  member is replaced by `titania`. Canonicalization now requires explicit
  depth, node, and output limits; history-tree APIs distinguish digests, leaf
  hashes, sizes, heads, and bounded consistency proofs with typed refusals.
  Minerva's runtime API and wire formats are unchanged. A pinned Titania
  generated-model lane now covers its typed head, strict subproof generation,
  successful bounded-proof construction, generator range refusal, proof-import
  bound and refusals, and invalid-size verification refusal. It is not yet a
  governed Rust-source claim. Full verifier-loop, collision correspondence, and
  claim-ledger admission remain explicitly unclaimed.

- **Breaking:** Recorded epoch recovery now requires exact authenticated
  `RetainedMembership`, including one explicit historical bound for every
  inactive seat. `RetainedGroundClaim::try_new` consumes that value; legacy
  proofs require `LineageProofRecord::migrate_legacy_recorded`. Canonical
  recorded checkpoints move to v5, recorded seals to versions 4 through 6,
  and recorded lineage to v4. Ordinary decoding rejects legacy recorded v4;
  use `EpochLedgerSnapshot::from_recorded_v4_bytes`, or the narrowed quiescent
  v3 migration door, then atomically persist the returned v5 frame. Legacy
  seal and lineage versions retain crash-only semantics. See the archived
  [consumer guide migration table](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/consumer-guide.adoc#_migration_reference) for exact compatibility and refusal
  rules.

- Recorded-epoch commitments are role-typed. `Epochs::open_arrival` and
  `Endorsement::from_parts` now take `PredecessorRecordCommitment`; the related
  accessors return that copyable type instead of bare `[u8; 32]` references.
  `CandidateContentCommitment`, `CandidateReference`, and distinct
  content-bound confirmation and adoption report codecs add the PRD 0029 v2
  report siblings. Existing v1 report bytes are unchanged; checkpoint
  migration is described above.

- `RefoundMap::compose` is renamed to `compose_structural`, and
  `RefoundComposeError` to `RefoundStructuralComposeError`. The names now state
  the operation's authority-neutral contract: numerical abutment and exact
  chained translation establish no shared document, aggregate, schema, epoch,
  checkpoint, or authorization. This is a source-only break; composition
  behavior and refound-map v1 bytes are unchanged.

- `Extent::Dangling { start: bool, end: bool }` is replaced by
  `Extent::Dangling(DanglingEnds)`. Each non-empty end verdict carries a
  `DanglingCause`: `Malformed`, `LocusUnavailable`, or `Unplaced`. This is a
  source-only break; extent behavior, storage, and wire formats are unchanged.
  The new enums and `Extent` are non-exhaustive.

- Have-set v1 encoding is checked before allocation. `DotSet::to_bytes` is
  replaced by fallible `encode_v1`, which returns `HaveSetFrameV1`; borrow its
  canonical bytes with `as_bytes` or consume it with `into_bytes`.
  `DotSet::encoded_len`, `Cut::wire_len`, `Cut::encode_v1`, the cut-bearing
  lifecycle `to_bytes` and `encoded_len` methods, and the Rhapsody v2 and
  snapshot encoders and snapshot length preflight now return
  `HaveSetEncodeError`. Successful wire bytes are unchanged. See the archived
  [consumer guide migration table](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/consumer-guide.adoc#_migration_reference) for exact call-site changes.

- The recursive kind-closure store is renamed from `Node<K, V>` to
  `Spot<K, V>`. `NodeContent` is now `SpotContent`, and the map-component
  methods `children()` and `insert_child` are now `kids()` and `insert_kid`.
  This is a naming-only breaking change; storage and merge behavior are
  unchanged (S634).

- `Clock` construction now rejects targets whose `AtomicU128` implementation
  may lock, returning layered `ClockError`. `Lockable<Clock<_>>` and the
  `LockableClock` alias explicitly opt into the portable locking fallback.
  Existing stamping methods and `Clock` call-site spelling are unchanged.

- The test-only resume door `Ideal::above` takes a `ClosedCut` instead of a
  `Cut`, so an unclosed base is refused by the type. No public signature
  changed (S378).

### Fixed

- Clock statistics and skew bounds are documented in the time source's units;
  the historical `_ns` field names remain unchanged. Public mint and receive
  contracts now state the existing finite physical-horizon limit. At the ceiling,
  logical carry can repeat or regress stamps; a skew bound does not check headroom.

- Archive README relative links resolve to packaged documents. Companion and proof-lane
  instructions use the manifest's repository URL and explicit checkout locations.

- Archive tests include their lock-skeleton fixture. Repository-only assurance
  gates stay in the checkout, and consumer guidance now matches the Rust 1.98
  minimum.

- Compiler annotations preserve original attributes and body tokens, including
  macro-forwarded blocks and Isar literals, large legal bodies and named-return
  local scopes. Vav and Belle share signature
  admission. Identifier spelling limits apply before NFC normalization: 64 UTF-8
  bytes for declarations and 66 for postcondition references including `r#`.
  Existing Vav/term depth 32 and post depth 33 remain accepted. Isabelle proposition
  elaboration retains actual source positions and refuses internal markup.

- Ledger sentry, reconciliation and selected-candidate staging reject duplicate
  decoded JSON keys, non-integer numeric spellings and unsafe integers before
  constructing accepted values. Selected sealed ledgers are admitted before
  session or Git lock state. Invalid raw ledgers report `Incoherent`; valid
  schemas, review histories and checkpoints retain their existing behavior.

- Assurance tooling only: horatio's wrapper-module census admits the
  inherent-impl method shape Charon emits for `Released::new` again, so the
  Ideal stanza of the extraction lane runs; the tightened census had refused
  it and the synthetic fixture never carried that shape.

## [0.2.1] - not published

This version was prepared but never published. Its fix first shipped in 0.3.0.

### Fixed

- docs.rs builds use `doc_cfg`, which replaced the removed `doc_auto_cfg`
  nightly feature in Rust 1.92. The published API and feature annotations are
  unchanged (S350).

## [0.2.0] - 2026-07-29

### Added

- The `metis` decision layer: `VersionVector` (causal order and concurrency),
  `Ideal` (the gated delivery buffer, with `Causal`, `Fifo`, and `And`
  gates), `Producer` (the send half of causal broadcast), `Stability` (the
  roster-wide safe-to-forget cut, with the departure door), and `DotSet`
  (the exact have-set with floor, high water, holes, and difference reads).
- Causal stores: `Dotted`, `DotStore`, `DotFun`, `DotMap`, `Node`, and the
  `Rhapsody` sequence store with sided anchors, movement, marks (`Scholia`),
  and reorder testimony (`Metatheses`). `Composer` is the write facade.
- Witness types: `Cut`, `Received`, `Retired`, and branded restriction
  scopes (`Scope`, `Scoped`, `with_scope`). Over-claims do not compile;
  each `trust` constructor is the audited escape.
- The epoch lifecycle (`Epochs`): declaration, confirmation, adoption, seal,
  with the `EpochLedgerSnapshot` checkpoint, the `EpochGate` adoption door,
  bootstrap admission, and lineage recognizers.
- Recorded membership: `ArrivalRound`, `Admission`, `Endorsement`, and the
  arrival/departure charter. Version 2 membership frames ship dormant; a
  version 1 machine emits version 1 bytes until a joint registry decision
  activates the version 2 family.
- Canonical wire codecs with budgeted, canonical-form-validating decoders
  for the vector, have-set, rhapsody, snapshot, seal, endorsement, and
  lineage frames.
- `Kairos::to_bytes`/`from_bytes` (PRD 0002 frame), `Clock::observe` and
  `Clock::try_observe` (the HLC receive rules), `Clock::now_run` (the run
  mint), and `LocalClock` (the single-threaded realization).
- Features: `std` (the `chronos` OS time sources), `instrumentation`
  (bounded structural counts), `timing` (wall-time attribution).

### Changed

- `ClockError` (single-variant enum) is replaced by the `InvalidStationId`
  unit struct on all four clock constructors (S348).
- `Clock` and `LocalClock` carry their owned `TimeSource` as a type
  parameter; `DynClock` and `DynLocalClock` name the erased forms, and
  `Producer` accepts the sealed `ClockCarrier` capability (S291).
- `EpochShadow::bequeath` renamed to `consign`; `EpochBequest` to
  `EpochConsignment`; `EpochBequestError` to `EpochConsignmentError` (S266).
- `Rhapsody::locus` and `Recension::locus` return `Option<Locus>` by value
  (S199).
- `Producer::deliver` renamed to `Producer::observe`: it is receipt, not
  application delivery (S32c).
- `Ideal<T>` is now `Ideal<T, G: Gate>` with no default gate; spell
  `CausalIdeal<T>` or `FifoIdeal<T>`. `Event<T>` gained a defaulted
  dependency parameter and stays valid (S27b).
- `CausalBuffer<T>` renamed to `Ideal<T>`; its `antichain()` reader renamed
  to `frontier()` (S26).

### Removed

- `Producer::latest()`: the clock is the single high-water. An `observe`
  ticks the clock once, so assert stamp relations, not absolute logical
  values (S21).

## [0.1.0] - 2025-07-14

### Added

- The `kairos` module: the 128-bit `Kairos` stamp and the lock-free hybrid
  logical `Clock` over the `TimeSource` seam, with spin-count backoff
  strategies.
