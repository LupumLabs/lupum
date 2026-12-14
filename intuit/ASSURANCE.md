# Intuit: operations, costs and evidence

This is repository documentation for the `intuit` crate. It holds the material
that the crate README carried before the 0.2.0 release: the contract and cost
of each operation family, the reference example, and the theorems behind them.
The migration notes from the unpublished `minerva::intuition` module are in
[`CHANGELOG.md`](CHANGELOG.md).

## Evaluation

Here, in the README example, the atom is absent at the initial world but becomes true at an accessible
future, so neither the atom nor its intuitionistic negation is forced initially.
A complete supplied preorder establishes results relative to that model;
coverage of an external transition system requires separate evidence.

## Recorded observations and completions

`Rows` validates borrowed flat prefixes and constructs recorded reachability:

```rust
use intuit::{Limits, RowPrefix, Rows};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let prefixes = [
        RowPrefix { end: 2, exhausted: true },
        RowPrefix { end: 2, exhausted: false },
    ];
    let slots = [None, Some(1)];
    let limits = Limits { worlds: 2, atoms: 0, nodes: 0, cells: 4, work: 100 };
    let rows = Rows::new(&prefixes, &slots, limits)?;
    assert_eq!(rows.row(0), Some(slots.as_slice()));
    assert_eq!(rows.row(1), Some(&slots[2..]));
    assert_eq!(rows.required_cells()?, 4);
    let mut storage = [false; 4];
    let reachability = rows.reachability(&mut storage, limits)?;
    let presentation = reachability.with_valuation(0, &[], limits)?;
    assert_eq!(presentation.model().frame().accessible(0, 1), Some(true));
    assert!(reachability.closed_cone(0, limits)?.is_none());
    Ok(())
}
```

Disabled slots and duplicate targets retain their positions. Exhaustion flags
are caller declarations. `reachability` computes the exact reflexive-transitive
closure of recorded edges, retaining the source rows and borrowing the computed
matrix immutably. `with_valuation` constructs a `Presentation` retaining those
exact rows and a persistent valuation; its model accessor always uses that
reachability. Validation follows the `Model::new` resource contract. The frame
can also be passed directly to `Model::new` when row binding is unnecessary.
`required_cells` checks the square for overflow; each construction independently
applies its world, cell, and work limits. A resource refusal can leave a partial
matrix prefix but returns no frame. Excess storage is untouched; split it off
before construction if it must remain independently usable during the borrow.

`closed_cone` returns `Some(ClosedCone)` only when every reachable row declares
exhaustion, retaining the presentation and selected world. `None` means a
reachable row remains pending; resource refusal is a separate error. In this
example row 0 is exhausted, but its reachable row 1 is pending. An unrelated
pending row would not prevent closure. These declarations need separate
callback provenance before the witness can establish external model coverage.

Use `with_valuation` to retain the row/model relationship when checking a
proposed completion. Known worlds map injectively into the candidate; their
atomic values and observed immediate edges must survive. Closed observed rows
allow no additional immediate edges. Candidate exhaustion flags are irrelevant
to this check.

```rust
use intuit::{Claim, Completion, Formula, Limits, Node, RowPrefix, Rows, Truth};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits { worlds: 2, atoms: 1, nodes: 1, cells: 4, work: 100 };
    let observed_rows = Rows::new(
        &[RowPrefix { end: 0, exhausted: false }], &[], limits)?;
    let candidate_rows = Rows::new(
        &[RowPrefix { end: 1, exhausted: true }, RowPrefix { end: 1, exhausted: true }],
        &[Some(1)], limits)?;
    let mut observed_storage = [false];
    let mut candidate_storage = [false; 4];
    let observation = observed_rows.reachability(&mut observed_storage, limits)?
        .with_valuation(1, &[false], limits)?;
    let candidate = candidate_rows.reachability(&mut candidate_storage, limits)?
        .with_valuation(1, &[false, true], limits)?;
    let completion = Completion::new(observation, candidate, &[0], limits)?;
    let formula = Formula::new(1, &[Node::Atom(0)], limits)?;
    let subject = completion.query(formula, 0)?;
    let refutation = subject.refute(Claim::NegationForced, &mut [false; 2], limits)?
        .expect("delayed truth refutes stable negation");
    assert_eq!(refutation.judgement().truth(), Truth::Neither);
    assert_eq!(refutation.subject().world(), 0);
    Ok(())
}
```

`Claim::Forced`, `NotForced`, and `NegationForced` quantify over admissible
completions separately. `refute` returning `None` means this candidate satisfies
the claim; it establishes no universal answer. Resource refusal is distinct
from both outcomes. `Refutation` retains the observation, candidate, embedding,
formula, selected observed world, and actual evaluation. The embedding and
presentation tables remain immutably borrowed.

## Frontier questions

`Presentation::frontier_query` binds the observation, formula, and selected root.
Its `check` method validates one proposed source and complete Boolean profile.
The source must be reachable. Pending sources preserve all true atoms, including
unused ones. A source declaring exhaustion must be terminal with an entirely
closed future cone, and its profile must preserve both true and false atoms.

```rust
use intuit::{Claim, Completion, Formula, Limits, Node, RowPrefix, Rows};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits { worlds: 1, atoms: 1, nodes: 1, cells: 1, work: 10 };
    let rows = Rows::new(&[RowPrefix { end: 0, exhausted: false }], &[], limits)?;
    let mut closure = [false];
    let observation = rows.reachability(&mut closure, limits)?
        .with_valuation(1, &[false], limits)?;
    let formula = Formula::new(1, &[Node::Atom(0)], limits)?;
    let query = observation.frontier_query(formula, 0)?;
    assert_eq!(query.required_cells(), 1);
    let witness = query.check(0, &[true], &mut [false], limits)?
        .expect("the pending row admits delayed truth");
    assert_eq!(witness.values(), &[true]);
    assert_eq!(witness.work(), 3);
    let candidate_limits = Limits { worlds: 2, cells: 4, work: 100, ..limits };
    let layout = witness.layout()?;
    assert_eq!((layout.worlds(), layout.entries(), layout.work()), (2, 1, 6));
    let mut headers = [RowPrefix { end: 0, exhausted: false }; 2];
    let mut slots = [None];
    let mut values = [false; 2];
    let mut embedding = [0];
    let tables = witness.materialize(&mut headers, &mut slots, &mut values,
        &mut embedding, Limits { work: layout.work(), ..candidate_limits })?;
    let mut candidate_access = [false; 4];
    let candidate = tables.rows().reachability(&mut candidate_access, candidate_limits)?
        .with_valuation(1, tables.valuation(), candidate_limits)?;
    let completion = Completion::new(observation, candidate, tables.embedding(), candidate_limits)?;
    assert!(completion.query(formula, 0)?
        .refute(Claim::NegationForced, &mut [false; 2], candidate_limits)?.is_some());
    Ok(())
}
```

`FrontierWitness` establishes that an admissible completion fails to force the
formula's negation at the retained root. It retains the observation, formula,
root, source, profile, and charged work without borrowing scratch. Classical
truth is checked by the existing evaluator on a temporary singleton model; it
does not assert truth at the observed root. `None` means only that this proposal
is not a witness. It establishes no universal answer or search exhaustion.
The profile is a one-world valuation, so a wrong length uses
`Rejection::Shape { matrix: Matrix::Valuation, .. }`.

The checker admits retained observation tables and one scratch cell per formula
node before checking the profile. Each atom costs one work unit. If those values
are compatible, a source claiming exhaustion scans every observed world at one
unit each.
The singleton evaluator receives the remaining work budget. Successful work is
`atoms + (sealed ? worlds : 0) + 2 * nodes + implication_nodes`.
A classically false root needs one further classification unit. Incompatible
profiles and unreachable sources skip later phases. Scratch is written only
by evaluation, and excess storage is untouched on every outcome. A work refusal
may leave a partial prefix but returns no witness. Query construction retains
`Model::query`'s overflow contract; each execution applies its own limits.

`FrontierWitness::layout` computes exact output sizes and construction work.
`materialize` writes candidate tables into four caller-owned buffers and returns
an immutable `FrontierTables` retaining that witness. Pending sources add one
fresh sink and one edge from the source; sealed sources add neither. Known world
identities, atomic values, disabled slots, and duplicate targets survive.
Candidate headers are synthetically exhausted; observed exhaustion declarations
and their external provenance remain unchanged.

For `k` known worlds, `s` recorded slots, `a` atoms, and `e` equal to one for a
pending source or zero for a sealed source, the four output lengths are
`k + e`, `s + e`, `(k + e) * a`, and `k`. Work is their sum, one unit per written
cell. Layout refuses arithmetic overflow. Materialization checks dimensions,
then the four supplied lengths in argument order, then total work, before any
write. `MaterializationError` distinguishes resource refusal from a named short
buffer. Every error preserves all four buffers; success preserves excess storage.

The returned rows satisfy `Rows`' structural invariant. Accessibility, valuation,
completion admission, and refutation remain explicit operations with separate
limits and work budgets, as shown above. The construction count excludes prior
witness checking and later validation. Universal acceptance and external
exhaustion provenance remain separate boundaries; resource refusal establishes
no logical answer.

## CNF encoding and proof replay

`Formula::encode_cnf` writes a shared classical CNF into caller-owned storage.
Atom variables precede one output variable per stored node; the last clause
asserts the final node. Encoding grants no universal judgement.

```rust
use intuit::{Formula, Limits, Literal, Node};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let limits = Limits { worlds: 0, atoms: 1, nodes: 1, cells: 5, work: 10 };
    let formula = Formula::new(1, &[Node::Atom(0)], limits)?;
    let layout = formula.cnf_layout(limits)?;
    assert_eq!((layout.variables(), layout.clauses(), layout.literals()), (2, 3, 5));
    let mut ends = [0; 3];
    let mut literals = [Literal::Positive(0); 5];
    let cnf = formula.encode_cnf(&mut ends, &mut literals, limits)?;
    assert_eq!(cnf.ends(), &[2, 4, 5]);
    assert_eq!(cnf.work(), 10);
    assert_eq!(cnf.formula().nodes(), formula.nodes());
    Ok(())
}
```

`Cnf` borrows only the written prefixes. Exclusive clause ends strictly increase
to the literal count; clauses contain one to three literals, including retained
duplicate occurrences. Every variable is below `variables()`. All errors leave
both buffers unchanged; success preserves tails. `EncodingError` distinguishes
resource refusal from a named short buffer with exact required/available lengths.

Sizing admits one visit per node. Full encoding repeats that scan and charges
`2 * nodes + clauses + literals`, including the root assertion. Layout success
alone does not admit the larger encoding work. `cells` bounds variables, ends,
and literals separately; `worlds` is unused. Certificate replay and source
coverage must supply their own explicit budgets.

`Cnf::check_negation` constructs the exact query from its retained formula and
visits every observed source under one work allowance. `FrontierProofs` borrows
flat tables; each `FrontierProof` names a pending source and selects checked
step, literal, and hint ranges. Offsets and clause IDs are local to those slices.
Ranges may overlap, but admission and fresh replay are charged at every source.
Unreferenced cells are permitted; all table lengths are bounded before execution.

Universal success requires exactly the reachable pending sources in increasing
order, with no unused source entries, plus false direct evaluation at every sealed
terminal source. A classically true sealed source returns a retained witness early.
Scratch is caller-owned and omitted from both result types. Preflight failures
preserve all buffers; later failures may dirty active prefixes, while tails remain
unchanged. Failed attempts return no universal result or work receipt; callers can
conservatively debit their full granted allowance before retrying.

`Presentation::check_cover` admits a formula-independent representative map into a
borrowed `FrontierCover`. The map contains one cell per observed world: each
reachable pending source names a pending representative, and other worlds contain
`None`. Representatives map to themselves and preserve every original positive
atom required by the representative at the covered source. Later representatives
are permitted. Identity uses `Some(source)` at every pending source.

Admission allocates nothing, mutates no storage, and charges exactly
`worlds + pending_sources * atoms` on success. It retains the exact observation,
root, and immutable map, with typed `CoverRejection` and `CoverError` failures.
This separate admission allowance does not pay for future proof checking.
A cover grants no refutation or universal result. The current `check_negation`
operation still independently checks every pending source. Generated admission
proofs establish coverage, totality, exact work, and useful acceptance; composition
with actual generated RUP returns justifies transferring a checked refutation.


## Dense certificates

`FrontierQuery::dense_layout` admits an allocation-free `DenseLayout` retaining
that exact query. With `a` declared atoms, `h` explicit implication nodes, and
`r` non-exhausted row headers, its signature and case tables have `2^(a+h)` and
`2^(r*h)` slots. Unused atoms, repeated or unused implication nodes, and
unreachable pending worlds all count. Each table has its own `cells` bound;
zero coordinates still require one slot. One shared sizing allowance charges
`nodes + worlds + a + h + r*h` operations. Each doubling checks work, overflow,
then cells, stopping at the first refusal. Generated proofs establish exact
acceptance, retained subject, consumed work, and agreement with the semantic
finite-space cardinalities. Admission grants no certificate validity or logical
answer and reserves no work for a future checker.

`DenseLayout::signature` and `DenseLayout::assignment` select bounded raw words,
returning distinct `DenseSignature` and `DenseAssignment` handles that retain
the exact layout. Out-of-range words return `None`. Signature bits place every
atom first, then each explicit implication in DAG order. Assignment bits group
implications by pending world in stored row order.

`DenseSignature::atom` reads a positional atom in constant time. Both handles'
`implication` methods take raw node positions; assignments also take a raw world
position. After checking per-call input limits, an absent coordinate returns
`Ok(None)` without scanning. Valid coordinates scan preceding storage, charging
exactly `node` work for a signature and `world + node` from one allowance for an
assignment. False bits return `Ok(Some(false))`; exhausted work is a refusal.
The generated proofs identify these reads with the semantic finite numbering.
No buffers are allocated or modified. Raw words may be unrealizable; formula
reconstruction and certificate validation remain separate operations.

`DenseSignature::decode` reconstructs the complete DAG in caller-owned Boolean
scratch. Constants, atoms, conjunctions, and disjunctions use the existing DAG
order; each explicit implication reads its independent signature bit. Success
returns `DenseValues`, retaining the exact signature and an immutable prefix
with one value per node. Unused atomic coordinates remain in the signature.
Decoding charges exactly one work unit per node, including unused or repeated
nodes. Input and storage refusals preserve all scratch; work exhaustion changes
only the completed prefix and returns no view. Excess scratch stays untouched.
The generated proofs establish exact acceptance, work, writes, and agreement
with arbitrary semantic signatures. Decoding establishes no local laws,
realizability, exclusion, or certificate validity.

The proofs also characterize full signature inclusion as bitwise containment
of the selected words, including unused atoms and every explicit implication.
This connects actual selected handles and successful decoder views without a
local-law premise. Numeric word order is insufficient, and containment does not
preserve target local validity. A runtime comparison API remains separate.

Successful decoder values also characterize local validity at every explicit
implication. Witnesses combine full word containment with a true antecedent and
false consequent in the target values, using one common layout. Witnesses alone
establish neither target local validity nor a false source implication bit;
logical exclusion checking retains those separate conditions.

`DenseValues::validate_local` checks local implication laws without allocation
or mutation. `Some(DenseLocalValues)` retains the complete decoded view and
signature; `None` identifies the first violated law. Input limits precede the
scan, and each raw node costs one work unit before inspection. A work refusal
provides no verdict. Success visits all nodes and reports exactly that count
through `work()`, excluding decoding. Early rejection can use less work. The
receipt establishes local validity, with realizability and logical exclusion
checking remaining separate obligations.

`DenseAssignment::reconstruct` computes the observed formula rows for an
arbitrary pending-world assignment. Pending implications use their assigned
bits. Exhausted implications check every observed future for both known
counterexamples and false reachable pending bits. Atoms retain the observation's
valuation; constants and Boolean connectives use earlier DAG operands.
`DenseRows` retains the exact assignment and borrows the complete node-major
`nodes * worlds` scratch prefix. Its bounds-checked `value(world, node)` getter
includes unused nodes and unreachable worlds. These rows establish no local
law, realizability, or root conclusion.

Reconstruction checks input and table-cell limits before storage and work.
One owned allowance charges each node, each world-cell, and every future visit
for each exhausted implication, including after a counterexample. Successful
work is exactly `nodes + nodes * worlds + implications * exhausted * worlds`.
Short storage leaves scratch unchanged. Work refusal can leave a completed cell
prefix and returns no view; excess scratch is always untouched. Successful work
is available through `DenseRows::work`.

`DenseRows::profile` encodes one observed world as a `DenseSignature` in the
retained layout. Every declared atom, including unused vocabulary, precedes
every explicit implication in stored DAG order. Repeated implications retain
distinct coordinates. Decoding the signature recovers every reconstructed node
at that world, even for nonlocal assignments. The signature grants no
realizability or root conclusion.

Input and retained row-table cell limits precede world selection. An absent
world returns `None` without work; an in-range world costs exactly `atoms + nodes`.
Work refusal returns no partial signature. Profiling allocates nothing and leaves
scratch untouched. The returned signature retains the layout and encoded word,
so it remains usable after reconstruction scratch is reused.

`DenseLayout::certificate` admits complete borrowed exclusion and reason tables.
Positions supply dense keys: exactly `2^(a+h)` exclusions and `2^(r*h)` reasons.
Every present `DenseExclusion` must name a raw explicit implication and a positive
machine rank; gaps and maximal ranks are permitted. `DenseReason` contains
conclusion, invalid-local, nonpersistent, and excluded candidates, with all world
fields checked against the complete observation. `DenseCertificate` retains the
exact layout and immutable tables. `None` supplies no realization evidence.

Input and per-table cell limits precede exact length checks. A single work
allowance charges one unit before each exclusion and then each reason, including
`None` and conclusion rows. Success records exactly the combined table length.
`DenseError` separates typed `DenseRejection` diagnostics from execution refusals.
Generated proofs establish total admission, exact acceptance and work, and a
semantic certificate preserving every row's tag, rank, and coordinates. These
are structural guarantees; logical exclusion and case checking remain separate.

`DenseCertificate::validate_exclusions` checks the ranked exclusion laws in
caller-owned decode scratch. A local source must have a false reason bit, and
every containing local witness must name a strictly lower-rank record. Nonlocal
sources and targets supply no such obligation. `Some(DenseExclusions)` retains
the exact certificate; `None` rejects its proposed exclusion laws. Missing
records supply no realization evidence, and case reasons remain unchecked.

Input and exclusion-table cell limits precede scanning. One owned budget charges
each source slot, candidate target, decoded node, and local-law node before
inspection or writing. Missing source records and noncontaining targets need no
decode. Each reached decode checks storage before writing; a table with no
records needs no scratch. Refusal returns no verdict and can leave a partial
decoded prefix. Excess scratch stays untouched. The receipt's `work()` reports
the complete successful scan cost, excluding structural admission.

The generated proofs establish totality, sound acceptance and rejection, and
equivalence to the semantic checker with sufficient resources. For `S = 2^(a+h)`
and `N` DAG nodes, `S * (1 + 2N + S * (1 + 2N))` is a sufficient work bound;
early rejection and skipped decoding can cost less. Actual constructor returns
supply the table representation, and validated exclusions cannot exclude any
profile realized in a Kripke model.

`DenseExclusions::validate_cases` validates every numbered assignment before
returning `Some(DenseConclusion)`. `DenseClaim` contains only `Forced` and
`NotForced`; nonforcing does not assert intuitionistic negation. The receipt
retains the exact exclusions receipt and requested claim without borrowing
scratch. `None` rejects the proposed reasons and grants no opposite claim.

Each reason checks the retained query's root value, a nonlocal world profile,
nonpersistence across an immediate recorded edge, or a local profile with a
present exclusion record. Both nonpersistence profiles come from one assignment;
reflexive/transitive accessibility cannot replace the required recorded edge.
Exclusion absence provides no realization evidence.

Input limits precede exclusion, reason and reconstructed-table cell bounds.
Both scratch capacities are checked before writes: `nodes * worlds` reconstruction
cells first, then `nodes` decode cells, even for conclusion-only tables. One owned
allowance charges each case, reconstruction, profile, decode, local-law and visited
row slot. Work refusal can alter active prefixes but preserves both excess tails.
The receipt reports only this case-validation call's work; admission and exclusion
checking have separate costs.

The generated proofs establish all four reasons, exhaustive coverage, refusal
order, tail preservation, sufficient-work acceptance, and universal soundness
through the actual constructor chain. With `K` assignments, `E` recorded slots,
`A` atoms, `N` nodes, and reconstruction cost `R`, a sufficient case-check allowance
is `K * (1 + R + max(A + 3N, E + 2(A + N)))`. Early rejection can cost less.
The API is additive. Certificate production remains external to this checker.

## Proof lane

The limit discriminator is named `LimitKind` rather than `Resource` so that the
pinned generated Intuit and Kripke types can coexist in one Lean proof
environment. The Lean proofs share Issy's proof workspace. The `Intuit` extraction lane
connects validated inputs, queries, evaluation, candidate validation, and
refutation to `MinervaOrder.Intuitionistic*`. Generated constructor proofs
establish totality, exact acceptance and work, recorded reachability, and storage
preservation. Successful candidate validation supplies finite admissibility:
an injective embedding preserving known atoms and immediate edges, with exact
closed observed rows. `Refutation.sound_of_construction` composes that validation
with query binding and refutation for the retained subject. Translation adequacy
and Rust ownership remain assumptions; snapshot capture and external callback
and exhaustion evidence remain separate. The frontier theorem now
characterizes universal negation over these generated tables and gives a
`known + 1` semantic countercompletion bound for its failure. The frontier witness checker reuses singleton evaluation and retains the exact
subject. Candidate materialization now has generated output and admission proofs.
The bounded CNF encoder has generated arithmetic, admission, exact-output,
storage-preservation, assignment-extension, and SAT-projection proofs. Its
returned base agrees with the exact frontier query and source assumptions.
Semantic hinted-RUP replay now composes with that returned base to prove universal
negation from complete frontier obligations. `Cnf::rup_proof` now admits borrowed
certificate tables, and `RupProof::check` returns an exact contextual
refutation using caller-owned assignment and trail buffers. Generated public-return
proofs cover soundness, strict replay conformance, failure frames, and acceptance
with independently bounded work and storage. A constructed `Bottom` example
establishes reachable public success from arbitrary stale scratch. The coordinator
proofs cover the actual ordered source traversal and public return: a universal
judgement has complete source coverage, while a sealed witness refutes the same
retained question. Both results have bounded work and preserve scratch tails;
preflight refusal preserves all scratch. Independent evidence and capacity
conditions, with a conservative `worlds * per_source_allowance` reserve, establish
whole-query acceptance from arbitrary scratch. A constructed pending `Bottom`
example proves an actual public universal result. Representative-cover proofs now
permit a refuted source to discharge other sources with stronger positive
assumptions, provided checked coverage includes every pending source and all
sealed obligations remain. The finite reference checker and generated RUP return
bridge do not yet change Rust traversal. Strict hint sequences need not replay
under stronger assumptions; the checked refutation's meaning transfers. The
[implementation boundary](src/mod.adoc)
and [proof boundary](../proofs/MinervaExtract/Intuit/mod.adoc)
describe the guarantees and verification commands.

Run `cargo test --locked -p intuit` from the workspace root. The tests include
generated finite preorders, persistent valuations, and formula graphs checked
against an independent recursive forcing evaluator. The proof lane additionally
checks constructor acceptance, evaluation, exact work, and scratch preservation
under its documented translation and ownership assumptions.

## Dense reference

Run the [reference example](examples/dense_reference.rs) from the workspace root:

```sh
cargo run --locked -p intuit --example dense_reference
```

The caller owns every input and output array. The observation has one pending
world, no recorded edges and no atoms; the DAG is `[Top, Imp(0, 0)]`, with root
`Top -> Top`. Finite per-call limits admit one world, zero atoms, two nodes,
eight cells per bounded table and 256 work units. Sizing gives two signatures
and two assignments. The actual `saturate` return records 37 work units and
retains the subject and exclusion table while its decode scratch is reused.

The example checks three observable continuations of that same receipt:

- Short reason storage with zero work refuses `Storage { required: 2,
  available: 1 }` before any write. All three buffers remain unchanged.
- A `Forced` request with work 16 refuses `Budget(Work)`, leaving a dirty active
  reason prefix and preserving every excess tail. Retrying the same buffers
  with work 17 returns actual `Covered` evidence. Its returned exclusions,
  reasons and claim are passed to `certificate`, `validate_exclusions` and
  `validate_cases`; the latter returns `Some(DenseConclusion)` for `Forced`
  and reports 16 case-check work units. Each check has its own allowance.
- A separate `NotForced` request returns actual `Counterassignment` index 1
  at work 17. Its reason and scratch buffers can immediately be overwritten.
  Reconstructing that returned assignment gives a true root row. This inspects
  a candidate assignment; it does not materialize or validate a completion.
  The generated producer proof derives existence of a finite compatible
  countercompletion from actual checked construction and saturation. That
  existential result supplies no native completion object or execution authority.
  `NotForced` does not mean forcing intuitionistic negation.

Coverage and the rechecked conclusion retain immutable exclusion and reason
borrows, together with the exact observation, formula and selected world. They
retain neither reconstruction nor decode scratch. A counterassignment retains
the saturation and assignment, borrowing none of the three production buffers;
a reconstructed row view borrows its initialized reconstruction prefix. When a
receipt is still used, its borrowed backing arrays cannot be overwritten.
The example inspects the reason tail after the last dependent receipt use;
callers needing independent tail access can split that storage before the call.
Resource refusal returns no outcome, but leaves the earlier saturation receipt
available for retry. These receipts establish no external execution occurrence
or authority, and exhaustion flags remain caller declarations.

| Public operation | Supporting theorem or executable evidence | Remaining boundary |
| --- | --- | --- |
| `saturate` | [`Intuit.Dense.Saturation.produce_ready`](../proofs/MinervaExtract/Intuit/Dense/SaturationProduce.lean#L34) and [`returned_table`](../proofs/MinervaExtract/Intuit/Dense/SaturationCases.lean#L27) relate the generated return to a settled, complete exclusion table. | Saturation alone establishes no selected-root claim. |
| `produce_cases` | [`DenseProduction.constructed`](../proofs/Minerva/Minerva/Verification/Intuit/DenseProduction/Contract.lean#L390) composes the actual generated query, layout and saturation returns into total case production. `Covered` supplies complete valid reasons and the universal claim; `Counterassignment` supplies the first uncovered index, exact reconstructed rows and a finite compatible completion refuting the selected claim. [`produce_accept_iff`](../proofs/Minerva/Minerva/Verification/Intuit/DenseProduction/Contract.lean#L106) and [`produce_retry`](../proofs/Minerva/Minerva/Verification/Intuit/DenseProduction/Contract.lean#L160) give exact shared work admission, buffer frames and same-buffer recovery. The example and [dense production tests](src/dense/tests/production.rs) exercise the native flow. | Valid presentation/formula and actual saturated construction are premises. A semantic countercompletion is existential; the candidate handle allocates no completion. Nat work bounds need an independently representable machine allowance. |
| `certificate -> validate_exclusions -> validate_cases` | [`Intuit.Dense.Cases.constructed`](../proofs/MinervaExtract/Intuit/Dense/CaseConclusion.lean#L62) composes the actual successful generated constructor chain into a claim over every admissible completion of the retained subject. | Valid supplied presentations and formulas are premises; this example rechecks actual returned coverage rather than assuming producer correctness. |
| `DenseAssignment::reconstruct` | [`Intuit.Dense.Reconstruct.constructed`](../proofs/MinervaExtract/Intuit/Dense/ReconstructAccess.lean#L107) identifies the generated returned rows; the example checks the native returned assignment's root. | Row reconstruction alone supplies no realizability or concrete completion receipt. |

The Lean results describe the pinned generated functions. Their application to
Rust remains conditional on translation adequacy and Rust ownership; native tests
do not prove those assumptions. The reference issues no broader runtime or
external-model claim.

## Static classification transport

`Judgement::check_transport(target, world, mapping, limits)` validates a pointed
map between two admitted immutable models. It compares every positional atom,
preserves source accessibility and checks a source lift for every target future
from every source world, including worlds outside the selected root cone.
Noninjective maps are allowed. Matching vocabulary sizes keeps positional names;
external interpretations still require caller contact.

`TransportedClassification` retains the exact historical judgement and its paid
evaluation work, the target query returned by `Model::query` using the same formula,
and the borrowed complete map. Its `work()` reports only this transport call.
No target evaluation scratch is required. Range and source visits cost one unit;
each source scans all atoms, source order partners and target positions. Each
target position also scans every source lift candidate, even after a match or
when it is not a future. Success costs
`s + s * (1 + a + s + t * (1 + s))` for source worlds `s`, target worlds `t` and
atoms `a`. Rejection and resource refusal yield no classification or work receipt.

This is a fixed-model classification, preserving `Neither` separately from
intuitionistic negation. It grants no renewed owner evidence or execution
permission. A changed model needs another admitted map. The Intuitif crate's
[`classification_transport` example](../intuitif/examples/classification_transport.rs)
uses an actual selected Disabled observation, retains its history and receipt,
transports a three-world classification into a two-world model, and rejects the
saved full record as stale despite equal valuation and reachability.

## Boundary formula

`FrontierQuery::boundary_formula` writes the universal-forcing question over an
observation as one classical formula: one atom per pending world and explicit
implication. Its root is true exactly at the boundary assignments with the wrong
root value and no admitted defect. `DenseSaturation::boundary_formula` and
`DenseExclusions::boundary_formula` add excluded profiles from their tables.
`BoundaryFormula::certify` encodes the formula, replays a hinted refutation, and
returns a receipt for the claim. The dense case table is not needed, and the
plain path imposes no dense assignment-count or signature-count admission.

The [owning correspondence family](../proofs/Minerva/Minerva/Verification/Intuit/BoundaryFormula/README.md)
proves all nine captured boundary roots. Its composition assumes a valid
presentation, a nonempty valid formula DAG and successful upstream query and
source returns. These supply the premises for total subsequent writer and
certifier outcomes. The written storage
prefix decodes to the exact boundary circuit, including shared and unused DAG
nodes, every physical implication, disabled edge pairs and present source slots
in physical order. Successful writes retain the subject, selected claim, atom
count, present record count, node count and reported layout work; storage length
and every excess cell survive. Refusals follow layout admission, output capacity,
then reported work allowance and preserve the entire incoming storage.
`writerWork` is the native formula-writing work threshold, not a count of executed scans.
It includes `worlds * atoms` even when plain writing skips the member scan.

Certification has total outcomes for arbitrary supplied proof, assumptions,
scratch contents and limits. Success requires all supplied assumptions to be
false, reports the exact assumption scan plus CNF encoding plus RUP admission
and replay work, and proves the selected claim in every compatible completion.
Failure retains the earlier successful stages, traces and next typed error;
scratch lengths and excess tails survive all outcomes. Actual source returns
supply representable signature coordinates and sound exclusions; completeness
of the exclusion table is not required by this composition. The formula and
conclusion retain the record count, not the source table. `NotForced` means
nonforcing, not intuitionistic negation. These theorems concern the pinned
generated functions; translation and native Rust borrow adequacy remain separate
premises.

## Symbolic certificates

`Formula::check_symbolic` admits borrowed evidence for a weighted atom-acquisition
model with a nonempty, strictly increasing menu of positive original demands.
Positive weights follow the formula's complete positional atom vocabulary.
The checker derives the menu gcd `Q` and the least normalized demand `delta`;
the caller supplies a nonempty phase interval, neutral minima with attaining
parents, and exact cutoff rows. It checks every stored node, including nodes
unused by the final root. The cutoff table has
`nodes * 2^atoms * delta` cells; minima and parent tables each have `delta`
entries. An empty vocabulary has one mask and still requires a nonempty menu.

The immutable `SymbolicArtifact` retains the exact formula, weights, original
menu, phase and evidence. `query(node, mask, credit, limits)` selects any stored
node and preserves that subject in its `SymbolicAnswer`. Potential phase
`(credit + mask_weight) % Q` is calculated without forming an overflowing sum.
A phase miss is rejection, rather than a false answer. `is_forced() == false`
means `NotForced` only; query a stored negation node to ask about negation.

One constructor allowance pays every input-dependent scan, including GCD and
all-node row checking. A successful query has a separate allowance and costs
`atoms + 1`; each returned `work()` reports only its own call. The API allocates
nothing and mutates no input. `SymbolicError` separates rejection from resource
refusal. Words, masks, dimensions and finite arithmetic must fit `usize` and the
specified limits. Finite `usize::MAX` remains distinct from infinity; exact
finite overflow refuses even in a candidate that would not win a minimum.
Zero normalized acquisition costs are retained. These limits do not bound
aggregate input bytes, wall-clock time or caller allocation.

`proofs/MinervaExtract/extract-intuit.sh` selects the nineteen symbolic
extraction roots, `intuit_symbolic_*_extraction_root`, together with the other
Intuit roots. It runs Charon with `--error-on-warnings` and Aeneas with
`-warnings-as-errors`, and writes unpatched generated `Types.lean` and
`Funs.lean`; without `--write` it compares them byte for byte with
`proofs/MinervaExtract/Intuit/Types.lean` and `Funs.lean`. Run it from a
checkout as `AENEAS_ROOT=<pinned Aeneas checkout> proofs/MinervaExtract/extract-intuit.sh`. Native regressions include an independent
finite execution oracle and immutable-handle controls. The
[owning correspondence family](../proofs/Minerva/Minerva/Verification/Intuit/SymbolicForcing/README.md)
proves total captured constructor outcomes for valid nonempty formulas and total
query outcomes under the constructor's shape and presentation facts. Construction
succeeds exactly when the independent `Ready` predicate holds, including every
evaluated finite intermediate fitting `usize`, even for candidates that do not
win a minimum. Success retains the original menu and phase, proves exact shared
work, and yields mathematical `Accepted`. Successful query answers retain the
artifact and coordinates and cost `atoms + 1`. They agree with forcing or
nonforcing under the execution's `GlobalMenu` and `Uniform` laws and matching
source membership and credit within the retained phase. Native translation and
Rust borrow adequacy remain separate premises. The API supplies no certificate
producer, serialization format, all-phase answer, execution authority or evidence
connecting positional atoms to an external system.
