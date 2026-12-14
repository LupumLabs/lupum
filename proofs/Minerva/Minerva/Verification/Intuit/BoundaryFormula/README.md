# Native boundary formula correspondence

This family derives the exact compiled circuit and certification meaning from
actual captured boundary writes. It reuses the native subject, formula, layout,
source receipt, proof, conclusion, limit and buffer carriers. It adds no runtime
operation or replacement writer.

`Contract.constructed_plain`, `constructed_saturated` and `constructed_validated`
require a valid presentation, a valid nonempty DAG and a successful actual
frontier-query construction. The source paths also require successful actual
dense layout and saturation, or actual dense layout, certificate admission and
exclusion validation. Those returns supply the subject validity, represented
source table and sound exclusions used by the full native writer and certifier.
Writer and certifier outcomes are total after these premises; only successful
certification yields the selected claim.
There is no assumed whole-writer result, circuit agreement or source-table
completeness premise.

`Writer.plain` and `formula_some` give total normal outcomes for valid native
subjects. The source-bearing writer requires representable signature coordinates
and the exact physical source indices. Actual source constructors discharge
those requirements. The plain path needs neither a dense assignment count nor
signature-count admission. `Ready` characterizes success independently: ordered
layout admission, output capacity, then the reported layout work allowance.
`Refused` preserves that order and every refused formula write preserves the
entire incoming storage.

`Written` retains the exact subject, selected claim, atoms, present record count,
node count and reported work. Its formula is the actual written storage prefix;
its decoded nodes are exactly the existing boundary circuit. All physical DAG
nodes contribute, including shared or unused implications. Present exclusion
slots compile in physical order. The generated members, reconstruction,
nonlocal defects, edge defects and final selector are proved through their
actual loops and updates. Storage lengths and every cell beyond the written
prefix survive. The boundary formula and conclusion retain the record count;
neither retains the source exclusion table.

`writerWork` is the exact native layout value and formula-writing work threshold.
It is not a count of executed writer scans: native layout includes `worlds * atoms` even
when the plain path skips the member scan. Layout admission itself charges only
its sizing scans; formula writing checks the larger reported allowance after
capacity. These existing thresholds are preserved.

`Certify.root` gives total outcomes for the actual formula returned by the writer,
for arbitrary proof, assumption slice, scratch contents and limits. Failures
retain the successful earlier stages, actual assumption/CNF/RUP traces and next
typed error. Scratch lengths and excess tails survive all outcomes. Success
retains the subject, claim and record count, requires every supplied assumption
to be false, reports exact assumption scan plus CNF encoding plus RUP admission
and replay work, and derives unsatisfiability of the actual asserted CNF.

`Contract.plain_returned`, `saturated_returned` and `validated_returned` compose
actual public writer and certifier returns. They expose the retained native
identities and prove the selected claim in every compatible completion.
`Semantics.native_unsatisfiable` transfers the native CNF result through the
writer-derived circuit equality to the existing boundary acceptance theorem.
Saturation is used for sound exclusions; its completeness theorem is not needed
by this composition. `NotForced` means nonforcing, not intuitionistic negation.

The nine captured boundary roots map to these public contracts:

| Captured root | Contract |
| --- | --- |
| `intuit_boundary_layout_extraction_root` | `Writer.plain_layout` |
| `intuit_boundary_formula_extraction_root` | `Writer.plain`, `Contract.constructed_plain`, `Contract.plain_returned` |
| `intuit_boundary_settled_layout_extraction_root` | `Writer.settled_layout` |
| `intuit_boundary_settled_formula_extraction_root` | `Writer.settled`, `Contract.constructed_saturated`, `Contract.saturated_returned` |
| `intuit_boundary_validated_formula_extraction_root` | `Writer.validated`, `Contract.constructed_validated`, `Contract.validated_returned` |
| `intuit_boundary_certify_extraction_root` | `Certify.root`, `Certify.returned`, `Certify.successful_work` |
| `intuit_boundary_formula_nodes_extraction_root` | `Writer.formula_getters` returns the retained whole native formula |
| `intuit_boundary_formula_layout_extraction_root` | `Writer.formula_getters` |
| `intuit_boundary_conclusion_claim_extraction_root` | `Writer.conclusion_claim` |

The proof leaves have these responsibilities:

| Leaf | Responsibility |
| --- | --- |
| `Representation` | Native decoders, physical source indices, exact metadata and `Written` |
| `Counts` | Actual charged implication, pending-world and present-record scans |
| `Dimensions` | All native checked arithmetic intermediates and exact region geometry |
| `Admission` | Independent ordered sizing failures, exact layout and acceptance |
| `Buffer` | Actual update, contiguous region and preserved-tail invariants |
| `Coordinates` | Physical DAG/implication positions and semantic circuit coordinates |
| `Geometry` | Exact captured dimension fields and region bounds |
| `Reconstruction` | Actual nested node/world/closed-implication reconstruction writes |
| `Defects` | Actual nonlocal, enabled or disabled edge, and final-selector writes |
| `Members` | Actual observed-atom mask, sparse physical slots and exclusion member writes |
| `Writer` | Total plain and source-bearing writes, ordered refusals, acceptance and exact getters |
| `Certify` | Total assumption, CNF, proof admission and RUP replay pipeline |
| `Semantics` | Native DAG/CNF and exact boundary-circuit semantic transfer |
| `Sources` | Actual represented admission, ordered profile compilation and sound source returns |
| `Contract` | Actual constructor/source-to-writer-to-certifier universal selected claims |
| `CertifyExamples` | Assumption priority, CNF/proof failures, successful replay and scratch controls |
| `WriterExamples` | Both claims, shared/unused implications, disabled edges, exact metadata/prefix/tails, ordered refusals, wide plain acceptance and actual saturation-to-writer success |

`Contract` is the family import for the public Intuit adapter. Examples remain
outside public aggregates. Imports name specific family leaves and existing
`Intuit.Dense`, CNF, RUP, memory and finite intuitionistic proofs. Their captured
edge cone ends in `Intuit.Types`, `Intuit.Funs` and the existing Aeneas scalar and
loop definitions. This boundary imports no SymbolicForcing, research, policy or
other verification family. `module-guard-counts.tsv` records every leaf and its
exact foundation-only public declaration guards.

From `proofs/`, run:

```sh
lake build Minerva.Verification.Intuit.BoundaryFormula.Contract Minerva.Verification.Intuit.BoundaryFormula.CertifyExamples Minerva.Verification.Intuit.BoundaryFormula.WriterExamples
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva Intuit
```

The [boundary implementation](../../../../../../intuit/src/dense/boundary.rs)
remains unchanged. The theorems concern the pinned generated functions. Relating those normal
returns, borrowed slice identity and storage frames to native Rust execution
and ownership remains conditional on translation and borrow adequacy. This
family proves no new translation theorem or native ownership theorem.
