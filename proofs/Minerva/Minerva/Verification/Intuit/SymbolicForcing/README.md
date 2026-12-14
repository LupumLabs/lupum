# Symbolic forcing correspondence

This family proves the total normal outcomes of the actual captured
`intuit_symbolic_check_extraction_root` and
`intuit_symbolic_query_extraction_root`. It reuses the native formula, candidate,
artifact, answer and limit carriers, the existing `Intuit.Formula.program`, and
the mathematical `Minerva.Intuit.SymbolicForcing.Artifact` account. It adds no
runtime operation or replacement checker.

`Contract.from_formula` follows an actual `Formula.new` return and derives the
formula provenance needed by `Contract.root`. For every such formula, arbitrary
candidate and allowance, the captured constructor returns normally with either
`Success` or an indexed `Failure`. Failures retain the first failing stage in
preparation, phase, neutral evidence, cutoff payloads and row equations. The
stage outcomes retain the prior successful scans, exact typed error and charged
position, including finite arithmetic overflow in a candidate that does not
win a predecessor minimum.

Success retains the exact formula, weights, demands, candidate and derived
modulus, delta, masks and cell dimensions. Shape facts discharge every bounded
table lookup. Decoders have total defaults, but explicit coordinate bounds and
table lengths make those defaults irrelevant to accepted entries. The checked
phase and neutral certificate, every row payload and every stored instruction
supply the existing mathematical `Artifact.Accepted`; these semantic facts are
proved from the actual loops.

`Contract.success_iff` characterizes actual constructor success by the independent
`Ready` predicate. Its domain is a valid nonempty native formula. `Ready` gives a
layout with `Prepared` presentation and arithmetic invariants, `Tables` shape
and association, exact retained inputs, input and cell admission, independent
`Checks`, and sufficient work. `Checks` states every phase endpoint, raw neutral
minima/parent/edge condition, cutoff payload and raw node equation. It also
requires every evaluated finite intermediate to fit, including nonwinning
predecessor candidates. It contains no actual checker-success premise.
Mathematical `Accepted` alone does not imply native acceptance: native
presentation, intermediate arithmetic and representable allowances still matter.

Successful work is exact. `Contract.work` sums the checked stage charges and
`Contract.work_eq_closed` proves the closed formula

```text
W = 2a + d + G + (n + 1)M(a + 1) + delta(d + 3)
    + n + 2nM delta + iM delta(delta + a)
```

Here `a` is atoms, `d` demands, `n` stored nodes, `M = 2^a`, and `i` counts all
stored implication nodes, including unused nodes. `G` sums the Euclidean steps
of the prefix-gcd scan, as defined by `gcdWork`; `delta` is the minimum demand
divided by their gcd. `Contract.ready_iff_closed` gives the same independent
acceptance characterization with `W` as the allowance bound. Nat work may exceed
the machine word, so these theorems do not promise a larger native allowance.

`Query.root` is total under the shape and presentation facts supplied by a
successful constructor, for arbitrary query coordinates, credit and limits.
It preserves the order of input limits, cells, node, mask, weight work, phase,
and the final work charge. `Query.success_iff` requires admitted inputs/cells,
bounded coordinates, an in-phase potential, and at least `a + 1` work.
A returned answer retains the exact artifact and coordinates, reports that exact
work, and equals the existing mathematical Boolean query.

`Contract.query_forces_iff` and `query_notForced_iff` relate an actual returned
answer to forcing in an existing weighted-observer execution. They retain the
existing `GlobalMenu` and `Uniform` hypotheses, exact source-present mask and
source-credit equations, and the admitted phase scope. False means nonforcing;
it does not establish intuitionistic negation. Existing accepted-artifact
forcing and refutation results apply with their existing assumptions.

The proof leaves have these responsibilities:

| Leaf | Responsibility |
| --- | --- |
| `Encoding` | Exact mask and inserted-bit correspondence |
| `Examples` | Encoding and representation edge controls |
| `Arithmetic` | Actual level, phase and cutoff arithmetic |
| `Gcd` | Actual Euclidean loop and exact charged steps |
| `ArithmeticExamples` | Zero, boundary, overflow and arithmetic controls |
| `Representation` | Shape, presentation, retained tables and semantic decoders |
| `Access` | Bounded flattening, lookup and retained getters |
| `Admission` | Ordered limits, lengths, weight validation and mask sizing |
| `Demands` | Positive ordered demand scan, prefix gcd and work |
| `Prepare` | Total preparation, ordered errors and derived layout facts |
| `Phase` | Charged mask weight, ordered endpoint scan and exact loop trace |
| `Neutral` | Total minima, parent and edge checks and least-attainable meaning |
| `NeutralExamples` | Root/scan ordering and candidate-overflow controls |
| `Predecessors` | Total neutral/acquisition minima with all-candidate fit |
| `Rows` | Payload and equation scans, independent success criteria and program decoding |
| `LoopExamples` | Actual loop work, empty-atom, shared/unused-node and overflow controls |
| `Query` | Total actual query, retained identity, exact work and lookup meaning |
| `Readiness` | Converse from independent preparation, phase and neutral conditions |
| `Contract` | Total constructor, independent success criterion, closed work and query semantics |
| `ContractExamples` | Actual singleton-four constructor/query chain, phase rejection and work refusal |

`Contract` is the family import for the public Intuit adapter. Controls remain
outside public aggregates. `module-guard-counts.tsv` inventories every leaf;
every explicit public declaration has an exact foundation-only axiom guard.
The literal dependency boundary reuses only the captured Intuit roots, existing
Aeneas scalar/loop proofs, finite arithmetic and the existing intuitionistic
semantics. DenseProduction's independent dependency boundary remains unchanged.

From `proofs/`, run:

```sh
lake build Minerva.Verification.Intuit.SymbolicForcing.Contract Minerva.Verification.Intuit.SymbolicForcing.ContractExamples
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva Intuit
```

The constructor controls retain the singleton-four fixture in
[`intuit/src/symbolic/tests.rs`](../../../../../../intuit/src/symbolic/tests.rs).
The theorems concern the pinned captured functions. Relating native Rust
execution, borrowed slice identity and ownership to those functions remains
conditional on translation and borrow adequacy. This family supplies no new
adequacy theorem, action authorization, dynamic menu, or readback completeness.
