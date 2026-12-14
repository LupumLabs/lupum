# Helly

`helly` begins with bounded agreement certificates for immutable partial
assignments. It is `no_std`, allocation-free, and has no runtime dependencies.

A binding constrains a key to one value. A family agrees when equal keys always
have equal values. Its union then supplies a joint partial assignment. Equivalently,
the sets of assignments extending these constraints have the **2-Helly property**:
pairwise intersections suffice for a common extension. This is a proved property
of this constraint family, not an assumption about arbitrary sets or graphs.

```rust
use helly::{Binding, Outcome, check};

let bindings = [Binding::new(7u64, 20u64), Binding::new(7, 20)];
let report = check(&bindings, 1);
match report.outcome {
    Outcome::Agreement(evidence) => assert_eq!(evidence.bindings().len(), 2),
    Outcome::Conflict(conflict) => panic!("conflict at {:?}", conflict.positions()),
    Outcome::Exhausted => panic!("more pair inspections required"),
}
assert_eq!(report.remaining, 0);
```

The checker visits unordered position pairs in lexicographic order. One allowance
unit is spent before each pair, including a conflicting pair. Exhaustion is
inconclusive. Empty and singleton inputs succeed at zero cost. The scan requires
at most `n(n-1)/2` inspections and constant auxiliary space. Equality itself must
terminate; its cost is outside the inspection budget. No quadratic product is
computed in machine arithmetic.

Certificates borrow their exact subject and cannot be constructed directly.
They rely on lawful, stable `Eq`, including consistency of `eq` and `ne`.
Interior mutation or stateful equality must not change the certified relation.
Conflict positions are returned without formatting keys or values.

## First consumer boundary

Alma's pending collaboration deltas reserve immutable document, cursor, and glyph
bindings. Overlapping identities must have identical meanings. This gives a
concrete candidate adapter: validate document/generation/basis/lineage scope,
retain distinct key domains, flatten the binding inventories, and check agreement
before reserving the batch. Preserve existing typed conflict errors at that
boundary. Hash equality retains the consumer's existing commitment assumptions;
it is not automatically equality of original payloads.

This crate does not yet change Alma. Agreement does not establish causal
admissibility, movement validity, authorization, inbox capacity, or successful
sequential absorption. Those conditions remain separate. No scheduling,
confluence, or deadlock theorem follows from this certificate.

## Verification

The mathematical module `Minerva.Order.PartialAssignment` proves joint
extension and the 2-Helly law for indexed partial assignments. It has no dependency
on generated Rust code. `Minerva.Verification.Helly.Checker` checks the actual
Charon/Aeneas translation separately; its `Array` and `Dot` modules discharge
specific equality obligations. The generated checker theorem is generic under
explicit total equality laws, and its scalar specialization discharges those
laws. A conflict also excludes a joint extension of the entire subject.
The generated modules live under `proofs/MinervaExtract/Helly` and are checked
against the pinned Charon/Aeneas toolchain via `merci verify`.

Graph theory can extend this boundary by interpreting compatibility edges and
cliques, provided the constraint family's Helly property is proved. Matroid
structure requires separate hereditary and exchange proofs. Storage layout,
resource independence, directedness, and algebraic-geometric invariants are
subsequent decisions; none is encoded as an unexplained flag here.
