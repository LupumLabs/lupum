# Alma immutable-binding correspondence

This owner interprets Alma's generated collaboration caller and binding inventory
constructors. Generated `alma` declarations and external primitive models live in
`MinervaExtract/Helly/Alma`; the model helper namespace remains `Helly.Alma`.
Handwritten declarations live in `Minerva.Verification.Helly.Alma` and reuse
`Minerva.Order.PartialAssignment` and the existing Helly equality correspondence.
Canonical Minerva carriers are shared through the extracted external-type adapter;
no parallel partial assignments, causal identities or collection carriers are added.

| Module | Checked result | Guards |
| --- | --- | --- |
| `Basis` | Structural basis equality, canonical causal denotation and stored-zero negative control. | 5 |
| `Caller` | Generation, basis, lineage and validation schedule; successful inventories yield three independent exact joint extensions. | 7 |
| `Comparisons` | Cursor, document and glyph predicates, and document-before-cursor chronology. | 4 |
| `HashInputs` | Exact rank, identity, locus, document and cursor input transcripts for an explicit digest interpretation. | 5 |
| `Inventory` | Extracted movement, cursor and register loops; duplicate refusal; ordering and support of successfully constructed cursor inventories; caller correspondence. | 17 |
| `MapEquality` | Ordered-map comparison under explicit equality laws, short circuiting and method divergence. | 5 |
| `Validation` | Generated validation, ordered lookup and exact joint compatibility, with a duplicate-input negative control. | 12 |

Every public theorem has an exact axiom guard. The 55 guards retain the source
axiom sets (`propext`, `Quot.sound` and, where used, `Classical.choice`); relocation
changes qualified declaration names only. Native collection and iterator adequacy,
cryptographic adequacy, Rust translation and admission or effect lifecycle remain
outside these theorem statements.

The digest is an explicit `Helly.Alma.Digest` parameter. Document and cursor input
domains remain distinct. Text traversal remains an explicit `TextStage` because
its native opaque iterator is outside this extraction closure. Successful cursor
construction supplies ordering and membership support without an input-order
premise. Glyph and document formation premises remain explicit at the final joint
extension boundary. Arbitrary raw extracted map records need not satisfy native
uniqueness; repeated cursor dots are refused even when their commitments agree.
The extension helper retains its modeled insertion on refusal, while its enclosing
constructor discards that local map. No rollback or contributor-multiplicity
property is asserted. Caller proofs retain outer failure and divergence and inner
ordinary refusal, including generation, basis, lineage, glyph, known-inventory,
incoming-inventory, document and cursor precedence.

Imports name specific modules. `Basis` imports generated functions, `MapEquality`
and `VersionVector.LatticeLaws`; `Caller` imports `Validation` and `Basis`;
`Comparisons` imports generated functions and the existing Helly `Array` leaf;
`HashInputs` imports generated functions and `Mathlib.Tactic.IntervalCases`;
`Inventory` imports `HashInputs` and `Caller`; `MapEquality` imports its external
model; `Validation` imports `Minerva.Order.PartialAssignment`, `Comparisons` and
`EpochBasis.RefoundMap`. External models never import this correspondence owner.
`Inventory` closes all seven correspondence leaves and all four generated files
and three external models. Build globs, import-owner checks and theorem hygiene
must enroll that complete closure.

From `proofs/`, after owner enrollment:

```sh
lake build Minerva.Verification.Helly.Alma.Inventory
./verify-lean.sh Minerva Helly
```

Replay provenance and the fail-closed source and artifact boundary are owned by
`MinervaExtract/alma-replay`. A fresh replay is required when its admitted native
source changes; theorem compilation alone does not establish current-source drift
or native primitive adequacy.
