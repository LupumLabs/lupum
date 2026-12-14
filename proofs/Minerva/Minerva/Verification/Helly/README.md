# Helly assignment correspondence

This boundary interprets actual generated agreement checks for immutable binding
slices. Generated carriers and functions stay in `MinervaExtract/Helly`;
`Minerva.Order.PartialAssignment` independently owns indexed partial assignments,
exact joint extensions and their 2-Helly property, with nine guards.

| Module | Checked result | Guards |
| --- | --- | --- |
| `Checker` | Total generated scan and caller under explicit equality laws; agreement supplies a joint extension, conflict retains two unequal overlapping positions and excludes a joint extension, and exhaustion returns zero allowance. Agreement and conflict evidence retain the exact subject. | 6 |
| `Array` | Existing array/slice model equality from element laws, specialized to commitment bytes. | 3 |
| `Dot` | Equality laws for the canonical extracted event identity and the corresponding checker result. | 2 |

Rust's `Eq` marker supplies no method laws. The generic proof requires successful,
total `eq` and `ne` methods matching equality and inequality. Native certificates
also require lawful equality that stays stable throughout the subject borrow.
The scalar, array-byte and Dot contacts discharge their stated model methods;
translation and primitive-model adequacy remain the existing source-transfer
boundary. The allowance counts pair inspections, including a conflicting pair;
it does not bound arbitrary equality-method cost. Exhaustion is inconclusive.
The result certifies assignment compatibility; consumers supply their own
admission and effect contracts.

Imports are specific: the mathematics imports only `Mathlib.Data.Set.Basic`;
`Checker` imports that owner, `Helly.Funs` and `ScalarSaturation`; `Array` imports
`Checker`; `Dot` imports `Checker` and `EpochBasis.Funs`. `verify-lean.sh` checks
these compiler-parsed imports and the ten-leaf owner inventory. The existing
`Minerva.Verification.*` glob builds every leaf; `Helly` builds the generated
aggregate, which imports only `Helly.Funs`. No legacy facade or parallel
partial-assignment carrier is introduced.

From `proofs/`:

```sh
./verify-lean.sh Minerva Helly
./MinervaExtract/extract-helly.sh
```

The drift check uses the current pinned Aeneas/Charon environment and includes
actual `helly/src/assignment.rs` through the wiring-only extraction root.

The [Alma boundary](Alma/README.md) adds seven correspondence leaves with 55
exact guards. Its three external models and four generated artifacts stay under
`MinervaExtract/Helly/Alma`; the `Helly.*` glob builds that model closure.
The frozen application replay lives in `MinervaExtract/alma-replay`. Only the
text inventory stage remains an explicit operation parameter; native collection,
translation, and cryptographic adequacy remain separate obligations.
