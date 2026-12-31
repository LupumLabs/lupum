# Lupum (Lean Library)

`Lupum` is the curated, pure-mathematics Lean library in this workspace.

## Boundary discipline

`merci verify run hygiene --repo-root .` (configured in `proofs/verify.toml`
and `proofs/boundary-policy.toml`) enforces a dedicated `lupum` dependency
lane: every module under `proofs/Lupum/` may depend only on Lean core,
Mathlib, and other `Lupum` modules. Imports from `Minerva.*`,
`MinervaOrder.*`, `MinervaExtract.*`, `Issy.*`, `Vav.*`, or
`Minerva.Experiments.*` are rejected. Conversely, `Minerva.*` semantic modules
and experiments may import `Lupum.*` foundations.

## Current modules

| Module | Topic |
| --- | --- |
| `Lupum.Order.AdaptiveMenu` | Adaptive choices, saturation and exact seed populations |
| `Lupum.Order.Checkpoint` | Strict bounded paths, refusal potentials and distance-preserving saturation |
| `Lupum.Order.CheckpointCritical` | Maximal legal refusal via shortest prefix and suffix witnesses |
| `Lupum.Order.CheckpointCertificate` | Maximal completion and projection to the original vetoing axes |
| `Lupum.Order.CheckpointPotential` | Ordinary caps, endpoint order and critical jumps |
| `Lupum.Order.CheckpointSorting` | Stable root injection and realization of full levels |
| `Lupum.Order.CheckpointGap` | Interleaved missing-level cuts and sharp product bound |
| `Lupum.Order.CheckpointBalanced` | Balanced full words at all budgets of at least three |
| `Lupum.Order.CheckpointWord` | Equivalent bounds on ordered roots and retained owners |
| `Lupum.Order.CheckpointCuts` | Exact paths via exceptional visits and ordinary interval hits |
| `Lupum.Order.CheckpointPrice` | Complete take and skip proofs of minimum refusal price |
| `Lupum.Order.CheckpointUnion` | Shared-owner approximation from local scenario minima |
| `Lupum.Order.CheckpointRoles` | Mixed endpoint roles and sufficient four-block counting conditions |
| `Lupum.Order.CheckpointFourStructure` | Lost ordinary distances and unused mixed roles at double charges |
| `Lupum.Order.CheckpointFourCount` | Balancing the exception classes and missing pairs |
| `Lupum.Order.CheckpointFour` | Sharp upper bound on retained axes at budget four |
| `Lupum.Order.CheckpointFourSharp` | Matching private plans for every exception count |
| `Lupum.Order.FirstCrossing` | First threshold crossing, upper-set brackets, bisection width, and `sInf` characterization |
| `Lupum.Order.FirstCrossingExamples` | Concrete crossing controls and counterexamples |
| `Lupum.Order.JoinCapacity` | Width of pair joins, coordinate deficiencies and saturation at the incidence bound |
| `Lupum.Order.JoinCapacityReduction` | Merging ranks, essential gaps and a width-bounded search domain |
| `Lupum.Order.JoinPolicy` | Exact success images, chain certificates, small supports and protected omissions |
| `Lupum.Order.JoinCapacityExamples` | Threshold witnesses and counterexamples to pair-only checks and tie refinement |
| `Lupum.Order.LegalMerge` | Exact singleton alphabets under promised legal unions and correlated local votes |
| `Lupum.Order.LegalMergeOneBit` | Binary rosters, endpoint conflicts and complete implication certificates |
| `Lupum.Order.LegalMergeRank` | Necessary rank inequalities from feasible ownership |
| `Lupum.Order.LegalMergeOneBitExamples` | Five-test obstruction to sufficiency of all rank inequalities |
| `Lupum.Order.MenuMoments` | Counts and lower moments of uniform schedules with repeated rows |
| `Lupum.Order.MenuComplement` | Pairing, integral averaging, intersection identities and multiplicity bounds |
| `Lupum.Order.MenuTrade` | Lower bounds on support changes and seed edits preserving menu counts |
| `Lupum.Order.MenuTradeExamples` | Sharp parity trade on sixteen seed entries |
| `Lupum.Order.PathCoefficients` | Exact typed quiver words, covariant transport, differentials, and path cochains |
| `Lupum.Order.PathCoefficientsExamples` | Concrete word-assignment and linear-transport controls |
| `Lupum.Order.PrefixObservation` | Prefix observation, exact observer criteria, and scope restriction laws |
| `Lupum.Order.StraightLine` | Finite-set straight-line combinatorics |
| `Lupum.Order.SuccessExecution` | Configuration-indexed successful edges, occurrence lists, erasure, and scalar telescoping |

## Incremental migration roadmap

Additional pure mathematical subtrees from `proofs/Minerva/Minerva/` can be
migrated into `Lupum` one self-contained cluster at a time (e.g.
`Order.PosetRecognition`, `Petri`, `Intuit`,
`Affect`, `Transition`, `Process`), keeping `MinervaExtract` and
`Minerva.Verification.*` in place alongside their Rust crates:

1. Verify the candidate cluster's imports depend only on Lean core, Mathlib,
   and `Lupum.*` (or move any shared foundation first).
2. `git mv` the cluster into `proofs/Lupum/Lupum/<Subtree>/`, update its
   namespaces and `#guard_msgs` axiom checks to `Lupum.*`, and export it from
   `Lupum/<Subtree>.lean` and `Lupum.lean`.
3. Update downstream callers in `proofs/Minerva/` to import `Lupum.<Subtree>.*`.
4. Verify with `lake build Lupum` plus the updated callers and
   `merci verify run hygiene --repo-root .` (per `proofs/verify.toml`).
