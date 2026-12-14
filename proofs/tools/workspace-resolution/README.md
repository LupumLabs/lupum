# Lake 4.31 workspace resolution lab

Formalizes the unmechanized middle layer of `merci/mercies/src/lean/`
(`lake.rs` and `workspace.rs`), sitting between `proofs/tools/header-readers/`
(Lean import extraction) and `proofs/tools/boundary-policy/` (declarative
import-boundary enforcement).

Ten competing hypotheses (`W1` through `W10`) are tested by explicit minimal
counterexamples, exhaustive finite searches (`#guard`), and general equivalence
theorems on core Lean 4.31.0 (no Mathlib, no imports, isolated Lake package,
zero `sorry`).

Build and verify (builds both `WorkspaceResolution` and `WorkspacePortability`):

```sh
cd proofs/tools/workspace-resolution && lake build
```

## extension (`WorkspacePortability.lean`)

Discharges the main theorems and refutations on core Lean 4.31.0 (16
additional theorems, zero `sorry`):

- Theorem P (`portable_iff_singleton_outcomes`, `claimant_portable_iff_no_phantom`)
- Theorem J (`theorem_j_join_overrejects_unicode_witness`, `join_free_implies_union_free`)
- H2 refutation (`h2_ascii_query_only_insufficient`: Kelvin `U+212A` + Win32 `CON`)
- Theorem O (`overlay_left_regular_band`, `overlay_comm_iff`, `overlay_whiteout_suppresses_lower`)
- Theorem C (`boundary_path_replacement_exact` with arbitrary cycles; `immediate_boundary_edge_insufficient`)
- Theorem L (`minimal_winner_loses_shadowed_overlap`, `provenanceOwners_sound`)
- Theorem I (`target_geometry_iff`, `nested_srcdir_not_necessary`)
- W8 sharpening (`w8_cone_evades_stem_only_skip_guard`)
- Lean 4.31 `SearchPath.findWithExt` directory-level prefix whiteout and `ModuleSetup.importArts` bypass (`searchpath_dir_prefix_whiteout_and_importArts_repair`)

## Hypotheses and verdicts

| ID | Hypothesis tested | Verdict | Witness or theorem |
| --- | --- | --- | --- |
| `W1` | Claimed-but-missing local module falls through to a later root or toolchain holding the file. | **Refuted** | `w1_claimed_missing_shadows_fallback`: Lake stops at the first claimant and fails (`.missingClaimed`), never falling through. |
| `W2` | `Library.claims` (`isBuildableModule`) equals `Library.builds` (glob matching), or every root is claimed. | **Refuted** | `w2_glob_differs_from_claim`: default `roots=[[A]], globs=[.one [A]]` claims `[A, B]` without building it; `globs=[.submodules [A]]` does not claim its own root `[A]`. |
| `W3` | Merging `roots` and `globs` across libraries sharing `srcDir` preserves `claims`. | **Refuted / Repaired** | `w3_naive_cross_library_merge_unsound` (10 of 144 small pairs break); `w3_per_library_claims_index_exact` proves `lake.rs`'s per-library `ClaimsIndex` is exact for all library lists and modules. |
| `W4` | Pairwise disjoint claimed module sets guarantee every physical `.lean` file maps to at most one module. | **Refuted / Repaired** | `w4_nested_srcdir_physical_aliasing`: nested `srcDir`s `.` and `A` have disjoint module sets `{A.B}` vs `{B}` yet alias physical file `A/B.lean`; `physical_path_unique_of_noNested` proves `NoNestedSrcDirs` eliminates aliasing. |
| `W5` | Unique exact-spelling resolution on a case-sensitive host guarantees identical resolution on a case-folding host. | **Refuted** | `w5_case_folding_hijack_and_extension_shadow`: loose `a/b.lean` or `A/B.LEAN` is invisible to `fsExact` yet hijacks `A.B` under `fsFold`; `merciesResolve` flags both as `.foldAlias`. |
| `W6` | Lake's sequential `findModule?` is independent of root/package order iff claims are pairwise disjoint. | **Proved** | `w6_permutation_flips_target` (counterexample under overlap); `w6_order_independent_of_disjoint_claims` (invariance under all reorderings when claims are disjoint). |
| `W7` | Adding a library is monotone on resolved targets, and removing a colliding file makes resolution safer. | **Refuted** | `w7_nonmonotone_add_and_remove`: adding a library shadows `Toolchain`; removing `A/B.lean` beside `a/b.lean` silently unmasks `a/b.lean` on a folding host unless `.foldAlias` stays fail-closed. |
| `W8` | Always skipping `.lake` during walking never misses a Lake-built module. | **Refuted / Repaired** | `w8_hidden_lake_dir_escape`: a glob stem mentioning `.lake` builds inside `.lake`; `w8_safe_skip_condition` states the exact `.lake`-free guard. |
| `W9` | Unambiguous source resolution across workspace, packages, and toolchain determines Lean's loaded module. | **Refuted** | `w9_stale_olean_bypasses_source_graph`: a stale `.olean` ahead of toolchain on `LEAN_PATH` hijacks unclaimed imports despite clean sources (explaining `workspace.rs` precondition 3). |
| `W10` | Fail-closed `merciesResolve` acceptance guarantees exact cross-host and permutation portability. | **Proved** | `w10_mercies_sound_and_cross_host_portable`: whenever `merciesResolve` returns `.ok res` with clean `LEAN_PATH`, every reordering of `roots` under both `fsExact` and `fsFold` resolves to `res`. |

## Exhaustive finite controls (`#guard`)

- All `12 x 12 = 144` single-root/single-glob library pairs on a shared `srcDir`: `ClaimsIndex` matches exact union on 144/144 pairs; naive root+glob merging fails on 10 pairs (`w3BreakingPairs == 10`).
- All 256 two-root workspaces over `{A/B.lean, a/b.lean, A/B.LEAN}`: 72 diverge between case-sensitive and case-folding Lake (`crossHostDivergentCount == 72`), all 72 are rejected by `merciesResolve`, and every accepted configuration agrees identically across all four `(exact/folding) x ([r1,r2]/[r2,r1])` runs.
