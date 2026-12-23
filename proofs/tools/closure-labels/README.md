# Closure labels lab (placeholder name; the owner may rename it)

Labellings checked edge by edge against reachability rules, after selectors are
resolved to sets of modules. One file, `ClosureLabels.lean`, core Lean 4.31.0, no imports; a
Lake package of its own (`lakefile.toml`, `lean-toolchain`), isolated on purpose: a
tool-side model, not a Minerva subject, kept out of the shared `proofs` project and its
verifier. No `sorry`, no new axiom, no `native_decide`.

## What is modelled

`Walk E ex a b`: reach along `E`, leaving a module only where `ex` holds. `StopRule`: roots
`R`, forbidden `X`, stops `Z`, `rootExpands`; it expands `v` iff `¬ Z v ∨ (rootExpands ∧ R v)`.
`Holds`: no walk from a root to `X`, the empty walk included. `HoldsPos`: no walk of at least
one edge from a root to `X`. `Graph n` (edge list on `Fin n`), `Rule n` (Bool roots, forbidden,
stops), `Safe`, `Unsafe`, and `check` (one pass over the modules for seeds and avoidance, one
over the edges for respect) on certificates `Fin n → Bool`. `GrantHolds`: one grant of `u`,
judged per root with a given expansion `ex`. `extent`, `meet`: roots and capability budgets.

Not modelled: selectors, loose files, dangling imports, unmatched entries, lanes, `forbid`,
the registry, work bounds; nothing here runs any software.

## Sources, none in this tree

| Source | Where | SHA-256 |
| --- | --- | --- |
| intake | `/Users/alp/issy/docs/lit-review/2026-12-07-can-a-labelling-checked-edge-by-edge-replace-reachability-rules-intake.typ` (gitignored) | `f0167e00b3ba27c37340743281cb5bb6ee547de97ea6a2ef88c9f844d34d328c` |
| report | `/Users/alp/issy/docs/lit-review/2026-12-06-can-a-labelling-checked-edge-by-edge-replace-reachability-rules/_report.typ` (gitignored) | `c3010d59f9602d494662795f07fb85203f6a8f06e6a59aa41b621a39e0016f92` |
| Intake's scratch Lean | `.../scratchpad//lean/.lean` (session scratch) | `5befdcaf31f12e57f2710ede002940e77d66d7009d52c9f47042ee7137d55f33` |
| Scout mirrors | `.../scratchpad//mine/real.py`, `crosscheck.py` (session scratch) | `6c7dca00d3fd605de98dc113943265fb8ecc0084649166ae971d9e32638a54ca`, `045711a905b2c6f7a2e664fa7dc50132ddd7ef75723194b6b0f6980bf036f4e6` |
| merci draft | `/Volumes/helio/worktrees/issy-merci-lean-next/issy/merci/src/lean/{audit,policy,graph}.rs`, `.../proofs/boundary.toml` | `2238f949592e880f6a9c12aeceb6c352b4a209266d91b276ab0fdf5ab3edce5b`, `9cbb67a4e58e52541a0ae6162ba43b25849e73d2b283c46fe4abf842ba89b2f1`, `ae9d1afaf3f8332c93f12754c1e6c473894bacf5de8e2a38e111bde90b18036b`, `1517bbbee55d2b18fe222e8b68c87299774c6d153d3381e019f14c39c40157db` |

**The merci draft.** The four files above are untracked in the worktree on branch
`claude/merci-lean-next` (tip `57d41107d`, an ancestor of dev); on 7 December 2026 no commit
on any ref held `merci/src/lean/audit.rs` or `proofs/boundary.toml`, and dev has neither.
`MerciClosure` and `MerciSeal` model that content as read that day, from
`Audit::seals_and_closures`: the closure walk expands `within.contains(id) && !stop.contains(id)`
and reports reached nodes, roots included (`Graph::reach`: `parent.insert(root, None)`), with
`!within.contains(id) && !stop.contains(id)`; the seal walk expands workspace modules with
`!forbid.contains(id)`, and the workspace test is dropped (`graph.rs`: "toolchain modules have
no out-edges"). Re-read on landing. dev's `merci/` has `closure` only under `merci/trace` and
no `seal`; `proofs/verify-lean.sh` is not modelled.

**The scout.** The draft `closures.toml` evaluator was not read and is not modelled here.
The intake author's `real.py` and `crosscheck.py` (hashes above) were read; `crosscheck.py`
calls its `judge` "a direct per-root walk mirroring evaluate.py". A reader comparing the lab
with it must account for at least two things: `judge` judges import targets of walked
modules (`for t in imp.get(u, ()):`), which is to be compared with the positive-walk
convention `HoldsPos` rather than `Holds` (`holds_iff_pos`); and rules with `lake` check
denied roots before any walk (`if any(deny(r) and not exc(r) for r in roots): return True`),
which nothing here models.

## Hypotheses

Each row paraphrases the Lean statement with its hypotheses. "Fin" rows are over graphs on
`Fin n`; the others over any module type unless a concrete graph is named.

| # | Statement | Status | Lean |
| --- | --- | --- | --- |
| T2 | A family of rules `(R i, X i, ex i)` holds iff some `t` seeds every root, avoids every forbidden module and holds across every edge out of a module `ex i` expands. | proved | `closure_iff_labelling`, `safe_of_labelling` |
| T1 | If every edge maps into `ok` and no `ok`-walk joins a root label to a forbidden label, no walk joins a root to a forbidden module. | proved | `labelling_sound` |
| C1 | Edge respect into `ok` alone (no seeds, no obligation) proves the rule. | refuted: one edge `true → false`, identity labelling | `respect_alone_fails` |
| A | On a safe graph, adding `a → b` creates a forbidden walk iff `a` is reached and expanded and `b` reaches a forbidden module. | proved | `add_edge` |
| C2 | For root `0`, forbidden `3` on `Fin 4`, some predicate on the pair decides, for every safe graph, whether adding `a → b` creates a forbidden walk. | refuted: adding `1 → 2` breaks `0 → 1, 2 → 3` and not the empty graph | `pair_alone_fails` |
| T3 | Some edge relation on `Fin 3` accepts exactly the graphs in which `0` does not reach `2`. | refuted | `no_fixed_envelope` |
| C3 | A stopped rule holds iff a three-state labelling exists with `stop` exactly on admitted stops, roots `one` unless admitted stops, forbidden `zero`, no edge `one → zero`. | proved; forward direction classical | `stopped_iff_labelling3`, `safe_iff_holds` |
| C3' | A stopped rule holds iff it holds with its forbidden stops dropped from the stops. | proved | `forbidden_stop_is_forbidden` |
| C3'' | With the starting root counted as reached on both sides, expanding each root in its own walk, stop or not, gives the same verdict as expanding every root everywhere. | proved | `root_expansion` |
| C3r | `Holds` iff `HoldsPos` and no root is forbidden; so where no root is forbidden they agree. On one module, root and forbidden, no imports, `Holds` fails and `HoldsPos` holds; on `0 → 1 → 0` with root `0` forbidden, both fail. | proved; witnesses | `holds_iff_pos`, `holds_iff_pos_of`, `root_exempt_differs`, `returning_walk_refused` |
| C3w | For every rule, `Holds` iff `AdmitStops` (`stop` exactly on the stops); and for every rule, `Holds` iff `Holds` with the stops removed from `X`. | refuted on `Fin 2`: root `0`, stop `1` in `X`; the empty graph is safe; with `0 → 1`, `AdmitStops` holds and `Holds` fails | `gated_stop_leak`, `every_stop_admitted_fails`, `stops_not_admitted` |
| C4 | `GrantHolds` iff no root walks (with `ex`) to `X` other than `u` and no root without the grant walks to `u`; where the first holds, iff the second does. | proved | `grant_split`, `grant_iff_seal` |
| C4g | A walk from a module `ex` does not expand ends there. On `1 → 2 → 3`, holder root `1`, `2` granted and a stop, `3` forbidden, the grant holds with expansion "not `2`", though a walk expanding every module reaches `3`. | proved; witness | `walk_stuck`, `granted_stop_stops` |
| C4w | `GrantDownward` (for a holder, nothing reached from `u` is forbidden) implies `GrantHolds`. | refuted on `0 → 1 → 2`, holder `0`, granted `1`, `X = {1, 2}` | `grant_admits_below_fails` |
| C4c | Fin: `GrantHolds` with expansion "not in `stop`" and forbidden "outside `within ∪ stop`" holds iff the holders' closure with `u` added to `within` and the others' closure with `u` removed from `within` and `stop`, other stops kept, are both safe. | proved | `grant_as_closures` |
| C4c' | Keeping `u` in the others' `stop` gives the grant's verdict. | refuted on the gate graph with `0 → 2`, stop `2` granted to `1`: the grant fails, both closures pass a mask; with `2` out of `stop`, no mask passes | `same_stops_leak` |
| C4s | Fin: if the closure with `u` added to `within` (all roots) and `Rule.ofSeal` of `u` from the roots without the grant are safe, the grant holds; the converse holds when no root without the grant reaches a stop by the walk expanding non-stops, and fails in general. | proved; converse refuted on `0 → 1 → 2`, stop `1` | `grant_of_closure_and_seal`, `seal_without_stops`, `grant_as_closure_and_seal`, `seal_overrefuses`, `seal_ignores_stops` |
| C5 | Fin: `check c g r = true` iff `c` seeds, avoids and holds across expanded edges; `check c g r = true → Safe g r`; `Safe g r → ∃ c, check c g r = true`. | proved; the last classical | `check_iff`, `check_sound`, `check_complete` |
| C5r | Fin: if `c` is the reach set, `check c g r = true` iff `Safe g r`; such `c` exists. Mask `0` fails on the empty three-module graph, which is safe. | proved; existence classical; witness | `check_reach_iff`, `reach_exists`, `mask0_fails_on_safe` |
| C5k | Fin, root `0`, forbidden `2`, three modules: passing masks are `{0}`, `{0, 1}` on the empty graph, `{0, 1}` on `0 → 1`, `{0}` on `1 → 2`, none on both, where no certificate passes. On the four-module gate graph the masks listed in `stop_example_certs`; after `0 → 2` no certificate passes the non-holders' rule. | proved by `decide +kernel` and soundness | `three_module_certs`, `union_refused`, `stop_example_certs`, `gate_refused` |
| C6 | Fin: on a safe graph, for `F`, `B` with `IsReachPair`, adding `a → b` makes the rule fail iff `F a && B b`; such `F`, `B` exist. | proved; existence classical | `incremental`, `reach_pair_exists` |
| C6' | Fin: on a safe graph with those `F`, `B` both nonempty, any `F'`, `B'` exact for every pair equal `F`, `B`. | proved | `reach_pair_unique` |
| C6'' | Fin: if `check c g r = true` and adding `a → b` makes the rule fail, then `c a`, `a` is expanded and not `c b`. | proved | `cert_refuses_breaking` |
| C6w | Fin: for every passing `c`, adding `a → b` makes the rule fail iff `c a && expand a && !c b`. | refuted on the empty three-module graph: masks `{0}` and `{0, 1}` each refuse a safe addition | `cert_test_inexact`, `great_refuses_safe` |
| C7 | A root set is one capability demand iff it equals the roots holding the intersection of its budgets. | proved | `t8` |
| C7w | Every root set over budgets `∅`, `{a}`, `{b}`, `{a, b}` is one demand. | refuted: the `a or b` set | `or_gate_not_demand`, `not_every_root_set_is_one_demand` |
| M1 | A no-path rule holds iff it holds when forbidden modules are not expanded. | proved | `prune_forbidden` |
| M2 | Fin: `MerciClosure` iff `Safe` of `Rule.ofClosure` (forbidden outside `within ∪ stop`, stops `stop`, a root in `stop` not expanded). Both are definitions here. | proved | `merci_closure` |
| M3 | Fin: `MerciSeal` iff `Safe` of `Rule.ofSeal` (forbidden `forbid`, no stops). Both are definitions here. | proved | `merci_seal` |

C3w compares with the report's labelling for a stopped closure ("Force label `Z`
exactly on the stop set"), stated for its stopped rule "`stopreach_Z(R) ⊆ S ∪ Z`", in which
every stop is admitted. The witness shows what fails when that labelling is applied to this
lab's rules, where a stop may be forbidden; it is not a fault in the report.

## For merci's audit

* A passing bitset proves the rule: corollary of `check_sound`. A failing bitset shows a
  violation if it is the reach set: corollary of `check_reach_iff`; otherwise it need not
  (`mask0_fails_on_safe`).
* On a safe graph, with `IsReachPair` sets computed on that graph, one added import is judged
  by `F a && B b`: corollary of `incremental`. Reuse after an accepted edit: not covered.
* One passing certificate `c`, testing `c a && expand a && !c b`, refuses every breaking
  addition: corollary of `cert_refuses_breaking`; it may refuse safe ones
  (`cert_test_inexact`).
* A grant inside a closure, in the model `Rule.ofClosure`: the holders' closure with `u` added
  to `within` and the others' with `u` out of `within` and `stop`: corollary of
  `grant_as_closures`. A granted module left in the others' `stop` is not forbidden to them
  (definition of `Rule.ofClosure`; `same_stops_leak`).
* The closure admitting `u` plus a seal of `u`: sound for the grant (corollary of
  `grant_of_closure_and_seal`), and equal to it when no root without the grant reaches a stop
  by the walk expanding non-stops (corollary of `grant_as_closure_and_seal`).
* A granted module that is a stop is not walked past (corollary of `walk_stuck`), so the
  grant's walk does not check what lies below it (`granted_stop_stops`).
* Root conventions `Holds` and `HoldsPos` differ only where a root is forbidden: corollary of
  `holds_iff_pos`. Which to keep: suggestion, not proved here.
* A gate is one flag demand iff `t8`'s test passes: corollary of `t8`. Keeping failing gates
  as rules of their own: suggestion, not proved here.
* Keep `closure` and `seal` as written rules, labels only as per-graph certificates:
  suggestion, not proved here (`no_fixed_envelope` shows one rule with no exact fixed
  envelope).

## Logic and finiteness

Classical logic enters only in `stopped_iff_labelling3` (its forward direction labels by
cases on reachability), `check_complete`, `reach_exists` and `reach_pair_exists` (reach and
co-reach decided classically); no reach-set algorithm is verified. Concrete witnesses use
`Fin 1` to `Fin 4`; rows marked "Fin" are for finite graphs on `Fin n`.

`#print axioms`, for every theorem in the table:

* none: `closure_iff_labelling`, `safe_of_labelling`, `walk_stuck`, `labelling_sound`,
  `add_edge`, `respect_alone_fails`, `prune_forbidden`, `forbidden_stop_is_forbidden`,
  `root_expansion`, `holds_iff_pos`, `holds_iff_pos_of`, `grant_split`, `grant_iff_seal`,
  `safe_iff_holds`, `merci_closure`, `merci_seal`, `seal_without_stops`, `t8`;
* `propext`, `Classical.choice`, `Quot.sound`: `stopped_iff_labelling3`, `check_complete`,
  `reach_exists`, `reach_pair_exists`;
* `propext` only: every other theorem in the table (30). It comes from core lemmas and
  decision procedures, and from numerals in `Fin n` (core's `Nat.instNeZeroSucc`).

## Check

From this directory, with the Lean 4.31.0 toolchain binary (no Lake):

    ~/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean ClosureLabels.lean

It exits 0 and prints the axiom report.
