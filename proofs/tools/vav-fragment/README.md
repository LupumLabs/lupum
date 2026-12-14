# vav fragment parser: Lean model

A Lean 4 model of the expression core of `vav::fragment`, with proofs that the
model's recursion is bounded by its depth parameter, that it terminates, that its
step counter is linear in the input, and that it is correct against an
independent grammar. Every theorem is about the model. What ties the model to the
Rust is stated separately below: a reading of the source and tests on the Rust
side. Nothing here executes the Rust, and nothing on the Rust side executes the
model.

A Lake package of its own (`lakefile.toml`, `lean-toolchain` Lean 4.31.0, core only,
no dependencies), isolated on purpose: a tool-side model, not a Minerva subject,
so it stays out of the shared `proofs` Lake project and out of the shared verifier
script, which is being retired. Every theorem keeps the bound `M` as a parameter;
`Final.lean` instantiates `M = 32` (`MAX_DEPTH`) and prints the axioms.

## The model

`Fragment.lean`. Tokens are `proc_macro2` token trees without spans: identifiers
by spelling class (a word of `RESERVED`, or any other spelling, raw identifiers
included), punctuation by character class and spacing, literals by byte length.
One Lean function per Rust function `block`, `tail`, `expression`, `chains`,
`unary`, `atom`, `conditional`, plus `clauses` for the `else if` loop; a self-call
of `chains` or `clauses` stands for a loop iteration, and the `!` run, `unwrap`
and `leads` are functions outside the mutual block. `nested` is `Depth::nested`;
a depth refusal carries its token. Fuel makes every definition total (T1). `L`
reads `Expr::leads` in `tail`: `leadsN` removes the invisible groups enclosing all
of the group's stream (the grammar's reading), `leadsAll` every group. `bodyI`
also counts frames and steps; `bodyI_res` shows it computes the parser's result.

The grammar (`DTail`, `DExpr`, `DOr`, `DConj`, `DUnary`, `DAtom`, `DIf`, `DHBlock`,
`DBody`) is an inductive relation indexed by level and parameterized by `M`,
written from the EBNF in `fragment.rs` and independent of the parser. The tail
exception is the side condition `leadsSpec` on the first atom's tree.

## Theorems about the model

"Any `L`" means any reading that refuses at least what `leadsN` refuses
(`L g a = false -> leadsN g a = false`); `leadsN` and `leadsAll` both qualify.

| # | Statement | Status | Lean |
| --- | --- | --- | --- |
| T1 | For any `L`, `M`, `ts`: `body L M ts != .error .fuel`. `body` runs `block` at level 0, then `finish`, with fuel `8 * size ts + 8` (`size` counts token trees as the scan does). Measure: `8 * size + rank`, ranks `block`, `chains`, `clauses` 1, `conditional` 2, `atom` 3, `unary` 4, `expression` 5, `tail` 6. | proved | `body_total`, `fuelAt`; `T1` |
| T2 | For any `L`, `0 < M`, fuel `n` and stream `ts`, accepted or refused: `(bodyI L M n ts).peak <= 7 * M`. Counted: one frame per call of the seven functions, the root `block` being frame 1; loop iterations count none. Invariant: a call at level `d` runs at frame at most `7 d + k`, `k` = 1 to 7 in the order above; every level passed is below `M`. | proved | `body_frames`, `peakAt`, `sameAt`, `bodyI_res`; `T2`, `T2_same` |
| T2' | If `g` has no group and no `if`: `(bodyI L M n [C g]).peak <= 6`, whatever its length. | proved | `body_frames_flat`; `T2_flat` |
| T3 | For any `L`, `0 < M`: `body L M ts = .ok e -> height e <= 4 * M` (`Expr` nodes on the longest path). On the grammar: a tree derived at level `d < M` has height at most `4 (M - d)`. | proved | `body_height`, `DTail.height_le`; `T3` |
| T4a | Soundness, any `L`: `body L M ts = .ok e -> DBody M ts e`. | proved | `body_sound`, `soundAt`; `T4_sound`, `T4_leadsAll_sound` |
| T4b | Completeness: `DBody M ts e -> body leadsN M ts = .ok e`. | proved for `leadsN`; false for `leadsAll` | `body_complete`, `below`; `T4_complete`. Counterexample: `cex_derivable`, `cex_rust_reading_32`, stream `C( N(P(C(x))) \|\| x )` |
| T4c | Uniqueness: `DBody M ts e -> DBody M' ts e' -> e = e'`. | proved | `body_unique`, `DBody.mono`; `T4_unique` |
| T5 | `body leadsN M ts = .error (.depth t) <-> PBody M ts t`: the stream begins with a derivation prefix (completed parts derive under `M`) ending at the token `t` of an `If`, `P`, `N` or brace atom at level `M - 1`. With T4: no depth refusal of a derivable stream, no acceptance of an underivable one. | proved | `body_depth_iff`, `toPrefixAt`, `PHBlock.parse`; `T5` |
| T6 | For any `L`, `M`, fuel `n`, stream `ts`: `(bodyI L M n ts).steps <= 8 * size ts + 2`, a bound on the model's step counter. It charges calls and loop iterations of the seven functions and one step per iteration of the `!` run, `unwrap` and both `leads` tests (in `tail`, and in `block` on the finished tail); `leadSteps` counts every group, so it bounds the Rust loop, which stops at a parenthesis group. It does not price Lean's own evaluation of the model (`con ++ [u]` copies the operand list) or Rust work outside these loops (`statement`'s search for `;` on a refusal, `Expr::span`, token-stream clones). | proved | `body_steps`, `stepsAt`; `T6` |
| T7 | For any `L`, no scan assumed: `body L M ts = .error (.depth t) -> M + 1 <= nest ts + ifs ts` (group nesting, `if` tokens). So with `nest ts <= G <= M` and no `if`, no depth refusal. | proved | `body_depth_needs`, `body_no_depth_without_if`; `T7`, `T7_scan` |

Model witnesses at `M = 32` (`data/witnesses.txt`), all within the scan's limits:
`C(frameTail 31)` reaches frame 224 and `C(heightTail 31)` height 128 (T2, T3
attained); `C(ifCond 32)`, with 2 nested groups, is refused for depth (T7).

Axioms: every theorem in `Final.lean` depends only on `propext`,
`Classical.choice` and `Quot.sound`. No `sorry`. `leanchecker --fresh Final`
exits 0 (5 December 2026).

## What ties the model to the Rust

Reading, on 5 December 2026, against `vav/src/fragment.rs` as the parser commit
preceding this one adds it, SHA-256
`aed076a13f533be2075dcd6c0279963e6b417ed8f458a0710cc67fa10cc8f180`.

* Same: the seven functions and which calls which; `Depth::nested` taken in
  `atom` for a parenthesis or invisible group before the group's stream is parsed
  (the Rust first collects it into an inner cursor, which changes no outcome), in
  `atom` for a brace group before `block`, and in `conditional` at entry; depth
  refusals reported at that group or `if` token; `chains` as one loop for `&&`
  and `||`, `chain` collapsing one operand; `!` runs, `else if`, `unwrap` and
  `leads` as loops; `Cursor::joint` checking only the first spacing; `tail`'s
  early returns refused by `block`'s `finish`; `Expr::leads` removing invisible
  groups only (`leadsN`), tested in `tail` and again in `block`; the 52 words of
  `RESERVED`.
* Abstracted: spans; the `invisible` flag of `Expr::Group` (the model decides
  `leads` from the tokens); `Not`'s spans as a count; `Block` and `Clause` as
  their expressions; `Kind::Unsupported(Construct)` as one kind, with no span,
  every construct included (`Trailing` for input after the item, which `body`
  refuses after `block`; `Block` and `ElseBlock`, which `block`'s third
  parameter selects when the brace group is missing).
  The Rust refuses some streams earlier than the model: in `chains` (another
  binary operator), `unary` (a postfix), `atom` (paths, literals, attributes),
  `conditional` (a missing `else`), and `block` renames a refusal in `statement`.
  Each fires where the model's parser returns to a caller that refuses the next
  token without reading further, so, by reading, the outcome (tree, depth
  refusal at its token, other refusal) is the same.
* Not modeled: the item header (attributes, visibility, parameters, paths),
  read in the Rust by loops; `Function::parse`, one frame below `block`; the
  scan's refusal order (`admitted` models only what it admits).
* Earlier versions (SHA-256 `18532fca5dffa5a2359246757db20e723a1abb9f204e1fd9594ff87677da2c`
  and `a3f1645d78dee8108eead0ce6882e13cec3497ec6177ee1dfd313d451943f671`) removed
  every group in `Expr::leads`, which is `leadsAll`; T4b's counterexample is the
  stream the Rust then refused.

Tests in `vav/src/fragment/tests.rs`:

* `fragment::tests::the_depth_bound_witnesses_on_a_small_stack` parses the three
  witnesses above and checks the outcomes the model gives: depth refusals at the
  last `if` for `frameTail` and `ifCond`, a tree of height `4 * MAX_DEPTH` for
  `heightTail`. Measured, not derived: the frame witness needed 160 KiB on a
  320 KiB test thread (5 December 2026, vav at opt-level 0, aarch64-apple-darwin).
* `a_leading_block_is_found_within_invisible_groups_only` checks the T4b
  counterexample and its invisible-only twin.
* `each_recursive_production_nests_exactly_max_depth_levels` checks that each
  recursive production nests `MAX_DEPTH` levels and is refused one level more.
* `the_fragment_agrees_with_the_syn_path` compares the Rust parser with the
  earlier syn path on random sources. It does not involve the model.

## Search before the proofs

`Search.lean` compares the model's parser with an enumerator written from the
grammar rules alone, exhaustively over the alphabet `true`, `x`, `!`, `&&`, `||`,
`if`, `else` and the four group kinds (sizes in token trees; `&&` and `||` count
two). Runs of 5 December 2026, `data/search.txt`:

| Mode | M | Streams | Bound | Accepted = derivable | Depth refusals |
| --- | --- | --- | --- | --- | --- |
| `all` (any stream) | 2, 3 | 267,759,194 each | size <= 7 | 708, 1,658 | 7,978,832, 2,172,255 |
| `all` | 4 | 13,124,657 | size <= 6 | 840 | 13,056 |
| `blk` (`C(g)`) | 2, 3, 4 | 267,759,194 each | `g` <= 7 | 1,196, 3,930, 7,172 | 78,170,706, 27,868,266, 7,814,544 |
| `spc` (`&`, `\|`, `!` single, either spacing) | 2, 3 | 83,290,691 each | size <= 6 | 770, 1,472 | 1,118,708, 191,728 |
| `gram` (derivable bodies and their edits, below) | 2, 4 | 22,879,426, 26,065,271 | size <= 13, <= 11 | 302,728, 502,996 | 1,920,748, 1,027,758 |

No run found a mismatch in acceptance, tree, ambiguity or instrumented result, or
a stream over the frame or height bound; the prefix relation, with its token,
matched every refusal up to size 6 (`all`), 5 (`spc`), `g` <= 5 (`blk`), not run in
`gram`. At `M = 4`, `leadsAll` differed from `leadsN` on 8 `blk` and 1,340 `gram`
streams, at `M = 2, 3` on none (the counterexample needs four levels).

`gram`'s edits (`edits` in `Search.lean`): delete a token; insert a one-token
letter or an empty group; replace a token by a one-token letter; also inside
groups (never `&&`, `||`, or a group as replacement). The `max steps` lines of
`data/search.txt` predate the charge for `block`'s `leads` test; nothing else
there depends on the step counter.

## Recheck

From this directory, with `TC` the Lean 4.31.0 toolchain (`lake build` needs no network):

```
lake build                  # every module; Final prints the axioms
LEAN_PATH=.lake/build/lib/lean:$TC/lib/lean leanchecker --fresh Final
leanc -O3 -o .lake/search .lake/build/ir/Fragment.c .lake/build/ir/Search.c
.lake/search blk 4 7 6      # mode, M, size bound, prefix-check bound; also all, spc, gram, wit
```
