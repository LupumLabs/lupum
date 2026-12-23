# Cone canonicity lab

Whether horatio's cone digest is a canonical form whose equality implies behavioural
equivalence. Subject: the staged `claude/cone-digest` work (worktree
`issy-cone-digest.KMvAjV`), read from the splitting executor's saved state
`/Volumes/helio/tmp/issy-cone-digest/split/combined/horatio/src/cone{.rs,/walk.rs,/schema.rs}`
(SHA-256 of the copies used: `cone.rs` 05729e80..., `walk.rs` f1b57648...,
`schema.rs` ab020725...). The worktree itself held only the first split commit
(no `walk.rs`) and was not touched. Pinned Charon 0.1.232 (binary SHA-256
`01fcfbd1...`, the repository pin), stable rustc 1.98.0, core Lean 4.31.0.

A Lake package of its own (`lakefile.toml`, `lean-toolchain` Lean 4.31.0, core only,
no dependencies), isolated on purpose: a tool-side model, not a Minerva subject, so
it stays out of the shared `proofs` Lake project and out of `proofs/verify-lean.sh`.
The gate runs nothing here, and `ConeCanon.lean` imports only core (`Std` hash maps
for the search).

## Results in brief

* **The digest is not sound for stable-compiler behaviour (H4 refuted).** Equal
  digests, different `stdout` on stable 1.98.0, in closed cones:
  * one blank line above `pub fn subject(x: u8) -> u8 { x + 1 }` moves the overflow
    panic from `src/lib.rs:1:31` to `src/lib.rs:2:31` (digest `47653c47...0178918`
    on both sides); spans are erased but name the panic location;
  * `#[track_caller]` on a callee moves the same panic to the caller's line; the
    attribute is in the LLBC (`item_meta.attr_info.attributes`), erased;
  * Charon drops panic payloads before the digest sees them: `assert!(x < 200)` and
    `assert!((x < 200))` share digest `606b9141...` but `catch_unwind` returns
    `"assertion failed: x < 200"` versus `"assertion failed: (x < 200)"`; in edition
    2018 `panic!("left")` and `panic!("right")` share `5fe013b4...`; `todo!()`,
    `unimplemented!()` and `unreachable!()` share `8ec08f53...`.
  * In every pair the two documents differ only in erased members (spans,
    `source_text`, attributes): Charon keeps the panic function's path, not its
    argument. Under a semantics where a panic is only a failure (Aeneas), all of
    these pairs are equivalent; the digest is sound there as far as this lab can tell.
* **A local `static mut` read in the cone and written outside it** (H10): equal
  digest `ef8b3f0a...`, outputs `7;7;8;...` versus `9;9;10;...`. Foreign statics are
  refused for exactly this reason; local ones are not.
* **Canonicity holds (H1, H2 proved).** For finite rooted graphs with labelled nodes
  and ordered references, cycles and sharing included, the first-visit encoding is
  equal exactly when the reachable parts are isomorphic, and slots outside the
  reachable part and any injective renumbering do not change it. The real walker
  agrees exhaustively on every generated call graph up to 3 functions with 2 calls
  each and up to 4 functions with 1 call each (28,330 graphs, plus 423,012 layout
  variants).
* **Soundness for a call-by-id language (H3 proved)**, and the refusal is exactly
  non-closure with the walked set equal to the semantic dependency closure (H9 on
  the model, proved). No id-bearing member is read as data in 113 real documents.
* **Completeness fails, and a quotient fixes the sharing part (H5, H6).** A DAG and
  its tree unfolding encode differently with equal meaning (proved witness, and a
  real pair). A Moore-refinement quotient before encoding is canonical for
  bisimilarity with recursion: for closed cones, quotient encodings are equal
  exactly when the roots are bisimilar (proved). Bottom-up hashing of declarations
  does not work with cycles.
* **Spurious changes (H7)**: struct field order, field-initializer order, `let`
  order, bound order, generic parameter order, enum variant order and trait-method
  declaration order (when the trait is in the cone) change the digest with equal
  behaviour; impl-method, impl-block and enum match-arm order do not. Integer
  `match` refuses (`Switch::SwitchInt` is not in the schema).
* **Trait resolution (H8)**: every attempt to reach a foreign default (method or
  associated constant, direct, through a generic, through a parent clause) refuses.

## Hypotheses

Statements are exact; the Lean names are in `ConeCanon.lean`.

| # | Statement | Status | Evidence |
| --- | --- | --- | --- |
| H1 | For documents `G, G'` and roots `r, r'`, if `encode G r = ok c` then `encode G' r' = ok c` iff there is `f` with `Iso G r G' r' f` (root to root, injective on reachable ids, every reachable slot, empty or not, maps to the renamed slot). | proved | `canonicity`, from `encode_iso` (iso implies equal encoding, refusals included) and `iso_of_encode`; `Iso.surj` shows `f` is onto the reachable part of `G'`. Search B1, B3. Real walker: digest classes equal isomorphism classes at every bound below. |
| H2 | Slots outside the reachable part, declaration order and id numbering do not change the encoding. | proved | `encode_congr` (agree on reachable slots), `encode_rename` (any injective renaming). Search B2: every slot permutation plus an unreachable slot. Real walker: every slot permutation with a pad function, other local names, lines, statement counters and shared-node id (N <= 3). |
| H3 | In the call-by-id language `Tm` (literals, argument, `+`, `-`, branching, calls by reference position, recursion), equal encodings imply `root G r n v = root G' r' n v` for every fuel `n` and input `v`. | proved | `soundness`, via `Iso.bisim` and `root_bisim` (bisimilar ids run alike). |
| H4 | Every erased member is semantically inert: two closed cones differing only in erased members behave identically on stable Rust. | refuted | Spans: `h4_span_overflow`, `h4_bounds_span`. Attributes: `h4_track_caller`. Panic payload lost in Charon's LLBC (not in `ERASED`, same effect): `h4_assert_parens`, `h4_panic_2018`, `h4_todo_vs_unimplemented_2018`. Controls that behave: local names in closures, `#[inline]`/`#[cold]`, `#[no_mangle]` (equal digest, equal output); `#[repr(C)]`, `line!()`, overflow-checks and debug-assertions profiles, `Drop` impls (digest changes). `type_name`, `size_of`, `Location::caller`, `TypeId`, formatted panics: refused. |
| H4' | Erasure is sound for observations that ignore panic location and payload (panic as failure). | open, survives | No counterexample among the pairs; on the model it is H3 for any semantics computed on the erased document. Not mechanized for LLBC or Aeneas. |
| H5 | Identical-bodied declarations stay distinct nodes; hash-consed types are resolved by content; resolution never identifies different things and table layout never leaks. | holds as stated; sharing is semantically finer than needed | `encode_incomplete` (tree and DAG encode differently, same meaning). Real: `h5_dag_vs_tree` (digests differ, outputs equal), `h5_hashcons_layout` and the S cases (moved shared ids, equal digest), `h5_type_rename` (local types by structure across documents), `h5_twin_types` (two declared types of one shape stay two nodes: digest changes, output equal), `h5_tuple_vs_struct`. No counterexample to resolution. |
| H6 | Digest equality is exactly isomorphism and strictly finer than bisimilarity; a bisimulation quotient gives a coarser sound identity, well defined with recursion. | proved | Exactly isomorphism: H1. Strictly finer: `encode_incomplete`. Coarser: `qencode_coarser`. Quotient canonical: `quotient_canonicity` (closed cones: equal quotient encodings iff bisimilar roots), from `qencode_complete` (via `quotient_minimal`, `minimal_iso`), `classes_stable` (Moore: `c.length + 1` rounds reach a fixed point, which is stable) and `qencode_total`; semantic soundness `qencode_sound`. Search B4 agrees. |
| H7 | No semantics-preserving source edit changes the digest. | refuted (expected) | Changed: struct field order, field-initializer order, `let` order, bound order, generic parameter order, enum variant order, trait-method declaration order with the trait reached through a generic (with a static call the trait is not in the cone and nothing changes). Unchanged: impl-method order, trait-impl order, inherent-impl order, enum match-arm order. Model: `order_sensitive` (the quotient does not repair it). |
| H8 | No pair has the same selected impl node with different downstream dispatch, within the admitted set. | no counterexample | Foreign default method direct, through a generic, through a parent clause; foreign default constant direct and through a generic: all refuse (`d::T::v`, `d::T::C`, `d::Super::m`). Local defaults change the digest with the behaviour. Const generic `{ 1 + 1 }` and `2` digest alike and behave alike. |
| H9 | If `encode` returns, every slot the root's semantics can read was walked; on real output no id-bearing member is read as data. | proved on the model; no counterexample on real output | `encode_refuses_iff` (refuses iff a reachable reference names an empty slot), `encode_ok_spec` (walked set equals reachable set), `walked_covers_semantics`. Search B5. Real: numeric leaves in 113 documents are all local ordinals (statement, local, region, clause, variant, field, method and type ordinals, de Bruijn indices, layout numbers); ids inside erased members are `src` impl and trait refs of methods, vtables and impl paths, none needed by a body. |
| H10 | A closed cone's behaviour depends only on the cone. | refuted | `h4_static_writer_outside`: local `static mut` written by a function outside the cone. |
| H11 | The schema admits every construct of a plain safe function over integers. | refuted (completeness only) | `match x { 1 => 10, _ => 0 }` refuses: unknown variant `SwitchInt`. |

## The model

`Doc α` is a list of optional `Decl α` (label, ordered references). `encode` is the
walker: root first, a queue processed in order, references numbered on first visit
and appended, an empty slot refuses. `walk.rs` is this algorithm with the label
being a declaration's canonical bytes with references cut out, member order being
byte order of keys; the model assumes the byte serialization is injective (every
value tagged and length-prefixed) and that cached shared nodes equal re-walked ones
(their item numbers are fixed by then). Neither assumption is mechanized; the
exhaustive real-walker check covers them on call graphs.

`eval` is total by fuel; `Bisim` is a bisimulation of documents. `qencode` runs Moore
refinement on the canonical graph (`c.length + 1` rounds), checks the partition is
stable (it always is), and encodes the quotient from the root's class.

Every theorem in the table is in `ConeCanon.lean` and checked there, in one file
with no project imports, so `#print axioms` does not depend on imported per-module
tables; it reports at most `propext`, `Quot.sound` and `Classical.choice` for each
of the 20 headline theorems. No `sorry`, no new axiom, `decide +kernel` only for
the concrete witnesses. `leanchecker --fresh ConeCanon` (the module's `.olean`
from `lake build`, its whole environment replayed in a fresh kernel) exits 0.

## Searches

Lean search (same definitions as the proofs), labels below `L`, at most `D`
references per declaration, 1 to `N` slots, all checks with 0 violations:

| N L D | documents | B2 variants | isomorphism / bisimilarity classes | B5 documents with empty slots (refused) |
| --- | --- | --- | --- | --- |
| 3 2 2 | 17,778 | 123,632 | 3,966 / 3,010 | 19,170 (844) |
| 4 1 2 | 196,730 | 4,877,557 | 12,020 / 4,851 | 226,215 (18,686) |
| 4 2 1 | 10,552 | 253,700 | 128 / 78 | 14,004 (1,084) |
| 5 1 1 | 8,476 | 957,000 | 20 / 6 | 15,600 (2,315) |
| 5 2 1 | 259,384 | 30,362,372 | 320 / 188 | 356,736 (29,652) |

Real walker (private copy of the cone code, documents from the generator of
`cone/tests.rs`, labels = the returned boolean), 0 violations:

| N D | call graphs | digest / isomorphism / bisimilarity classes | layout variants (digest changed) | spoiler pairs: certified apart / refused |
| --- | --- | --- | --- | --- |
| 3 2 | 17,778 | 3,966 / 3,966 / 3,010 | 423,012 (0) | 88,554 / 0 |
| 4 1 | 10,552 | 128 / 128 / 78 | not run | 83,226 / 0 |

N=4 D=2 (3,129,474 graphs) was started and stopped after 20 CPU minutes, about
40 percent through, because the host was at load average 61; it has no result.

The two independent implementations agree on the class counts wherever their
spaces coincide (N=3 L=2 D=2: 3,966 / 3,010; N=4 L=2 D=1: 128 / 78).

`issy::bisimulation::Spoiler::check` served as an oracle for apartness: for a
sample of pairs judged non-bisimilar, a spoiler certificate built from refinement
levels was accepted as `Apart` every time (counts above). It has no positive
check, so bisimilar verdicts rest on the unfolding comparison.

## Crate pairs

`data/` holds `pairs.tsv`, `lean-search.txt`, `walker-search.txt` and
`h9-audit.txt` (the outputs quoted here). `data/pairs.tsv`: 52 pairs, each digest in full, stable `stdout` per side. Each side
is a library `app` with `subject: fn(u8) -> u8` and a `main` that calls it on
`0, 1, 2, 3, 254, 255` under `catch_unwind`, printing values and panic payload (H4
location cases print the hook's location instead). Built and run with stable
1.98.0 (dev profile; with `--release` the bounds-check, assert, 2018-panic and
static pairs differ the same way, while the overflow-based pairs stop panicking),
extracted with `charon cargo --preset=aeneas -- --lib
--offline`, offline, private `CARGO_HOME`, as intake driver.

## What should change in horatio

Items 1 to 5 are in `horatio::cone` as landed: its module doc and `ConeDigest`
state identity up to panic location and message, with the three H4 pairs as
fixtures; every reachable static refuses (`Refusal::Storage`), local or foreign;
`SwitchInt` is in the schema; `h8_foreign_default_generic` is a fixture; the
module doc lists the H7 orders. The H10 and H11 rows and the `SwitchInt` refusal
above describe the copies tested, not the landed module.

1. State the semantics the digest is sound for. Recommended: results and failures,
   with panic location and payload excluded, in the module doc and the receipt
   type, with the three H4 pairs as fixtures pinning that exclusion. Keeping spans
   would make every line shift a new digest; keeping
   payloads is impossible from this LLBC, which never contains them.
2. Refuse reachable local mutable statics (`static mut`, and statics whose type
   has interior mutability), as foreign ones are: the cone of a reader omits its
   writers.
3. Add `SwitchInt` to the schema with a test; integer `match` now refuses.
4. Keep the foreign-default refusals under test: they rest on Charon filling an
   impl's method or constant slot with the trait's default declaration (no body),
   not on `selected_method`; add `h8_foreign_default_generic` as a fixture.
5. Document the H7 sensitivity list; it is inherent to a syntax-graph identity.
6. If a coarser identity is wanted later: Moore refinement over declarations
   before numbering gives equality exactly up to bisimilarity, recursion included
   (`quotient_canonicity`), so retargeting a call between identical-bodied
   functions keeps the digest; Merkle-style bottom-up hashing cannot handle cycles.

## Open

* The model-to-`walk.rs` correspondence (byte injectivity, shared-node caching,
  member order) is tested, not proved.
* H4' needs a semantics of LLBC or of Aeneas' output; none is mechanized here.

## Rechecking

Lean, from this directory, with `TC` the Lean 4.31.0 toolchain (`lake build` needs
no network):

    lake build                               # proofs and axiom report
    LEAN_PATH=.lake/build/lib/lean:$TC/lib/lean leanchecker --fresh ConeCanon
    lean --run ConeCanon.lean 3 2 2          # search, interpreted
    leanc -O3 -o .lake/search .lake/build/ir/ConeCanon.c && .lake/search 4 1 2

Rust and pairs (scratch, not in the tree): `/Volumes/helio/tmp/cone-canon-lab/` holds the private cone copy
and harness (`digest/`, binaries `cone-digest FILE ROOT` and `canon-search N D`),
the pair driver and case files (`driver/`), every pair's sources, LLBC and targets
(`pairs/`, `results.json`), the H9 audit (`h9/`).
