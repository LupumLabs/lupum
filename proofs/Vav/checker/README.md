# Runtime checker source contact

The bounded Verus comparison and Charon/Aeneas extraction consume the runtime
implementation in `vav/src/boolean/encoding/check.rs`. Neither substitutes a
handwritten checker or assumes its result specification.

## Bounded Verus comparison

```sh
VERUS_DIST=/path/to/verus-arm64-macos python3 proofs/Vav/checker/compare.py
python3 -m unittest discover -s proofs/Vav/checker -v
```

`compare.py` checks Verus `0.2026.08.09.92f466f` and the complete distribution
digest `1689d80ad77b568cbe84eb591a3ea2f5ee31529bf65d29f2facb8eb4258208ad`.
It requires a concrete distribution without symlinks, removes alternate Verus
root/Z3 overrides, and bounds each proof process to 60 seconds. Cancellation
and timeout kill and reap the process group. SIGINT and SIGTERM use that cleanup
path, including cancellation during process creation. Cleanup ignores repeated
cancellation and restores the caller's signal handlers. Lifecycle regressions
exercise real subprocesses, timeout, both signals, and the ownership handoff.

The script copies the complete runtime `core.rs` and `encoding/check.rs` bytes
into modules inside `verus!`, then adds `literal.rs`. The macro supplies the
verification syntax; it changes compilation context, so source-context adequacy
remains a premise. Source hashes are printed and checked for changes during
the run. No assumed specifications, disabled lifetime checks, or disabled
termination checks are used; `--no-cheating` remains enabled.

`literal.rs` states an independent literal grammar with exactly the four ASCII
whitespace bytes, mandatory argument separation, and complete input equality.
Its claim is limited to candidates of at most 64 bytes. The shared `join.rs`
positive control must report three verified obligations and zero errors.
The checker comparison must reach verification and report the expected missing
loop decreases and unsatisfied structural postcondition. A compiler panic,
internal error, unrelated failure, or changed verdict fails the replay.

**A successful comparison replay does not mean the checker is verified.** The
bounded literal obligation remains incomplete; adding contracts and termination
measures to the runtime source would be further work. This replay records a
source-contact comparison, not evidence of checker soundness.

## Charon/Aeneas proof lane

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/Vav/verify.sh
```

`proofs/Vav/root.rs` imports the same two runtime files by path. Extraction
selects both `core::lower` and `check::validate`, generating exactly the existing
`Vav/Types.lean` and `Vav/Funs.lean` pair. Lowering and checking use one generated
`vav_core.core.Term`; the generated lowerer namespace deliberately changes from
`vav_core` to `vav_core.core`. No external template, primitive assumption, or
generated-code patch is added. See [the module boundary](../mod.adoc) for pins
and the shared dependency/import gates.

The six entry/exit theorems are joined by ten cursor and termination laws in
`Vav/Checker/Cursor.lean` and `Vav/Checker/Traversal.lean`. Scanners, token checks,
index loops, and recursive term matching return with the exact input bytes and
monotone offsets bounded by its length, including on domain errors. Loop measures
use remaining bytes or index depth; term recursion uses the finite expected tree.
The validator always returns a domain result. Acceptance retains the actual
returned cursor path with the final offset equal to the original input length.
Alongside the five lowerer laws, these twenty-one exported theorems have exact
axiom guards allowing only `propext`, `Classical.choice`, and `Quot.sound`.

`Grammar.lean` separately defines maximal runs, lexical atoms, and literal
spelling over the original byte list. Scanner equivalence laws prove exact
maximal endpoints. `expect_lexes` proves successful token checks obey the
separator rules and match the complete expected bytes; `literal_spells`
composes this soundness through the four literal atoms. `accepted_literal_spells`
adds the actual validator's maximal whitespace suffix through end of input.
All four generated lowercase-loop copies use the same proved run relation.
These laws and the two shared byte-operation specs add eleven exact guards.
`expect_complete` and `expect_accepts_iff` prove the reverse lexical implication
and the full token equivalence with the specified returned cursor.
`literal_complete` and `literal_accepts_iff` compose that result through literals;
`validate_literal_iff` includes the byte cap, matching arity, and complete input
consumption through a maximal whitespace suffix. `Lexes.bounds` justifies
representable intermediate offsets. These six further laws bring the total to
thirty-eight exact guards.

`Index.lean` adds soundness and completeness for both actual index loops and
their composition around `fzero`. `IndexPrefix` and `IndexSuffix` require exactly
the expected number of successor pairs and closing parentheses over the original
bytes. `Parameter.lean` composes those results with the outer `param` syntax,
then characterizes full validator acceptance by cap, matching arity, spelling,
and maximal trailing whitespace. No canonical-whitespace restriction is added.
The cursor algebra and combined token spec are shared with the earlier proofs.
These twelve recognition laws and four shared helpers bring the total to
fifty-four exact guards. Run-endpoint uniqueness uses no axioms; the three cursor
helpers use only `propext`; the other guards permit the three foundations above.

`Term.lean` composes every constructor into the independent `TermSpells`
relation. Branches retain the condition, yes, and no child order. Its five laws
establish both directions with exact returned cursors and full validator
consumption. `Contract.lean` adds `checked_lowering`: actual lowering and
validation success on the same term imply source-scope preservation, the node
bound, source/target meaning equality, and the independent byte grammar.
The total is sixty exact guards, with the same allowed foundations.

`Vav/Indexed.lean` constructs a canonical arity-indexed Lean term from the exact
scoped extracted term. Its parameters retain `Usize.val` as `Fin arity` values;
encoding preserves constructors, node count, and evaluation under agreeing
inputs. Every source valuation supplies a finite environment in declaration
order. `Checker/Indexed.lean` proves spelling equivalence over unchanged bytes
and endpoints, then reuses actual validator equivalence for that indexed
subject. `checked_indexed_lowering` indexes the subject by the submitted arity
and composes the actual lowering and checking successes. These thirteen laws
bring the total to seventy-three exact guards. Three new representation laws
use no axioms and seven use only `propext`; the three spelling/composition laws
use the existing three foundations. No Agda value is identified by these Lean
theorems.

`AcceptedState` remains the operational relation beneath full structural recognition.
Syntactic index acceptance does not establish `index < arity`; admission and
lowering supply that scope invariant. Runtime tree resource
bounds still rely on admission; generated-model
termination makes no native stack claim for arbitrary raw trees. The Verus
comparison above retains its separate incomplete verdict on unchanged source.

Native execution and extraction adequacy, printer representation, and the
Lean-to-Agda value bridge remain separate premises. The generated term matcher
returns a domain error with its cursor, distinct
from outer failure or divergence, preserving a useful boundary for future
dependent-computation contracts. It introduces no new admitted effect or
source-level assurance claim.
