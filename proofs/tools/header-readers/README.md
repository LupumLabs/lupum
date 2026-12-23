# Header readers lab (placeholder name; the owner may rename it)

Models of the two module-header readers of Lean 4.31.0 (Lake's `parseImports'` and the
elaborator's `parseHeader`) and of the identifier predicates of an unlanded Rust port, with
hypotheses about them stated as Lean propositions. The models and every theorem are
in one file, `HeaderReaders.lean`: core Lean 4.31.0, no imports, the only root of a Lake
package of its own (`lakefile.toml`, `lean-toolchain`), isolated on purpose: a tool-side
model, not a Minerva subject, kept out of the shared `proofs` project and its verifier. No
`sorry`, no new axiom, no `native_decide`; concrete witnesses by `decide +kernel` or `rfl`.

A second file, `Compare.lean`, runs the models beside the production readers of the
toolchain and prints counts (see "Observations"). It imports `Lean` and the compiled models,
is not a root of the library, and no theorem depends on it. It exists so that the
observation below can be rerun from this directory.

## What is modelled

All inputs are `List Char` (decoded text); a position is the remaining suffix.

* Identifier predicates. `leanLetterLike`, `leanSubScriptAlnum`, `leanIdFirst`,
  `leanIdRest`: `isLetterLike`, `isSubScriptAlnum`, `isIdFirst`, `isIdRest` restated from
  `Init/Meta/Defs.lean`, each equal by `rfl` to the core definition of the toolchain that
  checks the file (`leanIdRest_is_core` and siblings). `rustIdFirst`, `rustIdRestOld`: the
  Rust port's `id_first` and `id_rest` (with `letter_like`) as read; `rustIdRestFixed`:
  `id_rest` with its range `0x2080..=0x209c` split into `0x2080..=0x2089` and
  `0x2090..=0x209c`.
* Comment scanners. `kFin`: `ParseImports.finishCommentBlock`; after a `-` not followed by
  `/` it steps over the next character. `pFin`: `Parser.finishCommentBlock`; it reads that
  character again. Both start after the opener and its stepped-over character (`comment`).
* Lake reader model, `kRead`: `whitespace`, `finishCommentBlock`, `keywordCore`,
  `isIdCont`, `isIdRestFast`, `moduleIdent` with `finalize`, `atomic`, `manyImports`,
  `setIsModule`, `setMeta`, `setExported`, `setImportAll`, `main` and the error check of
  `parseImports'`, all from `ParseImportsFast.lean`. State as `ParseImports.State` with the
  error message reduced to a flag, plus two ghost fields: `prelude` (set where `main`'s
  `prelude` keyword succeeds) and `exhausted` (fuel ran out). `kIdRestFast` equals
  `leanIdRest` on every `Char` (`kIdRestFast_eq_leanIdRest`).
* Elaborator reader model, `pRead`, on a fragment: `crlfToLf` (`Init/Data/String/Extra.lean`,
  via `mkInputContext` in `Parser/Extension.lean`); `whitespace` and `finishCommentBlock`;
  `tokenFn` for identifiers with guillemet escapes and dots (`identFnAux`), table atoms by
  longest prefix with the identifier-versus-token byte-length tie (`isToken`,
  `mkIdResult`, `mkTokenAndFixPos`), and raw string literals (`isRawStrLitStart`,
  `rawStrLitFnAux`), each with trailing trivia (`Parser/Basic.lean`); a mismatching symbol
  failing at the token's start (`satisfySymbolFn`, `mkUnexpectedTokenErrors`,
  `Parser/Types.lean`); `optional`, `many` and `atomic` as their position tests
  (`optionalFn`, `manyAux`, `atomicFn`); the grammar `header` and `import` of
  `Parser/Module/Syntax.lean`, with `identWithPartialTrailingDot` (`Parser/Extra.lean`); and
  the post-checks of `parseHeader` (`Parser/Module.lean`). It returns `outside` at the sites
  listed under "Where the elaborator model returns `outside`". The token table is data: 241
  entries (see "Sources").
* `Proj`, the report both models give: module bit, prelude bit, explicit import records in
  order (name components, `meta`, `all`, exported). The Lake model drops the two `Init`
  records `main` pushes when `prelude` is absent; the elaborator model's exported flag is
  `public || !module`, as in `HeaderSyntax.imports` (`Elab/Import.lean`).
* `Sound r`, for `r : List Char → Option Proj`: every report `r` gives is the report both
  models give (`kRead s = .accept h` and `pRead s = .accept h`).

Not modelled: the Rust reader beyond its identifier predicates; reading and decoding files
(a byte-order mark, invalid UTF-8); Lake's JSON printer and `lean --deps`; anything the
elaborator parses after the header; the draft fuzzer, beyond the characters it uses.

## Sources

The Lean sources are those shipped with the toolchain. Each hash below can be recomputed
with `shasum -a 256`: the binary's path is relative to
`~/.elan/toolchains/leanprover--lean4---v4.31.0/`, the sources' paths to its `src/lean/`.

| Source | SHA-256 |
| --- | --- |
| `bin/lean`, Lean 4.31.0, commit `68218e876d2a38b1985b8590fff244a83c321783` | `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554` |
| `Init/Meta/Defs.lean` | `293adf32a669d46d2a7295101e4c0188d9b632229c96742d6daf489ee6dd84ff` |
| `Lean/Elab/ParseImportsFast.lean` | `119ddfbd5e6b7dbe1847bfe5094c87c65e330669966b3a76de02dc12087abcb3` |
| `Lean/Parser/Basic.lean` | `52bc0d189a600e760fde91f55e1429d9a612b1a63452da063ee74de9ed3f3d8e` |
| `Lean/Parser/Types.lean` | `450faec4439ebaf7c7656ffd881e8bfeb2e0104a3368b92956f8e1e2a6aed51d` |
| `Lean/Parser/Extra.lean` | `86bb9281800026ae13da0dfd4921791067ec8d632b18af01c178ec16cc09bf83` |
| `Lean/Parser/Extension.lean` | `98e709d27527de027e6e7c6aff0b4fe2a624c6d9d8beb12df79a4b73d4115c99` |
| `Lean/Parser/Module.lean` | `e6e18dc8a1679132639b0b07b30234583eac29e1b4b636a9a6f54343466637b3` |
| `Lean/Parser/Module/Syntax.lean` | `95fceb73fa2c26f1266bc02859b68c0f6a725577a8529060c8f4982930271669` |
| `Lean/Elab/Import.lean` | `0b3c31c053ce542d94029277445845ab2c9d9436cf3773d96115477f0907e18d` |
| `Init/Data/String/Extra.lean` | `bc3013e310fe4f3481fc5c07f2a9367253e4d2ada2a8299636fcc4400c77eed3` |

`tokenTable` is data, transcribed from the `--tables` output bundle's adapter
`HeaderOracle.lean` (outside this tree). `Compare.lean` builds the header parser's table from the toolchain
(`Parser.Module.updateTokens` of an empty environment's table) and prints whether the two
sorted lists are the same; on the runs below they were (241 entries each).

Outside this tree, and not reproducible from it:

| Source | Where | SHA-256 |
| --- | --- | --- |
| intake (source of the hand probes) | `/Users/alp/issy/docs/lit-review/2026-12-07-how-should-a-native-header-reader-be-shown-equal-to-two-reference-lexers-intake.typ` (gitignored) | `4593b211c9e952946f0346d54d61e5cef7f10bacb7bbcfb84aefd0faaa4bc693` |
| bundle generator (rules of the `bundle` family) | `/Users/alp/issy/docs/lit-review/2026-12-06-how-should-a-native-header-reader-be-shown-equal-to-two-reference-lexers/_cases.py` (gitignored) | `1bbd2bf48008f0548888e4007de697ebe0acbaf9349c6d0150595be982668249` |
| bundle adapter (source of `tokenTable`) | `/Users/alp/issy/docs/lit-review/2026-12-06-how-should-a-native-header-reader-be-shown-equal-to-two-reference-lexers/HeaderOracle.lean` (gitignored) | `0423e31c9314c8beeb84aac8cb374d438ff331cad0536b9b8365d102b4718ef6` |
| Rust draft, `name.rs` | `/Volumes/helio/worktrees/issy-merci-lean-next/issy/merci/src/lean/name.rs` | `83c16b670c5b293dc7ecb1e312ef7d06d0267f1fc1a8e071d30b79f6a106a578` |
| Rust draft, `oracle.rs` | `/Volumes/helio/worktrees/issy-merci-lean-next/issy/merci/trace/tests/oracle.rs` | `d441272394d33a46f057fafe56749632a171b787677fd227cfc05f6eb4d58f23` |

The two Rust files are untracked drafts in that worktree, on no commit of dev; they were
read on 7 December 2026 and are being changed by another executor. `rustLetterLike`,
`rustIdFirst` and `rustIdRestOld` model `letter_like`, `id_first` and `id_rest` of
`name.rs` as read. `fuzzNonAscii` lists the non-ASCII characters of the string literals in
`oracle.rs`'s arrays `PIECES`, `QUOTATIONS`, `SEPARATORS` and `NAMES`, read by a script;
every other character in them is ASCII.

## Restrictions

* Decoded text only; UTF-8 decoding and invalid bytes are not modelled. Byte lengths enter
  only in the identifier-versus-token tie, through `Char.utf8Size`.
* Every loop takes the input length plus one as fuel; a run that exhausts it returns
  `noFuel`, distinct from every reader outcome. No theorem below shows fuel suffices; the
  witnesses evaluate to other outcomes, and the observation runs count `noFuel`.
* One representational difference, in both whitespace models: where `whitespace` meets a
  slash and a hyphen at the end of the input, the source moves one position past the end
  before reporting the unterminated comment; the models report it at the end.
* The elaborator model's token cache is not modelled; nor are antiquotations and splices,
  the lexing of string, character, numeric and name literals, or the construction of the
  token table (data).
* `pRead` models `parseHeader` followed by "no error message" and the explicit imports of
  the syntax; it does not model diagnostics, recovery or anything after the header.

## Where the elaborator model returns `outside`

Each site, with what the source does there (`Parser/Basic.lean`, `Parser/Extra.lean`,
`Parser/Module/Syntax.lean`); `pMany` and `pRead` only pass `outside` on. A `$` is lexed as
the table atom `$` with its trailing trivia before any site decides; it reaches a site as
`dollar` only when that trivia is empty and the next character is an identifier start, `«`,
`(`, `$` or `[` (`antiquotNext`), the characters with which an antiquotation or splice
continues after `checkNoWsBefore`. Over-approximated inputs are named in each row.

| Site in the model | Input there | What the source does there | Over-approximated: `outside` though the source's answer does not depend on it |
| --- | --- | --- | --- |
| `pLead`, `module` and `prelude` positions | `dollar` | `withAntiquotFn` tries the antiquotation or `$[...]?` splice of `moduleTk`, `prelude` or the header; if none parses, reads `$` as an atom | inputs on which no antiquotation or splice parses there |
| `pLead`, `module` and `prelude` positions | literal start | `tokenFn` lexes the literal and its trailing trivia; whether the optional keyword is absent or the header is refused depends on that | none known: the answer depends on the literal's lexing |
| `pImport`, atomic prefix (`public`, `meta`, `import`) | `dollar` | tries the antiquotation of `public`, `meta` or `import`, or a `many` splice; if none parses, `atomic` ends the loop | inputs on which no antiquotation or splice parses there |
| `pImport`, `all` position | `dollar` | tries `$x:all` or `$[all]?`; if neither parses, `all` is absent and the identifier position tries `ident`'s antiquotation at the same `$` | inputs on which none of these three parses there |
| `pImport`, identifier position | `dollar` | tries the antiquotation of `ident`; if it does not parse, the header is refused | inputs on which it does not parse there |
| `pImport`, after the identifier with no trivia | literal start | the symbol `.` lexes the literal; an error after progress refuses, otherwise the directive ends | none known: the answer depends on the literal's lexing |
| `pImport`, after `.` with no trivia | `dollar` | `checkNoWsBefore` passes and `ident` tries its antiquotation; if it does not parse, the header is refused | inputs on which it does not parse there |

Decided by the model instead: a `$` whose trailing trivia errors fails there after progress
(refused at `module`, `prelude`, `all`, the identifier and after the identifier or the dot;
the loop ends in the atomic prefix); a `$` with nonempty trivia, or with a next character
outside `antiquotNext`, is the atom `$`, a mismatch at every keyword and no identifier; a
literal start in the atomic prefix ends the loop (it is never the keyword, and any lexing
error there is undone by `atomic`); a literal start where `all` or the identifier must
stand refuses (a progressed error, or no identifier after `import`); a `$` directly after
the identifier is read by the symbol `.`, which has no antiquotation; a `.` followed by
trivia refuses (`checkNoWsBefore` fails after the `.` was consumed).

## Hypotheses

Each row states the Lean proposition with its hypotheses. "Model" means the definition in
this file.

| # | Statement | Status | Lean |
| --- | --- | --- | --- |
| I1 | For every `Char` `c`: `rustIdFirst c = leanIdFirst c`; `rustIdRestFixed c = leanIdRest c`; `rustIdRestOld c ≠ leanIdRest c` iff `0x208A ≤ c.toNat ≤ 0x208F`; at U+208A `rustIdRestOld` is true and `leanIdRest` false. Each `lean*` predicate is the core definition by `rfl`. | proved; old predicate refuted at U+208A | `rustIdFirst_eq_leanIdFirst`, `rustIdRestFixed_eq_leanIdRest`, `rustIdRestOld_ne_iff`, `rustIdRestOld_eq_widened`, `rustIdRestOld_admits_208a`, `leanIdRest_is_core`, `leanIdFirst_is_core`, `leanLetterLike_is_core`, `leanSubScriptAlnum_is_core` |
| I2 | "A fuzzer whose alphabet contains a subscript finds a wrong subscript range." Refuted in this form: for every reader `R` that consults its predicate only at characters of its input (`LocalIn R`), all predicates `p`, `q`, every set `A` on which they agree and every word over `A`, `R p w = R q w`. Every ASCII character and each character of `fuzzNonAscii` (U+2081 among them) lies where `rustIdRestOld` and `leanIdRest` agree. That the draft fuzzer's texts use only these characters is read from `oracle.rs`, not proved. | refuted | `agreeing_alphabet_cannot_distinguish`, `map_is_local`, `fuzz_alphabet_in_agreement_set` |
| C1 | For every `n`, `b`, `t`: if `noDelim b` (no adjacent hyphen-slash or slash-hyphen) and the last character of `b`, if any, is neither `-` nor `/`, then `kFin n (b ++ ['-','/'] ++ t) = kFin n (['-','/'] ++ t)`, and the same for `pFin`. Hence, for `b` empty or ending in LF, both comment models on slash, hyphen, LF, `b`, hyphen, slash, `t` end with `t`. Without the last-character condition: body `"x-"`, the elaborator model closes, the Lake model reports unterminated. | proved; witness | `kFin_flat`, `pFin_flat`, `flat_prologue_closes_both`, `flat_prologue_fails_on_trailing_hyphen` |
| C2 | "One scanner serves both readers." On `"x--/ X"` after the opener, `pFin 1` closes before ` X` and `kFin 1` reports unterminated. For every `n` and every `s` with no hyphen, hyphen, slash in a row, `(kFin n s).rest? = (pFin n s).rest?`: both close at the same place or both report unterminated (positions of that report may differ). The condition is not necessary: on `"x---/ X"` both close before ` X`. | refuted; sufficient condition proved; witness | `scanners_differ_on_dash_dash_slash`, `scanners_close_alike_without_dash_dash_slash`, `scanners_close_alike_on_three_dashes` |
| R1 | In the Lake model, for every `f`, `g`, `s`: if the atomic prefix (`public`?, `meta`?, `import`, each with its trivia) errs on `s`, then `kMany (f + 1) (kImport g) s` has error flag false, the position of `s` and the records of `s`. Witnesses: on `"import\tA"` and `"import /- x"` the Lake model reports no import and the elaborator model refuses; on `"import A\nimport\tB"` both report `A`. On `"import A."`, `"import A.1"`, `"import def"` the Lake model reports one import (`A`, `A`, `def`) and the elaborator model refuses. | proved; witnesses | `lake_model_prefix_error_ends_loop`, `lake_model_rollback_witnesses`, `lake_model_accepts_three_inputs_elaborator_model_refuses` |
| R2 | "Where both readers succeed they return the same imports." Both models accept with different import lists on `"import /-x--/ A"` (none, `A`), `"module\nimport alloy"` (`oy` with `all`, `alloy`), `"/-x--/x-/ import A"` (`A`, none), `"importFoo"` (`Foo`, none), `"module\nimport allA"` (`A` with `all`, `allA`), `"module\npublicimport A"` (`A`, none). On `"preludeX"` both report no import, and the prelude bit is true in the Lake model, false in the elaborator model. | refuted | `models_accept_six_inputs_with_different_imports`, `not_both_accept_implies_same_imports`, `models_differ_only_in_prelude_bit_on_preludeX` |
| S1 | `Sound r` iff every report of `r` is `bothAgree`'s; `bothAgree` is sound; for every `r` and every predicate `bad`, if `r` is sound so is `r` refusing where `bad` holds; the reader refusing everything is sound; `bothAgree` refusing inputs with `«` or `$` is sound; every sound `r` refuses the seven inputs of R2. | proved | `sound_iff_below_bothAgree`, `bothAgree_sound`, `sound_of_refusing_more`, `refusing_everything_is_sound`, `bothAgree_without_guillemet_or_dollar_is_sound`, `sound_reader_refuses_splits` |
| S1' | A model of the Rust reader is sound. | open (see below) | none |
| F1 | For every `n ≥ 1`, `m`, `l`, with `fam n m l` = `r`, `n` hashes, two quotes, `m` hashes, `x`, a quote, `l` hashes, a tab: the elaborator model refuses iff `m < n` and `l = n`, and otherwise reports no module, no prelude, no import; the Lake model reports no module, no prelude, no import (for every text starting with `r`). | proved | `fam_refused_by_elaborator_model_iff`, `rawScan_famTail`, `lake_model_reads_nothing_from_r_inputs` |

Quoted inputs are the `String` literals of the theorems.

## Open

* **S1'.** Missing, in order: (1) a model of `each_import` of the Rust draft
  `merci/src/lean/header.rs` (SHA-256
  `da8b6b7d350d974ccf04dc79505b3838fc8f3ff300576019dae2e535d447700f`, untracked, not in this
  tree; with `comment_end`, `Cursor::skip`, `Cursor::keyword`, `Cursor::module_name`,
  `Cursor::first_token` and `lex::token`); (2) a simulation lemma: after each directive the
  Rust model accepts, `kRead`'s state stands at a suffix `t` of the input and `pRead`'s
  position at `crlf t`, with the same records, the same module and prelude bits and no
  pending error; (3) for each way
  the Rust model ends an accepted header (end of input; a token that starts no directive,
  checked by `first_token` when there is no `prelude` and no import), the lemma that both
  models end there without error. With (1) to (3), `Sound` follows from
  `sound_iff_below_bothAgree`; refusals need no lemma (`sound_of_refusing_more`). Lemma (2)
  ties the Rust model's name scan to `leanIdRest`, which `id_rest` as read does not match
  at U+208A to U+208F (`rustIdRestOld_ne_iff`).
* `pRead` returns `outside` on part of the input space, and `Sound` asks for `pRead s =
  .accept h`; a reader accepting an input where `pRead` is `outside` is not sound in this
  sense, whatever the production elaborator does there.

## Observations from running real `lean`

Separate from the theorems: runs of the production binary beside the models, not
theorems. What they show is agreement on the inputs run, not that the models equal the
readers.

`Compare.lean` projects each production reader as the models report. Lake's reader:
`ParseImports.main` after `ParseImports.whitespace`, refused on an error, the prelude bit
from two `keywordCore` probes, the two implicit `Init` records dropped; an import whose name
is empty or has a numeric component is counted as unusable. The elaborator's reader:
`Parser.parseHeader`, refused on any error message; otherwise the header node must have the
plain shape, checked node by node: kind `Parser.Module.header` with three children; an
empty `null` node or a `null` node holding exactly `moduleTk` (resp. `prelude`) with the atom
`module` (resp. `prelude`); a `null` node of `Parser.Module.import` nodes, each with six
children: `public`?, `meta`? as the same optional-keyword shape, the atom `import`, `all`?,
an identifier node whose name is nonempty with string components, and an empty partial
trailing dot. Any other shape, an antiquotation or a splice among them, is counted as
unusable. The 4.31.0 grammar (`Parser/Module/Syntax.lean`) has no other header modifier to
project. For each input `Compare.lean` compares the outcome of `kRead` with Lake's and of
`pRead` with the elaborator's, refusals included; inputs where `pRead` is `outside` are
counted and not compared.

The corpus is generated by `Compare.lean` itself, from lists written in its source:

| Family | Inputs | Default run | Full run |
| --- | --- | --- | --- |
| `probes` | the intake's 142 hand probes, as literals | all | all |
| `adapter` | 16 adapter regression cases, as literals, each with an expected elaborator-adapter class: an antiquotation or splice at each projected position (whole header; `module`, by `$x` and `$[module]?`; `prelude`, `$x:prelude` and a splice; one import directive, `$x` and a `many` splice; `public`, `meta`, `all`, each as `$x:kw` and a splice; the identifier; the partial trailing dot), 15 expected unusable; and `"module%$x\nimport A"`, expected accepted as module with no import (the header parser has no `%` token) | all | all |
| `model` | 38 elaborator-model regression cases, as literals, each with an expected class of `pRead`: trivia after the partial trailing dot (space, line comment, block comment, newline), followed by nothing, an identifier or `$x`, expected refused (12); `"import A.$x"` and `"import A$x"`, expected `outside` (2); a string or a number at a directive start after an import, expected accepted with that import (2); a string or a number where `all` or the identifier must stand, expected refused (3); a `$` followed by a tab, an unterminated block comment, a space or `%`, at the `module` and `prelude` positions, in the atomic prefix, at `all`, at the identifier, after the identifier and after the dot, each expected refused or accepted as the source does (19) | all | all |
| `bundle` | the bundle's bounded families, regenerated from the rules of its `_cases.py`: comments over `/`, `-`, `x` up to length 6 in five frames, raw-string and lookahead products, name and modifier products, three anchors (7,488) | all | all |
| `raw` | `fam n m l`, `1 ≤ n ≤ 16`, `0 ≤ m, l ≤ 16` (4,624) | all | all |
| `pairs` | every two-character word over `pairAlphabet` (ASCII 0 to 127 and nine others), each in four frames: with and without a leading `"module\n"`, followed by a tab or by nothing (75,076) | every 8th word | all |
| `triples` | every three-character word over `tripleAlphabet` (40 characters), same frames (256,000) | every 8th word | all |
| `scalar-continuation` | `"import A"` + c + `"\n"`, every Unicode scalar c (1,112,064) | code points divisible by 128 | all |
| `scalar-name-start` | `"import "` + c + `"\n"` (1,112,064) | same | all |
| `scalar-first-token` | c + `"\t"` (1,112,064) | same | all |

Commands, from this directory, with a build directory outside the tree:

    B=$(mktemp -d)
    L=~/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean
    $L -R . -o "$B/HeaderReaders.olean" HeaderReaders.lean
    LEAN_PATH="$B" $L --run Compare.lean          # default run
    LEAN_PATH="$B" $L --run Compare.lean full     # full run

`-R .` names the module `HeaderReaders`; `LEAN_PATH` lets `import HeaderReaders` find the
`.olean`, beside the toolchain's own library. `Compare.lean dump FAMILY` prints one family's
inputs (a dump that prints nothing exits 2). Any other argument list prints the usage to
standard error and exits 2. A run exits 1, and names what failed, if any comparison
differed or ran out of fuel, an adapter or model case missed its expected class, a family's
`outside` count differs from the table `expectedOutside` in `Compare.lean`, or the token
tables differ; it exits 0 otherwise. A change to the model that moves inputs into or out of
its fragment must update `expectedOutside`, for the default and the full run.

The adapter and model cases are counted twice: each is checked against its expected class
(lines `adapter cases` and `model cases` of the output), and each also runs through the
model comparison as family `adapter` or `model`. There the 15 antiquotation cases of
`adapter` and the 2 `outside` cases of `model` are `outside` for `pRead` and so are not
compared on the elaborator side; the 36 other `model` cases are.

Both runs below used a copy of the staged files exported with `git checkout-index` into an
empty scratch directory, on the binary with SHA-256 `1b370cfc…` (full hash above), on a
shared machine; `Compare.lean` had SHA-256
`4480f988190cede36d3a2fd60114e77874737aaabb8a872cf252a394438d800e` and `HeaderReaders.lean`
`f6cee8156e787d4bc7fd6703030df4e81675d5f11aebd3eb0d208a29712d9406`. Each printed the
token-table check `same list: true` (241 entries each), `adapter cases: 16, expected class
met: 16, not met: 0`, `model cases: 38, expected class met: 38, not met: 0` and `outside
counts: 0 families differ from the expected table`, and exited 0.

Default run: 61.3 s wall, 44.9 s user (load average 38 at the start, 35 at the end);
building the `.olean` took 30.9 s wall before it.

| Family | Cases | Lake model: equal / differ / noFuel | Elaborator model: outside / equal / differ (unusable) / noFuel |
| --- | --- | --- | --- |
| `probes` | 142 | 142 / 0 / 0 | 4 / 138 / 0 (0) / 0 |
| `adapter` | 16 | 16 / 0 / 0 | 15 / 1 / 0 (0) / 0 |
| `model` | 38 | 38 / 0 / 0 | 2 / 36 / 0 (0) / 0 |
| `bundle` | 7,488 | 7,488 / 0 / 0 | 218 / 7,270 / 0 (0) / 0 |
| `raw` | 4,624 | 4,624 / 0 / 0 | 0 / 4,624 / 0 (0) / 0 |
| `pairs` | 9,388 | 9,388 / 0 / 0 | 894 / 8,494 / 0 (0) / 0 |
| `triples` | 32,000 | 32,000 / 0 / 0 | 3,616 / 28,384 / 0 (0) / 0 |
| `scalar-continuation` | 8,688 | 8,688 / 0 / 0 | 0 / 8,688 / 0 (0) / 0 |
| `scalar-name-start` | 8,688 | 8,688 / 0 / 0 | 0 / 8,688 / 0 (0) / 0 |
| `scalar-first-token` | 8,688 | 8,688 / 0 / 0 | 0 / 8,688 / 0 (0) / 0 |
| total | 79,760 | 79,760 / 0 / 0 | 4,749 / 75,011 / 0 (0) / 0 |

Full run: 4,638.7 s wall, 2,542.6 s user (load average 33 at the start, 62 at the end).

| Family | Cases | Lake model: equal / differ / noFuel | Elaborator model: outside / equal / differ (unusable) / noFuel |
| --- | --- | --- | --- |
| `probes` | 142 | 142 / 0 / 0 | 4 / 138 / 0 (0) / 0 |
| `adapter` | 16 | 16 / 0 / 0 | 15 / 1 / 0 (0) / 0 |
| `model` | 38 | 38 / 0 / 0 | 2 / 36 / 0 (0) / 0 |
| `bundle` | 7,488 | 7,488 / 0 / 0 | 218 / 7,270 / 0 (0) / 0 |
| `raw` | 4,624 | 4,624 / 0 / 0 | 0 / 4,624 / 0 (0) / 0 |
| `pairs` | 75,076 | 75,076 / 0 / 0 | 7,132 / 67,944 / 0 (0) / 0 |
| `triples` | 256,000 | 256,000 / 0 / 0 | 28,968 / 227,032 / 0 (0) / 0 |
| `scalar-continuation` | 1,112,064 | 1,112,064 / 0 / 0 | 1 / 1,112,063 / 0 (0) / 0 |
| `scalar-name-start` | 1,112,064 | 1,112,064 / 0 / 0 | 0 / 1,112,064 / 0 (0) / 0 |
| `scalar-first-token` | 1,112,064 | 1,112,064 / 0 / 0 | 12 / 1,112,052 / 0 (0) / 0 |
| total | 3,679,576 | 3,679,576 / 0 / 0 | 36,352 / 3,643,224 / 0 (0) / 0 |

On these inputs no outcome differed and no fuel ran out; this is agreement on the inputs
run, not a statement that the models equal the readers.

Both runs also print the production readers' outcomes on sixteen fixed inputs:

* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import /-x--/ A"`: Lake reader `module false, prelude false, imports []`, elaborator reader `module false, prelude false, imports [["A"] exported]`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"module\nimport alloy"`: Lake reader `module true, prelude false, imports [["oy"] all]`, elaborator reader `module true, prelude false, imports [["alloy"]]`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"/-x--/x-/ import A"`: Lake reader `module false, prelude false, imports [["A"] exported]`, elaborator reader `module false, prelude false, imports []`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"importFoo"`: Lake reader `module false, prelude false, imports [["Foo"] exported]`, elaborator reader `module false, prelude false, imports []`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"module\nimport allA"`: Lake reader `module true, prelude false, imports [["A"] all]`, elaborator reader `module true, prelude false, imports [["allA"]]`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"module\npublicimport A"`: Lake reader `module true, prelude false, imports [["A"] exported]`, elaborator reader `module true, prelude false, imports []`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import\u0009A"`: Lake reader `module false, prelude false, imports []`, elaborator reader `refused`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import /- x"`: Lake reader `module false, prelude false, imports []`, elaborator reader `refused`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import A\nimport\u0009B"`: Lake reader `module false, prelude false, imports [["A"] exported]`, elaborator reader `module false, prelude false, imports [["A"] exported]`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import A."`: Lake reader `module false, prelude false, imports [["A"] exported]`, elaborator reader `refused`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import A.1"`: Lake reader `module false, prelude false, imports [["A"] exported]`, elaborator reader `refused`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import def"`: Lake reader `module false, prelude false, imports [["def"] exported]`, elaborator reader `refused`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"preludeX"`: Lake reader `module false, prelude true, imports []`, elaborator reader `module false, prelude false, imports []`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"import A₊"`: Lake reader `module false, prelude false, imports [["A"] exported]`, elaborator reader `module false, prelude false, imports [["A"] exported]`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"r#\"\"x\"#\u0009"`: Lake reader `module false, prelude false, imports []`, elaborator reader `refused`
* on lean 4.31.0 (binary sha256 1b370cfc…), input `"r#\"\"#x\"#\u0009"`: Lake reader `module false, prelude false, imports []`, elaborator reader `module false, prelude false, imports []`

## Axiom report

`#print axioms`, for every theorem in the table:

* none: `leanLetterLike_is_core`, `leanSubScriptAlnum_is_core`, `leanIdFirst_is_core`,
  `leanIdRest_is_core`, `rustIdRestOld_admits_208a`, `agreeing_alphabet_cannot_distinguish`,
  `fuzz_alphabet_in_agreement_set`;
* `propext` only: `map_is_local`;
* `propext`, `Quot.sound`: `rustIdFirst_eq_leanIdFirst`, `kFin_flat`, `pFin_flat`,
  `flat_prologue_closes_both`, `scanners_close_alike_without_dash_dash_slash`;
* `propext`, `Classical.choice`, `Quot.sound`: every other theorem in the table (21), and
  `kIdRestFast_eq_leanIdRest`.

## Check

From this directory, with the Lean 4.31.0 toolchain binary (no Lake):

    ~/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean HeaderReaders.lean

It exits 0 and prints the axiom report. The comparison commands are under "Observations".
