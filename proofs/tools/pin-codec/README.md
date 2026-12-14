# Pin codec lab (the directory name `pin-codec` is a placeholder; rename freely)

A Lean 4.31.0 model of a pin file codec, core only, one file (`PinCodec.lean`), in an
isolated Lake package: a tool-side model, not a Minerva subject, kept out of the shared
`proofs` Lake project and out of `proofs/verify-lean.sh`. The question comes from the
brief that followed the intake
(`docs/lit-review/2026-12-07-verifying-a-checker-before-compiling-it-intake.typ`,
outside the tree: `docs/lit-review` is gitignored).

## What is modelled

* Format: the merci gate slice's pin (branch `claude/merci-lean`), embedded as
  `slicePin`, SHA-256 `14c51080ba710846d56028db4e86e05a65a0259fa6ac097aff19b34c4e55a90e`.
  The slice's file has changed since (SHA-256 `6bcad5b7...` when last read); the model
  was not checked against the newer file.
  The identity text `ident` is the first line of `slicePin` up to its 40 hex digits;
  rows are `path TAB digest LF`; no footer.
* Not modelled: dev's checked-in pin, embedded as `devPin` only as a refused input,
  SHA-256 `2d4a136c255816349358f24543ce7b05d31c9d7fe5fd768b04210010fdf31c85`; the
  report's fixture format.
* Definitions: `Record` (`origin`, `rows : List (path × digest)`); `WellFormed` (`origin`
  40 lowercase hex digits; rows non-empty; paths over `[A-Za-z0-9._/-]`, no `..`, every
  `/`-segment non-empty and not `.`; digests 64 lowercase hex digits; paths strictly
  increasing in byte order); `encode`; `decode` (final LF required, identity text
  stripped from line 1, other lines split at the first TAB, then `WellFormed` checked).
  Every function is total, and every recursive one is structural.

## Hypotheses

`SoundOnly d`: every record `d` returns is well formed. `Canonical d`:
`d b = some r -> encode r = b`. `Complete d`: `WellFormed r -> d (encode r) = some r`.
`Conforms d`: all three. `Collides d`: two distinct byte strings `d` reads as one record.
`Settled b`: any two sound and complete decoders read `b` alike, and every such reading
`r` has `encode r = b`. `hnc`: the hash `H` does not collide on the strings named in that
theorem. Rows marked "conditional" assume their `hnc`; see Idealizations.

| # | Statement (all hypotheses shown) | Status | Lean |
| --- | --- | --- | --- |
| H0 | Not every `SoundOnly` decoder is `Canonical`: `decodeLax` is `SoundOnly` and reads `b0` and `bLax` (b0 plus an unterminated row) as `r0`. | refuted with witness | `h0_refuted`, `decodeLax_soundOnly`, `decodeLax_collides`, `h0_hidden_row` |
| H1 | `decode b = some r -> encode r = b`; `Canonical (decodeBy ok)` for every check `ok`. | proved | `h1_canonical`, `decodeBy_canonical` |
| H2 | `WellFormed r -> decode (encode r) = some r`. | proved | `h2_complete`, `encode_frames`, `decode_complete` |
| H3a | `decode b1 = some r -> decode b2 = some r -> b1 = b2`. | proved | `h3_injective` |
| H3b | With `hnc` on `b1`, `b2`, `decode b1 = some r1`, `decode b2 = some r2`: `H b1 = H b2 <-> r1 = r2`. | proved, conditional | `h3_digest_binds` |
| H3c | `WellFormed r1 -> WellFormed r2 -> encode r1 = encode r2 -> r1 = r2`. | proved | `encode_injective` |
| H4 | `SoundOnly d` and `Collides d` for each relaxed decoder: no final LF, CRLF, uppercase hex lowered, blank row skipped, trailing LF dropped, duplicate rows merged, rows sorted, TAB runs and trailing TABs trimmed. | proved (witnesses) | `h4_no_final_lf`, `h4_crlf`, `h4_upper_hex`, `h4_blank_row`, `h4_trailing_lf`, `h4_duplicate`, `h4_unsorted`, `h4_shell_tabs` |
| H4' | `Canonical decodeAnyOrder` (sortedness unchecked); it reads `b0`, `b0swap`, `b0dup` as `r0`, `rSwap`, `rDup`, the latter two distinct from `r0`; `sameRows r0 rSwap` and `sameRows r0 rDup` are `true` (`sameRows_spec`: true means equal origins and equal row sets); `permRows r0 rSwap` is `true` and `permRows r0 rDup` is `false` (`permRows_spec`: true means equal origins and rows a permutation). | proved | `h4_order_finding`, `h4_order_finding_perm`, `sameRows_spec`, `permRows_spec` |
| H5 | `Admits digest pin tree`, every read path has a content in `tree`: every read path `p` has `lookup p pin.rows = some d` and every content at `p` has `digest` equal to `d`. No hypothesis on `digest`. | proved | `h5_admission` |
| H5' | For every `digest` whose outputs are 64 lowercase hex digits, there are a well-formed pin, a tree and reads with one-way inclusion, reads in the tree, and a read not covered. | refuted with witness | `h5_one_way_refuted`, `hex_digest_exists` |
| H6a | Paths of `tree` distinct: `Admits digest (pinOf digest o tree) tree`. | proved | `h6_every_tree_admits_its_pin` |
| H6b | For `digest` with 64-hex outputs: the pins computed from `tree₀` and `tree₁` are well formed and each admits its own tree; the trees have the same paths and differ (by definition, only in the content of `src/lib.rs`). The two pins may be equal. | proved | `h6_two_candidates` |
| H6d | The pins computed from `tree₀` and `tree₁` are equal iff the two contents of `src/lib.rs` have equal digests. No hypothesis on `digest`. | proved | `h6_pins_equal_iff` |
| H6c | For `digest` with 64-hex outputs, `digest "b" != digest "c"`, `hnc` on the two pin encodings: their `H` values differ. | proved, conditional | `h6_protected_pin_separates` |
| A1 | With `hnc` on `b1`, `b2` and `H b1 = H b2`: `b1 = b2` and `d b1 = d b2` for every `d`. Uses neither H1 nor H2. | proved, conditional | `authentication` |
| A2 | With `hnc` on `b0tabs`, `b0`: `decodeTabs b0tabs = decodeTabs b0` and `H b0tabs != H b0`. | proved, conditional | `authentication_without_canonicity` |
| U1 | `Conforms d -> d = decode`; two conforming decoders agree on every input; `Conforms decode`. | proved | `conforming_unique`, `conforming_agree`, `decode_conforms` |
| U2 | `Canonical decodeAny`, `decodeAny (ident ++ [LF]) = some ⟨[], []⟩`, and that record is not well formed. | proved (witness) | `canonical_not_sound` |
| U3 | If no well-formed `r` has `encode r = b`: some `SoundOnly`, `Complete` decoder reads `b` as `r0` while `decode b = none`. | proved | `reading_undetermined_off_encodings` |
| U4 | With `hnc` on `b`, `bHidden` and `H b = H bHidden`: `decodeNoFinalLF b = some rHidden`, `decodeLax b = some r0`, `decode b = none`; `rHidden` has a row for `src/main.rs`, `r0` has none. | proved, conditional | `authenticated_differential` |
| R1 | `decode b = some r -> H (encode r) = H b`, for every `H`. | proved | `renewal` |
| R2 | With `hnc` on `encode r0`, `b0tabs`: `decodeTabs b0tabs = some r0` and `H (encode r0) != H b0tabs`. | proved, conditional | `renewal_fails_without_canonicity` |
| S1 | `(exists r, WellFormed r and encode r = b) <-> exists r, decode b = some r`. | proved | `encodes_wellFormed_iff_decodes` |
| S2 | `Settled b <-> exists r, decode b = some r`. No hypothesis. | proved | `settled_iff_decode_accepts` |
| S3 | `SoundOnly d -> Canonical d -> d b = some r -> WellFormed r and decode b = some r and Settled b`. | proved | `approval_sound_canonical` |
| S4 | `decodeAny` accepts `ident ++ [LF]`, `decode` refuses it, and it is not `Settled`. | proved (witness) | `canonical_approval_not_settled` |
| S5 | With `hnc` on `b`, `b0`, `H b = H b0`, `decode b0 = some r0`, `Complete d`: `d b = some r0` and `encode r0 = b`. | proved, conditional | `approved_reading` |
| S6 | `bHidden` is not `Settled` (`decodeNoFinalLF` and `decodeLax` are sound, complete, and differ on it). | proved | `bHidden_not_settled`, `decodeLax_complete`, `decodeNoFinalLF_complete` |
| E1 | `decode slicePin` has 8 rows and re-encodes to `slicePin`; `slicePin` has 862 bytes. | proved (kernel evaluation) | `slice_pin_round_trip`, `slice_pin_length` |
| E2 | `decode devPin = none`; its unterminated tail is empty; stripping `ident` from its first line fails; its other lines parse to 7 rows, each row well formed, not sorted; 708 bytes. | proved (kernel evaluation) | `dev_pin_refused`, `dev_pin_length` |

On the brief's question (is a pin an authority only if its codec is canonical): A1
needs no codec property; S2 says bytes are `Settled` exactly when `decode` accepts them;
S3 and S4 say approval through a sound and canonical decoder yields settled bytes and
approval through a canonical one alone may not. An approval step that accepts bytes only
through `decode` yields settled bytes (corollary of `approval_sound_canonical` with
`decode_conforms`).

## Idealizations

* **Hash.** No theorem assumes a globally injective hash. The results that infer byte
  equality from hash equality, or hash inequality from byte inequality, take `hnc`,
  non-collision on the strings named there: H3b, H6c, A1, A2, U4, R2, S5. R1 holds for
  every `H`. For SHA-256, `hnc` is not a proved fact: it stands for the computational
  assumption that nobody finds two distinct inputs with one digest, under which an
  accepted candidate equals the approved bytes except with negligible probability. This
  lab does not formalize that argument.
* **File digests.** `digest : Bytes -> Bytes` is an opaque function; H5', H6b, H6c assume
  only that its outputs are 64 lowercase hex digits, and H6c that it separates two
  named contents.
* **Bytes.** Pins and file contents are `List UInt8` of any length; a tree is a list of
  `(path, content)` pairs. No file system, no I/O.

## Shell observations

Each line is one run of the named script lines, sourced by a scratch harness under
`/bin/bash` 3.2.57 against a scratch tree, on the script text whose SHA-256 is given, as
probed on 7 December 2026; the slice's file has changed since (SHA-256 `41a0ca1c...`
when last read) and the runs were not repeated on the newer text; nothing else is
claimed about the scripts.

Slice script, SHA-256 `f60911f048071b1f57ef4dbadee24367bbff869260e42ee758f8879a3f4779b4`
(its `preflight` function and its lines from `grep -c '^#' marcellus.pin` to
`done < marcellus.pin`), tree `merci/Cargo.toml`, `merci/src/lib.rs`, `merci/src/main.rs`:

* on `f60911f0`, input: identity row and three correct rows in byte order, final LF: accepted
* on `f60911f0`, input: the same without the final LF: refused
* on `f60911f0`, input: CR before every LF: refused
* on `f60911f0`, input: CR before the last LF only: refused
* on `f60911f0`, input: one digest in uppercase hex: refused
* on `f60911f0`, input: a blank line after the identity row: refused
* on `f60911f0`, input: one row duplicated: refused
* on `f60911f0`, input: rows out of byte order: accepted
* on `f60911f0`, input: an extra LF at the end: refused
* on `f60911f0`, input: two TABs between a path and its digest: accepted
* on `f60911f0`, input: a TAB after the first row's digest: accepted
* on `f60911f0`, input: a TAB after the last row's digest: accepted
* on `f60911f0`, input: three TABs between path and digest and two after: accepted
* on `f60911f0`, input: a TAB before a path: refused
* on `f60911f0`, input: a space before a TAB: refused
* on `f60911f0`, input: a space after the last digest: refused
* on `f60911f0`, input: a space after the identity row: refused
* on `f60911f0`, input: uppercase hex in the identity row's commit: refused
* on `f60911f0`, input: an extra line `#x` after the rows: refused
* on `f60911f0`, input: an extra line `#` after the rows: refused
* on `f60911f0`, input: an unterminated extra line `#junk`: refused
* on `f60911f0`, input: a third TAB-separated field: refused
* on `f60911f0`, input: a row with no digest field: refused
* on `f60911f0`, input: path `./Cargo.toml`: refused
* on `f60911f0`, input: path `src//lib.rs`: refused
* on `f60911f0`, input: extra file and row `src/a b.rs`: accepted
* on `f60911f0`, input: extra file and row `src/é.rs`: accepted
* on `f60911f0`, input: extra file and row `src/cr<CR>.rs`: accepted
* on `f60911f0`, input: extra file and row `src/a#b.rs`: accepted
* on `f60911f0`, input: extra file and row `src/a..b.rs`: refused

Dev's script, SHA-256 `fa816d11ff3b8de3efe1c59439faa24e594c04230152c67ae7056f1badfbe227`
(its lines from `grep -c '^#' marcellus.pin` to the identity check, and from
`expected_surface=` to `done < marcellus.pin`; the sibling-commit check skipped), tree
`sib/Cargo.toml`, `sib/src/lib.rs`, `sib/src/evil.rs`:

* on `fa816d11`, input: dev identity row and three correct rows, final LF: accepted
* on `fa816d11`, input: last row `src/evil.rs` with an all-zero digest, final LF: refused
* on `fa816d11`, input: the same without the final LF: accepted
* on `fa816d11`, input: last row `src/evil.rs` correct, no final LF: accepted
* on `fa816d11`, input: two TABs after one path, a TAB after another digest: accepted
* on `fa816d11`, input: rows out of byte order: accepted

## Not covered

* The scripts, beyond the runs above; the behaviour of `sed`, `grep`, `cut`, `sort`,
  `find`, `shasum`, `git` and bash's `read`, none of which is modelled.
* Any property of SHA-256.
* That two strictly sorted row lists with the same members are equal (would need `lt`
  shown a strict total order).
* Any Rust decoder; the correspondence between `decode` and an implementation.
* Edits to either pin after the embedded digests.

## How to check

From this directory, with the plain binary (no Lake):

    ~/.elan/toolchains/leanprover--lean4---v4.31.0/bin/lean PinCodec.lean

Expected: exit 0, no warnings, about 70 to 90 s. The `#print axioms` lines at the end
report `[propext, Classical.choice, Quot.sound]` or fewer for every theorem listed:
`h5_admission` `[propext]`, `h6_every_tree_admits_its_pin` `[propext, Quot.sound]`,
`authentication` and `hex_digest_exists` none. No `sorry`, no new axiom, no
`native_decide`; concrete witnesses by `decide +kernel`.
