# Roadmap

One model for every type: a **writer** edits, each edit returns a **change**, a
**claim** says what a replica holds, and `changes_since(claim)` answers with
the rest. Snapshots carry complete history. Refusals are typed and leave the
state as it was.

`DurableText` differs in two ways. An edit returns a receipt, and
`changes_since` supplies the change. A refusal that proves the writer is behind
its peers also disables it until it recovers.

## Done

- Text and durable text speak changes and claims in Rust, Python, Node.js and Ruby.
  An edit costs the edit to send and apply. `DurableText` appends it to its
  checkpoint and folds the records when they have grown. `FileStore` writes only
  that record, after comparing the whole file. Neither needs snapshots to stay
  in sync.
- `tests/fixtures/conformance.json` is one script of steps that all four languages
  run, and `frames.json` beside it holds the frames that each must reproduce.
- `rhapsody::domain`: one history and one store from dots to records, with
  previewed commits, derived removals, digests, split changes and abridged
  claims. It knows nothing of what its records mean. `rhapsode::domain::Frames`
  carries them, and the object that they belong to, as bytes.
- The wheel scripts live in `py/release/`, and no package names a path of the machine
  that built it. `git archive` gives the public copy, see `.gitattributes`.
- Registers, sets and maps are views over a `Domain` in all four languages, with one claim,
  one snapshot and one refusal each. `prepare` checks a batch and moves nothing until `commit`.
- One header for every frame and for checkpoints, and `peek` reads whom a frame is for.
- One vocabulary in all four languages, each in its own case: `Scope`, `Manifest`, limits that
  start with `max_`, and a refusal whose code is the name of its Rust variant, from one `code()`
  in the crate. Only a refusal that a binding alone can make has a code of its own, as `Closed`.
- One workspace. `rhapsode` depends on the `rhapsody` in this tree, and an
  exported tree builds and packages without any other repository.

## Layout

Decided by the owner on 24 December 2026, with dependencies pointing one way:

| Crate | Owns | Depends on |
| --- | --- | --- |
| `minerva` | Dots, clocks, causal contexts, dot stores and their merge | |
| `rhapsody` | Dot runs, the domain, registers, sets and maps, what their changes and claims mean | `minerva` |
| `rhapsode` | Text, frames, durability, bindings, re-exports of `rhapsody` | both |

`rhapsode` is the one front, on crates.io, npm, PyPI, and RubyGems. `rhapsody` is published for
Rust hosts with a format of their own, and for `no_std`: it has no frames, no files and no
bindings.

Text stays in `rhapsode` for 0.3.0. The journal plans, encodes and replays edits through its
internals, and its limits are checked by the length of a frame. To move it, `rhapsody` would
have to publish them. First they need a boundary of their own.

The source is maintained in its own repository and distributed as `rhapsode/` in
`LupumLabs/lupum`, a nested workspace. Packages link there. A public copy leaves
out `.cargo/config.toml` and `AGENTS.md`, which describe one machine.

## 0.3.0, built and waiting for review

The owner's charter of 23 December 2026, as revised that day. Work lands on `dev`. Nothing is
uploaded, and the public copy in `lupum` is not touched, until this milestone is whole and
the owner asks for a release after reviewing it.

`design-0.3.0.md` beside this file has the byte layouts, the costs and the slices.

**No backwards compatibility for now.** One format, one version of every API, the current
one. Anything else is refused by the general rule. Code, tests and documents say nothing of
past releases, and no format is promised to last until the owner decides so. The version byte
stays `0x01` until 1.0, and the package version tells of a change.

### 1. Shared tests

One reference model serves all collections: `rhapsody/tests/collections.rs`. One script of steps
and expected frames is run by Rust, Python, Node.js and Ruby in place of four suites that
each say the same. It covers deltas to a claimant that already holds a surviving binding,
text order read back by an independent frame reader, refused batches and limits, and
`ChangeUnavailable`. Behaviour is stated apart from bytes, so that a new
format changes the bytes alone. Seeded faults decide whether a test may go: none that is
caught today may pass.

### 2. One front, one envelope

The `RHAP` header with version, family and kind, and the text frames' CRC-32, for text,
collections and the domain, whose claims and changes get canonical bytes. `peek` finds the
replica that a frame is for. Digests carry live counts, since fingerprints of retired records can
cancel to zero. The collection codecs move into `rhapsode`, and no binding names
`rhapsody`.

### 3. Collections over the domain

`MultiValueRegister` and `ObservedSet` become views over one `Domain`: one claim, one
snapshot, one refusal, bounded live entries, no rebuild of the whole on receive, and
nothing to send between equal peers. `ObservedMap` joins them: observed-remove keys over
multi-value registers, live keys and concurrent values both bounded. All four languages
offer all three. Text keeps its own store, because its characters depend on their anchors.

### 4. Reach

Minerva 0.3.141 is adopted. It finds the anchor of an insertion without walking the earlier
ones at that caret, and holds `DotSet` exceptions as runs. Taking turns at one place and
deleting from a long text are no longer known costs. `design-0.3.0.md` has the numbers.

Last-writer-wins registers, counters and a `wasm32` package join 0.3.0 only if they come
small and clean. Otherwise they wait. None of them is in it.

### Proofs

Decided: proofs live in `lupum`, and this repository exports fixtures to them. The
`*_extraction_root` functions in `rhapsody/src/core.rs`, and the types they use, stay as they
are until the targets there are updated, though nothing here calls them, see (e) in
`design-0.3.0.md`. First to prove are the rank law in `src/text/run.rs`, then `DotRuns` and the domain's
preview and commit. Joins and local edits preserve the rank law, so a change is checked
against its own anchors without walking the document.

Minerva keeps its sequence store and its API.

### With `fora`

`fora` 0.2.0 stays on the published 0.2.0 and no longer uses the claims and digests of a
domain, so neither repository waits for the other. `Domain::overlap`, which served its old
beacon, is gone.

## Known costs

- The domain keeps its history as runs, so a gap costs one run. `max_runs`
  bounds the gaps a domain will hold.
- Two records under one dot are reported when they meet, which is by the second
  exchange of claims, not the first. If the dot is retired before then, they are
  never reported. Detection compares fingerprints, which can collide.
- Concurrent insertions at one place share a sorted `Vec` in Minerva. An
  arrival moves those behind it, so a hub that hears from n writers one at a
  time does n² moves of 16 bytes. 65,536 writers cost 1.7 seconds in all.
- A claim lists every run of removed characters. Text edited in many small
  scattered deletions has larger claims. An unchanged peer could answer a
  digest instead.
- Tombstones are never collected. A shared history budget bounds them, and a
  fresh document ID resets it.

## Open doubts about durable commits

- No real power cut was tried. The suites ran on macOS, and on Linux on ext4.
- If a sync fails and the tail cannot be cut off, a later load may sync over lost bytes.
- A record can fit `max_checkpoint_bytes` where the whole checkpoint no longer does. The
  first commit after reopening then needs a higher cap.
- A store that always declines still has each small record built for it.
