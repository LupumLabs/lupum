# Design of 0.3.0: one envelope, one store

Accepted on 23 December 2026 as the plan for the slices in `roadmap.md`, and built since. It had these changes:

- **No compatibility.** There is one format, the current one. Any other version is refused by
  the general rule, and nothing here knows of a past release. No format is frozen until the
  owner says so.
- **Views owe nothing to the old collections** but the promises in (c). The old ones measure
  cost only.
- Slice 1 lands after the shared conformance script, like every slice that changes the
  collections. Building it first is what tests the riskiest assumption.
- Version numbers move when a release is made, not before.
- **Plainer names** came last, and this text has the older ones: `Print` is now `Fingerprint`,
  `spell` and `read` of `Canonical` are `encode` and `decode`, and each `Limits` and `Error` says
  whose it is. The changelog lists those that 0.2 had.

Source paths are those of ca9d43d. It was written from reading the code. The figures are estimates, except the two computed collisions in (a) and (b) and what (g) calls measured.

## Recommendation

Build it as decided, with two amendments:

1. **Views must not trust digests while the claimant lacks anything.** `Domain::changes_since` finds missed removals by a 64-bit sum (`src/domain/mod.rs:454-472`), which can be forged. See (c).
2. **Do not keep today's text snapshot body.** It embeds a Minerva format and spends 16 bytes per visible character (`src/wire.rs:41, 80-92`). Make a snapshot a whole-history change.

**Biggest risk:** the views may break a promise or cost too much. Slice 1 proves or kills that without touching bytes.

**Weak reasons in the decisions**

- *"Empty deltas" as a reason for the move.* Collection removals always mint a dot, so for honest peers equal seen-sets already imply equal state. The old set could extend its shortcut (`rhapsody/src/set.rs`, `changes_since`) without a new store. The better reasons are one codec, one refusal surface, bounded keys, and set edits that stop visiting every key.
- *Proofs.* The proven admission functions will guard nothing that ships until `DotRuns` and preview/commit are proven.

## (a) Envelope

Integers are big-endian and fixed width.

| Offset | Bytes | Field |
|---|---|---|
| 0 | 4 | `RHAP` |
| 4 | 1 | version `0x01` |
| 5 | 1 | family |
| 6 | 1 | kind |
| 7 | 16 or 40 | text: document u128. Others: object u128, domain u128, generation u64 |
| then | n | body |
| end | 4 | CRC-32/ISO-HDLC of every byte before it |

| Family | Code | Kind | Code |
|---|---|---|---|
| register | 1 | change | 1 |
| set | 2 | claim | 2 |
| map | 3 | snapshot | 3 |
| text | 4 | abridged claim (records only) | 4 |
| records (application domain) | 5 | checkpoint (text only, never sent) | 5 |

Code 0 is never assigned, and 6 and up are free.

**Order of checks**
1. Caller's byte cap, then magic.
2. For a frame of this version, family and kind known, the length bound of its kind.
3. Checksum.
4. Version, family and kind, then the body, which must end exactly.

Checking the checksum before reporting an unknown code separates "another version" from "damaged". There is no total-length field, because transports delimit frames and the end is exact.

**Errors.** One `FrameError` replaces `FrameError`, `WireError` and most of `CodecError`: `UnknownVersion(u8)`, `UnknownFamily(u8)`, `UnknownKind{family, kind}`, `Unexpected{family, kind}`, `InvalidFormat`, `ChecksumMismatch`, `BufferUnavailable`, `Invalid(Error)`.

**Maximum sizes.** S = stations, R = runs, L = live, I = item bytes, n = retained text elements.

| Frame | Bound | At the maximum |
|---|---|---|
| text change or snapshot | 35 + 42n | 42,000,035 |
| text claim | 35 + 28n | 28,000,035 |
| collection change or snapshot | 59 + 20(2R+L) + L·max(21, 17+I) | 70,336,571 |
| collection claim | 59 + 20(R+S) | 1,392,699 |
| abridged claim | 67 + 40S | 163,907 |

R bounds the history that a replica holds, not the runs of a change. An answer tells what one history has and another lacks. The gaps of both cut that, so it has up to 2R runs. It also leaves out live dots that its claimant has seen, and a preview tells alone those that it retires. Each can split a run in two, which makes 2R+L. The decoder allows that many at the binding maxima, whatever the limits of the receiver, which judge the merged state alone. A Rust test needs an answer with more runs than `max_runs` whose merged state fits.

S bounds the stations that runs name too, in a change and in a claim. No row counts them, so the decoder does as it reads. An honest sender tells only of events that it has seen, so it never needs more.

A row is 21 bytes when withheld and 17+I when told; test the bound with small items and withheld rows. The collection column uses the binding maxima (S 4,096, R 65,536, L 16,384, I 4,096) and fits the existing 72 MiB cap. A map entry spells its key length, key and value within one I.

An abridged claim is bounded by S because `Domain::abridged_claim` admits to one prefix for each station. `Claim::Abridged` can hold any `Holdings`, so encoding and decoding both refuse a second run for a station and a run that starts past counter 1, with a fixture for each. Records frames and checkpoints have no bound of their own: the caller's byte cap and `max_checkpoint_bytes` apply.

**Nesting.** No frame contains another. Journal records should embed a change *body*, not a frame. Keep CRC-32C outside them, because the record's CRC-32 lead still sits inside.

One case remains: a user's item may itself be a frame. A big-endian CRC-32 trailer leaves 16 of 32 bits against swapping one valid inner frame for another. Ordinary damage is still caught in full. Document the rule: whatever wraps a frame uses another polynomial.

*Strongest argument against:* fixed-width rows are permanent, and varints would shrink small changes. I still prefer them, since canonical decoding stays trivial and the header dominates small frames.

## (b) Domain frames

| Body | Layout |
|---|---|
| change | u32 count, runs (station u32, first u64, last u64); u32 count, rows (station u32, counter u64, tag u8, then print u64 if tag 0, or u32 length and item if tag 1) |
| snapshot | the same, with no tag 0 rows |
| claim | u32 count, runs; u32 count, digests (station u32, live u64, sum u64) |
| abridged claim | whole print u64; the rest of a claim, with at most one run for each station, which starts at counter 1 |
| text change | u32 count, insertion runs as today; u32 count, removed runs as today (`src/wire.rs:43-54`) |
| text snapshot | a text change that is the complete history |
| text claim | today's claim body |

Rows ascend. Runs accept one spelling through `DotRuns::push` (`src/dots.rs:260`). Every told dot lies in a run. A digest has `live >= 1` and no more live dots than that station has seen.

**Records as bytes.** Add one trait and leave `Record` unchanged, so existing implementers still compile:

```rust
pub trait Canonical: Record + Sized {
    fn spell(&self, out: &mut Vec<u8>);
    fn read(bytes: &[u8]) -> Option<Self>;
}
```

Canonical means that `read` inverts `spell`, each value has one spelling, and `print() == Print::of(spelling)`. The decoder spells each item again and compares the bytes, so a `read` that normalises fails closed. Comparing prints would not do, since two byte strings can share one. It then checks the print as a rule of its own. A Rust test needs a `read` that normalises. The polymorphism is real: byte strings, map entries and application records. The trait replaces the sealed `OwnedBytes`.

**`fora` keeps its own frames.** They are published, carry a clock horizon, pack into datagrams and lend bodies (`src/wire.rs` there).

*Strongest argument against:* the records family then has no real consumer on day one. It is still cheap, because collections use the same codec.

### Live counts and the blind spot

- **In rhapsode it is already closed.** `Digest` is `(live, sum)`, where `sum` is a *wrapping sum* of mixes, not an XOR; XOR occurs only inside `mix` (`src/domain/print.rs`). A record whose print equals `counter * 0x9e3779b97f4a7c15` has a mix of zero, so retiring it leaves the sum alone. The count exposes it (`tests/domain.rs:628`). I computed such a record for counter 1: bytes `41909b17f75798e0`.
- **What the count closes:** every one-sided retirement, since a strict subset has fewer live dots.
- **What it does not close:** two-sided differences of equal count and equal sum, and two records under one dot with equal prints. I computed a pair: `approved` at counter 1 and the bytes `72656a65637465649e4fab021130f251` at counter 2 have equal mixes. If one replica retired the first and the other retired the second, their digests match.

`Holdings::print` folds in counts too (`src/domain/claim.rs`), so an abridged claim shows what an exact one does, unless two of these 64-bit prints collide.

## (c) Register and set over the domain

**Records.** A register's record is its value and a set's record is its key. Prints are `Print::of` over the spelling. Never use `core::hash::Hash`: it varies by word size and byte order, so a wasm32 peer would report false conflicts.

**Index.** `BTreeMap<K, Dots>` lives in the view, beside the domain. It is rebuilt on restore and updated between `ready()` and `commit()`, as `Ready` is documented to allow (`src/domain/preview.rs:71-75`).

**One path for local edits, batches and receives.** Build a `Change`, `preview`, check the key limits, `ready`, update the index, `commit`. An edit is offered in two steps so bindings can drop their full private copy:

```rust
let edit = set.prepare(vec![SetEdit::Insert(key)])?; // checked, nothing changed
let frame = edit.change().to_bytes(bounds)?;         // may fail, still nothing changed
let applied = edit.commit();                         // cannot fail
```

A register edit still sends the whole state, as `assign` does today. `Preview::change()` is only a delta. A peer that lost a change in between would then show a version that the writer had replaced (`rhapsody/tests/frontend.rs:844`).

**The answering rule**
- If the claimant has seen everything held here, answer by digests, which is normally empty.
- Otherwise retell *every* retired run. To do so, call `changes_beyond` with `Digest::new(u64::MAX, 0)` for each local station.

This is exact without trusting digests, by one invariant: **whoever has seen every event has seen every retirement.** An edit that retires what others may have seen mints an event for the retirement, and then one for what it adds. So an insertion of a present key, and `put` in (f), is a removal and an insertion, and takes two counters. With one event for both, a later removal could name the new addition alone. Two replicas that lost different replacements would then have equal seen-sets, unequal keys and, with a forged pair, equal digests. A register needs no second event, since each of its edits tells the whole state. The views must therefore never expose `Change::split`. That holds for histories made by the views alone. A hand-built change can retire a dot without teaching a new one. Digests catch most of those once the seen-sets match, but not the pair in (b): peers with equal digests stay silent although they differ. As today, a truthful sender is a premise, and the documentation of `receive` must say so.

*Strongest argument against:* a catch-up answer carries every retired run, 20 bytes each and up to R+L of them: 1,638,400 bytes at the maxima, of which splitting around live keys accounts for 327,680.

**What a loss can show.** A change tells what its own edit replaced, not what earlier ones did. So until a claim is answered, a replica that lost an edit can still show what that edit had replaced or removed: a key after its removal, or an older addition or version beside a newer one of the same writer. A claim ends it once a peer that has the lost edit answers, if the answer fits the limits of the replica. A register never shows this, because each of its edits tells the whole state. The documentation of `receive` says so, and that a host must exchange claims, not changes alone. Retiring such records on arrival is no way out: it would be derived from a record that another replica may never have had, and two replicas with equal seen-sets could then differ.

**Empty edits.** An edit that adds nothing and ends nothing that others may have seen makes no event and spends no counter: removing an absent key, clearing what is empty, or removing what the same batch added, which never left its writer. A batch without events has an empty change, and succeeds even for a writer with no counter left. `Applied::events` has one entry for each edit: the run of dots it made, whose last dot is that of what it adds, or `None`.

**Limits.** Defaults: live 16,384; stations 1,024; runs 65,536; keys 16,384; versions per key 1,024. They bound the state that a batch leaves, by the same check as for a received change, and nothing on the way there, so the order of edits to different keys never decides whether a batch fits. A batch has no ceiling of its own: it is a `Vec`, so its caller has already bounded it. Counters are checked first, so a spent writer gets `Exhausted` even if a limit is exceeded too.

**Errors.** `ScopeMismatch`, `WriterBehind`, the domain's `Conflict`, `CounterExhausted` and `LimitExceeded`, which also covers keys and versions per key. Their `code` is the name of the variant, in every language.

**What differs from the old collections**
1. Gaps are limited as runs, not single dots.
2. An incoming change is no longer refused for its own sparseness, only for the merged result (`frontend.rs`, `a_compact_full_state_fits_where_a_sparse_change_does_not` flips).
3. Inserting a present key replaces the additions it observed, as two events. So a writer holds at most one of its own for each key.
4. `changes_since` loses its visit budget, mode and full-state fallback. An answer suits its claimant only; use a snapshot for anyone else.
5. Equal peers get an empty answer even after removals.
6. A claim ahead of the local writer is refused, as text does.
7. Keys and values must implement `Canonical`.
8. `kernel()`, `try_from_kernel` and `try_from_parts` go.
9. A set may hold several equal key objects, one per dot plus the index's.
10. The order of refusals changes.
11. Limits judge only the state that a batch leaves.
12. An edit that changes nothing for others is no event.

What stays: a concurrent insertion survives a removal, concurrent versions are kept, and a batch applies whole or not at all.

## (d) Versions

One version byte, which stays `0x01` until 1.0 freezes the format. Until then the package version tells of a change: replicas that exchange frames, and a process that opens a checkpoint, must run the same minor version, and no decoder can check that. A whole frame with any other byte, within the caller's byte cap, is `UnknownVersion`, whatever its length, and a damaged one is `ChecksumMismatch`. A checkpoint is different, because its journal follows it and only its own version says where it ends: another version byte there is `UnknownVersion` before any checksum. Every refusal comes before anything is written or cut off. There is no conversion, no negotiation and no table of old tags. When the format changes before 1.0, change it in place, regenerate `frames.json`, and raise the minor version of the package, not the byte.

## (e) What remains of `rhapsody`

**The engine.** `dots`, `domain` and `collections`, without a frame, a file or a binding. `rhapsode` depends on it, re-exports it and adds the frames: `domain::Frames`, and the trait `collections::Frame`, since inherent `to_bytes` cannot be given to the types of another crate.

**What the proofs read,** until they are pointed at the engine:
- `rhapsody/src/core.rs`: `ensure_count`, `check_context`, `check_state`, `preflight_context`, `preflight_local_context` and the four roots (lines 249-289), under the same module path.
- From `common.rs`: `Limits`, `Error`, `Resource`, `Identity` and `ElementId`.

`Owner`, both old collections and their codec go.

**No proof reads this copy yet.** `horatio` in `lupum` checks four captured `.lean` files. Its `provenance.json` names the hash of `lupum`'s own `rhapsody/src/core.rs`, and nothing enforces it. The script that extracted them was deleted in `caf57c1be`. The nine functions are byte-identical in all three copies, while the files differ. To extract again, restore a script in `lupum`, point it here, and renew the captures with their provenance. With Minerva 0.3.141 the Station proofs need ruling R-192 first. The next targets are `DotRuns` and the domain's preview and commit, which ship. When they are proven, `core.rs` and `common.rs` go.

## (f) `ObservedMap`

- **Record:** `Entry{key, value}`, spelled as u32 key length, key, value.
- **`put`** replaces every version of the key it observed, as two events if there is one. See the invariant in (c).
- **`remove`** retires the observed versions and mints an event. A concurrent write it had not seen survives, so the key reappears with only that value.
- **After a loss** the rule of (c) holds: until a claim is answered, a replica can show what a lost edit had replaced. If B gets the first and third of A's three puts, it shows both values, and the first alone once A removes the key. Reading hides nothing, since hiding the first would only bring it back at the removal. The model has this delivery, and a claim that ends it.
- **Bounds:** live entries, keys, and stored versions per key, all checked before commit.

*Strongest argument against tight bounds:* a change refused for a bound stays refused until some peer resolves the key, so replicas stay apart meanwhile.

```rust
map.put(key, value)?; map.remove(&key)?; map.apply_batch(edits)?;
map.get(&key) // Read::{Empty, One, Concurrent}
map.versions(&key); map.keys(); map.len(); map.contains(&key);
map.claim(); map.changes_since(&claim)?; map.receive(&change)?; map.snapshot();
```

- Python: `m = ObservedMap(7, exclusive_station=1); m.put(b"k", b"v"); m.get(b"k")`
- Node.js: `const m = new ObservedMap(7n, { exclusiveStation: 1 }); m.put(key, value); m.get(key)`
- Ruby: `m = Rhapsode::ObservedMap.new(7, exclusive_station: 1); m.put("k", "v"); m.get("k")`

**Room for later:** a last-writer-wins register is a record `(stamp, value)` read as the greatest `(stamp, dot)`. A counter is one live total per station, summed. Both are new families with no domain change.

## (g) Costs

Sizes are derived from B-tree node layouts, not measured.

| Operation | Against the old collections | Why |
|---|---|---|
| register, one value | about 1,060 B, was 780 B | three trees instead of two |
| set, per key | about 160 B, was 480 B | no `DotSet` per key, but the key handle is held twice |
| register assign | slower | print, three trees, copy of seen runs |
| set edit, receive | faster | no visit to every held key |
| binding edit | faster | no full private copy |
| restore, decode | slower | a print per item, index build, checksum |
| answer to a claim | similar when behind, empty when level | retired runs come from walking live records |

**Measured** with `tests/collections_cost.rs`, a benchmark that slice 1 adds, against ca9d43d and before the second event of (c): a set edit or receive costs 0.5 to 0.9 of the old at one key, 0.10 to 0.15 at 100, and 3 µs against 800 at 10,000, in under a third of the memory from 100 keys. Registers pay: the first assign after a restore takes 1.0 µs for 0.6, a restore 0.6 for 0.2, an answer to a peer behind 1.1 for 0.5, and 256 for 54 and 409 for 142 at 1,000 versions. Heap is 1.3 times the old. These costs are accepted, because an honest register holds few versions, and no longer hold up the slice.

**Text snapshots:** a whole-history change may take at most twice the time of the old body to decode. Best and median CPU milliseconds, old (`1705f60`, on Minerva 0.3.14) and new (on 0.3.141) taking turns on a shared machine at a load of 20 to 80. Times vary with that load, so the last column compares instructions at 1,000,000:

| Shape | 100,000 old | new | ratio | 1,000,000 old | new | ratio | instructions |
|---|---|---|---|---|---|---|---|
| one long run | 102 / 108 | 1.5 / 2.1 | 0.01 / 0.02 | 1,130 / 1,321 | 22 / 28 | 0.02 / 0.02 | 0.02 |
| typed backwards | 131 / 165 | 154 / 181 | 1.18 / 1.10 | 1,463 / 1,889 | 1,758 / 2,057 | 1.20 / 1.09 | 1.05 |
| alternating | 151 / 159 | 134 / 179 | 0.89 / 1.13 | 1,421 / 1,966 | 1,900 / 2,223 | 1.34 / 1.13 | 1.06 |
| small edits | 114 / 180 | 111 / 144 | 0.97 / 0.80 | 2,198 / 2,489 | 1,694 / 2,176 | 0.77 / 0.87 | 0.86 |
| every second deleted | 101 / 122 | 95 / 122 | 0.94 / 1.00 | 1,231 / 1,645 | 1,140 / 1,652 | 0.93 / 1.00 | 1.02 |
| one element a station | 175 / 228 | 108 / 136 | 0.62 / 0.60 | 2,212 / 2,625 | 1,248 / 1,528 | **0.56 / 0.58** | 0.66 |

On 0.3.14 the last row took 1.86 / 1.81 in the same runs and 2.01 / 1.96 in earlier ones, because Minerva searched all siblings twice for the place of each. It now looks at the last sibling first.

There is one way to build a text: runs at the origin are woven at once, and all others wait apart for one rebuild. Texts that many stations began at once and others went on with pay for it: a million elements take 1.33 / 1.41 if one of them is a reply, and 1.15 / 1.27 if half are. A long text with later edits in it takes 0.60 / 0.53.

To repeat: `cargo test --release --test snapshot_cost -- --ignored --nocapture`, here and with that file copied into the older commit, under the names that its header gives. It prints wall time, so the machine has to be idle. For the CPU times and instructions here, the clock in the test was replaced by macOS's `CLOCK_THREAD_CPUTIME_ID` and the `ri_instructions` of `proc_pid_rusage`, read before and after each case. Old and new were built beforehand and ran in turns.

**Edits:** best and median CPU milliseconds of the cases in `tests/edit_cost.rs`, measured like the table above. The deletes are scattered over 200,000 characters.

| Edits | on 0.3.14 | on 0.3.141 | ratio | bytes retained | allocated |
|---|---|---|---|---|---|
| 10,000 by two peers in turn at one caret | 2,186 / 2,746 | 37 / 50 | 0.02 / 0.02 | 9.7 MB, as before | 34 MB, as before |
| 10,000 by one writer in turn at two carets | 1,064 / 1,396 | 18 / 26 | 0.02 / 0.02 | 4.8 MB, as before | 8.6 MB, as before |
| one own delete | 10 / 14 | 0.02 / 0.02 | 0.001 | 560 B, was 3.8 MB | 4 kB, was 3.8 MB |
| one delete of a peer | 10 / 13 | 0.01 / 0.01 | 0.001 | 560 B, was 3.8 MB | 4 kB, was 3.8 MB |
| 1,000 own deletes | 12 / 16 | 2.1 / 2.5 | 0.18 / 0.16 | 80 kB, was 4.0 MB | 3.6 MB, was 5.9 MB |
| 1,000 deletes of a peer | 12 / 16 | 1.9 / 2.8 | 0.16 / 0.17 | 80 kB, was 4.0 MB | 3.6 MB, was 5.9 MB |

A snapshot no longer remembers the caret of the last insertion, since finding an anchor takes logarithmic time. Typing, appending and replaying a journal take 0.97 to 1.08 of the median time without it, and at most 1.05 of the instructions. One case got dearer with 0.3.141: 20,000 replacements at one caret take 1.11 of the instructions.

Runs in `DotSet` help text and `fora`, not the views, which already use `DotRuns`.

## (h) Slices

**Carrying behaviour across the move**

- **Model** (`rhapsody/tests/model.rs`): copy it to `collections.rs` with a new `Methods` table, and keep both running until slice 8. Express each change in (c) as a named rule in `Model::{counts, check, edit, receive, answer}`, so every rule is one reviewable line. Drop its `Rc::ptr_eq` check for sets (change 9). Add the map as a third `Kind`.
- **Conformance script:** land it on `dev` against today's code first. After that, a wire slice may change only regenerated frame bytes, and a slice that changes any other expected line must say which rule of this design asks for it.

| # | Slice | Gate | Lines | Needs |
|---|---|---|---|---|
| 1 | **Register and set views**, in process, no bytes: `src/collections/*`, `prepare`/`commit`, answering rule. **Proves or kills the riskiest assumption** | model; benchmarks in (g); a test with the forged pair | 650 + tests | none |
| 2 | **Envelope:** header, `FrameError`, text change, claim and snapshot | other versions refused; truncation and bit-flip tests | 350 | the script |
| 3 | **Domain frames** and `Canonical` | round trips; one spelling only; allocation bounded by input | 450 | 2 |
| 4 | **Text snapshot as whole-history change** | equal snapshot after decode; time gate in (g) | 150 | 2 |
| 5 | **Durable:** checkpoint in the envelope, manifest and changes embedded as bodies, `Store::append` required of every store | a checkpoint of another version, with and without a journal, refused with the file untouched; crash tests | 200 | 2, 4 |
| 6 | **`ObservedMap`** in Rust | model's third kind; bounds; remove against concurrent put | 350 | 1 |
| 7 | **Switch-over:** collection frames, `peek`, `rhapsode::collections` on the views, `rhapsody` dependency dropped | conformance script; new golden frames | 400 | 1, 3, 6 |
| 7a, b, c | **Python, Node.js, Ruby:** drop `rhapsody`, use `prepare`, add the map | conformance script in each | 350 each | 7 |
| 8 | **The engine moves into `rhapsody`**, and its old collections go | roots byte-identical; conformance script in all four languages | mostly renames, then -2,900 | 7a-c |
| 9 | **Documents:** format, READMEs, changelog | all of the above | docs | all |

Line counts are estimates. Slices 1 and 2 run in parallel, then 3 and 4 beside 6, then the three bindings together.

**No `Update`.** One entry point for every family wants the limits of a frame before anyone knows which object it is for, and it leaves out claims. `peek` returns the family, kind and scope instead, and the host picks the replica and its decoder. The decoder of a change reads a snapshot as well, so every type has one `receive`.

*Strongest argument against it:* a host with several families writes the `match` itself. It has to pick the replica there anyway.

**Not verified:** the other memory and speed figures, and line counts.
