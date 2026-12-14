# Source-bound finite sequence families

These optional leaves relate the actual generated `vav::sequence_family`
operations to the existing finite-code, sequence-readout and descent contracts.
The constructor computes compatibility from the exact captured source. No native
field supplies a desired profile, correctness law, callback or source hash.
Import specific leaves; no public aggregate exports this owner or its examples.

## Construction and supplied values

`Row` in `Model` records one selector result for every submitted tail, in order,
using the source's original captures. It includes unreachable tails.
`SelectorsTotal` is a separate input-provenance/termination proposition for the
existing selectors. The Vave bridge derives it from `RecordsChecked`; capture
scope alone does not establish that premise. Neither proposition is stored in
the native `Family`.

`Rows.row_total` proves the actual generated traversal returns exactly such a
row. `same_rows_eq` proves the actual length/index comparison loop decides
equality of the complete ordered rows. Equal aggregate observations such as OR
are insufficient. Equal rows can belong to different sources or captures and
do not make evidence transferable between those source owners.

`Construction` proves entry-count totality, exact success, overflow and exhausted
allowance. The constructor checks `2 * tails.len()` for machine overflow, then
the entry allowance, before traversing either row. `new_entry_refusal` needs no
selector-totality or code-validity premise and retains both exact Code operands.
After funded traversal, collapsed rows require equal code cardinalities.
`new_total` classifies every returning outcome under selector totality and the
two existing `VavFinite.Code.Wf` premises, retaining source, Codes, actual rows,
derived collapse and compatibility on success. `new_success_sound` is separate
from `new_complete`, which establishes acceptance with sufficient allowance and
compatible actual rows. Ordinary refusal retains both original Codes and its
precise overflow, entry-limit or incompatible-width error.

Generated raw records can forge Rust's private fields. `Family.Wf` therefore
retains recursive finite-code validity, complete rows, the computed collapse
bit and collapsed cardinality equality. The entry allowance bounds newly stored
logical entries, not bytes, source construction, selector work or allocator
capacity. Existing finite-code node/depth and machine-width restrictions remain
owned by `VavFinite`.

`Api` refines actual count-selected normalization and same-count decoding using
the chosen finite normalizers. A successful bound result retains its exact
family, supplied witness, supplied count and returned Normal. Both raw round
trips hold. Totality and inner Shape/Index refusal remain distinct from the
outer Aeneas Result. An empty fibre creates no inhabitant. The native API accepts
a supplied Value rather than an arbitrary Normal and adds no cross-count
transport operation or new dependent producer result.

## Actual receipt contact

`Receipt` inverts the canonical `bound_record` and both `record_for_tail`
getters against the indexed committed journal prefix. Its `Contact` retains
the precise occurrence, Ok tag, full resource snapshot, actual record witness,
same-source tail and bound selector. It neither searches by receipt equality
nor confuses a record length or journal count with the resource-prefix length.
Paused and stopped wrappers retain their original `AtCut`, `StoppedAt` or
`EndAt` relations; a terminal non-Ok receipt supplies no successful record.

`Sequence` connects complete constructor-derived rows to the existing
`SequenceReadout.build` and derives `SequenceDescent.checkSource`. With sufficient
entry allowance, actual constructor acceptance agrees with that independently
owned compatibility decision. `NormalizedContact` combines actual successful
normalization with the getter's same-source receipt and fixes
`count = resource.prefix.length`. The run/end adapters preserve the original
admission, captures, prepared plan, journal, `RunReadout`, `EndAt` and ordered
trace. Payloads remain supplied. Current ownership, returning calls, frame room,
refusal recovery and fault behavior keep their existing separate premises.

`Sequence.Native` covers the actual Vave adapter. Both `successful_for_tail`
getters construct a private `SuccessfulStage` from the exact prepared source and
indexed journal occurrence. Its domain is the successful producer for an admitted
tail; the final invocation has no following tail. `successful_iff` and the paused
and stopped getter laws retain the source, producer index, Ok tag and complete
resource snapshot. `SuccessfulStage::family` consumes that view and constructs
the generic family from its own source, so the interface accepts no alternate
source or preconstructed family. Exact construction refusals preserve the
submitted Code operands through the existing generic refusal.

The concrete `ReceiptFamily::normalize` derives the count from that snapshot
and calls the existing finite normalizer through the read-only `Family::code`
selector. Its private `ReceiptNormal` retains the actual family, receipt,
producer index, derived count and returned Normal; decoding uses the same family
and count. `Native.normalize_contact` derives the existing `NormalizedContact`
and same-count round trip from actual getter, construction and normalization
returns. `Native.end_normalization` retains the original `EndAt` beside this
contact. Native shape/index refusals agree exactly with the selected finite code.
The generic supplied-witness/count normalization API is unchanged. These owner
proofs add no selected-registry claim or native identity/capability assurance.

## Retained occurrence replay control

[`LiveCutPayload`](../LiveCutPayload.lean) links the two-occurrence live-hiding
control to the first committed append of the submitted one-tail parity source.
Generated admission and capture retain that source with no captures. The
replay starts at an empty journal and pauses with exactly one successful
receipt. The paused store is the store returned by the generated commit for
that receipt. The paused journal and the stage getter both expose it at index
zero. Its actual snapshot contains `[false]`. The generated family selects
the width-two code, normalizes the snapshot bit at rank zero and decodes it
using the same receipt count. The singleton payload on the residual cut and
both concrete cuts is read from that snapshot. Its length is the retained cut
cardinality, and transport along the hidden edge preserves its content. The
record formed from the replayed tuple belongs to both signed extensions.

At the native limits (`prefix = 1`, `trace = 32`), the generated prepare
factory yields the same first receipt and committed store given the exact
ordered successful reservation calls and their content laws. These are premises
on the external allocator. The second append reaches `PrefixLimit` with the
store and provider intact. The Rust control reads the paused store through the
first receipt's renewed owner and checks the prefix `[false]` and full state
against the snapshot. A separate scripted replay at arbitrary limits allows
one provider call and then pauses on a storage denial. The hidden identity
event lives in the mathematical history.

```sh
cargo test --locked --offline -p vave --example sequence_family
cd proofs
lake build +Minerva.Verification.LiveCutPayload
```

## Vav records across safe live erasure

Safe erasure recovers the residual input profile from a fibre-constant profile
on actual futures. At each concrete future arrow, indexed source substitution
and the world comparison agree on the full labeled record, retaining its
supported witness, label, dependent length and ordered entries. This gives
the exact singleton return and agrees on every indexed read. Given a successful
checked `substitute_record` call, the rule also identifies the bound record's
complete observation and the result of the checked continuation.
[`LiveCutRecord`](../LiveCutRecord.lean)

`ReceiptReplay` carries the factory evidence for the same first receipt and
store. The receipt control supplies the committed snapshot bit at producer zero
to both captures of the Vav record code. The singleton read returns that bit at
both endpoints of the hidden step and in the residual record. Two supported
witnesses with equal empty payloads still give distinct records. Changing the
singleton entry makes the read at index zero disagree with the same receipt.
The original completion flag differs between the two concrete cuts that share
the same residual cut and record, ruling out a completion observer on that
residual pair.
[`LiveCutRecordReplay`](../LiveCutRecordReplay.lean)

The generated Vav `substitute_record` and `bind_record` calls instantiate the
comparison with a capture whose contents equal the committed receipt prefix.
At each concrete future, the bound witness, label, length and indexed reads
agree with the interpreted record.
[`LiveCutRecordNative`](../LiveCutRecordNative.lean)

`LiveCutRecord` imports `LiveCutWorlds`, `Vav.RecordWorld`, `Vav.RecordRead` and
`Vav.RecordContinuation`. `LiveCutRecordReplay` imports `LiveCutRecord` and
`LiveCutPayload`. `LiveCutRecordNative` imports `LiveCutRecordReplay`,
`Vav.RecordSubstitution` and `Vav.Checker.Canonical`. The verifier checks these
direct imports and walks the research and Vav provider dependencies. It
enforces opt-in access by walking the imports of all public library roots.
The existing `Minerva.Verification.*` glob builds all three record modules.

```sh
cd proofs
lake build +Minerva.Verification.LiveCutRecord +Minerva.Verification.LiveCutRecordReplay \
  +Minerva.Verification.LiveCutRecordNative
```

## Imports and controls

The exact direct import edges are:

| Leaf | Imports |
| --- | --- |
| `Model` | `Minerva.Verification.VavFinite.Api` |
| `Rows` | `Model` |
| `Construction` | `Rows` |
| `Api` | `Model` |
| `Examples` | `Construction`, `Api` |
| `Receipt` | `Minerva.Verification.Vave.SequenceDescent` |
| `Sequence` | `Api`, `Construction`, `Receipt` |
| `ReceiptExamples` | `Sequence`, `Desc.Prepared` |

The first five leaves form the Vav-only boundary. They cannot import the Vave
bridge, its providers or examples. The final three consume existing sequence
and receipt contracts; no foundation or existing provider gains a reverse edge.
Examples remain opt-in and outside public umbrellas. The existing recursive
`Minerva.Verification.*` Lake glob supplies build coverage without a new target.

`module-guard-counts.tsv` and `axioms.tsv` enumerate all 97 authored public roots:
Model 8, Rows 2, Construction 13, Api 12, Examples 8, Receipt 11, Sequence 29 and
ReceiptExamples 14. Every root has an exact axiom guard. Footprints are subsets
of `propext`, `Classical.choice` and `Quot.sound`, including smaller or empty
sets. The global enrollment must preserve this exact direct/transitive boundary
and both independently owned sequence/readout/descent inventories.

`Examples` checks zero entries, overflow precedence, ordered rows with equal OR,
early refusal retaining arbitrary Code operands, empty-source acceptance and
incompatible widths, actual retained normalization/decode, and zero fibres.
`ReceiptExamples` checks an actual generated commit/getter/normalization contact,
pause/stop retention, non-success exclusion, and wrong occurrence/count/source
controls. Four native-adapter controls distinguish outside tails, uncommitted
producers, entered non-success and forged Ok receipts missing their resource.
These are generated-model correspondence controls. Translation,
native borrowing/address identity, custody, allocation nonreturn, destruction,
unwinding, stack/cost and execution-progress adequacy remain explicit boundaries.
