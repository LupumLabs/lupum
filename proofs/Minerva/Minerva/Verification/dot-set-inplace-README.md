# Generated in-place DotSet merge

This models the source as of `ce8cfe73e`, with a `BTreeSet` of exceptions, as in
minerva 0.3.14. The shipped `DotSet` holds runs, which nothing here covers yet.

`Minerva.Verification.DotSetInplace` proves correspondence for the existing
`DotSet::merge_from` body selected by the private owned extraction contact
`dot_set_merge_from_extraction_root`. The contact calls that method and returns
the updated left owner. The maintained Station lane captures its complete Entry
branches and loop through the unchanged pinned Charon/Aeneas pair.

`loop_eq_pure` follows the generated loop one source iteration at a time.
`merge_from_eq_pure` equates the complete generated Result with the existing pure
merge on every executable input, retaining matching modeled failure and divergence.
`merge_from_spec` constructs normal canonical support-union returns from canonical
inputs. `complete` constructs both generated normal returns and proves equality
of their entire represented contexts using canonical extensionality.

The three newly reached Entry value models live in the existing
`VersionVector.FunsExternal` collection boundary. Vacant insertion retains the
inserted row in the consumed cursor's backward fragment so the unchanged rebuild
preserves it. Occupied get observes the old value; occupied insertion returns that
old value and replaces only the selected row. Five general primitive laws retain
the exact returned values and rebuilt maps. `entry_update_eq` proves the full
consumed Entry/callback/writeback protocol equals the existing ordered insertion,
including callback failure and divergence. No new carrier or whole-set algorithm
is introduced.

The core imports only `Station.Extensionality` and its existing local closure.
`DotSetInplaceExamples` retains nine guarded controls: empty right, empty inputs,
new and existing stations, overlapping gapped rows, the retained logical right
observation, faulty identity vacant writeback and its distinction from correct
writeback, and occupied old-value/replacement reconstruction. Examples stay
outside public umbrellas. The existing `Minerva.Verification.*` Lake glob builds
both leaves; `verify-lean.sh` checks their exact imports and every local edge in
the Station closure. The owning guard table and hygiene tests pin all 19 names.
These are kernel-checked generated-model theorems. The new contact is enrolled
by its generated artifact and proof inventories; this slice creates no new
governed ledger claim.

`NativeCollectionModelAdequacy`, `TranslationAdequacy`, and
`SourceToBinaryPreservation` remain independent premises. The value models do
not establish native collection internals, allocation, shared/mutable loans,
drop/unwind or resource lifecycle. The source contact reaches only the context
coordinate used by Dotted and Composer. Their complete payload transitions,
full next-dot callers, native readers and frontend refusal/receipt/caller
correspondence remain separate. The logical retained-right control is not a
native resource-retention theorem. This enrollment does not extend the
`DOTSET-MERGE-EXACT` ledger contract or its pure-root scope.

`Rhapsody.Context.context_eq_inplace` and `complete_inplace` use the exact Result
equality to connect generated preflight insertion with the actual in-place merge.
See [the context composition boundary](Rhapsody/README.md).
The [next-dot read correspondence](dot-set-next-dot-README.md) supplies the local
fresh event below saturation; historical issuance, caller stability and frontend
exhaustion rejection remain independent.

From `proofs/`, run:

```sh
lake build Minerva.Verification.DotSetInplace Minerva.Verification.DotSetInplaceExamples
./verify-lean.sh Minerva.Verification.DotSetInplace Minerva.Verification.DotSetInplaceExamples
```

From the repository root, run:

```sh
cargo test --test proof_hygiene dot_set_inplace
```
