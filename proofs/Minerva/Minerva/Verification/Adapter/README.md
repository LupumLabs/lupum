# Adapter correspondence

This subject states the meaning of one supplied adapter instance over
the pinned Charon/Aeneas extraction of the proof-local validator
(`MinervaExtract/Adapter`, root `adapter.validate`). See
[the extraction lane](../../../../MinervaExtract/Adapter/mod.adoc) for the
table schema, the product encoding, and the three checks per pair.

| Leaf | Content |
| --- | --- |
| `Semantics` | Product ids, silent and letter steps, `Reach`, open and marked languages, the receptiveness rule, and `Static`, one field per table check. The `cuts` field puts every input Letter row at a quiescent state; the `budget` field requires room for one pair. |
| `Sets` | Total specifications of the generated bitset helpers under `Static`: closure, letter targets, quiescent states, marks, the three checks at one pair, `known`, and the witness word. |
| `Tables` | `check_tables` returns `ok`, and `Ok` exactly when `Static` holds; one lemma per table checker. |
| `Search` | What an `ok` result of the search means. Each visited pair holds the sets that both sides reach on the word along its parent chain; the pairs follow breadth-first order within the budget; a failed check carries a located shortest witness; a full search gives `Exhausted`; the visited pairs are distinct and reachable, so at an exhaustion the budget is below the number of reachable pairs; a completed search covers every word and visits exactly the reachable pairs. The count is at most the product of the two one-sided counts and at most `widthBound`, a closed form of the table header; it is below `widthBound` with two or more memories or with a non-Letter row. |
| `Proofs` | The twenty-three theorems at the `validate` root, from `validate_sound` to `validate_decides_max`, and the measures behind `validate_total`. |
| `Transfer` | Each side as a `Transition.OpenLanguage` system, the H monitor, `CommonInputs`, `WellFormed` for both sides, `validate_exact`, and the non-exactness theorems for `NonExact`. It also holds the generic reading of the instance in `Transition.Adapter`, its two bisimulations, and `adapterExact_of_validate`; that reading stays in this leaf. |
| `Examples` | Six instances run through the generated code with `#guard`: one `Exact`, one `NonExact`, two `Invalid` (a rank defect and a zero budget), one `Exhausted`, and `decoupled`, which attains `widthBound` = 49 with one memory: budget 49 gives `Exact`, and budget 48 gives `Exhausted`. These are tests, not theorems. |

Every public value of each leaf has an exact axiom guard; the counts are in
`module-guard-counts.tsv`. `Examples` stays outside the public imports.

## Theorems

- `validate_sound`: an `Exact` result implies `Static`, `Receptive`, and
  `LanguagesEqual`. At each anchor, H and C x T have the same open prefix
  language and, for each mark, the same marked language.
- `validate_nonexact`: a `NonExact a w m` result implies `Static`, `a` in
  range, and `Distinguishes`. Both sides admit `w` at anchor `a`, and after `w`
  the letter or mark `m` holds on one side only.
- `validate_nonexact_shortest`: a `NonExact a w m` result gives a shortest
  witness. No word shorter than `w` distinguishes the sides at anchor `a`, with
  any mismatch. Receptiveness is not needed.
- `validate_invalid`: an `Invalid` result implies that the instance is not
  `WellFormed`, that is `Static` and `Receptive`. A table defect breaks
  `Static`. An `Enabling` defect names two quiescent states after one word
  that disagree on an input.
- `validate_exhausted`: an `Exhausted a n` result implies `Static`, `a` in
  range, and `n` equal to the budget. Nothing about exactness follows.
- `validate_exhausted_count`: an `Exhausted a n` result implies that the
  budget is below the number of pairs reachable at anchor `a`, the pairs of
  state sets that both sides reach on one word that both sides admit.
- `complete_budget`: a budget of at least the number of pairs reachable at
  anchor `a` never gives `Exhausted` at `a`.
- `validate_not_exhausted`: a budget of at least that number at every anchor
  in range never gives `Exhausted`.
- `validate_decides`: under `Static`, `Receptive`, and `LanguagesEqual`, such a
  budget gives `Exact`.
- `budget_of_complete`: an `Exact` result implies that at every anchor in range
  the number of reachable pairs is at most the budget.
- `validate_count_before`: under `Static`, every result bounds that number by
  the budget at each anchor before its anchor. `budget_before_nonexact`,
  `budget_before_exhausted`, and `budget_before_enabling` read it for each
  verdict. At a `NonExact` anchor nothing about the number follows.
- `validate_exact_iff`: under `Static`, `Receptive`, and `LanguagesEqual`, the
  result is `Exact` exactly when the budget is at least the number at every
  anchor in range.
- `validate_exhausted_iff`: under the same premises, the result is
  `Exhausted a n` exactly when `a` is the least anchor whose number is above
  the budget and `n` is the budget.
- `reachable_ncard_le_width` (in `Search`): under `Static`, at an anchor in
  range, the number is at most `widthBound`, that is
  `(2^N_H - 1)(2^(N_C k) - 1)`. `reachable_ncard_lt_width`: it is below
  `widthBound` with two or more memories or with a non-Letter row.
- `validate_not_exhausted_width`: a budget of at least `widthBound` never
  gives `Exhausted`.
- `validate_decides_width`: under `Static`, `Receptive`, and `LanguagesEqual`,
  a budget of at least `widthBound` gives `Exact`. `validate_decides_pair` does
  the same with the one-sided product `pairBound`, and `validate_decides_max`
  with a budget of `Usize.max` when `N_H + N_C k <= 32`.
- `validate_complete`: under `Static`, `Receptive`, and `LanguagesEqual`, each
  `ok` result is `Exact` or `Exhausted`.
- `validate_total`: `validate` returns `ok` on every instance.
  `validate_ne_div` (no divergence) follows from it.
- `validate_exact`: an `Exact` result gives `Exactness.Exact` at every anchor
  for the H monitor `legal i a`, which admits an input `x` after `w` when H
  admits `w ++ [x]`. Under every context over that monitor, H and C x T have
  the same finite and infinite outcomes.
- `validate_nonexact_not_exact`: a `NonExact a w m` result refutes
  `Exactness.Exact` at anchor `a` for every common monitor under which both
  sides are `WellFormed` at `a`. `validate_nonexact_not_exact_canonical` gives
  this for the H monitor under `Receptive` and `CommonInputs`; the verdict
  establishes neither. `validate_nonexact_input`: a mismatch on an input letter
  refutes `CommonInputs`.
- `adapterExact_of_validate`: an `Exact` result gives
  `Transition.Adapter.AdapterExact` for the generic reading of the instance.
  At every anchor in range, under every context over the H monitor, the
  generic H system and the generic product C x T have the same finite and
  infinite outcomes.

`Transfer` reads side `s` as `system i s` over product ids: Letter rows give
letter steps, every other row gives a silent step, and letters below `inputs`
are inputs. `reach_iff`, `open_iff`, and `marked_iff` identify its languages with
those of `Semantics`. `wellFormed` derives the five premises of Theorem V from
`Static`, `Receptive`, and `CommonInputs`: at each anchor, the two sides admit
the same input extensions of each word. `LanguagesEqual` gives `CommonInputs`.
For H, the generic `Receptive` comes from the checker's rule and the cut check.
For C x T, it also uses `CommonInputs`: an input legal for H is open on C x T,
the cut check puts the enabling state at a cut, and the checker's rule moves
the input to every quiescent state of that word. The cut check gives
`InputsAtCuts`, rank decrease gives silent progress, the finite row list gives
finite branching, and the mark check gives marked terminals.

For a `NonExact` verdict, `languages_of_exact` gives the necessity direction:
exactness at the anchor would give equal open and marked languages there, and
the witness refutes them. That direction needs the unbounded context class and
a nonempty alphabet. A mismatch on an input letter refutes `CommonInputs`; then
`validate_nonexact_not_exact_canonical` holds vacuously, and the verdict shows
a failed premise, not non-exactness.

The generic reading puts the tables into `Transition.Adapter` over `ℕ`.
`canonicalOf` takes the Letter and Silent rows of H, `plantOf` takes every row
kind of C, and `transducerOf` reads the T tables with the defaults of
`Semantics`; `anchorsOf` holds the anchors in range, and `legalOf` is the H
monitor of a generic anchor. Under `Static`, equality is a bisimulation between
H over product ids and `canonicalOf`, and `Pid` (the id `c * k + m` with
`m < k`) is one between C x T over product ids and the generic product. Both
keep marks up to `toMark`. Without `Static`, an adapter row of H has no generic
reading, and a table entry at or above `memories` moves the product id to
another plant state. The premises of Theorem V transport along the two
bisimulations (`Integration.OpenLanguageSpine.wellFormed_of_bisimulation`);
finite branching transports because each related generic state is a function
of the product id. The languages transport by `openLanguagesEqual_of_bisimilar`
and `marked_map_iff_of_bisimulation`, and `adapterExact_iff` then gives
`adapterExact_of_validate`.

The search is proved totally correct. `Vec.push` fails at `Usize.max`
entries, but the search pushes a pair only while it holds fewer than `budget`
pairs, and `budget` is a `usize`. Each loop has a decreasing measure; the
measure of the search loop is `2 * (budget - length) + (length - cursor)`, plus
one before a stop. Thus `validate_total` holds, and the verdict theorems state
what each `ok` result means. `Exhausted` is the only inconclusive verdict: it
names the anchor and reports the budget, and the budget is below the number of
pairs reachable at that anchor. A completed search visits exactly the reachable
pairs (`explored_count`). Thus an `Exact` verdict bounds their number by the
budget at every anchor, and the anchor of `Exhausted` is the least anchor whose
number is above the budget. The hypotheses of `complete_budget` and of the
budget theorems are on the natural value of the `usize` budget; `widthBound` is
a natural number.

## Not established

- No theorem computes the number of reachable pairs. The sharp bound
  `(2^N_H - 1)(2^(N_C k) - 1)` (`widthBound`) is proved and computable from the
  header; `decoupled` attains it with one memory, and the count is below it with
  two or more memories or with a non-Letter row. The one-sided product
  `pairBound` is proved complete but is not computed in Lean. Nothing is stated
  when a count or `widthBound` is above `Usize.max`. An `Exhausted` verdict
  states neither exactness nor non-exactness.
- Nothing is stated for bounded contexts. A `NonExact` verdict refutes
  exactness only for a common monitor under which both sides are `WellFormed`;
  the verdict does not establish `Receptive` or `CommonInputs`.
- No synthesis of an adapter and no bounded adapter search.
- No accessor authority or encoding ownership. The tables are trusted input.
- Charon/Aeneas translation adequacy is assumed. It stays assumed under claim
  `ADAPTER-VALIDATOR-GENERATED-MODEL`.

## Verification

From `proofs/`: `./verify-lean.sh Minerva Adapter`. From the repository root:
`cargo test --locked --test proof_hygiene`. The generated model is checked by
`proofs/MinervaExtract/extract-adapter.sh`.
