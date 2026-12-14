# Rekeying observed-remove maps

A migration can combine keys and keep the underlying writes distinct.
For `Dotted<DotMap<K, DotFun<V>>>`, the dots under one key must be grouped
into a single child before construction. Repeating a key in
[`from_disjoint`](../../../../minerva/src/metis/causal_store/dot_map/mod.rs)
replaces that child and can lose an earlier write.

## Which migrations commute with delivery?

[DotMapRekey](DotMapRekey.lean) represents a covered frame by one cell per
dot. A cell is unseen, removed, or live at one key with one value. Assume
a migration preserves the entire global context and the set of live dots.

* `compatible_iff` considers all pairs that agree on the key and value of
  each shared live dot. Commutation is equivalent to mapping each binding
  by a function of its dot, key and value. Even a constant route is allowed.
* `pair_iff` tests such a function on a given ordered pair, including
  conflicts. At every shared live dot, the two target keys must be equal
  exactly when the two source keys are equal. No comparisons between
  distinct dots are needed.
* `characterization` considers all individually covered frames and assumes
  the old value type is nonempty. Commutation is equivalent to choosing an
  injective key map per dot, independent of the old value, and an arbitrary
  payload map. `complete_tests` reduces the law to holding each binding as
  a singleton receiver against its frame, plus pairs of singleton offers
  at the same dot. The latter probes include inconsistent assignments.

One dot suffices for both failure directions. If two frames place it under
different keys, each child sees the other frame's global cover and drops it.
Rekeying both to the same key before delivery preserves it. Conversely, a
shared key with two values keeps the receiver's value. Routing by those
values to different keys loses the dot. These pairs violate immutable write
identity. Disjointness within either frame alone does not exclude them.

[DotMapRekeyChildren](DotMapRekeyChildren.lean) checks the cell rule against
the generated pure and in-place `DotFun` child calls and the in-place
`DotSet` context merge, assuming canonical representations and normal,
identity-preserving clones. `captured_pair_iff` applies the exact test to
the returned families, given representations of both input families and
their regrouped images. Missing children denote empty stores. The outer
[map traversal](../../../../minerva/src/metis/causal_store/dot_map/store.rs),
grouping, cloning keys and admitting honest writes remain outside these
captures.

## How much can a one-bit display reveal?

[DotMapRekeyDisplay](DotMapRekeyDisplay.lean) uses the same cells with one
key and one value. The reader sees whether any dot survives. For each
inspectable prefix, combine the delivered frames starting from the empty
frame. `prefix_shows` proves that applying this cumulative frame gives the
same read. `absent_iff` says that each side must have removed every live dot
on the other side for the key to disappear.

Fix a common set of possible cumulative frames and allow every initial
assignment of unseen, removed and live. `separates_iff` gives the least
family that distinguishes all assignments. For each dot, cover every
other dot and inspect both of these cases.

| Treatment of the selected dot | The key is visible exactly when the dot was |
| --- | --- |
| Leave unseen | Live |
| Offer | Live or unseen |

Necessity follows by leaving every sibling live in two alternative initial
frames. Any sibling left uncovered masks the difference. At the remaining
dot, live versus unseen forces the first test and unseen versus removed
forces the second. `offers_alone_fail` shows why offering every dot and
reading the initial display can still fail on just two dots.

For a finite universe of n dots, `minimum_queries` gives exactly 2n distinct
cumulative frames, including zero for the empty universe. A code answering
all tests in a separating family with no other side information needs at
least 3^n values (`code_bound`), hence 3^n ≤ 2^b for b fixed bits
(`bits_bound`). This counts possible frames across a common language.
It does not assume one execution can realize every probe, or that any
particular transport admits all initial assignments and probes.

## What can a reader learn without rewinding?

Suppose m independent copies start in the same unknown state on n dots.
At most k dots are initially live. Every other dot can independently be
unseen or removed. Each observation delivers a frame to one copy, keeps
the merged result there and returns one bit of key presence. Delivering
the empty frame reads the current display. There is no reset, cloning
mid-run or access to a hidden payload or context.

[DotMapObservationAdaptive](DotMapObservationAdaptive.lean) proves that
**the minimum for exact recovery is min(n, k + 1) copies**. The
observer can interleave copies and choose each delivery from all earlier
replies. In particular, one copy cannot recover two unrestricted dots,
however many times the reader looks.

* For necessity, follow the decision tree on an all-live input, even
  if that input exceeds k. On each copy, keep one witness from the last
  cut that still shows the key. It survives every earlier cut because a
  removal is permanent. Keeping those witnesses live masks every choice
  of the other cells (`masked`). If m ≤ k and m < n, even restricting the
  other cells to unseen or removed leaves at least 2^(n − m) admitted
  states with identical reply streams and final guesses (`hidden_bits`).
* For sufficiency, [sweep](DotMapObservation.lean) the candidate dots in
  any order. At each dot, remove everything preceding it, inspect the
  remaining suffix, then offer the dot and read again. The last suffix
  visible before its offer starts at a live dot. Exclude that dot on the
  next copy. Once no suffix starts visible, each offer distinguishes
  unseen from removed. The proof constructs a finite decision tree, with
  no efficiency claim about representing the tree itself.

## When does feedback save copies?

[DotMapObservationFixed](DotMapObservationFixed.lean) allows arbitrary
finite delivery lists chosen in advance, with all intermediate replies
available. `fixed_iff` reduces existence of such lists to a condition on
rankings. For each dot and each set of at most k other dots, some ranking
must place that dot strictly after all of them. To see why, make the
other dots live and compare unseen with removed at the selected dot.
It must outlast all the blockers on one copy, so rank by time to first
removal. Conversely, sort by each ranking, break ties arbitrarily and
run the corresponding sweep.

For m ≤ k, fixed recovery requires one copy per dot (`fixed_small`).
For k < m < 2k, fixed recovery is possible exactly when n ≤ m + 1
(`fixed_threshold`). Give one dot priority on each copy and put the
extra dot second everywhere. With two extra dots, each needs at least k
copies ranking it above the other. Otherwise that rival and one maximum
per winning copy can mask it. Those two sets of copies must be disjoint.

| At most two initially live | Adaptive copies | Minimum fixed copies |
| --- | ---: | ---: |
| Four dots | 3 | 3 |
| Five dots | 3 | 4 |
| 2^(2^r) dots, r ≥ 1 | 3 | Between r + 1 and 2r + 2 |

The gap grows without bound. `fixed_bound` labels a dot by its comparison
patterns against rivals ranked no higher on a reference copy. Equal
labels would give two blockers that always hide one of the dots. This
allows at most 2^(2^(m − 1)) dots for m positive. In the other direction,
[DotMapObservationGrowth](DotMapObservationGrowth.lean) starts with
opposite orders on two dots. Representing dots by pairs squares the
capacity. Reuse each ranking lexicographically in both coordinates, then
add two rankings that use opposite orders in the two coordinates. These
handle the case where one blocker shares the selected dot's first
coordinate and the other differs there. The bounds meet within a factor
of two on this family (`gap`).

The admission bound concerns the initial live set only. The results
assume arbitrary valid messages on this dot universe, reliable replies
and independent identical copies. They do not grant a peer permission
to construct such messages or imply that ordinary replication provides
these copies.

For restricted messages, [permitted observations](permitted-observation-README.md)
characterizes the histories that conceal a distinction, the copy budgets
that recover shared secrets and the information an exact implementation
must retain across alternative plans.

## Checks

The [native controls](../../../../minerva/tests/dot_map_rekey.rs) compare
both Rust merge methods across 1,296 ordered two-dot frame pairs and three
rekeyings. The single-key control tests all 512 families of the nine
possible two-dot messages using actual key presence.
With at most two live dots, the native sweeps recover all 72 four-dot
states using three fixed orders and all 192 five-dot states using three
adaptive copies. Every triple of the 120 five-dot orders misses at least
one of 30 masked distinctions. Lean extends the obstruction to arbitrary
fixed delivery lists.

```sh
(cd proofs && lake build Minerva.Verification.DotMapRekey \
  Minerva.Verification.DotMapRekeyChildren Minerva.Verification.DotMapRekeyDisplay \
  Minerva.Verification.DotMapObservationGrowth)
cargo test --locked --all-features -p minerva --test dot_map_rekey -- --skip intuitif_operational_producer_fast_controls
```
