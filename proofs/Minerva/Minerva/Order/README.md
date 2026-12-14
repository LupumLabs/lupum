# Order mathematics

## Typed-word coefficients

`PathCoefficients` owns generic covariant coefficient transport on Mathlib's
`Quiver.Path`, retaining typed endpoints, exact generator occurrences and empty
words. It supplies path-valued assignments, transport identity/composition,
generator-square propagation to complete words, transported word-sum telescoping,
and the degree-0/1 pullback cochain-map equation. Fibres may vary and maps may be
singular. The scalar assumption is only a Semiring, with additive-group module
fibres; no inverse or metric is used.

The foundation imports exactly `Mathlib.Combinatorics.Quiver.Path`,
`Mathlib.Algebra.Module.LinearMap.Basic`, and `Mathlib.Tactic.Abel`.
`PathCoefficientsExamples` imports the foundation and `Mathlib.LinearAlgebra.Prod`
for five separate controls: parallel occurrences, erasure to the empty typed
word, zero pullback on an erased edge, varying fibres with a singular comparison,
and a rejected generator square. The forty core and five example guards are
recorded in `path-coefficients-guard-counts.tsv`.

The `Minerva` and `Minerva.Order.*` Lake globs already build both leaves. Examples
remain outside public umbrellas. The import gate enrolls only the two
`PathCoefficients*` files and their exact direct imports; it does not enroll or
freeze other Order files. The dedicated proof-hygiene test checks this family's
guard counts, prefix enrollment and public theorem guards.

From `proofs/`, check the import gate with `./verify-lean.sh --check-imports-only`
and build the focused modules with:

```sh
./verify-lean.sh Minerva.Order.PathCoefficients Minerva.Order.PathCoefficientsExamples
```

The repository's proof-hygiene target
includes `path_coefficient_guard_inventory_and_theorems_match_sources`.

The mathematical premises are a typed path-valued assignment and generator
comparison squares. These laws do not establish a native or generated Vav
interpretation, successful value-table attachment, runtime admission, state/error
channels, resource budgets, owner correspondence or affine readiness. They use
the existing Mathlib path carrier without replacing the repository's Spine or
claiming its implementation correspondence. Such a bridge requires its own
explicit occurrence and endpoint relation. Cohomology, matrices, metrics,
harmonics and spectra are outside this foundation. Partial execution and changing
success domains require the separate contract before a runtime cochain
claim can be made.

## Configuration-indexed successful executions

`SuccessExecution` owns a quiver indexed by a supplied configuration family and
success relation. Every edge retains its particular structural occurrence and
its exact source and successor configurations. Structural erasure preserves
endpoints, path length and composition, including loops, parallel occurrences
and empty words. Indexing the vertex type by the relation keeps different
success domains distinct even when their configuration families agree.

Constant coefficient fibres with identity transport use a generic Semiring and
an additive-group module. The transported sum and degree-0/1 cochain equation
hold for a supplied typed `WordAssignment`; they do not assert that its image
words were obtained from native execution or an intended structural substitution.
No determinism, completeness of the success domain, authority or metric is inferred.

The foundation imports only `Minerva.Order.PathCoefficients`. The optional
`Minerva.Integration.SuccessExecution` comparison constructs paths from recorded
steps in the existing `Minerva.Transition.Execution` carrier. It supplies the
exact structural word and endpoints without choosing intermediate configurations
from an existential success claim. Its fourteen example controls include empty
words, loops, parallel occurrences, absent success edges, unequal allowances,
recorded two-step execution and a nonzero transported word sum.

The nineteen foundation, ten comparison and fourteen example guards are recorded
with owner-qualified filenames in `../success-execution-guard-counts.tsv`.
The existing `Minerva.Order.*` and `Minerva.Integration.*` Lake globs build all
three leaves. No public umbrella imports the examples. The exact-import gate
and `success_execution_guard_inventory_and_theorems_match_sources` enroll this
family across its two owners. From `proofs/`, run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.SuccessExecution Minerva.Integration.SuccessExecution Minerva.Integration.SuccessExecutionExamples
```

Configurations, success proofs, recorded steps and the path assignment remain
supplied mathematical inputs. Source/native attachment, state and frame fidelity,
complete outcome channels, owner identity, domain coverage and application
legality require separate correspondence. Vav policy, matrices, cohomology,
harmonics and spectra are outside these leaves.

## Constructive finite support

`FiniteSupportConstructors` and `FiniteSupportMembership` own finite natural
support and station-tagged support on the existing `Finset` carrier. They use
explicit decidable equality, list deduplication, union and finite ranges; no
extracted scalar or implementation model enters either module. Their seven
public value guards and twelve membership/empty guards allow exactly `propext`
and `Quot.sound`.

`FiniteSupportCompatibility` separately proves exact equality with the original
library union, `List.toFinset`, `Finset.Icc` and `Finset.image` operations. Its
five guards retain `Classical.choice` through those original constants. Strict
support consumers import only the constructors or membership module. No global
instance or Mathlib declaration is changed. The existing `FiniteSupport` facade
and its legacy owner remain separate.

The existing `Minerva.Order.*` Lake glob builds all three leaves. Their exact
imports are enrolled by `verify-lean.sh`; owner-qualified guard counts are in
`../Verification/constructive-next-dot-support-guard-counts.tsv`. From `proofs/`,
run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.FiniteSupportConstructors Minerva.Order.FiniteSupportMembership Minerva.Order.FiniteSupportCompatibility
```

`Minerva.Verification.StationSupportCompatibility` owns the implementation-side
function equalities for Station's original represented-support and
`WholeCanonical` definitions. Scalar construction belongs separately to
`MinervaExtract/ScalarLiterals.lean`; neither boundary is generic Order mathematics.

## Exact observation on finite prefixes

`PrefixObservation` owns the materialized observer on the prefix tree of
edge lists. A witness diagram gives a type at every history and a transport
along every edge. The profile `R` is a parameter. The observer starts at `I` and
adds the transported support and the emitted witnesses at every edge.

- `available_eq` and `available_eq_iff`: the observer equals `R` at every
  history if and only if it agrees at the root and `R` obeys the one-edge law.
- `edgeBy_exact_iff`: with exactness at `p` and exact transport of the current
  support, exactness at `e :: p` is three inclusions. Without that transport
  premise, both directions fail.
- `available_subset` and `subset_available` split exactness into soundness
  and completeness.
- `exact_observer_iff`: an observer that sees only an input is exact if and
  only if equal inputs demand equal targets.
- `image_inter_scope`, `availableIn_eq`, `availableIn_eq_profile` and
  `availableIn_restrict`: when transports keep identities, the observer on
  filtered inputs is the filtered observer, and scopes compose by intersection.
  No injectivity is needed.

Supports are sets, not finite lists, so listability is not modeled. A scope is
an identity set. Joint observations and their restriction law, an occurrence
ledger, infinite runs and strategies are outside the module. The foundation
imports exactly `Mathlib.Data.Set.Image` and `Mathlib.Logic.Function.Basic`.
The thirty-one guards are recorded in `prefix-observation-guard-counts.tsv`.
The controls are in the research leaf
`Minerva.Experiments.FutureEvidence.ProfileScopeRestrictionExamples`, which
imports this module; the reverse import is forbidden.

`Minerva.Order` imports the module, and the `Minerva.Order.*` Lake glob builds
it. From `proofs/`, run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.PrefixObservation
```

The proof-hygiene target includes
`prefix_observation_guard_inventory_and_theorems_match_sources`.

## Straight-line programs and least chip-firing words

`StraightLine` owns acyclic straight-line programs: terminal rules and
concatenations of two earlier rules, start at the last rule. `expandAt` is total;
in a `Program` every concatenation is backward (`expandAt_concat`). The factor
lemma `card_factors_le`: for `2 ≤ ℓ`, the expansion has at most
`concatCount G * (ℓ - 1)` distinct factors of length `ℓ`. Each factor crosses the
boundary of one concatenation rule at one of `ℓ - 1` split points. Without
`2 ≤ ℓ` the bound fails (`one_letter_factors`). The module imports exactly
`Mathlib.Data.Finset.Card`.

`ChipStraightLineLowerBound` records Theorem N1. On the three-vertex
undirected chip rule with thresholds `m`, `m + 1`, `2` and order `a < b < h`,
the canonical word of the score `(2 (m + 1), 2 m, 2 m (m + 1))` is the block word
(`crt_star_multiCanon_eq`, `0 < m`). It has `m (m + 1)` distinct factors of length
`3 (m + 1) + 1` (`crt_card_factors`), so every straight-line program for it has at
least `m / 3` concatenation rules (`crt_star_canon_factor_lower_bound`, `3 ≤ m`).
The input has `O(log m)` bits. The module uses the landed `chipStep`,
`chip_commutingDiamond` and `multi_canon_lex`; it adds a greedy-run test
without a quota clause, not the capped-greedy characterization. No query
algorithm, simple-graph or order variant, or complexity statement. It imports
exactly `StraightLine` and `MinervaOrder.CanonicalWordsRepetition`.

`Minerva.Order` imports `StraightLine` but not the lower-bound leaf; the
`Minerva.Order.*` Lake glob builds both. The 24 and 50 guards are in
`straight-line-guard-counts.tsv` and `chip-straight-line-guard-counts.tsv`. From
`proofs/`, run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.StraightLine Minerva.Order.ChipStraightLineLowerBound
```

The proof-hygiene target includes
`straight_line_guard_inventory_and_theorems_match_sources`.

## Capped chip-firing closures and the capped greedy rule

`ChipCappedClosure` records slice CC1 (O64) and slice K1. The chip
language is `ofMachine (chip_commutingDiamond t out c)` with `[Fintype α]`.
After a legal word of score `s` the configuration is `c + A s` in ℤ, with
`A s v = ∑ u, s u (out u v - [u = v] t v)` (`config_eq_comparator`). If
`c + A h` is stable, every legal score is at most `h`
(`legal_score_le_comparator`); the proof uses only `0 ≤ out`. `close t out c b`
is the greatest attainable score below the cap `b`. `isClosure_iff_eq_close`:
it is the unique score in the box that is attainable and leaves every
unsaturated letter disabled. `close_eq_of_maximal_run` gives the run form. The
closure is monotone in the cap and in added chips. `chip_exchange` is the
chip-rule exchange, fact K4 prompt. K1,
`multiCanon_iff_capped_greedy`: for an attainable `p`, `multiCanon p = W`
exactly when `W` has score `p`, runs, and at each position no smaller letter
that has fired fewer than `p` times is enabled. The generic form
`multiCanon_iff_cappedRun` holds for every machine with the commuting diamond.
Pins on `Fin 2`: the path `a - b - s` (E6 at `M = 4`, the quota clause, two
closures, the endpoint obstruction) and the batching obstruction at `W = 4`. No
MEMBER algorithm, separator, transcript certificate, complexity statement or
Rust. It imports exactly `ChipStraightLineLowerBound` and
`MinervaOrder.CanonicalWordsRepetition`.

`Minerva.Order` does not import the leaf; the `Minerva.Order.*` Lake glob builds
it. The 60 guards are in `chip-capped-closure-guard-counts.tsv`. From
`proofs/`, run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.ChipCappedClosure
```

The proof-hygiene target includes
`chip_capped_closure_guard_inventory_and_theorems_match_sources`.

## The cap gadget

`ChipCappedClosureGadget` records slice O73 (Theorem A1, report
`R:169-210`). It reduces `close t out c b` to one uncapped stabilization. The
gadget is over `α ⊕ α`: `inl v` is the original, `inr v` its refund helper,
the sink is implicit. `capT t K` is `t v + K` and `K + 1`; `capOut out K` keeps
`out` and adds `K` edges between `inl v` and `inr v`; `capStart c b K` gives
`inl v` the buffer `K` when `b v ≠ 0` and `inr v` the chips `b v - 1`. A
zero-cap vertex gets no buffer and an empty helper; no vertex is deleted. The
hypothesis is outgoing balance, `OutBalanced t out`, not symmetry; undirected
degree-threshold rules satisfy it, so it is strictly more general than the
model of the report. `CapInv` is
the buffered or pending invariant of `R:185-200` (`capInv_of_legal`).
`close_eq_of_terminal`: a legal gadget word that no letter extends projects to
the closure. `stab` is the greatest attainable gadget score under the premises
of `le_stab`, the odometer of every maximal run (`score_eq_stab_of_terminal`).
`length_le_of_legal`: every gadget run has at most `2 ∑ b` letters.
`proj_stab_eq_close`: `proj (stab t out c b K) = close t out c b` from
`OutBalanced t out`, `∑ c < K` and `b ≤ K + 1`; `gadgetK` meets both bounds.
`score_le_of_cappedTerminal` and `close_le_of_terminal` give the capped least
terminal comparator; `isLeast_cappedTerminal` packages it. Pins on `Fin 2`: the
path under the cap `(1, 3)`, a zero cap, a directed rule that is not symmetric,
the K11 pair under the cap `(2, 1)`, and the gadget without outgoing balance: a
terminal gadget word projects to `(3, 2)` while the closure is `(3, 1)`. Pins on
`Fin 1`: the K16 instance of `R:512` (the gadget is not its sinkification), and
the excluded shapes `∑ c ≥ K` and `b > K + 1`, which both fail, so
`b ≤ K + 1` is sharp. No bit-polynomial claim (`R:208` is a paper remark), no
converse ODOMETER ≤ CLOSE (`R:210`), no terminal helper count (`R:206`), no
claim for Q390, MEMBER algorithm, separator, transcript certificate or Rust. P90
is unchanged: the gadget is a producer step, never a verifier step. It imports `ChipCappedClosure` and
`Mathlib.Data.Fintype.BigOperators`.

The 60 guards are in `chip-capped-closure-guard-counts.tsv`. The owner inventory
and exact-import checks of `verify-lean.sh` enroll the leaf. The existing
`Minerva.Order.*` build glob builds it outside public umbrellas. From `proofs/`, run:

```sh
lake build Minerva.Order.ChipCappedClosureGadget
```

The proof-hygiene target
`chip_capped_closure_guard_inventory_and_theorems_match_sources` covers it.

## Convex geometries and anti-exchange closures

`ConvexGeometry` owns the complement duality of finite antimatroids. For a
family inside a ground set `E`, `E` is a member and the family is accessible
and union-closed exactly when its complements in `E` contain `E` and `∅`, are
intersection-closed and grow by one element to `E`
(`antimatroid_iff_compl_convexGeometry`). Rootedness is derived by
`FloorFamily.Accessible.rooted`. In closure form, with complements taken in
`Finset.univ`, a rooted union-closed family is accessible exactly when the
closure of its complements is anti-exchange
(`accessible_iff_antiExchange_compl_close`). The complements of poset ideals
are the up-sets, whose closure is the up-closure, anti-exchange under a partial
order. Three decided rows on `Fin 3` separate the cases: the non-poset
antimatroid `three`, the uniform matroid `U(2,3)` with exchange and no
anti-exchange, and a chain. The closure is relative to `Finset.univ` only. The
attribution to Edelman and Jamison 1985 and Korte, Lovász and Schrader 1991,
Ch. III, opens no section and claims no theorem number. It imports exactly
`MinervaOrder.FloorFamily` and `MinervaOrder.CanonicalWords`.

`Minerva.Order` does not import the leaf; the `Minerva.Order.*` Lake glob builds
it. The 33 guards are in `convex-geometry-guard-counts.tsv`. The bounded audit
is `minerva/src/metis/tests/history/convex_audit.rs`. From `proofs/`, run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.ConvexGeometry
```

The proof-hygiene target includes
`convex_geometry_guard_inventory_and_theorems_match_sources`.

## Poset recognition for gate-defined antimatroids

`PosetRecognition` owns the ND13 test on a finite alphabet with a
monotone gate. Saturation avoiding a set `K` adds, per round, every letter
outside `K` that the gate enables; within `card α` rounds it returns the
greatest reachable set that avoids `K` (`subset_sat`). So reachability is
decidable (`reachable_iff_sat`). The needs-set `needs d` holds the letters `e`
whose saturation avoiding `e` misses `d`: exactly the letters that every
reachable set with `d` holds (`mem_needs_iff`). The test `posetCheck` asks that
every live letter has a reachable needs-set. It holds exactly when the
reachable family is closed under intersection (`posetCheck_iff_interClosed`),
through the reachable least enabler of `FencePosetCriterion`. The ND13
schedule makes at most `(2n + 1) · n²` gate queries (`checkCost_le`); a counted
run returns the saturation and the query count (`saturateCounted_fst`,
`saturateCounted_snd`). The measure counts gate queries only. Three decided rows: the chain gate passes;
`orGate` fails at `2`; `three` of `CanonicalWords`, as a gate, fails at `1`. It
imports exactly `MinervaOrder.FencePosetCriterion`.

`PosetRecognitionQueries` bounds the number of gate queries from both sides
(register Q355). A query algorithm stops with a value or asks whether the gate
enables a letter at a set (`Query`); `Decides q` says that `q` answers, against
every monotone gate, whether the reachable family is closed under intersection.
Lower bound: on `b` free letters and `t` letters that each need every free
letter, the gate is a poset antimatroid, and it differs from a gate that is not
(one dependent letter needs all free letters but `i`, or all but `j`) only at
queries about that letter at a set missing exactly `i` or exactly `j`. So a
deciding algorithm asks at least `t (b - 1)` queries against the reference gate
(`cost_ge_of_decides`), which is `⌊n / 2⌋ (⌈n / 2⌉ - 1)` on `n` letters
(`exists_cost_ge`). With `b ≥ 3` and `t ≥ 3` it asks `b + t` further queries
against the same gate, one for each letter: a dependent letter could need one of
two other dependent letters (`altDep`), which shows only at a set containing
every free letter, and a free letter could need one of two other free letters
(`altFree`). The classes of queries are pairwise disjoint (`region_disjoint`,
`card_le_length_of_hit`), so the count is `b (t + 1)` (`cost_ge_of_decides_sharp`),
which is `⌊(n + 1)² / 4⌋` on `n ≥ 6` letters (`sharp_bound`,
`exists_cost_ge_sharp`). Certified lower bound: an algorithm is `Certified` when
each set it asks at is reachable for the least monotone gate with the positive
answers it has received (`leastGate`). Against such an algorithm the adversary
hides a chain: it keeps a word and the candidates for the next letter, answers
at prefixes of the word as the chain does, refuses each candidate at the whole
word while another remains, and accepts the last (`exists_answer`). The chain
(`wordGate`) is a poset antimatroid and a fork after it (`forkGate`) is not, and
both agree with the answers while `stageBound` is positive (`exists_fork`). So
an algorithm that decides, and is certified on every poset antimatroid, asks at
least `n (n + 1) / 2 - 4` queries against some gate on `n ≥ 3` letters
(`cost_ge_of_decides_certified`, `exists_cost_ge_certified`). The next leaf
proves `peelRecognize` certified; an algorithm that asks at sets not shown
reachable is outside the statement. Lower bound for every algorithm with
leading coefficient `1 / 2`: on `β ⊕ τ`, each `y` of `β` has a hidden exception
`f y` in `τ` and lies below every other letter of `τ`. The exception gate
`excGate f` enables `x` of `τ` once its predecessors are present, or once two
other letters of `τ` are; the second clause leaves the family unchanged
(`reachable_excGate_iff`, `interClosed_excGate`) and makes a query at a set
with two letters of `τ` say nothing. The gate `excAlt f y x`, not a poset
antimatroid (`not_interClosed_excAlt`), differs from it only about `x` at the
letters of `β` without `y` together with `f y` (`oracle_excAlt`). So a deciding
algorithm asks every `x ≠ f y` at that set (`excHit_of_decides`): it must name
the exception, which it can only find by eliminating candidates. The adversary
keeps candidates for each `f y`, drops one that is asked, and drops one that
more than `θ` queries have bet on; a potential falls by at most `θ + 2` per
query (`exists_excAnswers`, `exc_adversary`). Against some `excGate f` the
algorithm asks at least `b ((t - 1) (θ + 1) + (θ + 2) (t - 1 - θ)) / (θ + 2)`
queries with `b` and `t` the sizes of `β` and `τ`
(`cost_ge_of_decides_exception`); on `2 (k² + 1)` letters that is
`2 (k² + 1) (k² - k + 1)`, or `n² / 2 - n k` (`exists_cost_ge_exception`). The
gate depends on the algorithm. The deficit below `n² / 2` is linear for another
gate on the same orders. The hybrid gate `hybGate f` adds one clause to the
exception gate: `x` is also enabled at a set that holds every letter of `β` but
some `y` together with a letter `u ≠ x` of `τ` that is not the exception of
`y` (and at a set that holds `x`). The family is unchanged
(`reachable_hybGate_iff`, `interClosed_hybGate`); `hybAlt f y x` is not a poset
antimatroid and differs from `hybGate f` only about `x` at the needle set of
`y` under `f y` (`not_interClosed_hybAlt`, `oracle_hybAlt`,
`hybHit_of_decides`). A query at a needle set of `y` under `u` now asks whether
`u` is the exception: the adversary answers yes and drops `u` while another
candidate remains, so a query either removes a candidate or pays a needle at a
closed letter, never both, and no bet exists (`exists_hybAnswers`,
`hyb_adversary`). A deciding algorithm asks at least `2 b (t - 1)` queries
against some `hybGate f` (`cost_ge_of_decides_hybrid`), which on
`Fin (n / 2) ⊕ Fin (n - n / 2)` is `2 ⌊(n - 1)² / 4⌋` for every `n ≥ 1`
(`hybrid_bound`, `exists_cost_ge_hybrid`, `card_alphabet_hybrid`): `n² / 2 - n`
for even `n`. Upper bound: `recognize` saturates by `n` sweeps and keeps
the legal word; for each letter it runs one greedy pass over that word without
the letter and tests that the result is a fixed point; for each live letter it
runs one pass over the needs-set. In a poset antimatroid a legal word filtered
to a reachable set stays legal, so one pass returns each saturation; otherwise a
test fails. The test is exact (`recognize_decides`) with at most `4 n²` queries
(`cost_recognize_le`, `exists_quadratic`). The order is `n²`; the constant is
not determined, and the bound is for deterministic algorithms. It imports
`Minerva.Order.PosetRecognition`, `Mathlib.Data.Fintype.BigOperators` and
`Mathlib.Data.Fintype.Sum`.

`PosetRecognitionCertificates` mechanizes the certificates of packet
(register Q416). For a strict order on a finset `L` of letters, the cover
certificate is the answers: each letter of `L` is enabled at its strict
predecessors, each other letter is disabled at `L`, and for each cover `y ⋖ x`
the letter `x` is disabled at `L` without the up-set of `y`. A monotone gate
with these answers reaches exactly the down-sets of the order inside `L`
(`reachable_iff_isDown`), a gate with that family gives them (`coverCert_iff`),
and they are at most `card α` plus the number of covers answered pairs
(`card_certificate_le`, `reachable_iff_of_agree`). The cover graph is triangle
free, so there are at most `⌊m² / 4⌋` covers on `m` letters (`card_covers_le`,
by Turán's theorem for `r = 2` in Mathlib). `coverRecognize` discovers a legal
word by restart scans, runs one avoidance pass per letter, rejects a candidate
that is not a strict order, and verifies the candidate by its certificate. On a
list that holds every letter it is exact (`coverRecognize_decides`); if the list
also has no repetition, so that it has the `n` letters, it asks at most
`n² + n + ⌊n² / 4⌋` queries (`cost_coverRecognize_le`, `exists_cover_recognizer`),
against `4 n²` above. `peelRecognize` lowers the leading constant from `5 / 4` to
`3 / 4`. It discovers the word by sweeps, greedy passes over all the letters until
one executes nothing, so a letter is refused once per pass. For each letter it
starts from the letters before it and asks the letter at that set without one
kept letter that lies below no kept letter; a positive answer drops that letter,
and what remains is the candidate's strict predecessors. The passes that refuse
a letter and its peel are counted together (`cost_peel_add_le`): a letter of pass
`σ` keeps a chain of `σ - 1` letters, of which at most the top was kept after a
negative answer, so its `σ - 1` refusals, the dropped letters and the negative
answers number at most the letters before it plus one. It is exact
(`peelRecognize_decides`) and asks at most `n (n + 5) / 2 + ⌊n² / 4⌋` queries
(`cost_peelRecognize_le`, `exists_peel_recognizer`). With the sharper lower bound
and the exception bound, the leading constant lies between `1 / 2` and `3 / 4`. On a
layered order of four
letters it asks 21 queries against the bound 22 (`peel_layered_row`).
`peelRecognize` is certified against every oracle (`certified_peelRecognize`,
`peelRecognize_certified`): once the positive answers give each letter of the
word a set of earlier letters at which it is enabled (`KnowsTable`), every set
closed under that table is certified (`reachable_of_knowsTable`), and the
sweeps, the peels and the verification ask only at such sets. So it asks at
least `n (n + 1) / 2 - 4` queries against some gate
(`exists_cost_peelRecognize_ge`): its worst case has leading constant between
`1 / 2` and `3 / 4`.
The reference gate `base` is decided at its certificate: for an injection `p`
from the dependent to the free letters, the answers "free letters enabled at the
empty set, each dependent letter `x` enabled at the free letters, `x` disabled at
everything but itself and one free letter other than `p x`" force a closed family
(`interClosed_of_baseAnswers`), and `baseQuery` asks them before falling back on
`peelRecognize`. With at least three letters on each side and no more dependent
than free letters, some deciding algorithm asks exactly `b (t + 1)` queries
against `base` (`exists_decides_cost_base`): `cost_ge_of_decides_sharp` is the
most that this reference can force.
When the family is not closed under intersection, at most `n + 2` answered
pairs, true for the gate, exclude every monotone gate with a closed family
(`exists_failure_certificate`). Not claimed: the lower bound `n + 2` for such
certificates, the randomized and identification bounds of the packet, and the
leading constant of deterministic recognition, which lies between `1 / 2` and
`3 / 4`. It imports `Minerva.Order.PosetRecognitionQueries` and
`Mathlib.Combinatorics.SimpleGraph.Extremal.Turan`.

`PosetRecognitionAcceptance` bounds the queries a deciding algorithm needs on
YES gates whose order has height at most two (`HeightLE`, `YesHeightLE`; the
`bottoms` are the minimal live letters, the `tops` the others). With `A₂(n)` the
least, over deciding algorithms on `n` letters, of the largest number of queries
on such a gate, it proves `2 ⌊(n - 1)² / 4⌋ ≤ A₂(n) ≤ 3 n + 2 ⌊(n - 1)² / 4⌋` on
`Fin (n / 2) ⊕ Fin (n - n / 2)` (`acceptance_height_two`). A sound branch's
`true` is correct on every gate and its `false` is no verdict (`SoundBranch`).
`acceptElse` runs a fallback when the branch does not accept. It decides when the
fallback decides (`acceptElse_decides`), asks only the branch's queries on an
accepted gate (`cost_acceptElse_of_accept`), and keeps soundness and
certification. `heightTwoBranch` asks every letter at the empty set (the bottoms),
the other letters at the bottoms (the tops), and each top at the bottoms without
each bottom. A refused answer puts that bottom below the top. It then checks the
cover certificate of this candidate order (`heightTwoVerify`, `coverZeros`),
without asking the bottoms again. The candidate joins tops to bottoms only, so it
is a strict order whatever the answers were, and the branch is sound on every
gate (`heightTwoBranch_sound`). Under intersection closure a live letter is
enabled at a reachable set without it exactly when its strict predecessors lie
inside; under height two each of them is a bottom. So the branch finds the order
and accepts (`run_heightTwoBranch`). It asks exactly `3 n - 2 b + b t + c`
queries for `b` bottoms, `t` tops and `c` covers on a list of `n` distinct
letters (`cost_heightTwoBranch_eq`). Every cover joins a bottom to a top, so
`c ≤ b t` (`card_covers_le_of_heightLE`); with `b + t ≤ n` this is at most
`3 n + 2 ⌊(n - 1)² / 4⌋` (`height_two_count_le`). With `peelRecognize` as the
fallback, `heightTwoRecognize` decides every gate (`heightTwoRecognize_decides`)
within that bound on these gates (`cost_heightTwoRecognize_le`,
`exists_height_two_recognizer`). The branch, and so the recognizer, is certified
against every oracle (`heightTwoBranch_certified`,
`heightTwoRecognize_certified`). A letter of `β` in a hybrid gate strictly needs
nothing, and a letter of `τ` strictly needs letters of `β` only, so hybrid gates
are YES gates of height at most two (`heightLE_hybGate`, `yesHeightLE_hybGate`),
and the hybrid bound holds on them (`cost_ge_of_decides_height_two`,
`exists_yes_height_two_cost_ge`, also at `n = 0`). Not claimed: the bounds over
all gates are those of the two leaves above, unchanged; the gap `3 n` between the
two sides is not closed; nothing is stated about height three or more. `A₂(n)` is
not a Lean definition. It imports `Minerva.Order.PosetRecognitionCertificates`.

`PosetRecognitionLeast` bounds the queries needed when an algorithm need only be
right on least gates (`DecidesLeast`). A least gate enables a letter at a set only
when the letter can be added to a reachable subset of the set (`IsLeastGate`).
`leastOf G` is the least gate with the family of `G` (`reachable_leastOf_iff`,
`isLeastGate_leastOf`), pointwise below `G` (`enabled_of_leastOf`). Least gates
with the same family are equal (`eq_of_isLeastGate`,
`isLeastGate_iff_eq_leastOf`), so an algorithm that decides least gates decides
the family of every gate from the oracle of its least gate (`run_leastOf_iff`). On
a YES least gate a letter is enabled at a set exactly when it is live and its
strict predecessors lie inside (`enabled_iff_of_isLeastGate`). `rejectAfter B`
answers `false` instead of asking a query beyond the `B`-th; it keeps soundness,
and a sound algorithm that accepts every YES least gate within `B` queries decides
least gates under it (`decidesLeast_rejectAfter`). `leastRecognize` runs the
sweeps of `peelRecognize`, a peel that asks each search question at the big set of
all letters without the two letters (`bigPeelOne`, `bigPeel`), and the positive
answers of the candidate (`predChecks`), under the budget `n (n + 5) / 2`. A letter
that the big-set peel keeps was refused at its big set or lies below a kept letter,
so every cover zero follows from a refused search question by monotonicity, and
the core is sound on every gate (`leastCore_sound`, `leastRecognize_sound`). On a
YES least gate the big sets get the answers of the kept sets, so the core accepts
(`run_leastCore`) within `n (n + 5) / 2` queries (`cost_leastCore_le`): the
queries of `peelRecognize` less its cover zeros
(`cost_leastCore_add_card_covers`). So `leastRecognize` decides least gates
(`leastRecognize_decidesLeast`) within `n (n + 5) / 2` queries against every
oracle (`cost_leastRecognize_le`, `exists_least_recognizer`), and it does not
decide every gate (`leastRecognize_not_decides`). `base`, `alt`, `altFree` and
`altDep` are least gates (`isLeastGate_base`, `isLeastGate_alt`,
`isLeastGate_altFree`, `isLeastGate_altDep`), so the sharper bound holds for
algorithms that decide least gates (`cost_ge_of_decidesLeast_sharp`); `base` has
height at most two (`heightLE_base`, `yesHeightLE_base`), which gives
`⌊(n + 1)² / 4⌋` for `n ≥ 6` (`exists_cost_ge_least_sharp`). `leastTwoBranch` asks
the bottoms at the empty set, the tops at the bottoms, and each top at the bottoms
without one bottom together with the tops without itself; then each top at its
candidate predecessors and the other letters at the live letters
(`leastTwoVerify`), with no cover zero. It is sound on every gate
(`leastTwoBranch_sound`) and accepts every YES least gate of height at most two
(`run_leastTwoBranch`) with exactly `3 n - 2 b + b t` queries
(`cost_leastTwoBranch_eq`), at most `3 n + ⌊(n - 2)² / 4⌋`
(`height_two_least_count_le`). With `peelRecognize` as the fallback,
`leastTwoRecognize` decides every gate (`leastTwoRecognize_decides`) within that
bound on those gates (`cost_leastTwoRecognize_le`,
`exists_least_height_two_recognizer`). With `A₂(n)` the least, over algorithms
that decide least gates on `n` letters, of the largest number of queries on a YES
least gate of height at most two, this gives
`⌊(n + 1)² / 4⌋ ≤ A₂(n) ≤ 3 n + ⌊(n - 2)² / 4⌋` on `Fin (n - n / 2) ⊕ Fin (n / 2)`
for `n ≥ 6` (`acceptance_height_two_least`). Not claimed: `leastRecognize`
decides least gates only; the cost of its core off YES least gates is not bounded;
neither recognizer is certified, since the big sets need not be reachable; nothing
is claimed for the membership oracle; no bound below one half of `n²` for least
gates, asymptotic or exact, is formalized; the lower bound is at the reference
gate only, for `n ≥ 6`; nothing is stated about height three or more on least
gates. `A₂(n)` is not a Lean definition. It imports
`Minerva.Order.PosetRecognitionAcceptance`.

`PosetRecognitionMembership` bounds the queries needed when the oracle answers
membership. `memOracle G` answers whether a set is reachable and ignores the
letter, so a `Query` against it is a membership algorithm and its cost counts
membership calls; `DecidesMem q` asks it to be right against the membership oracle
of every monotone gate. Every membership decision tree `MemQuery` is such a query,
with the same value and cost (`MemQuery.run_toQuery`, `MemQuery.cost_toQuery`).
Membership is a function of the family (`memOracle_congr`, `memOracle_leastOf`), so
deciding from membership is deciding on least gates (`decidesMem_iff_least`); at a
reachable set without the letter one gate query is one membership query
(`oracle_eq_memOracle_insert`), and one membership query is the conjunction of
`card S` least-gate queries (`memOracle_eq_true_iff_leastOf`). The exception order
of `f : β → τ` puts `y` below `x` unless `x = f y`. Its least gate `excPos f` has the
reachable sets of `excGate f` (`reachable_excPos_iff`,
`memOracle_excPos_eq_excGate`) and an explicit membership answer
(`memOracle_excPos`), and it is a YES least gate of height at most two
(`isLeastGate_excPos`, `interClosed_excPos`, `heightLE_excPos`,
`yesHeightLE_excPos`). The mutant `excOne f y x` adds the one set `excZ y (f y) x`,
every letter of `β` but `y` with `f y` and `x` (`not_reachable_excZ`,
`reachable_excOne_iff`, `memOracle_excOne`), and for `x ≠ f y` it is not a poset
antimatroid (`not_interClosed_excOne`), so a deciding algorithm asks at every added
set (`exists_asked_excZ_of_decidesMem`). An adversary keeps candidates for each
`f y`: it gives the common answer when every function within the candidates
agrees, and otherwise answers `false` after removing the one top of the set from
one missing row that has another candidate. Its objective, the candidates outside
chosen targets plus the pairs of tops that meet a target and whose pair set is not
yet asked, drops by at most one per query and starts at
`card β * min (2 (t - 1)) (t (t - 1) / 2)`, so against some `excPos f` a deciding
algorithm asks at least that many membership queries
(`cost_ge_of_decidesMem_exception`). On `Fin ((n - 1) / 2) ⊕ Fin (n - (n - 1) / 2)`,
an alphabet of `n` letters (`card_alphabet_mem`), this is `2 ⌊(n - 1)² / 4⌋` for
`n ≥ 6` (`mem_bound`), on a YES least gate of height at most two
(`exists_cost_ge_mem`). For `n ≥ 13` it exceeds `3 n + ⌊(n - 2)² / 4⌋`
(`gap_bound`; at `n = 12` the two are `60` and `61`), so on that alphabet some
algorithm that decides every gate from the gate oracle asks fewer queries on every
YES least gate of height at most two than every algorithm that decides from
membership asks on one of them (`height_two_gap`, with
`exists_least_height_two_recognizer`). Not claimed: no upper bound under membership
and no recognizer from membership is proved; the bound is on exception orders
chosen against the algorithm, with no single hard gate; it is not shown to be the
value of the game on the exception orders and their mutants; nothing is stated
below `n = 6`; the separation compares worst cases over YES least gates of height
at most two only, and holds from `n = 13`; the simulations between the oracles are
stated query by query, not for algorithms. It imports
`Minerva.Order.PosetRecognitionLeast`.

`Minerva.Order` imports none of the six leaves; the `Minerva.Order.*` Lake glob
builds them. The 41, 132, 136, 36, 55 and 36 guards are in `poset-recognition-guard-counts.tsv`.
The bounded audit is `minerva/src/metis/tests/history/poset_recognition_audit.rs`: it checks
the cubic schedule, the quadratic schedule, the cover recognizer, the peel
recognizer, the cover certificate and the adversary pairs on every monotone gate with at most four
letters, the adversary pairs up to six, and the gates of the sharper bound on
three free and three dependent letters. On conjunctive gates of orders with up
to 64 letters it runs the same recognizers on the family of packet that
keeps `coverRecognize` at `5 / 4`, on the family that attains the bound of
`peelRecognize` less one, and on `base`; it finds the three-letter game value 5
by minimax and checks the packet's depth-ten tree on every four-letter table.
It plays the adversary of the certified bound as an oracle with state on 3 to
64 letters: the four schedules ask only at prefixes of its word, get the answers
of its final chain, and ask at least `n (n + 1) / 2 - 4` queries. It also runs a
batch form of the peel and a monotone cache, both test code: exact on every gate
with at most four letters; on the late-isolate family of packet the peel
and the batches each ask at least `n + 2bt` queries. For the exception bound it
checks the gates on up to six letters, finds the exact value of the game on
those gates (equal to the bound at four small shapes), and plays the adversary
against the four schedules on up to 64 letters and against sampled strategies.
For the hybrid bound it checks the hybrid tables against the exception tables,
finds the game value on them equal to `2 b (t - 1)` at seven shapes, and plays
the hybrid adversary against the four schedules and sampled strategies.
On the grouped spoiler family of packet it checks the exact counts of the
peel and the batches; by the packet's closed forms both schedules have worst
case `3 / 4`, which no run at these sizes shows. From
`proofs/`, run:

```sh
./verify-lean.sh --check-imports-only
./verify-lean.sh Minerva.Order.PosetRecognition
./verify-lean.sh Minerva.Order.PosetRecognitionQueries
./verify-lean.sh Minerva.Order.PosetRecognitionCertificates
./verify-lean.sh Minerva.Order.PosetRecognitionAcceptance
./verify-lean.sh Minerva.Order.PosetRecognitionLeast
./verify-lean.sh Minerva.Order.PosetRecognitionMembership
```

The proof-hygiene target includes
`poset_recognition_guard_inventory_and_theorems_match_sources`.
