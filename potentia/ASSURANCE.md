# Potentia: notes and evidence

This is repository documentation for the `potentia` crate. It holds the
material that the crate README carried before the 0.2.0 release: the detailed
carrier, path, mapping and nerve contracts, the integration goal with Vav, the
proof inventory and the commands that rerun the checks from a checkout.

The README example runs as `cargo run -p potentia --example parallel --locked`.

## Carrier and ownership

`Quiv<T, V, A>` owns `[T; V]` labels and `[Incidence; A]` generating arrows.
Construction validates source and target slots. Arrow identity is its slot,
not its endpoint pair. Duplicate labels do not identify vertices. Empty
quivers, discrete quivers, parallel arrows, and loops are all valid.

`Vertex` and `Arrow` are separate checked views borrowing the exact carrier.
Their indices cannot be replaced independently. `Path` also borrows that
carrier and cannot outlive it. Mixing witnesses from distinct instances is
refused, even when all incidence and labels agree. The carrier is deliberately
nonzero-sized even for unit labels and no arrows, so instance identity does
not collapse for zero-sized values. It supplies no clone or mutable incidence
view. Witnesses and words are `Copy` independently of label capabilities.

Labels are annotations, not a Vav type universe. Potentia supplies dynamic,
checked source/target incidence, not Rust dependent `Hom<A, B>` types, a
judgment of inhabitation, or a policy identifying or coercing labelled types.
It never executes a label or generating arrow.

## Free paths and admission

Mathematically, the free category on a quiver has its vertices as objects,
all finite composable generator words as morphisms, and the empty word at
each vertex as identity. Forward composition concatenates words. This is the
free-category construction of [Riehl, Example 4.1.12](https://math.jhu.edu/~eriehl/161/context.pdf).

`Path<T, V, A, CAP>` represents one such word of length at most `CAP`.
Admission checks the entire word's incidence, bounds, and capacity. There is
no search or truncation. Equality compares the exact carrier, starting slot,
and generator word; it ignores storage capacity. A direct generator and a
two-generator route with the same endpoints remain different.

`p.then(&r)` means `r ∘ p` and retains the same capacity. Use
`p.then_with_capacity::<8>(&r)` for a chosen larger output buffer or
`p.with_capacity::<8>()` to change one buffer. Composition refuses distinct
carriers, mismatched endpoints, and insufficient capacity. Subpaths retain
the actual object at each cut; empty subpaths are identities there.

These are partial computational operations on a total mathematical free
category. A one-loop quiver has distinct words of every finite length.
Every positive finite capacity admits a loop whose square exceeds it. At capacity
zero, only identities are admitted and their composites fit. Units hold
for every admitted path. Associativity holds whenever the complete three-word
concatenation fits the selected capacity. Refusal is an operational boundary,
not a relation equating words or a semantic claim that a composite is absent.
Storage is caller-selected finite arrays: paths use `O(CAP)`, a nerve uses
`O(CAP + POINTS)`, a `QuivMap` uses `O(V + A)` slots, and a
`PathMap` uses `O(V + A * (IMAGE + 1))` slots. There is no global budget,
heap fallback, filesystem, prover, time source, or cache in the crate.

## Mapping and representation boundary

`QuivMap::new(&source, &target, vertex_images, arrow_images)` validates bounds
and both incidence squares. A map can identify object slots or parallel
arrows; it does not promise injectivity or faithfulness. It does not impose
relations on the source carrier. Labels have no preservation policy here.

The map extends to paths by replacing each generator with its generator
image. This preserves length, identities, and admitted compositions.
`map.then(&next)` checks the exact intermediate carrier. `map_nerve` commutes
with simplex reindexing. This is a concrete functor between the corresponding
free categories, restricted computationally to stored words. It is not an
API for every category-valued interpretation. `PathMap` extends this case to
target identities and composite free paths. Arbitrary target categories still
need their own checked interpretation, such as Vav’s telescope adapter.
No blanket `Category` trait is used to let implementors assert unchecked laws.

## Path-valued substitution

`WordSubstitution<A, IMAGE>` owns one bounded image word for each source
generator. `new` admits arrays with explicit prefix lengths; `from_words`
copies slices. Padding is excluded from the words. The substitution itself
asserts no incidence or target-generator bounds.

`PathMap::new(source, target, vertex_images, substitution)` checks every
object image, then admits every image as a path between its mapped endpoints.
`PathMap::from_words` combines copying and admission. An empty image is valid
only when both mapped endpoints coincide. Parallel generators can have equal
images without identifying their source words.

```rust
use potentia::{Incidence, PathMap, Quiv};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let source = Quiv::new([(), ()], [Incidence::new(0, 1), Incidence::new(1, 1)])?;
    let target = Quiv::new([(), (), ()], [Incidence::new(0, 1), Incidence::new(1, 2)])?;
    let map = PathMap::<_, _, 2, 2, 3, 2, 2>::from_words(
        &source, &target, [0, 2], [&[0, 1], &[]],
    )?;
    let image = map.map_word::<2, 2>(0, &[0, 1])?;
    assert_eq!(image.arrow_indices(), &[0, 1]);
    Ok(())
}
```

`map_word::<INPUT, OUTPUT>` first admits the complete input on the receiver’s
source carrier. It then computes the full expanded length, checks output
capacity, copies the image words, and admits the target path. `map_path` adds
an exact source-carrier check for an existing borrowed witness. The input,
per-image and output capacities are independent. Invalid source paths refuse
before expansion; raw substitution rejects bad input indices before output
capacity, whose refusal reports the full required size. Nothing truncates.

`WordSubstitution::then` substitutes the next assignment into every stored
image and returns an owned assignment at a chosen per-image capacity. It checks
all source generators in order; an `ImageError` retains the source generator and
the precise expansion refusal. Composition can erase a large intermediate word,
so a fitting composed application does not imply that a separately stored
intermediate application would fit its budget.

`PathMap::then` checks the exact intermediate carrier, calls that same owned
composition operation, and admits the resulting map with the chosen image
capacity. `QuivMap::to_path_map` is its singleton-image inclusion. `map_nerve` recomputes each cut as the expanded
length of the corresponding prefix; erasing a generator can introduce a
degenerate leg. Reindexing commutes whenever the aggregate mapped word fits.
Expansion can exceed a fixed nerve budget, so this is not a total action
between every pair of fixed-budget carriers.

The Vav `quiver` example expands a macro generator to the actual two-step
literal/diagonal path and erases an output loop, then feeds that retained path
to the existing checked telescope interpreter and vector consumer.

The following layers are distinct:

| Layer | Additional data or obligation | This slice |
| --- | --- | --- |
| Quiver | Objects, distinct generators, source/target | `Quiv` |
| Free category | All finite words, identities, concatenation | admitted `Path` values |
| Relations / quotient | Specified parallel-path equations and congruence | absent |
| Category-valued representation | Target category, object and generator interpretation | `QuivMap` and `PathMap` into free categories; Vav's separate checked telescope adapter |
| Linear representation | Chosen field, vector spaces, and linear arrow maps | absent |
| Path algebra | Chosen coefficients, finite linear combinations of paths, multiplication | absent |
| Directed type theory | Syntax, dependent judgments, shape/extension rules and semantics | absent |

A path algebra is a linear construction on the path basis; unlike a free
category, its algebra product uses zero for noncomposable pairs. Relations
require explicit quotient data in either setting. Neither construction
licenses arbitrary Rust coercions or proves a directed type judgment. These
linear definitions follow [Crawley-Boevey, §1](https://www.math.uni-bielefeld.de/~wcrawley/quivlecs.pdf);
Potentia keeps words in forward order, while those notes write products in
function-composition order.
[Mathlib's path category](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/PathCategory/Basic.html)
provides `Paths.of`, `Paths.lift`, and lift uniqueness as a possible future
alignment for the abstract path theory. The extracted correspondence below
currently establishes image admission, exact word substitution and receiver-bound
path mapping under explicit source-quiver bounds.

## The budgeted nerve

`Nerve::new(path, cuts)` subdivides one retained generator word. Cuts must be
nonempty, monotone, bounded by its length, start at zero, and end at its length.
`POINTS` counts vertices, so its dimension is `POINTS - 1`. Each leg is a
category morphism that may itself be a multigenerator path. A path of length
five with cuts `[0, 5]` is a 1-simplex, not a 5-simplex.

Affectus's `SimplexMap<S, POINTS>` acts contravariantly by selecting cuts,
trimming the outer path, and subtracting its new initial offset. Inner faces
concatenate adjacent morphisms, outer faces omit them, and degeneracies insert
empty words. The selected intervals are disjoint and ordered, so their total
generator length cannot increase. This shared total budget makes reindexing
total, with identity and composition laws, at each fixed `CAP`.

Thus this is a simplicial subset of the ordinary free-category nerve, not
merely a collection of separately bounded legs. It need not satisfy Segal
composition: two individually admitted length-`CAP` loops have no joint
admitted 2-simplex under that same total budget. The abstract unbounded nerve
has strict composition; the crate supplies no horn/filler capability.
The definitions follow [Riehl's nerve construction, §2](https://math.jhu.edu/~eriehl/ssets.pdf).

Repeated **cuts** insert identities. Repeated **object slots** need not:
a nonempty loop `a: x → x` has cuts `[0, 1]` and is nondegenerate. The identity
at `x` has cuts `[0, 0]` and is degenerate. At `CAP = 0`, every nonempty vertex
count is valid with all-zero cuts. `POINTS = 0` is refused; this is not the
augmented simplex convention.

Affectus's `CubeSimplex` is specifically the nerve of the Boolean cube poset.
It cannot faithfully replace the general quiver carrier. The cover-quiver
square has two different paths `00 → 10 → 11` and `00 → 01 → 11`; their inner
faces remain distinct here. In the poset nerve, both composites are the unique
arrow `00 → 11`. The regression test demonstrates precisely this forgetting.

## Goal and measurable next step

The goal is to make `Quiv` carry a small admitted Vav fragment with explicit
contexts, generator meanings, composition and program interpretation. A
successful new fragment must use actual checked Vav data and a real consumer,
retain its source owners, and test both admitted laws and refusal boundaries.
Graph reachability alone does not satisfy this goal.

The first interpretation milestone is
[`vav::quiver::Telescope`](../vav/src/quiver.rs). Vertices label exact borrowed
Vav telescope contexts. Arrows borrow complete checked field substitutions.
A path interprets by forward substitution composition; its borrowed target
view feeds `vector::Program::capture_view`. The dependency is acyclic:
`vav → potentia → affectus`. Potentia's core remains independent of Vav and
allocation; the Vav adapter uses Vav's existing allocated substitution syntax.

Context labels annotate the domains and codomains of field maps. A retained
outcome or readout classification needs a separate invariance check or proof;
context annotations alone supply none. This imposes no invariant-classification
constraint on general Quiv labels.

The milestone has concrete acceptance criteria:

- Empty paths interpret as full-field identities on the exact context owner.
- Concatenated paths interpret as the actual Vav `next.compose(before)` map,
  preserving dependent length slots and complete fields.
- Reordered and diagonal vector projections feed a parsed, quoted and
  byte-checked vector program, preserving borrowed field identity and refusing
  indices beyond the actual vector.
- Equal declarations on different context owners, foreign quiver instances,
  malformed field maps, disconnected words, and exhausted budgets refuse.
- Distinct parallel paths may have equal interpretations. No quotient or
  faithful mapping is inferred from that equality.

Run the real consumer with `cargo +1.98.0 run -p vav --features quiver --example quiver --locked`.
The adapter tests enumerate two actual field maps and all words through length
two for units, concatenation and three-map composition, then check Boolean
inputs and vectors through length three. Compile-fail examples bind the result
to its interpretation and the borrowed view to its input and result owners.

The next proof milestone is to bind this adapter's construction and fold to
the actual extracted Vav substitution functions and retained path data. Existing
Vav correspondence theorems do not automatically certify this new adapter.
Only after that boundary is explicit should the fragment grow toward dependent
term reindexing or directed shape/extension judgments.

The first path-valued obligation is established: the generated expansion fold
returns exactly the concatenation of declared image prefixes. Its refinement
uses constructor evidence and supplies exact length, bounds and occurrence
reads, including empty images and repeats. Erasure retains all generated
result branches.

Generated path-map admission and `map_word` now also have correspondence proofs.
Given explicit source-quiver incidence and image-prefix bounds, constructor
success is exactly retention of the supplied map with every vertex image in
range and every generator image joining its mapped endpoints. Mapping succeeds
exactly for a valid source word within its input capacity whose full expanded
word fits its output capacity. The returned path retains the exact expanded
word and mapped endpoints; a refined consumer can use its stored target as
`Fin W`. Direct `Quiv::new` admission now supplies the source invariant. Explicit
reversible conversions connect the independent Kripke extraction's carriers,
with exact quiver and path constructor correspondence across the two models.
The actual owned word-composition kernel also has exact success conditions,
image laws, associativity and a certificate consumed by certified expansion.
The generated helper called by `PathMap::then` now retains the carrier-refusal
branch, composes the full vertex array, and admits the resulting incidence.
Its exact success condition and complete mapped-word law feed the existing
dependent target consumer. An optional proof uses the existing native
carrier-identity contract to relate the supplied flag to exact owner equality.
The pinned extractor still rejects the public wrapper's raw-pointer conversion
for `ptr::eq`; native validity, targeting and faithful carrier payloads remain
explicit assumptions at that boundary.

The remaining proof and integration obligations are:

1. The generated `PathMap::map_nerve_checked` naturality square with
   `Nerve::reindex` is proved up to `SameNerveObservation` for four actual
   successful returns under validity, alignment and aggregate-fit premises.
   Stronger `QuivMap` and native-wrapper claims remain separate. Keep native
   `ptr::eq` adequacy explicit; reproduce the separate `PathMap::then` translation
   limit with `extract-potentia.sh --probe-native-then`. The target quiver is
   retained as supplied; these theorems do not certify every target incidence
   record globally.
2. Bind Vav's telescope interpretation fold to its actual extracted substitution
   functions, retaining exact context owners, field identities and cumulative
   copying allowances. Graph-arrow erasure does not justify erasing program
   effects; that requires an interpretation law.
3. As the ongoing dCBPV prototype exposes a concrete checked production
   consumer, select its actual call graph with pinned Charon/Aeneas. Use the
   existing dependent Result machinery to attach evidence about the selected
   return and its legal continuation. Preserve normal refusal, outer failure,
   divergence, required inputs and joint responses as distinct obligations.
   Full directed extension judgments and whole-language adequacy remain further
   work, not consequences of endpoint equality.

## Finite interpretation laws

The Vav suite checks 24 generator maps on a context containing a Boolean, a
length and a dependent vector. It checks semantic composition and the first
refusal of a copy budget separately. A one-entry literal followed by two
identities costs three copies in a forward fold. Interpreting the two pieces
and then composing them gives the same field map for two copies.
[Finite grammar, bounds and executable checks](../vav/ASSURANCE.md#finite-interpretation-laws)

## Vav contact and limits

Minerva's internal [`kripke_quiver::ClosedView`](../minerva/src/kripke_quiver.rs)
also consumes this carrier. It binds generators to actual model successor
slots, validates complete outgoing rows under an explicit inspection limit,
and retains exact generator and action words. Its lock and join controls use
the existing models; no path quotient follows from equal endpoints. The
[execution presentation contract](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/metis-quiver-execution.adoc)
separates this Rust admission from mathematical completeness and the future
extracted adapter correspondence. This adds no reverse dependency to Potentia.

At the initial source base `7ba9f9aa54b19793861c00ca0e35e908052120a7`, Vav owns
admitted dCBPV+ fragments, source-bound encodings, and their representation
relations. Affectus owns simplex indexing and the concrete cube comparison.
The core dependency is `potentia → affectus`; Vav now consumes it through the
separate telescope interpretation adapter. Vav's existing syntax and admission
APIs retain their contracts. The adapter chooses concrete context labels and
explicit owner admission without a reverse dependency or cycle.

Quivers and strict free-path nerves are a first carrier, not a choice of a
complete directed type theory. [Riehl and Shulman, §§2–5](https://arxiv.org/abs/1705.07442v5)
require directed shapes and extension types, Segal composition/coherence, and
additional Rezk identity structure for their synthetic categorical semantics.
None of those judgments, dependent elimination rules, adequacy results, or
cross-kernel identifications follows from reachability or these Rust laws.
A future semantic extension must choose and justify them explicitly.

## Verification

```sh
cargo +1.98.0 test -p potentia --locked
cargo +1.98.0 clippy -p potentia --all-targets --locked -- -D warnings
cargo +1.98.0 run -p potentia --example parallel --locked
```

The invariant suite includes the exact square, parallel generators, direct
versus composite arrows, distinct loop powers, non-Clone labels, exact owner
identity, endpoint and word refusals, capacity and range refusals, zero-budget
identities, ordinary empty-shape refusal, and loop degeneracy. It enumerates
all words through length two on a two-object/four-generator quiver for units
and three-path associativity within capacity six. It enumerates words through
length three and monotone `3 → 4` and `2 → 3` vertex maps for nerve-action
composition, including identities and repeated cuts. Mapping tests cover
incidence, allowed collapse, units, composition, and nerve naturality.

The path-map suite also enumerates small word images and inputs against ordinary
list substitution, units, path and map composition, and nerve naturality,
including erasure, expansion, zero capacity and invalid endpoints.

Pinned Charon/Aeneas now extracts actual quiver admission, the word constructor,
preflight, expansion, owned composition, path-map constructor and receiver-bound
`map_word`. Its only emitted
external operation reuses the existing executable `Option::ok_or` model.
[`Minerva.Verification.Potentia`](../proofs/Minerva/Minerva/Verification/Potentia/README.md)
proves image admission, complete preflight, full-size capacity refusal and
exact copying of the concatenated image words. With admitted images, expansion
succeeds iff every source occurrence is valid and the full word fits. Refinements
over the existing dependent Result carrier preserve the exact generated result
on erasure and give dependent consumers access to admitted lengths and actual
output occurrences. The generated accessor exposes the precise expanded word.
The path-map correspondence additionally proves generator-image admission,
incidence preservation along complete words and exact mapped endpoints, under
source incidence and image-prefix bounds supplied by actual constructors. An
optional bridge proves exact quiver/path correspondence with the older Kripke
extraction. Owned composition has exact success conditions, associative image
semantics and agreement with successive expansions when both routes succeed.
Native path-map composition and Vav telescope interpretation remain distinct
correspondence obligations.

Actual nerve construction and reindexing are also extracted. Correspondence
proves complete cut admission and checked vertex-map construction, then combines
them with path incidence to establish total reindexing. The returned carrier,
selected occurrence word, endpoints, length and every translated cut are
certified without increasing the input length. Refinement retains the whole
generated return. The extracted nerve-mapping helper additionally retains the
mapped aggregate and every cut's prefix expansion length. Its refinement and
the four actual returns of the naturality square certify the same meaningful
nerve observation. Full aggregate fit supplies both routes; a selected interval
may fit when aggregate mapping refuses. Global target incidence validity remains
an explicit premise. The separate native wrapper contact binds the actual
accessor chain and Boolean guard, with owner, decoding and frame adequacy still
conditional.

```sh
AENEAS_ROOT=/path/to/pinned/aeneas proofs/MinervaExtract/extract-potentia.sh
cd proofs
lake build Potentia Minerva.Verification.Potentia \
  Minerva.Verification.Potentia.Examples Minerva.Verification.Potentia.MapExamples \
  Minerva.Verification.Potentia.KripkeBridge Minerva.Verification.Potentia.CompositionExamples \
  Minerva.Verification.Potentia.NerveExamples Minerva.Verification.Potentia.NerveReindexExamples \
  Minerva.Verification.Potentia.MapNerveExamples \
  Minerva.Verification.Potentia.MapNerveNaturalityExamples
```

The [remaining proof work](#goal-and-measurable-next-step) connects these
foundations to actual Vav and future dCBPV consumers.
