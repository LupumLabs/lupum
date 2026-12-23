# Affectus: notes and evidence

This is repository documentation for the `affectus` crate. It holds the
material that the crate README carried before the 0.2.0 release: the
mathematical notes, the test inventory, the Lean extraction lane and the
commands that rerun them from a checkout.

## Simplices

`SimplexMap<S, T>` counts **vertices**, not dimensions. It represents
`[S - 1] → [T - 1]` and privately owns an array of `S` images. Construction
checks nonemptiness, bounds, and monotonicity. Repeated images are valid;
they are essential to degeneracy. The empty ordinal is excluded, so this is
Δ rather than its augmented version.

`f.then(g)` means `g ∘ f`. Cofaces omit a vertex; codegeneracies identify two
adjacent vertices. A simplicial object acts **contravariantly** on these maps.
The crate does not define a blanket trait whose implementors can claim those
laws without evidence. Its precise mathematical reference is the standard
representable simplex `Δ[n] = Hom_Δ(-, [n])`; the definitions follow
[Riehl, §§2–3](https://math.jhu.edu/~eriehl/ssets.pdf). The crate supplies
the indexing category. It does not package general presheaves, realization,
horns, fillers, or coherence witnesses.

Simplicial shapes are the first carrier for composable computations: an
`n`-simplex indexes a string of `n` composable arrows, a face composes or
omits, and a degeneracy inserts an identity. A strict category is determined
by its nerve, so this fragment needs no filler condition. The nerve of the
Kleisli category itself is a semantic object built above `affectio`, not part
of this crate.

## Cubes

`CubeMap<S, T>` describes `I^S → I^T` with one endpoint or source variable for
each target axis. It implements the Cartesian cube signature with constants,
exchange, weakening, and contraction, without connections or reversal.
`f.then(g)` means `g ∘ f`. Zero-dimensional cubes are valid.

Evaluation is at **Boolean vertices**. Boolean endpoints do not implement the
Agda path interval, Kan composition, or arbitrary cubical types. No operation
copies an arbitrary Rust value because the geometric base is Cartesian.

## The nerve comparison

`CubeSimplex<V, D>` is a nonempty componentwise monotone chain of `V` Boolean
vertices in dimension `D`, including repetitions. It is a simplex of the nerve
`N({0 < 1}^D)`. `SimplexMap<S, V>` selects its vertices contravariantly;
`CubeMap<D, E>` acts on each vertex covariantly. The two actions commute:

```text
simplex.map_cube(f).reindex(α) = simplex.reindex(α).map_cube(f)
```

The variance is `□ × Δᵒᵖ → Set`: a functor from the cube category to
simplicial sets. It is not a presheaf on `□ × Δ`, so it is not an instance of
the mixed carrier in [Affect's design note](../affect/DESIGN.md). It supplies
neither an equivalence of cubical and simplicial models nor effectful
execution at every vertex.

`tests/geometry.rs` also records one negative fact about finite sets of cubes.
Take the vertex-coskeletal object `C(Bool)`, whose cubes are vertex labelings.
Its objectwise finite subsets `P_f C(Bool)` have a compatible open 3-box with
no filler, although `C(Bool)` fills that box. Finite subsets taken objectwise
on cube representatives do not preserve filling. The test states the box with
`CubeMap` face inclusions; the design note bounds the consequence.

## Tests

From the repository root:

```sh
cargo +1.98.0 test -p affectus --locked
cargo +1.98.0 clippy -p affectus --all-targets --locked -- -D warnings
```

Tests enumerate small map spaces for identity, composition, and associativity,
exercise all three families of cosimplicial identities at fixed sizes, check
the commuting cube and simplex actions on every three-vertex chain of the
square, and enumerate the open-box obstruction. These are bounded Rust
checks, not a proof for every size.

## Lean extraction

`CubeMap::new`, `coordinates`, `apply`, `then` and `identity` are extracted
with the pinned Charon and Aeneas toolchain. The Lean development proves
admission, total evaluation, forward composition and identity for every
representable dimension, and identifies admitted records with the geometric
cube maps used elsewhere in the proofs. The claim is conditional on translation
adequacy; native execution is outside it. `SimplexMap` and `CubeSimplex` are
not extracted. The lane, its source adaptations and its reproduction steps are
described in [`proofs/MinervaExtract/Affectus/mod.adoc`](../proofs/MinervaExtract/Affectus/mod.adoc).

## Planned boundary

The intended [Vav boundary](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/VAV_DESIGN.md) assigns simplicial geometry to
Affectus and Cartesian cubes to Cubical. `CubeMap` and the cube/simplex
comparison still live here in the current implementation. Their migration
must preserve the comparison's variance and commuting actions, Affectio's
substitution API, and an acyclic dependency graph. Vav will use both geometry
providers.
