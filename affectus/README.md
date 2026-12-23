# Affectus

`affectus` provides checked maps between small finite shapes. `SimplexMap` is
an order-preserving map between finite ordered sets of points (the simplex
category Δ), `CubeMap` is a substitution of Boolean cube coordinates (the
Cartesian cube category □), and `CubeSimplex` is a chain of cube vertices on
which both kinds of map act. Every map is validated when it is built and
composes with `then`.

```toml
[dependencies]
affectus = "0.2.0"
```

The crate has no feature flags.

## Example

```rust
use affectus::{Coordinate::Axis, CubeMap, SimplexMap};

fn main() {
    // Skip the middle point of three, then merge the first two: the identity.
    let face = SimplexMap::<2, 3>::coface(1).unwrap();
    assert_eq!(face.images(), &[0, 2]);
    let collapse = SimplexMap::<3, 2>::codegeneracy(0).unwrap();
    assert_eq!(face.then(collapse), SimplexMap::identity().unwrap());

    // The diagonal of the square copies one coordinate into two.
    let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
    assert_eq!(diagonal.apply([true]), [true, true]);
}
```

`f.then(g)` means "first `f`, then `g`", that is `g ∘ f`.

## Guarantees and limits

`SimplexMap<S, T>` counts points, not dimensions: `SimplexMap<2, 3>` maps two
points into three. Construction refuses an empty ordinal, an image outside
`0..T` and a decreasing image sequence with a typed `SimplexError`; repeated
images are allowed, since they express degeneracies. `CubeMap<S, T>` stores one
endpoint or source axis for each of the `T` target coordinates and refuses an
axis outside `0..S` with `CubeError`. It supports constants, exchange,
weakening and diagonals, but not reversal or connections (`min`, `max`), and it
evaluates only at Boolean vertices. `CubeSimplex<V, D>` is a nonempty chain of
`V` vertices of the `D`-cube in which no coordinate falls from `true` to
`false`; `reindex` selects vertices along a `SimplexMap`, `map_cube` moves
every vertex along a `CubeMap`, and the two commute.

All sizes are const generic parameters, so every value is a fixed-size array.
Construction, application and composition take time linear in those sizes. The
crate is `no_std`, has no dependencies, never allocates and contains no unsafe
code. It provides the index shapes only: no general simplicial or cubical sets,
fillers, Kan composition or effectful payloads.

## Related crates

`affectio` reindexes its affine computations along `CubeMap` and nothing else.
`potentia` reindexes nerves of free paths along `SimplexMap`. `affect`
re-exports this crate together with `affectio` under one import path.

## Evidence

The `CubeMap` operations (`new`, `coordinates`, `apply`, `then`, `identity`) are
translated to Lean with Charon and Aeneas. The Lean development
(`MinervaExtract.Affectus` and `Minerva.Verification.Cube`) states and proves
that, for every dimension, they agree with the geometric definitions of
evaluation, composition and identity, assuming the translation is faithful to
the compiled Rust.
`SimplexMap` and `CubeSimplex` are covered by exhaustive Rust tests over small
sizes only. The [assurance notes](https://github.com/almanaculum/wills/blob/affectus-v0.2.0/affectus/ASSURANCE.md)
in the repository list the tests, the proof lane and how to rerun them.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
