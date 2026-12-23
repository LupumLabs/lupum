# Affect

`affect` puts finite cube and simplex geometry and the affine execution
boundary under one import path. It re-exports every public item of `affectus`
and the `Computation` and `Substitution` types of `affectio`, unchanged, and
adds no types of its own. A design note on combining the two geometries,
`DESIGN.md`, stays in the repository.

```toml
[dependencies]
affect = "0.2.0"
```

The crate has no feature flags. It is `no_std`, and through `affectio` it
needs `alloc`.

## Example

```rust
use affect::{Computation, Coordinate::Axis, CubeMap};

fn main() {
    let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
    let plan = Computation::defer(|xy: [bool; 2], writes: &mut Vec<bool>| {
        let value = xy[0] && xy[1];
        writes.push(value);
        value
    })
    .reindex(diagonal);

    let mut writes = Vec::new();
    assert!(plan.run([true], &mut writes));
    assert_eq!(writes, [true]);
}
```

## Guarantees and limits

The guarantees are those of the two crates it re-exports. `Computation` is
affine: `bind`, `map`, `reindex` and `run` consume it, and nothing clones a
callback, a result or a resource. `Substitution` is sealed and implemented only
for `CubeMap`, so a computation over Boolean vertices can be pulled back along
cube maps and along nothing else. A `Computation` runs over any `Copy` context;
`CubeMap` evaluates only at Boolean vertices, and this is not a cubical type
theory with path transport or Kan composition. The
resource limits are described in the `affectus` and `affectio` READMEs.

## Related crates

Depend on `affectus` or `affectio` directly when only one side is needed, and
on `affectio` for its `desc` interpreter, which this crate does not re-export.
The `issy` crate re-exports this crate as `issy::affect` behind its `affect`
feature, and its `macros` feature provides `#[issy::settle]` for Agda contracts
on pure functions called inside an action.

## Evidence

This crate contains no logic of its own. The geometry laws are tested in
`affectus`, and for `CubeMap` they are stated and proved in Lean in
`Minerva.Verification.Cube`; the execution laws and the Agda constant-state
model live in `affectio`. The
[assurance notes](https://github.com/almanaculum/wills/blob/affect-v0.2.0/affect/ASSURANCE.md)
in the repository list the commands that check the three crates together and
the open questions for the next language boundary.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
