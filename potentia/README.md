# Potentia

`potentia` stores a finite directed graph with labelled vertices and numbered
arrows, a quiver, and builds checked paths in it. Parallel arrows and loops stay
distinct, and a path is an exact sequence of arrows rather than a pair of
endpoints. Paths compose, map along graph maps, and cut into simplices that
`affectus` simplex maps reindex. Every value lives in fixed-size arrays whose
capacities the caller chooses.

```toml
[dependencies]
potentia = "0.2.0"
affectus = "0.2.0" # for the example, which builds a simplex map
```

The crate has no feature flags. Its only dependency is `affectus` 0.2.0.

## Example

```rust
use potentia::{Incidence, Nerve, Quiv};
use affectus::SimplexMap;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let q = Quiv::new(["Input", "Middle", "Output"], [
        Incidence::new(0, 1),
        Incidence::new(0, 1), // a distinct parallel arrow
        Incidence::new(1, 2),
        Incidence::new(1, 1), // a loop, not an identity
    ])?;
    let f = q.arrow(0).unwrap().path::<4>()?;
    let g = q.arrow(2).unwrap().path::<4>()?;
    let fg = f.then(&g)?;
    assert_eq!(fg.arrow_indices(), &[0, 2]);
    // The route through the parallel arrow is a different path.
    assert_ne!(fg, q.path::<4>(0, &[1, 2])?);
    // Cut the path into two legs, then take the face that composes them.
    let spine = Nerve::new(fg, [0, 1, 2])?;
    let face = spine.reindex(SimplexMap::<2, 3>::coface(1)?);
    assert_eq!(face.morphism(0), Some(fg));
    Ok(())
}
```

`p.then(&r)` means "first `p`, then `r`".

## Guarantees and limits

`Quiv<T, V, A>` owns `V` vertex labels and `A` arrows. Construction checks
every arrow's endpoints and reports the first bad one in `QuivError`. An
arrow's identity is its slot, so equal labels never identify vertices and two
arrows with the same endpoints stay different. Empty graphs, parallel arrows
and loops are valid. Labels are annotations only; the crate never interprets
or executes them.

`Path<'q, T, V, A, CAP>` holds at most `CAP` arrows and borrows its quiver, so it
cannot outlive it. Combining paths from two quiver instances is refused with
`PathError::WrongQuiv`, even when the instances are equal. Equality compares the
quiver, the starting vertex and the arrow sequence; it ignores capacity. A
finite quiver with a loop has paths of every length, so capacity is an
operational limit: a path operation whose result would exceed it refuses with
`PathError::Capacity`, giving the required and available sizes (wrapped in
`PathMapError` for path maps), and an unrepresentable length refuses with
`PathError::LengthOverflow`. Nothing truncates.
`then_with_capacity` and `with_capacity` move a result into a larger buffer.
Identities are units for every path; associativity holds whenever the whole
three-path concatenation fits the capacity.

`Nerve<'q, T, V, A, POINTS, CAP>` cuts one path into `POINTS - 1` consecutive legs.
`reindex` along an `affectus::SimplexMap` is total, because the selected legs
are never longer than the original path. All legs share the one capacity: the
sum of their lengths is the path's length and must fit `CAP`, so the crate
builds a bounded part of the usual nerve of the free category on the quiver.

`QuivMap` sends arrows to arrows. `PathMap` sends each arrow to a whole path,
possibly empty, stored in a `WordSubstitution<A, IMAGE>` with at most `IMAGE`
arrows per image. `map_word::<INPUT, OUTPUT>` first admits the input path into
its own buffer, then computes the full expanded length and refuses before
writing any output if that length exceeds `OUTPUT`. Storage is fixed by the type: `O(CAP)` for a path,
`O(CAP + POINTS)` for a nerve, `O(V + A)` for a `QuivMap` and
`O(V + A * (IMAGE + 1))` for a `PathMap`. The crate is `no_std`, never
allocates and contains no unsafe code. It has no relations between paths, no
quotients, no path algebras and no directed type theory.

## Related crates

`affectus` supplies the simplex maps that reindex nerves. `vav`, with its
opt-in `quiver` feature, interprets potentia paths as compositions of its
telescope substitutions. `minerva::presentation` re-exports potentia's path
types.

## Evidence

Quiver admission, path construction, word expansion and composition, path-map
construction, `map_word`, nerve construction and reindexing are translated to
Lean with Charon and Aeneas. The Lean development in
`Minerva.Verification.Potentia` states and proves their exact success
conditions, that expansion copies exactly the concatenated image words, that
reindexing is total, and that mapping a nerve commutes with reindexing for the
returns it covers. These results assume the translation is faithful to the
compiled Rust. Rust tests enumerate all short paths on small quivers for the
unit, associativity and naturality laws. The
[assurance notes](https://github.com/almanaculum/wills/blob/potentia-v0.2.0/potentia/ASSURANCE.md)
in the repository list the theorems, the remaining obligations and how to rerun
the checks.

## Rust version and license

Requires Rust 1.98 or later.

Licensed under either the Apache License, Version 2.0, or the MIT License, at
your option.
