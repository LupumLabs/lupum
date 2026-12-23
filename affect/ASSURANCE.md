# Affect: notes and evidence

This is repository documentation for the `affect` crate. It holds the material
that the crate README carried before the 0.2.0 release: the commands that check
the geometry and execution crates together, and the open questions for the
next language boundary. The mixed-geometry design note is
[`DESIGN.md`](DESIGN.md).

## Checks

From the repository root:

```sh
cargo +1.98.0 test -p affectus -p affectio -p affect -p issy -p vav --features issy/macros --locked
cargo +1.98.0 test -p affectio -p affect --all-features --locked
cargo +1.98.0 clippy -p affectus -p affectio -p affect -p issy -p vav --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo +1.98.0 doc -p affectus -p affectio -p affect --no-deps --document-private-items --locked
cargo +1.98.0 run -p issy --features macros,affect --example phase_barrier --locked
```

The geometry laws and the open-box obstruction are tested in `affectus`; the
execution laws, cube reindexing, and the Agda constant-state replay live in
`affectio`. This crate carries no tests of its own. The phase-barrier example,
which puts `#[issy::settle(...)]` on a pure function inside a resource action,
moved to the `issy` crate in 0.2.0; compilation checks admission only and does
not verify that action.

## Next boundary

The next language contact belongs to [Vav](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/VAV_DESIGN.md): an admitted
fragment of the existing dCBPV+ language and its interpreter, with an explicit
admission/translation relation to the Affectio protocol. Cubical can express
the relevant contracts for Vav to interpret. Before adding
context-dependent resource types, specify their fibre category, permitted
reindexings, comparison maps, and coherence laws. Before adding outcome-dependent
certificates, specify dependent sequencing and its erasure laws. These are
separate obligations; a marker trait or a type named `Verified` supplies none
of them.
