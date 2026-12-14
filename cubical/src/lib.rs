//! Mathematical primitives for cubical theory.
//!
//! The first primitive is a finite cubical complex given as a marked box. A
//! box with `K` axes has positions `0..=extent[i]` on axis `i`; a table of
//! marks holds one Boolean per vertex in mixed radix order, axis 0 least
//! significant, and a vertex is legal when it is inside the box and marked.
//! The kernel decides legal cubes, builds the pair graph at a vertex, checks
//! the top-filling axiom, chordality and diamond-freeness of the pair graphs,
//! and fills the table of the count recursion over legal cubes. Under the
//! top-filling axiom and chordality that table counts the run classes to each
//! vertex. That is proved in Lean about the Charon and Aeneas translation of
//! this code, the translation assumed (`proofs/MinervaExtract/Cubical/`).
//!
//! The kernel also marks the vertices that runs from the origin reach
//! ([`reach_table`]), tests whether no axis can step from a vertex ([`dead`]),
//! finds the least reached dead vertex other than the top ([`deadlock`]), and
//! writes a run to a vertex, checked against the marks whatever table guides
//! it ([`witness`]). The forward cube axiom, which every lock program satisfies,
//! certifies the same table without chordality: [`forward`] decides it on the
//! reached vertices and [`forward_table`] fills the table when it holds. The
//! crate README lists what is proved about each function and under which
//! assumption.
//!
//! The crate is `no_std`, allocates nothing and has no dependencies; callers
//! supply every buffer. Public functions validate their arguments once and
//! refuse with [`KernelError`]; at most [`MAX_AXES`] axes are admitted.
//! [`cube_below`] scans all `2^K` masks of axes, and the count recursion asks
//! it once per mask at each vertex, so a table costs on the order of `4^K`
//! mask tests per vertex: meant for small boxes, up to about six axes.
//!
//! ```
//! use cubical::{certified_table, index};
//! // Two axes of one step each, every vertex legal: one class everywhere.
//! let extent = [1, 1];
//! let table = [true; 4];
//! let mut out = [0i64; 4];
//! assert_eq!(certified_table(&extent, &table, &mut out), Ok(true));
//! assert_eq!(index(&extent, &[1, 1]).map(|c| out[c]), Ok(1));
//! ```

#![no_std]

mod table;

pub use table::reach::{dead, deadlock, reach_table, witness};
pub use table::tally::{forward, forward_table};
pub use table::{
    KernelError, MAX_AXES, above, below, card, cells, certified_table, chordal, cube_below, decode,
    diamond_free, eliminate, euler_at, euler_table, index, inside, legal, odd, pair_graph,
    top_filling,
};
