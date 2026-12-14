//! The pure decode core for the have-set frame: the Creusot-provable half of
//! [`DotSet::from_prefix`](crate::metis::DotSet::from_prefix), extracted under
//! the never-in-place discipline (horizons axis 5, S94; landed by ruling
//! R-18).
//!
//! This file is *dual-homed*: minerva compiles it contract-free (every proof
//! attribute is `#[cfg_attr(creusot, ...)]`, and `cfg(creusot)` is never set
//! by a normal build, so no proof dependency exists), and the detached
//! `proofs/` crate includes the same file by `#[path]` and compiles it under
//! `cargo creusot`, where the contracts come alive and the verification
//! conditions are discharged. One source, two readings; the shipped adapter
//! in `wire/mod.rs` is a thin fold over this core's output. The proven core is
//! the same source the normal build uses, never a mirrored shadow. Compiler,
//! runtime, and binary transfer remain outside this rung.
//!
//! The subset discipline (the S94 record, so the proof tail does not wag the
//! production dog *twice*): index-cursor reads instead of slice patterns
//! (array destructuring ICEs the 0.12 translator), unrolled big-endian
//! assembly instead of shift loops (constant-bounded overflow obligations),
//! hand-rolled comparison guards instead of `checked_*` (no library specs
//! needed), a plain error enum (no `thiserror` mask), derives gated off
//! under `cfg(creusot)` (a derived `Eq` pulls a `DeepModel` obligation), and
//! flat `Vec` output (no map model; the `BTreeMap`/`BTreeSet` fold stays on
//! the shipped side of the adapter).
//!
//! Creusot proves totality and the local acceptance shape. The generated Lean
//! lane proves whole-frame canonicality and exact expansion-budget
//! conservation. Canonical encoder coupling remains separate.

extern crate alloc;

use alloc::vec::Vec;

/// The pearlite vocabulary (`Int` in the quantifiers) and the loop-spec
/// macros, alive only under the proofs crate's `cargo creusot` compile; a
/// normal minerva build strips these imports with the rest of the proof
/// reading. Loop-spec attributes must be bare idents (the desugaring pass
/// collects sibling `#[invariant]`/`#[variant]` attributes by single ident
/// only, and one collected pass keeps the variant closure in the
/// first-statement slot the termination checker reads); only the FIRST
/// loop-spec attribute on a loop expands as a macro and so needs importing,
/// here `variant`, which leads every loop. The trailing `invariant`s are
/// consumed as inert tokens by that same pass.
#[cfg(creusot)]
use ::creusot_std::macros::variant;
#[cfg(creusot)]
use ::creusot_std::prelude::Int;

/// Version tag for the canonical have-set wire encoding (PRD 0016).
pub const HAVE_SET_WIRE_V1: u8 = 0x01;
/// Frame header: one version byte plus a `u32` big-endian station count.
pub const HAVE_SET_WIRE_HEADER_LEN: usize = 5;
/// One station header: `u32` station, `u64` floor, `u32` run count.
pub const HAVE_SET_WIRE_STATION_HEADER_LEN: usize = 16;
/// One run: a `u64` big-endian `start` then a `u64` big-endian `len`.
pub const HAVE_SET_WIRE_RUN_LEN: usize = 16;

/// The core's decode failure, variant-for-variant the public
/// [`HaveSetDecodeError`](super::HaveSetDecodeError) without the `thiserror`
/// derive (the S94 mask lesson); the adapter maps it one-to-one, so the
/// public error surface and its `Display` text are untouched.
#[cfg_attr(not(creusot), derive(Debug, Clone, Copy, PartialEq, Eq))]
pub enum PureDecodeError {
    /// The leading version byte is not a version this build understands.
    UnknownVersion(u8),
    /// The input is shorter than a declared count requires.
    UnexpectedLength {
        /// A lower bound on the frame length the declared counts require.
        expected: usize,
        /// The actual length of the supplied input.
        found: usize,
    },
    /// A station entry carried `floor == 0` and no runs (canonical form
    /// holds an empty station absent).
    EmptyStation {
        /// The station whose entry was empty.
        station: u32,
    },
    /// Station entries were not strictly ascending.
    NonAscendingStations {
        /// The preceding entry's station id.
        previous: u32,
        /// The offending station id.
        found: u32,
    },
    /// A run declared a length of zero.
    ZeroLengthRun {
        /// The station whose run carried the illegal zero length.
        station: u32,
    },
    /// A run began at or below its absorption point (non-maximal form).
    NonMaximalRun {
        /// The station whose run was absorbable.
        station: u32,
        /// The offending run's start dot.
        start: u64,
    },
    /// A run's end (`start + len - 1`) exceeds [`u64::MAX`].
    RunOverflow {
        /// The station whose run overflowed.
        station: u32,
        /// The run's start dot.
        start: u64,
        /// The run's declared length.
        len: u64,
    },
    /// The frame's runs would materialize more dots than the input length
    /// justifies (the decompression-bomb budget).
    RunTooLong {
        /// The station whose run overran the budget.
        station: u32,
        /// The run's start dot.
        start: u64,
        /// The run's declared length.
        len: u64,
    },
}

/// A structurally validated frame: the flat, map-free reading of exactly the
/// bytes a canonical encoder produces. `stations` carries `(station, floor)`
/// in frame order; `runs` carries `(station, start, len)` in frame order,
/// each run's station equal to some station entry's and the runs of one
/// station contiguous. The adapter folds this into the `BTreeMap` form.
#[cfg_attr(not(creusot), derive(Debug, Clone, PartialEq, Eq))]
pub struct PureDecoded {
    /// Per frame station record, `(station, floor)`, strictly ascending.
    pub stations: Vec<(u32, u64)>,
    /// Every validated run, `(station, start, len)`, `len >= 1`, budget
    /// charged; grouped contiguously by station in frame order.
    pub runs: Vec<(u32, u64, u64)>,
    /// The number of frame bytes consumed (the prefix boundary).
    pub consumed: usize,
}

/// A successful decode and the expansion allowance it did not consume.
#[cfg_attr(not(creusot), derive(Debug, Clone, PartialEq, Eq))]
pub struct PureDecodeSuccess {
    /// The canonical decoded value.
    pub decoded: PureDecoded,
    /// Expansion allowance left after every accepted run was charged.
    pub remaining_budget: u64,
}

impl PureDecoded {
    /// Number of exceptional dots materialized by this frame.
    ///
    /// The Aeneas lane extracts this proof-side helper. The production adapter
    /// does not need to recompute the charge after admission.
    #[cfg(not(creusot))]
    #[must_use]
    #[allow(dead_code)] // Extracted by Aeneas; the production adapter does not need it yet.
    fn admission_cost(&self) -> u64 {
        let mut cost = 0u64;
        let mut next_run = 0usize;
        while let Some(&(_, _, len)) = self.runs.get(next_run) {
            cost = cost.saturating_add(len);
            next_run += 1;
        }
        cost
    }

    /// Reconstructs the unique canonical prefix represented by this value.
    ///
    /// The Aeneas lane extracts this implementation. Creusot 0.12 has no
    /// contracts for endian conversion or `Vec::extend_from_slice`; excluding
    /// this method is explicit rather than admitting impossible preconditions.
    #[cfg(not(creusot))]
    #[must_use]
    #[allow(dead_code)] // Extracted by Aeneas; the production encoder remains map-backed.
    fn encode(&self) -> Vec<u8> {
        let station_count = u32::try_from(self.stations.len()).unwrap_or(u32::MAX);
        let mut out = Vec::with_capacity(self.consumed);
        out.push(HAVE_SET_WIRE_V1);
        out.extend_from_slice(&station_count.to_be_bytes());

        let mut next_run = 0usize;
        for &(station, floor) in &self.stations {
            let first_run = next_run;
            while let Some(&(run_station, _, _)) = self.runs.get(next_run) {
                if run_station != station {
                    break;
                }
                next_run += 1;
            }
            let run_count = u32::try_from(next_run - first_run).unwrap_or(u32::MAX);

            out.extend_from_slice(&station.to_be_bytes());
            out.extend_from_slice(&floor.to_be_bytes());
            out.extend_from_slice(&run_count.to_be_bytes());
            for &(_, start, len) in &self.runs[first_run..next_run] {
                out.extend_from_slice(&start.to_be_bytes());
                out.extend_from_slice(&len.to_be_bytes());
            }
        }
        out
    }
}

/// Big-endian `u32` at `bytes[at..at + 4]`. Unrolled so every overflow
/// obligation is a constant bound (each term is at most `255 << 24` and the
/// sum is at most `u32::MAX` exactly).
#[cfg_attr(creusot, ::creusot_std::macros::check(terminates))]
#[cfg_attr(creusot, ::creusot_std::macros::requires(at@ + 4 <= bytes@.len()))]
const fn be_u32(bytes: &[u8], at: usize) -> u32 {
    (bytes[at] as u32) * 0x0100_0000
        + (bytes[at + 1] as u32) * 0x0001_0000
        + (bytes[at + 2] as u32) * 0x0000_0100
        + (bytes[at + 3] as u32)
}

/// Big-endian `u64` at `bytes[at..at + 8]`, unrolled as [`be_u32`] is.
#[cfg_attr(creusot, ::creusot_std::macros::check(terminates))]
#[cfg_attr(creusot, ::creusot_std::macros::requires(at@ + 8 <= bytes@.len()))]
const fn be_u64(bytes: &[u8], at: usize) -> u64 {
    (bytes[at] as u64) * 0x0100_0000_0000_0000
        + (bytes[at + 1] as u64) * 0x0001_0000_0000_0000
        + (bytes[at + 2] as u64) * 0x0000_0100_0000_0000
        + (bytes[at + 3] as u64) * 0x0000_0001_0000_0000
        + (bytes[at + 4] as u64) * 0x0000_0000_0100_0000
        + (bytes[at + 5] as u64) * 0x0000_0000_0001_0000
        + (bytes[at + 6] as u64) * 0x0000_0000_0000_0100
        + (bytes[at + 7] as u64)
}

/// The error's `expected` field: the bytes the frame would need for the next
/// fixed-width record, saturating at the type ceiling so the arithmetic is
/// total without a slice-length axiom (unreachable in practice: a slice is
/// at most `isize::MAX` bytes).
#[cfg_attr(creusot, ::creusot_std::macros::check(terminates))]
const fn expected_at(pos: usize, need: usize) -> usize {
    if pos > usize::MAX - need {
        usize::MAX
    } else {
        pos + need
    }
}

/// One station's run-block verdict: the advanced cursor and remaining dot
/// budget, or the frame's refusal. A domain enum rather than `Result`,
/// deliberately: the terminates reading cannot spec `?`'s `Try::branch`
/// desugar (no termination contract upstream yet), and the crate's
/// `question_mark` lint forbids the manual propagation match over a
/// `Result`, so a `Result` here cannot satisfy both homes of this file at
/// once. The verdict enum says the same thing and both readers accept it
/// (the dual-home constraint, recorded in ruling R-18).
pub enum RunBlock {
    /// Every run validated: the cursor past the run block, and what remains
    /// of the whole-frame dot budget.
    Advanced(usize, u64),
    /// A run failed validation; the frame's refusal, verbatim.
    Refused(PureDecodeError),
}

/// One run's validated transition. Keeping the cursor, budget, separation
/// bound, and decoded run together makes a successful step atomic.
enum RunStep {
    Advanced {
        pos: usize,
        dot_budget: u64,
        min_start: Option<u64>,
        start: u64,
        len: u64,
    },
    Refused(PureDecodeError),
}

/// Validates one fixed-width run record without mutating the decoded frame.
/// The caller commits an [`RunStep::Advanced`] transition as one operation.
#[cfg_attr(creusot, ::creusot_std::macros::check(terminates))]
#[cfg_attr(creusot, ::creusot_std::macros::requires(pos@ <= bytes@.len()))]
#[cfg_attr(creusot, ::creusot_std::macros::ensures(match result {
    RunStep::Advanced { pos: new_pos, len, .. } =>
        new_pos@ <= bytes@.len() && len@ >= 1,
    RunStep::Refused(_) => true,
}))]
const fn decode_run(
    bytes: &[u8],
    pos: usize,
    station: u32,
    min_start: Option<u64>,
    dot_budget: u64,
) -> RunStep {
    if bytes.len() - pos < HAVE_SET_WIRE_RUN_LEN {
        return RunStep::Refused(PureDecodeError::UnexpectedLength {
            expected: expected_at(pos, HAVE_SET_WIRE_RUN_LEN),
            found: bytes.len(),
        });
    }

    let start = be_u64(bytes, pos);
    let len = be_u64(bytes, pos + 8);
    let pos = pos + HAVE_SET_WIRE_RUN_LEN;

    if len == 0 {
        return RunStep::Refused(PureDecodeError::ZeroLengthRun { station });
    }
    // One lower bound excludes both floor-absorbable and mergeable runs.
    // Shape precedes budget so malformed input cannot impersonate exhaustion.
    match min_start {
        Some(bound) if start >= bound => {}
        _ => {
            return RunStep::Refused(PureDecodeError::NonMaximalRun { station, start });
        }
    }
    // `len >= 1`; reject an inclusive endpoint beyond the integer ceiling.
    if len - 1 > u64::MAX - start {
        return RunStep::Refused(PureDecodeError::RunOverflow {
            station,
            start,
            len,
        });
    }
    // Every admitted run spends from the frame-wide expansion budget.
    if len > dot_budget {
        return RunStep::Refused(PureDecodeError::RunTooLong {
            station,
            start,
            len,
        });
    }

    let dot_budget = dot_budget - len;
    let last = start + (len - 1);
    // `None` means no representable canonical successor clears this run.
    let min_start = if last > u64::MAX - 2 {
        None
    } else {
        Some(last + 2)
    };
    RunStep::Advanced {
        pos,
        dot_budget,
        min_start,
        start,
        len,
    }
}

/// Decodes and validates one station's `run_count` runs starting at `pos`,
/// pushing each `(station, start, len)` onto `runs` and returning the new
/// cursor and the remaining dot budget as a [`RunBlock`] verdict. Check
/// order per run is the shipped contract's: length, non-zero, maximality
/// bound, `u64` end, then budget --- shape before the charge, so a
/// malformed run keeps its own name at every budget (S389, ruling
/// R-108).
#[cfg_attr(creusot, ::creusot_std::macros::check(terminates))]
#[cfg_attr(creusot, ::creusot_std::macros::requires(pos@ <= bytes@.len()))]
#[cfg_attr(creusot, ::creusot_std::macros::requires(
    forall<k: Int> 0 <= k && k < (*runs)@.len() ==> (*runs)@[k].2@ >= 1
))]
#[cfg_attr(creusot, ::creusot_std::macros::ensures(
    forall<k: Int> 0 <= k && k < (^runs)@.len() ==> (^runs)@[k].2@ >= 1
))]
#[cfg_attr(creusot, ::creusot_std::macros::ensures(match result {
    RunBlock::Advanced(new_pos, _) => new_pos@ <= bytes@.len(),
    RunBlock::Refused(_) => true,
}))]
fn decode_station_runs(
    bytes: &[u8],
    pos: usize,
    station: u32,
    floor: u64,
    run_count: u32,
    dot_budget: u64,
    runs: &mut Vec<(u32, u64, u64)>,
) -> RunBlock {
    let mut pos = pos;
    let mut dot_budget = dot_budget;
    // The lowest a run may start at and stay non-absorbable: strictly above
    // `floor + 1`, tracked forward as `previous end + 2`. `None` means the
    // ceiling closed the door on any further canonical run.
    let mut min_start: Option<u64> = if floor > u64::MAX - 2 {
        None
    } else {
        Some(floor + 2)
    };

    let mut r: u32 = 0;
    let mut refusal: Option<PureDecodeError> = None;
    #[cfg_attr(creusot, variant(run_count@ - r@))]
    #[cfg_attr(creusot, invariant(pos@ <= bytes@.len()))]
    #[cfg_attr(creusot, invariant(
        forall<k: Int> 0 <= k && k < runs@.len() ==> runs@[k].2@ >= 1
    ))]
    while r < run_count && refusal.is_none() {
        match decode_run(bytes, pos, station, min_start, dot_budget) {
            RunStep::Advanced {
                pos: new_pos,
                dot_budget: new_budget,
                min_start: new_min_start,
                start,
                len,
            } => {
                pos = new_pos;
                dot_budget = new_budget;
                min_start = new_min_start;
                runs.push((station, start, len));
            }
            RunStep::Refused(error) => refusal = Some(error),
        }
        r += 1;
    }
    #[allow(clippy::option_if_let_else)]
    match refusal {
        Some(error) => RunBlock::Refused(error),
        None => RunBlock::Advanced(pos, dot_budget),
    }
}

/// Decodes and structurally validates one canonical frame from the start of
/// `bytes`, returning the flat form and the consumed length. Exactly the
/// acceptance set and error assignment of the shipped
/// [`DotSet::from_prefix`](crate::metis::DotSet::from_prefix), whose
/// standalone budget is the input byte length (PRD 0016's
/// decompression-bomb rule, applied at the adapter): version, then per
/// station (length check, strict ascent, non-emptiness), then per run
/// (length check, non-zero length, maximality bound, `u64` end, dot
/// budget), in that order, so every input maps to the same verdict.
///
/// The run expansion may materialize at most `dot_budget` dots. An
/// embedding codec whose own validated structure bounds the honest set
/// passes that bound instead of the byte length (the rhapsody codecs pass
/// their decoded skeleton's cardinality, since visibility is a subset of
/// the skeleton); that also makes a *prefix* decode's acceptance
/// independent of whatever trails the frame (the S197 gate review's
/// finding: a byte-length budget read through an outer tail inflates with
/// the tail).
///
/// # Errors
/// The [`PureDecodeError`] variants, each mapped one-to-one onto the public
/// error by the adapter.
#[cfg_attr(creusot, ::creusot_std::macros::check(terminates))]
#[cfg_attr(creusot, ::creusot_std::macros::ensures(match result {
    Ok(d) => d.decoded.consumed@ <= bytes@.len()
        && (forall<i: Int, j: Int> 0 <= i && i < j && j < d.decoded.stations@.len()
            ==> d.decoded.stations@[i].0@ < d.decoded.stations@[j].0@)
        && (forall<k: Int> 0 <= k && k < d.decoded.runs@.len()
            ==> d.decoded.runs@[k].2@ >= 1),
    Err(_) => true,
}))]
pub fn decode_prefix_with_budget(
    bytes: &[u8],
    dot_budget: u64,
) -> Result<PureDecodeSuccess, PureDecodeError> {
    if bytes.len() < HAVE_SET_WIRE_HEADER_LEN {
        return Err(PureDecodeError::UnexpectedLength {
            expected: HAVE_SET_WIRE_HEADER_LEN,
            found: bytes.len(),
        });
    }
    let version = bytes[0];
    if version != HAVE_SET_WIRE_V1 {
        return Err(PureDecodeError::UnknownVersion(version));
    }
    let station_count = be_u32(bytes, 1);

    let mut pos = HAVE_SET_WIRE_HEADER_LEN;
    let mut stations: Vec<(u32, u64)> = Vec::new();
    let mut runs: Vec<(u32, u64, u64)> = Vec::new();
    let mut previous_station: Option<u32> = None;
    // The run expansion may materialize at most `dot_budget` dots (the
    // decompression-bomb budget; the standalone default is the input byte
    // length, PRD 0016).
    let mut dot_budget = dot_budget;

    let mut s: u32 = 0;
    let mut refusal: Option<PureDecodeError> = None;
    #[cfg_attr(creusot, variant(station_count@ - s@))]
    #[cfg_attr(creusot, invariant(pos@ <= bytes@.len()))]
    #[cfg_attr(creusot, invariant(
        forall<i: Int, j: Int> 0 <= i && i < j && j < stations@.len()
            ==> stations@[i].0@ < stations@[j].0@
    ))]
    #[cfg_attr(creusot, invariant(match previous_station {
        Some(previous) => forall<i: Int> 0 <= i && i < stations@.len()
            ==> stations@[i].0@ <= previous@,
        None => stations@.len() == 0,
    }))]
    #[cfg_attr(creusot, invariant(
        forall<k: Int> 0 <= k && k < runs@.len() ==> runs@[k].2@ >= 1
    ))]
    while s < station_count && refusal.is_none() {
        if bytes.len() - pos < HAVE_SET_WIRE_STATION_HEADER_LEN {
            refusal = Some(PureDecodeError::UnexpectedLength {
                expected: expected_at(pos, HAVE_SET_WIRE_STATION_HEADER_LEN),
                found: bytes.len(),
            });
        } else {
            let station = be_u32(bytes, pos);
            let floor = be_u64(bytes, pos + 4);
            let run_count = be_u32(bytes, pos + 12);
            pos += HAVE_SET_WIRE_STATION_HEADER_LEN;

            if let Some(previous) = previous_station
                && station <= previous
            {
                refusal = Some(PureDecodeError::NonAscendingStations {
                    previous,
                    found: station,
                });
            } else {
                previous_station = Some(station);

                if floor == 0 && run_count == 0 {
                    // Canonical form holds an empty station absent.
                    refusal = Some(PureDecodeError::EmptyStation { station });
                } else {
                    stations.push((station, floor));

                    match decode_station_runs(
                        bytes, pos, station, floor, run_count, dot_budget, &mut runs,
                    ) {
                        RunBlock::Refused(error) => refusal = Some(error),
                        RunBlock::Advanced(new_pos, new_budget) => {
                            pos = new_pos;
                            dot_budget = new_budget;
                        }
                    }
                }
            }
        }
        s += 1;
    }
    #[allow(clippy::option_if_let_else)]
    match refusal {
        Some(error) => Err(error),
        None => Ok(PureDecodeSuccess {
            decoded: PureDecoded {
                stations,
                runs,
                consumed: pos,
            },
            remaining_budget: dot_budget,
        }),
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn frame(station: u32, floor: u64, runs: &[(u64, u64)]) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.push(HAVE_SET_WIRE_V1);
        bytes.extend_from_slice(&1u32.to_be_bytes());
        bytes.extend_from_slice(&station.to_be_bytes());
        bytes.extend_from_slice(&floor.to_be_bytes());
        let run_count = u32::try_from(runs.len()).unwrap_or(u32::MAX);
        bytes.extend_from_slice(&run_count.to_be_bytes());
        for &(start, len) in runs {
            bytes.extend_from_slice(&start.to_be_bytes());
            bytes.extend_from_slice(&len.to_be_bytes());
        }
        bytes
    }

    fn push_station(bytes: &mut Vec<u8>, station: u32, floor: u64, runs: &[(u64, u64)]) {
        bytes.extend_from_slice(&station.to_be_bytes());
        bytes.extend_from_slice(&floor.to_be_bytes());
        let run_count = u32::try_from(runs.len()).unwrap_or(u32::MAX);
        bytes.extend_from_slice(&run_count.to_be_bytes());
        for &(start, len) in runs {
            bytes.extend_from_slice(&start.to_be_bytes());
            bytes.extend_from_slice(&len.to_be_bytes());
        }
    }

    fn canonical_frame_strategy() -> impl Strategy<Value = (Vec<u8>, usize, u64, u64)> {
        (
            prop::collection::vec(
                (any::<u16>(), prop::collection::vec((0u8..8, 1u8..16), 0..5)),
                0..5,
            ),
            prop::collection::vec(any::<u8>(), 0..32),
            0u16..64,
        )
            .prop_map(|(row_seeds, suffix, budget_slack)| {
                let mut bytes = Vec::new();
                bytes.push(HAVE_SET_WIRE_V1);
                let station_count = u32::try_from(row_seeds.len()).expect("bounded generator");
                bytes.extend_from_slice(&station_count.to_be_bytes());

                let mut exact_cost = 0u64;
                for (index, (floor_seed, run_seeds)) in row_seeds.into_iter().enumerate() {
                    let floor = if floor_seed == 0 && run_seeds.is_empty() {
                        1
                    } else {
                        u64::from(floor_seed)
                    };
                    let station = u32::try_from(index * 2 + 1).expect("bounded generator");
                    let mut next_start = floor + 2;
                    let runs: Vec<_> = run_seeds
                        .into_iter()
                        .map(|(gap, len)| {
                            let start = next_start + u64::from(gap);
                            let len = u64::from(len);
                            next_start = start + len + 1;
                            exact_cost += len;
                            (start, len)
                        })
                        .collect();
                    push_station(&mut bytes, station, floor, &runs);
                }

                let consumed = bytes.len();
                bytes.extend_from_slice(&suffix);
                let budget = exact_cost + u64::from(budget_slack);
                (bytes, consumed, exact_cost, budget)
            })
    }

    #[test]
    fn accepted_ceiling_run_reencodes_and_costs_exactly() {
        let bytes = frame(7, 0, &[(u64::MAX, 1)]);
        let success = decode_prefix_with_budget(&bytes, 1).expect("valid ceiling run");
        let decoded = success.decoded;

        assert_eq!(decoded.encode(), bytes);
        assert_eq!(decoded.admission_cost(), 1);
        assert_eq!(decoded.consumed, bytes.len());
        assert_eq!(success.remaining_budget, 0);
        assert!(matches!(
            decode_prefix_with_budget(&bytes, 0),
            Err(PureDecodeError::RunTooLong { .. })
        ));
    }

    #[test]
    fn deep_floor_never_expands_into_cost() {
        let bytes = frame(9, u64::MAX, &[]);
        let success = decode_prefix_with_budget(&bytes, 0).expect("valid compressed floor");
        let decoded = success.decoded;

        assert_eq!(decoded.encode(), bytes);
        assert_eq!(decoded.admission_cost(), 0);
        assert_eq!(success.remaining_budget, 0);
    }

    #[test]
    fn multistation_value_reencodes_only_the_consumed_prefix() {
        let mut bytes = Vec::new();
        bytes.push(HAVE_SET_WIRE_V1);
        bytes.extend_from_slice(&2u32.to_be_bytes());
        push_station(&mut bytes, 3, 4, &[(7, 2), (11, 1)]);
        push_station(&mut bytes, 9, 0, &[(2, 3)]);
        let consumed = bytes.len();
        bytes.extend_from_slice(&[0xAA, 0xBB]);

        let success = decode_prefix_with_budget(&bytes, 6).expect("valid framed prefix");
        let decoded = success.decoded;

        assert_eq!(decoded.encode(), bytes[..consumed]);
        assert_eq!(decoded.admission_cost(), 6);
        assert_eq!(decoded.consumed, consumed);
        assert_eq!(success.remaining_budget, 0);
    }

    proptest! {
        #[test]
        fn every_generated_canonical_frame_reencodes_at_exact_cost(
            (bytes, consumed, exact_cost, budget) in canonical_frame_strategy(),
        ) {
            let success = decode_prefix_with_budget(&bytes, budget)
                .expect("the generator constructs canonical frames");
            let decoded = success.decoded;
            let canonical = decoded.encode();

            prop_assert_eq!(&canonical, &bytes[..consumed]);
            prop_assert_eq!(decoded.consumed, consumed);
            prop_assert_eq!(decoded.admission_cost(), exact_cost);
            prop_assert!(exact_cost <= budget);
            prop_assert_eq!(success.remaining_budget, budget - exact_cost);

            let replay = decode_prefix_with_budget(&canonical, exact_cost)
                .expect("a canonical value is admitted at its exact cost");
            prop_assert_eq!(&replay.decoded, &decoded);
            prop_assert_eq!(replay.remaining_budget, 0);

            if let Some(insufficient) = exact_cost.checked_sub(1) {
                let refused = matches!(
                    decode_prefix_with_budget(&canonical, insufficient),
                    Err(PureDecodeError::RunTooLong { .. })
                );
                prop_assert!(refused);
            }
        }
    }
}
