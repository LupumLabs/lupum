extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::{DotSet, RunSet, StationDots};

mod error;
mod pure;

pub use error::{HaveSetDecodeBudget, HaveSetDecodeError, HaveSetEncodeError};

use pure::{HAVE_SET_WIRE_V1, PureDecodeError};

// Lifecycle preflight reuses the codec's header width.
pub use pure::HAVE_SET_WIRE_HEADER_LEN;
const HAVE_SET_STATION_LEN: usize = 4 + 8 + 4;
const HAVE_SET_RUN_LEN: usize = 8 + 8;

/// Canonical version-1 bytes paired with their exact semantic decode budget.
///
/// Values can only be constructed by [`DotSet::encode_v1`], after every v1
/// count constraint has passed. The budget is derived from the
/// held value, never from untrusted wire bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HaveSetFrameV1 {
    bytes: Vec<u8>,
    required_budget: HaveSetDecodeBudget,
}

impl HaveSetFrameV1 {
    /// Canonical v1 wire bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Exact exception-dot budget required to decode this frame.
    #[must_use]
    pub const fn required_budget(&self) -> HaveSetDecodeBudget {
        self.required_budget
    }

    /// Consumes the capability into its canonical bytes.
    #[must_use]
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }
}

/// Checked facts required before allocating a version-1 frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct V1EncodePlan {
    station_count: u32,
    encoded_len: usize,
    required_budget: HaveSetDecodeBudget,
}

fn station_count_v1(stations: usize) -> Result<u32, HaveSetEncodeError> {
    u32::try_from(stations).map_err(|_| HaveSetEncodeError::TooManyStations { stations })
}

/// Exact v1 length for a gap-free set with `stations` rows, without allocation.
pub(in crate::metis) fn gap_free_encoded_len(stations: usize) -> Result<usize, HaveSetEncodeError> {
    let _ = station_count_v1(stations)?;
    Ok(HAVE_SET_WIRE_HEADER_LEN.saturating_add(stations.saturating_mul(HAVE_SET_STATION_LEN)))
}

fn run_count_v1(station: u32, runs: usize) -> Result<u32, HaveSetEncodeError> {
    u32::try_from(runs).map_err(|_| HaveSetEncodeError::TooManyRuns { station, runs })
}

impl V1EncodePlan {
    #[allow(clippy::for_kv_map)]
    fn for_set(dots: &DotSet) -> Result<Self, HaveSetEncodeError> {
        let stations = dots.stations.len();
        let station_count = station_count_v1(stations)?;

        let mut encoded_len = HAVE_SET_WIRE_HEADER_LEN;
        let mut exceptions = 0usize;
        for (&station, slot) in &dots.stations {
            let runs = slot.above.run_count();
            let _ = run_count_v1(station, runs)?;
            encoded_len = encoded_len
                .saturating_add(HAVE_SET_STATION_LEN)
                .saturating_add(runs.saturating_mul(HAVE_SET_RUN_LEN));
            // A run can name more dots than `usize` counts, and a saturated
            // budget would refuse the very frame it travels with.
            exceptions = usize::try_from(slot.above.dots())
                .ok()
                .and_then(|dots| exceptions.checked_add(dots))
                .ok_or(HaveSetEncodeError::TooManyExceptions { station })?;
        }

        Ok(Self {
            station_count,
            encoded_len,
            required_budget: HaveSetDecodeBudget::new(exceptions),
        })
    }
}

/// Lifts the pure core's error onto the public error surface, variant for
/// variant (the core carries no `thiserror`, per the S94 subset record; the
/// public type keeps the derive and its `Display` text unchanged).
const fn lift(error: PureDecodeError) -> HaveSetDecodeError {
    match error {
        PureDecodeError::UnknownVersion(version) => HaveSetDecodeError::UnknownVersion(version),
        PureDecodeError::UnexpectedLength { expected, found } => {
            HaveSetDecodeError::UnexpectedLength { expected, found }
        }
        PureDecodeError::EmptyStation { station } => HaveSetDecodeError::EmptyStation { station },
        PureDecodeError::NonAscendingStations { previous, found } => {
            HaveSetDecodeError::NonAscendingStations { previous, found }
        }
        PureDecodeError::ZeroLengthRun { station } => HaveSetDecodeError::ZeroLengthRun { station },
        PureDecodeError::NonMaximalRun { station, start } => {
            HaveSetDecodeError::NonMaximalRun { station, start }
        }
        PureDecodeError::RunOverflow {
            station,
            start,
            len,
        } => HaveSetDecodeError::RunOverflow {
            station,
            start,
            len,
        },
        PureDecodeError::RunTooLong {
            station,
            start,
            len,
        } => HaveSetDecodeError::RunTooLong {
            station,
            start,
            len,
        },
    }
}

impl DotSet {
    /// Exact byte length of a successful [`encode_v1`](Self::encode_v1),
    /// computed without allocating the frame.
    ///
    /// Embedding protocols use this to enforce their outer byte budget before
    /// asking the canonical encoder to allocate. The walk is `O(stations)`.
    ///
    /// # Errors
    ///
    /// Returns the intrinsic v1 count errors from
    /// [`encode_v1`](Self::encode_v1).
    pub fn encoded_len(&self) -> Result<usize, HaveSetEncodeError> {
        Ok(V1EncodePlan::for_set(self)?.encoded_len)
    }

    /// Encodes this have-set as a canonical version-1 frame.
    ///
    /// The returned capability exists only when every serialized count is
    /// exact. It carries the semantic exception budget needed for a guaranteed
    /// budgeted round trip; the secure default decoder remains byte-budgeted.
    ///
    /// # Byte identity is a v1 contract, not an evolving format
    ///
    /// Every encodable value has exactly one encoding. A future need is a sibling
    /// codec under a new version byte, never an in-place evolution of v1
    /// (R-8; the `VersionVector` frame's discipline, PRD 0007). Polis
    /// possession protocol v1 embeds these exact bytes since Polis S3
    /// (`5d10141`), so a version change is coordinated with that protocol.
    /// # Errors
    ///
    /// Returns [`HaveSetEncodeError::TooManyStations`] or
    /// [`HaveSetEncodeError::TooManyRuns`] when a v1 count is not representable,
    /// and [`HaveSetEncodeError::TooManyExceptions`] when no
    /// [`HaveSetDecodeBudget`] can state the exceptions.
    pub fn encode_v1(&self) -> Result<HaveSetFrameV1, HaveSetEncodeError> {
        let plan = V1EncodePlan::for_set(self)?;
        let mut out = Vec::with_capacity(plan.encoded_len);
        out.push(HAVE_SET_WIRE_V1);
        out.extend_from_slice(&plan.station_count.to_be_bytes());
        for (&station, slot) in &self.stations {
            out.extend_from_slice(&station.to_be_bytes());
            out.extend_from_slice(&slot.floor.to_be_bytes());
            let run_count = run_count_v1(station, slot.above.run_count())?;
            out.extend_from_slice(&run_count.to_be_bytes());
            for (start, last) in slot.above.runs() {
                out.extend_from_slice(&start.to_be_bytes());
                out.extend_from_slice(&(last - start + 1).to_be_bytes());
            }
        }
        debug_assert_eq!(out.len(), plan.encoded_len);
        Ok(HaveSetFrameV1 {
            bytes: out,
            required_budget: plan.required_budget,
        })
    }

    /// Decodes exactly one canonical frame produced by [`encode_v1`](Self::encode_v1),
    /// rejecting trailing bytes.
    ///
    /// # Errors
    /// [`HaveSetDecodeError::UnexpectedLength`] if `bytes` carries trailing bytes;
    /// otherwise the variants of [`from_prefix`](Self::from_prefix). Never panics
    /// on adversarial input.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, HaveSetDecodeError> {
        Self::from_bytes_with_budget(bytes, HaveSetDecodeBudget::new(bytes.len()))
    }

    /// Decodes exactly one canonical frame under a caller-supplied expansion
    /// budget, rejecting trailing bytes.
    ///
    /// This is the embedding-protocol counterpart to [`from_bytes`](Self::from_bytes).
    /// The caller must derive `budget` from a validated outer resource limit or
    /// authenticated structure. The default decoder remains the secure choice
    /// when no such bound exists.
    ///
    /// Polis possession protocol v1 uses this seam beneath its authenticated
    /// envelope, passing the receiver's validated exception ceiling. Accepted
    /// bytes and budget semantics are therefore a downstream protocol contract.
    ///
    /// # Errors
    /// [`HaveSetDecodeError::UnexpectedLength`] if `bytes` carries trailing bytes;
    /// otherwise the variants of
    /// [`from_prefix_with_budget`](Self::from_prefix_with_budget). Never panics
    /// on adversarial input.
    pub fn from_bytes_with_budget(
        bytes: &[u8],
        budget: HaveSetDecodeBudget,
    ) -> Result<Self, HaveSetDecodeError> {
        let (set, tail) = Self::from_prefix_with_budget(bytes, budget)?;
        if tail.is_empty() {
            Ok(set)
        } else {
            // `from_bytes` is `from_prefix` plus "the tail must be empty"; the
            // consumed prefix is the exact frame the counts described.
            Err(HaveSetDecodeError::UnexpectedLength {
                expected: bytes.len() - tail.len(),
                found: bytes.len(),
            })
        }
    }

    /// Decodes a canonical frame from the start of `bytes`, returning the have-set
    /// and the unconsumed tail (the [`VersionVector::from_prefix`] seam, one type
    /// over).
    ///
    /// Decode validates structure *and* canonical form, so a frame the type's own
    /// encoder could never produce is rejected rather than admitted, and every
    /// accepted frame re-encodes bit-for-bit (the canonical bijection). Rejected:
    /// stations not strictly ascending; a station with `floor == 0` and no runs
    /// (canonical form holds it absent); runs not strictly ascending; a run
    /// adjacent to the floor or to its predecessor (absorbable, so non-maximal); a
    /// zero-length run; a run whose end (`start + len - 1`) overflows [`u64`].
    ///
    /// Allocation is bounded by the input length, never by an untrusted count: the
    /// remaining byte budget is checked (in `u64`, so it cannot overflow `usize` on
    /// a 32-bit target) before each station header and before each station's run
    /// block, so a frame claiming `u32::MAX` stations or runs is rejected in `O(1)`
    /// against the buffer it cannot fill, exactly as [`VersionVector::from_prefix`]
    /// does.
    ///
    /// [`VersionVector::from_prefix`]: crate::metis::VersionVector::from_prefix
    ///
    /// # Errors
    /// [`HaveSetDecodeError::UnknownVersion`] for an unrecognized version byte;
    /// [`HaveSetDecodeError::UnexpectedLength`] if the input is shorter than a
    /// declared count requires; [`HaveSetDecodeError::EmptyStation`],
    /// [`HaveSetDecodeError::NonAscendingStations`],
    /// [`HaveSetDecodeError::ZeroLengthRun`],
    /// [`HaveSetDecodeError::NonMaximalRun`], and
    /// [`HaveSetDecodeError::RunOverflow`] for the canonical-form violations; and
    /// [`HaveSetDecodeError::RunTooLong`] when the runs name more dots
    /// than the input length justifies. Never panics on adversarial input.
    pub fn from_prefix(bytes: &[u8]) -> Result<(Self, &[u8]), HaveSetDecodeError> {
        Self::from_prefix_with_budget(bytes, HaveSetDecodeBudget::new(bytes.len()))
    }

    /// [`from_prefix`](Self::from_prefix) under a caller-supplied dot
    /// budget, for embedding codecs whose validated structure bounds the
    /// honest set (the rhapsody frames pass their decoded skeleton's
    /// cardinality: visibility is a subset of the skeleton). This buys an
    /// embedder what the byte-length default cannot: dense-above-a-hole
    /// values round-trip, and prefix acceptance is independent of the tail
    /// (a byte budget read through an outer tail inflates with it; the
    /// S197 gate review's finding). The standalone frame keeps the
    /// PRD 0016 byte-length budget.
    ///
    /// # Errors
    /// The [`HaveSetDecodeError`] variants of
    /// [`from_prefix`](Self::from_prefix), with
    /// [`RunTooLong`](HaveSetDecodeError::RunTooLong) read against
    /// `budget`. Never panics on adversarial input.
    pub fn from_prefix_with_budget(
        bytes: &[u8],
        budget: HaveSetDecodeBudget,
    ) -> Result<(Self, &[u8]), HaveSetDecodeError> {
        // Structure and canonical form are validated by the pure decode core
        // (`wire/pure.rs`), whose totality and acceptance-shape contracts are
        // machine-checked under the detached `proofs/` crate (ruling R-18);
        // this adapter only folds the flat validated output into the map form
        // and never re-derives a check. The shared source prevents proof-shadow
        // drift; the source-level result still trusts Creusot and its solvers.
        // A wire run cannot name more than `u64::MAX` dots. Saturating a wider
        // allocation domain therefore preserves every representable budget.
        let dot_budget = u64::try_from(budget.max_dots()).unwrap_or(u64::MAX);
        let success = pure::decode_prefix_with_budget(bytes, dot_budget).map_err(lift)?;
        let decoded = success.decoded;

        let mut stations = BTreeMap::new();
        let mut next_run = 0usize;
        for &(station, floor) in &decoded.stations {
            // The core emits each station's runs contiguously under its id,
            // in frame order, so a linear cursor partitions them exactly.
            let mut above = RunSet::new();
            while let Some(&(run_station, start, len)) = decoded.runs.get(next_run) {
                if run_station != station {
                    break;
                }
                // The core proved `len >= 1` and refused an end past the
                // `u64` ceiling; the total fallbacks keep this fold
                // panic-free without leaning on the proof.
                let last = start.checked_add(len.saturating_sub(1)).unwrap_or(start);
                let _ = above.insert(start, last);
                next_run += 1;
            }
            let _ = stations.insert(station, StationDots { floor, above });
        }

        Ok((
            Self { stations },
            bytes.get(decoded.consumed..).unwrap_or(&[]),
        ))
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
mod encode_plan_tests {
    use super::super::Dot;
    use super::{DotSet, HaveSetEncodeError, run_count_v1, station_count_v1};
    use crate::metis::VersionVector;

    #[test]
    fn v1_counts_accept_the_exact_limit() {
        let limit = u32::MAX as usize;
        assert_eq!(station_count_v1(limit), Ok(u32::MAX));
        assert_eq!(run_count_v1(7, limit), Ok(u32::MAX));
    }

    #[test]
    fn v1_counts_refuse_the_first_unrepresentable_value() {
        let first_too_many = u32::MAX as usize + 1;
        assert_eq!(
            station_count_v1(first_too_many),
            Err(HaveSetEncodeError::TooManyStations {
                stations: first_too_many,
            })
        );
        assert_eq!(
            run_count_v1(7, first_too_many),
            Err(HaveSetEncodeError::TooManyRuns {
                station: 7,
                runs: first_too_many,
            })
        );
    }

    /// Two stations can hold more exceptions than any budget states. The frame
    /// refuses; it never carries a budget that would reject it.
    #[test]
    fn v1_exceptions_are_exact_or_refused() {
        let mut seen = VersionVector::new();
        seen.observe(1, u64::MAX);
        let mut dots = DotSet::from_cut(&seen);
        assert!(dots.remove(Dot::from_parts(1, 1).unwrap()));
        let frame = dots.encode_v1().unwrap();
        assert_eq!(frame.required_budget().max_dots(), usize::MAX - 1);
        assert_eq!(
            DotSet::from_bytes_with_budget(frame.as_bytes(), frame.required_budget()).as_ref(),
            Ok(&dots)
        );

        assert!(dots.insert(Dot::from_parts(2, 2).unwrap()));
        assert_eq!(
            dots.encode_v1().unwrap().required_budget().max_dots(),
            usize::MAX
        );
        assert!(dots.insert(Dot::from_parts(2, 4).unwrap()));
        let refused = HaveSetEncodeError::TooManyExceptions { station: 2 };
        assert_eq!(dots.encode_v1(), Err(refused));
        assert_eq!(dots.encoded_len(), Err(refused));
        assert_eq!(dots.exceptions_len(), usize::MAX);
    }
}

// Proof selectors retain the public wrapper calls without widening the API.
#[allow(dead_code)]
pub(super) fn dot_set_from_bytes_extraction_root(
    bytes: &[u8],
) -> Result<DotSet, HaveSetDecodeError> {
    DotSet::from_bytes(bytes)
}

#[allow(dead_code)]
pub(super) fn dot_set_from_bytes_with_budget_extraction_root(
    bytes: &[u8],
    budget: HaveSetDecodeBudget,
) -> Result<DotSet, HaveSetDecodeError> {
    DotSet::from_bytes_with_budget(bytes, budget)
}

#[allow(dead_code)]
pub(super) fn dot_set_from_prefix_extraction_root(
    bytes: &[u8],
) -> Result<(DotSet, &[u8]), HaveSetDecodeError> {
    DotSet::from_prefix(bytes)
}

#[allow(dead_code)]
pub(super) fn dot_set_from_prefix_with_budget_extraction_root(
    bytes: &[u8],
    budget: HaveSetDecodeBudget,
) -> Result<(DotSet, &[u8]), HaveSetDecodeError> {
    DotSet::from_prefix_with_budget(bytes, budget)
}

#[allow(dead_code)]
pub(super) fn dot_set_encode_v1_extraction_root(
    dots: DotSet,
) -> (DotSet, Result<HaveSetFrameV1, HaveSetEncodeError>) {
    let frame = dots.encode_v1();
    (dots, frame)
}
