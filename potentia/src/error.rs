use core::fmt;

/// An endpoint of a generating arrow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
// The pinned Aeneas discriminant attribute gives anonymous instances global
// names. Distinguish the direct lane from the same types in Kripke extraction.
#[cfg_attr(potentia_direct_extraction, charon::rename("PotentiaEndpoint"))]
pub enum Endpoint {
    /// The arrow's source.
    Source,
    /// The arrow's target.
    Target,
}

/// Invalid incidence in a proposed quiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuivError {
    /// Index of the refused arrow.
    pub arrow: usize,
    /// Which endpoint failed validation.
    pub endpoint: Endpoint,
    /// The proposed vertex slot.
    pub vertex: usize,
    /// Number of available vertex slots.
    pub vertices: usize,
}

impl fmt::Display for QuivError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "arrow {} {:?} vertex {} is outside {} vertices",
            self.arrow, self.endpoint, self.vertex, self.vertices
        )
    }
}
impl core::error::Error for QuivError {}

/// A refused path operation. No operation truncates a word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(potentia_direct_extraction, charon::rename("PotentiaPathError"))]
pub enum PathError {
    /// The proposed starting object is outside the carrier.
    VertexOutOfBounds {
        /// Proposed vertex slot.
        vertex: usize,
        /// Available slots.
        vertices: usize,
    },
    /// An arrow index is outside the carrier.
    ArrowOutOfBounds {
        /// Position in the proposed word.
        position: usize,
        /// Proposed arrow slot.
        arrow: usize,
        /// Available slots.
        arrows: usize,
    },
    /// An arrow does not start where the preceding word ends.
    Disconnected {
        /// Position of the offending arrow.
        position: usize,
        /// Required source vertex.
        expected: usize,
        /// Actual arrow source.
        actual: usize,
    },
    /// The operands borrow different quiver instances.
    WrongQuiv,
    /// The right path does not start at the left path's target.
    NotComposable {
        /// Left target vertex.
        target: usize,
        /// Right source vertex.
        source: usize,
    },
    /// The entire result would exceed the chosen capacity.
    Capacity {
        /// Required generator slots.
        needed: usize,
        /// Available generator slots.
        capacity: usize,
    },
    /// The combined length cannot be represented by `usize`.
    LengthOverflow,
    /// A requested subpath interval is invalid.
    InvalidRange {
        /// First generator position.
        start: usize,
        /// Exclusive last generator position.
        end: usize,
        /// Path length.
        length: usize,
    },
}
impl fmt::Display for PathError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::VertexOutOfBounds { vertex, vertices } => {
                write!(f, "vertex {vertex} is outside {vertices} vertices")
            }
            Self::ArrowOutOfBounds {
                position,
                arrow,
                arrows,
            } => write!(
                f,
                "word position {position} references arrow {arrow} outside {arrows} arrows"
            ),
            Self::Disconnected {
                position,
                expected,
                actual,
            } => write!(
                f,
                "word position {position} starts at {actual}, expected {expected}"
            ),
            Self::WrongQuiv => f.write_str("paths must borrow the same quiver instance"),
            Self::NotComposable { target, source } => {
                write!(f, "left target {target} differs from right source {source}")
            }
            Self::Capacity { needed, capacity } => {
                write!(f, "path needs {needed} slots, capacity is {capacity}")
            }
            Self::LengthOverflow => f.write_str("combined path length overflows usize"),
            Self::InvalidRange { start, end, length } => {
                write!(f, "subpath range {start}..{end} is outside length {length}")
            }
        }
    }
}
impl core::error::Error for PathError {}

/// A refused quiver map or application of one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapError {
    /// An object image is outside the target carrier.
    VertexImageOutOfBounds {
        /// Source object slot.
        vertex: usize,
        /// Proposed target slot.
        image: usize,
    },
    /// A generator image is outside the target carrier.
    ArrowImageOutOfBounds {
        /// Source generator slot.
        arrow: usize,
        /// Proposed target slot.
        image: usize,
    },
    /// A generator image has different incidence from its mapped endpoints.
    Incidence {
        /// Source generator slot.
        arrow: usize,
    },
    /// The input or intermediate carrier is not this map's exact source.
    WrongQuiv,
}
impl fmt::Display for MapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::VertexImageOutOfBounds { vertex, image } => {
                write!(f, "object {vertex} has out-of-bounds image {image}")
            }
            Self::ArrowImageOutOfBounds { arrow, image } => {
                write!(f, "generator {arrow} has out-of-bounds image {image}")
            }
            Self::Incidence { arrow } => {
                write!(f, "generator {arrow} image does not preserve incidence")
            }
            Self::WrongQuiv => f.write_str("map input must borrow the exact source quiver"),
        }
    }
}
impl core::error::Error for MapError {}

/// Invalid subdivision of a path into a nerve spine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NerveError {
    /// An ordinary simplex has at least one vertex.
    Empty,
    /// The subdivision must cover exactly the supplied path.
    IncompleteSpine {
        /// First cut, which must be zero.
        first: usize,
        /// Last cut, which must equal the path length.
        last: usize,
        /// Supplied path length.
        length: usize,
    },
    /// A cut is beyond the path's last generator.
    CutOutOfBounds {
        /// Cut position in the spine.
        position: usize,
        /// Proposed generator position.
        cut: usize,
        /// Path length.
        length: usize,
    },
    /// Adjacent cuts decrease.
    NotMonotone {
        /// Position of the decreasing cut.
        position: usize,
    },
}
impl fmt::Display for NerveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("nerve simplex must have a vertex"),
            Self::IncompleteSpine {
                first,
                last,
                length,
            } => write!(
                f,
                "spine cuts {first}..{last} do not cover path 0..{length}"
            ),
            Self::CutOutOfBounds {
                position,
                cut,
                length,
            } => write!(
                f,
                "spine cut {position} is {cut}, beyond path length {length}"
            ),
            Self::NotMonotone { position } => write!(f, "spine cuts decrease at {position}"),
        }
    }
}
impl core::error::Error for NerveError {}
