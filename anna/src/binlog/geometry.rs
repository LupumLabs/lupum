//! Validated frame geometry and wire lengths.

/// Byte order of a frame's payload length field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Endian {
    /// Little-endian integer encoding.
    Little,
    /// Big-endian integer encoding.
    Big,
}

/// Width of a frame's unsigned payload length field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LengthWidth {
    /// 32-bit unsigned payload length (`u32`).
    U32,
    /// 64-bit unsigned payload length (`u64`).
    U64,
}

impl LengthWidth {
    /// Width of the length field in bytes.
    #[must_use]
    pub const fn bytes(self) -> usize {
        match self {
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

/// Validated framing geometry of a length-prefixed binary log:
/// `[header (header_bytes)][payload (length from header)][trailer (trailer_bytes)]`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Layout {
    header_bytes: usize,
    length_offset: usize,
    length_width: LengthWidth,
    endian: Endian,
    trailer_bytes: usize,
    max_payload: usize,
}

impl Layout {
    /// A log whose frame header is a 4-byte little-endian `u32` payload length, followed by the
    /// payload and `trailer_bytes`.
    ///
    /// # Panics
    ///
    /// If `4 + max_payload + trailer_bytes` exceeds [`isize::MAX`].
    #[must_use]
    pub const fn u32_le(max_payload: usize, trailer_bytes: usize) -> Self {
        Self::custom(
            4,
            0,
            LengthWidth::U32,
            Endian::Little,
            trailer_bytes,
            max_payload,
        )
    }

    /// A log whose frame header is an 8-byte little-endian `u64` payload length, followed by the
    /// payload and `trailer_bytes`.
    ///
    /// # Panics
    ///
    /// If `8 + max_payload + trailer_bytes` exceeds [`isize::MAX`].
    #[must_use]
    pub const fn u64_le(max_payload: usize, trailer_bytes: usize) -> Self {
        Self::custom(
            8,
            0,
            LengthWidth::U64,
            Endian::Little,
            trailer_bytes,
            max_payload,
        )
    }

    /// A custom binary log layout with a fixed header of `header_bytes`, a payload length field at
    /// `length_offset`, and a fixed trailer of `trailer_bytes`.
    ///
    /// As soon as the entire header arrives, [`crate::binlog::Reader::next_frame`] rejects
    /// a declared payload above `max_payload` before reading the body or calling the verifier.
    /// An oversized declaration therefore takes precedence over any verifier error.
    ///
    /// # Panics
    ///
    /// If the length field extends past `header_bytes` or if
    /// `header_bytes + max_payload + trailer_bytes` exceeds [`isize::MAX`] (the maximum slice and
    /// `Vec<u8>` size in Rust).
    #[must_use]
    pub const fn custom(
        header_bytes: usize,
        length_offset: usize,
        length_width: LengthWidth,
        endian: Endian,
        trailer_bytes: usize,
        max_payload: usize,
    ) -> Self {
        let Some(length_end) = length_offset.checked_add(length_width.bytes()) else {
            panic!("length field offset overflows usize");
        };
        assert!(
            length_end <= header_bytes,
            "length field extends past header"
        );
        let Some(min_frame) = header_bytes.checked_add(trailer_bytes) else {
            panic!("header and trailer bytes exceed isize::MAX");
        };
        let Some(max_frame) = min_frame.checked_add(max_payload) else {
            panic!("maximum frame size exceeds isize::MAX");
        };
        assert!(
            max_frame <= isize::MAX as usize,
            "maximum frame size exceeds isize::MAX"
        );
        Self {
            header_bytes,
            length_offset,
            length_width,
            endian,
            trailer_bytes,
            max_payload,
        }
    }

    /// Fixed header size in bytes.
    #[must_use]
    pub const fn header_bytes(&self) -> usize {
        self.header_bytes
    }

    /// Fixed trailer size in bytes.
    #[must_use]
    pub const fn trailer_bytes(&self) -> usize {
        self.trailer_bytes
    }

    /// Maximum allowed payload size in bytes.
    #[must_use]
    pub const fn max_payload(&self) -> usize {
        self.max_payload
    }

    /// Minimum size of a complete frame (`header_bytes + trailer_bytes`).
    #[must_use]
    pub const fn min_frame_bytes(&self) -> usize {
        self.header_bytes + self.trailer_bytes
    }

    /// Maximum size of a complete frame (`header_bytes + max_payload + trailer_bytes`).
    #[must_use]
    pub const fn max_frame_bytes(&self) -> usize {
        self.min_frame_bytes() + self.max_payload
    }

    /// Narrow only after the validated slice bound applies to the wire length.
    pub(super) const fn frame_len(&self, declared: u64) -> Option<usize> {
        if declared > self.max_payload as u64 {
            return None;
        }
        Some(self.min_frame_bytes() + declared as usize)
    }

    pub(super) const fn length_field(&self) -> (usize, LengthWidth, Endian) {
        (self.length_offset, self.length_width, self.endian)
    }

    pub(super) fn read_length(&self, header: &[u8]) -> u64 {
        let start = self.length_offset;
        let end = start + self.length_width.bytes();
        crate::prefix::decode(self.endian.little(), &header[start..end])
    }

    /// A configured ceiling can exceed what the length field can encode.
    fn wire_limit(&self) -> u64 {
        let max = self.max_payload as u64;
        match self.length_width {
            LengthWidth::U32 => max.min(u64::from(u32::MAX)),
            LengthWidth::U64 => max,
        }
    }

    /// A cut before or inside the field must still admit some permitted length.
    pub(super) fn length_prefix_can_fit(&self, partial: &[u8]) -> bool {
        let start = self.length_offset.min(partial.len());
        let read = crate::prefix::uint(
            self.endian.little(),
            self.length_width.bytes(),
            &partial[start..],
            0,
            self.wire_limit(),
        );
        !matches!(read, Err(crate::prefix::Stop::Foreign))
    }
}

impl Endian {
    const fn little(self) -> bool {
        matches!(self, Self::Little)
    }
}

/// What can be established without consuming any bytes of the next frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Boundary {
    NeedHeader,
    TooLong { declared: u64 },
    NeedBody { frame_len: usize },
    Complete { frame_len: usize },
}

impl Layout {
    pub(super) fn boundary(&self, bytes: &[u8]) -> Boundary {
        if bytes.len() < self.header_bytes {
            return Boundary::NeedHeader;
        }
        let declared = self.read_length(bytes);
        let Some(frame_len) = self.frame_len(declared) else {
            return Boundary::TooLong { declared };
        };
        if bytes.len() < frame_len {
            Boundary::NeedBody { frame_len }
        } else {
            Boundary::Complete { frame_len }
        }
    }
}

/// The buffered prefix fits the current target, either header or full frame.
pub(super) const fn transfer(target: usize, held: usize, available: usize) -> (usize, bool) {
    let need = target - held;
    if available < need {
        (available, false)
    } else {
        (need, true)
    }
}

/// Only a complete frame supplied directly by the caller can be borrowed.
pub(super) enum FrameStep<'a> {
    BufferHeader,
    BufferFrame { frame_len: usize },
    TooLong { declared: u64 },
    Borrow { frame: &'a [u8], rest: &'a [u8] },
}

impl Layout {
    /// A buffered header has already been consumed. Commit a direct
    /// oversized header here, but leave a complete frame for verification.
    pub(super) fn header_step<'a>(&self, held: &[u8], input: &mut &'a [u8]) -> FrameStep<'a> {
        let bytes = *input;
        let direct = held.is_empty();
        match self.boundary(if direct { bytes } else { held }) {
            Boundary::NeedHeader => FrameStep::BufferHeader,
            Boundary::TooLong { declared } => {
                if direct {
                    *input = &bytes[self.header_bytes..];
                }
                FrameStep::TooLong { declared }
            }
            Boundary::Complete { frame_len } if direct => {
                let (frame, rest) = bytes.split_at(frame_len);
                FrameStep::Borrow { frame, rest }
            }
            Boundary::NeedBody { frame_len } | Boundary::Complete { frame_len } => {
                FrameStep::BufferFrame { frame_len }
            }
        }
    }
}
