//! Bounded Boolean certificate framing, separate from semantic replay.
//!
//! Version one is `ISSY`, version byte `1`, an arity byte, a quotation-length
//! byte, that many quotation bytes, and four Boolean bytes in `ff, ft, tf, tt`
//! order. Booleans use exactly `0` or `1`. Every field is mandatory and trailing
//! bytes are refused. Decoding preserves an untrusted arity and quotation;
//! it establishes neither program meaning nor external prover provenance.

use core::fmt;

/// Seven header bytes, at most 255 quotation bytes, and four outcomes.
pub const MAX_BYTES: usize = 266;

/// A complete table indexed by the two ordered Boolean inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Outcomes {
    ff: bool,
    ft: bool,
    tf: bool,
    tt: bool,
}

impl Outcomes {
    /// Observes the candidate's result without asserting its correctness.
    pub fn get(self, first: bool, second: bool) -> bool {
        match (first, second) {
            (false, false) => self.ff,
            (false, true) => self.ft,
            (true, false) => self.tf,
            (true, true) => self.tt,
        }
    }
}

/// A well-framed candidate borrowing its quotation from the input packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Candidate<'a> {
    arity: usize,
    quotation: &'a [u8],
    outcomes: Outcomes,
}

impl<'a> Candidate<'a> {
    /// The sender's unverified scope declaration.
    pub fn arity(self) -> usize {
        self.arity
    }

    /// The exact quotation bytes supplied by the sender.
    pub fn quotation(self) -> &'a [u8] {
        self.quotation
    }

    /// Four claimed results, each tied to its fixed input position.
    pub fn outcomes(self) -> Outcomes {
        self.outcomes
    }
}

/// Transport refusals precede subject validation and proof replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeErrorKind {
    /// The packet exceeds [`MAX_BYTES`].
    ByteLimit,
    /// A mandatory header, quotation, or outcome byte is absent.
    Truncated,
    /// The packet does not start with `ISSY`.
    Magic,
    /// The version byte is unsupported.
    Version,
    /// An outcome byte is neither `0` nor `1`.
    Boolean,
    /// Bytes follow the complete declared packet.
    TrailingInput,
}

/// A bounded diagnostic that retains no packet data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodeError {
    kind: DecodeErrorKind,
    offset: usize,
}

impl DecodeError {
    /// The violated framing invariant.
    pub const fn kind(self) -> DecodeErrorKind {
        self.kind
    }

    /// Byte position of refusal; zero for the overall byte limit.
    pub const fn offset(self) -> usize {
        self.offset
    }

    fn new(kind: DecodeErrorKind, offset: usize) -> Self {
        Self { kind, offset }
    }
}

impl fmt::Display for DecodeError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{} at byte {}", self.kind, self.offset)
    }
}

impl core::error::Error for DecodeError {}

fn boolean(byte: u8, offset: usize) -> Result<bool, DecodeError> {
    match byte {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(DecodeError::new(DecodeErrorKind::Boolean, offset)),
    }
}

/// Decodes one complete packet without allocation or semantic validation.
///
/// Refusal precedence is byte limit, header length, magic, version, declared
/// packet length, then outcomes in input-pair order. Borrowed input is unchanged.
pub fn decode(bytes: &[u8]) -> Result<Candidate<'_>, DecodeError> {
    if bytes.len() > MAX_BYTES {
        return Err(DecodeError::new(DecodeErrorKind::ByteLimit, 0));
    }
    if bytes.len() < 7 {
        return Err(DecodeError::new(DecodeErrorKind::Truncated, bytes.len()));
    }
    if bytes[0] != b'I' || bytes[1] != b'S' || bytes[2] != b'S' || bytes[3] != b'Y' {
        return Err(DecodeError::new(DecodeErrorKind::Magic, 0));
    }
    if bytes[4] != 1 {
        return Err(DecodeError::new(DecodeErrorKind::Version, 4));
    }
    let end = 7 + bytes[6] as usize;
    if bytes.len() < end + 4 {
        return Err(DecodeError::new(DecodeErrorKind::Truncated, bytes.len()));
    }
    if bytes.len() > end + 4 {
        return Err(DecodeError::new(DecodeErrorKind::TrailingInput, end + 4));
    }
    let outcomes = Outcomes {
        ff: boolean(bytes[end], end)?,
        ft: boolean(bytes[end + 1], end + 1)?,
        tf: boolean(bytes[end + 2], end + 2)?,
        tt: boolean(bytes[end + 3], end + 3)?,
    };
    Ok(Candidate {
        arity: bytes[5] as usize,
        quotation: &bytes[7..end],
        outcomes,
    })
}

impl fmt::Display for DecodeErrorKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ByteLimit => write!(f, "packet exceeds {MAX_BYTES} bytes"),
            Self::Truncated => f.write_str("truncated packet"),
            Self::Magic => f.write_str("packet does not start with `ISSY`"),
            Self::Version => f.write_str("unsupported packet version"),
            Self::Boolean => f.write_str("outcome byte is neither 0 nor 1"),
            Self::TrailingInput => f.write_str("bytes follow the complete packet"),
        }
    }
}
