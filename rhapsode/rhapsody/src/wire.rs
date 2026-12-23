#![doc = include_str!("../WIRE.md")]

use alloc::boxed::Box;
use alloc::rc::Rc;
#[cfg(target_has_atomic = "ptr")]
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use core::ops::Deref;

use minerva::metis::{
    Dot, DotFun, DotMap, DotSet, Dotted, HaveSetDecodeBudget, HaveSetDecodeError,
    HaveSetEncodeError,
};

use crate::core::{context_len, ensure_count};
use crate::{
    ElementId, Error, Identity, Limits, RegisterChange, RegisterClaim, RegisterSnapshot, Resource,
    SetChange, SetClaim, SetSnapshot,
};

/// Owned, immutable bytes for one register value or set key.
///
/// The choice affects memory only, never a frame. `Arc<[u8]>` lets an owner cross
/// threads. The trait is sealed because a set frame lists its keys in the order of
/// their type, which must be the lexicographic order of their bytes.
pub trait OwnedBytes:
    sealed::Sealed + Ord + Clone + Deref<Target = [u8]> + for<'a> From<&'a [u8]>
{
}

impl OwnedBytes for Rc<[u8]> {}
#[cfg(target_has_atomic = "ptr")]
impl OwnedBytes for Arc<[u8]> {}
impl OwnedBytes for Vec<u8> {}
impl OwnedBytes for Box<[u8]> {}

mod sealed {
    use super::*;

    pub trait Sealed {}

    impl Sealed for Rc<[u8]> {}
    #[cfg(target_has_atomic = "ptr")]
    impl Sealed for Arc<[u8]> {}
    impl Sealed for Vec<u8> {}
    impl Sealed for Box<[u8]> {}
}

/// Receiver policy for one complete record. All ceilings are inclusive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct WireLimits {
    /// Maximum byte length of the entire frame.
    pub frame_bytes: usize,
    /// Maximum byte length of any one value or key.
    pub item_bytes: usize,
    /// Limits on live bindings, context stations and expanded exceptions.
    pub structural: Limits,
}

impl WireLimits {
    /// Sets independent byte and structural ceilings. Zero is valid for each.
    #[must_use]
    pub const fn new(frame_bytes: usize, item_bytes: usize, structural: Limits) -> Self {
        Self {
            frame_bytes,
            item_bytes,
            structural,
        }
    }
}

/// A record could not be represented, decoded or admitted.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum WireError {
    /// The input exceeds the frame byte ceiling.
    FrameTooLarge,
    /// A value or key exceeds the item byte ceiling.
    ItemTooLarge,
    /// A field or frame length is not representable.
    LengthOverflow,
    /// The encoder could not reserve the output buffer.
    AllocationFailed,
    /// A field runs past the end of the input.
    Truncated,
    /// The decoder found bytes after the record.
    TrailingBytes,
    /// The Rhapsody magic bytes are absent.
    InvalidMagic,
    /// Unsupported outer frame version.
    UnknownVersion(u8),
    /// The frame belongs to a different family.
    WrongFamily,
    /// The record kind does not match the decoder.
    WrongKind,
    /// A live dot has counter zero.
    ZeroCounter,
    /// Keys or live dots repeat or appear out of order.
    NonAscending,
    /// A set key has no surviving additions.
    EmptyAdditions,
    /// Minerva could not encode the causal context.
    ContextEncode(HaveSetEncodeError),
    /// Minerva refused the causal context bytes.
    ContextDecode(HaveSetDecodeError),
    /// A structural ceiling, coverage check or binding check failed.
    Admission(Error),
}

impl fmt::Display for WireError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FrameTooLarge => f.write_str("frame exceeds byte limit"),
            Self::ItemTooLarge => f.write_str("value or key exceeds byte limit"),
            Self::LengthOverflow => f.write_str("record length or count is not representable"),
            Self::AllocationFailed => f.write_str("cannot reserve record buffer"),
            Self::Truncated => f.write_str("truncated record"),
            Self::TrailingBytes => f.write_str("trailing bytes after record"),
            Self::InvalidMagic => f.write_str("invalid Rhapsody record header"),
            Self::UnknownVersion(version) => write!(f, "unknown Rhapsody version {version}"),
            Self::WrongFamily => f.write_str("wrong Rhapsody family"),
            Self::WrongKind => f.write_str("wrong Rhapsody record kind"),
            Self::ZeroCounter => f.write_str("zero live dot counter"),
            Self::NonAscending => f.write_str("keys or dots are not strictly ascending"),
            Self::EmptyAdditions => f.write_str("set key has no additions"),
            Self::ContextEncode(error) => error.fmt(f),
            Self::ContextDecode(error) => error.fmt(f),
            Self::Admission(error) => error.fmt(f),
        }
    }
}

/// Displays as the error it wraps, so the source is what lies beneath that one.
impl core::error::Error for WireError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::ContextEncode(error) => core::error::Error::source(error),
            Self::ContextDecode(error) => core::error::Error::source(error),
            Self::Admission(error) => core::error::Error::source(error),
            _ => None,
        }
    }
}

impl From<Error> for WireError {
    fn from(error: Error) -> Self {
        Self::Admission(error)
    }
}

const MAGIC: [u8; 4] = *b"RHAP";
const VERSION: u8 = 1;
const REGISTER: u8 = 1;
const SET: u8 = 2;
const CHANGE: u8 = 1;
const CLAIM: u8 = 2;
const SNAPSHOT: u8 = 3;
const HEADER_LEN: usize = 4 + 3 + 16 + 16 + 8;
const DOT_LEN: usize = 4 + 8;

fn header(
    family: u8,
    kind: u8,
    identity: Identity,
    context: &DotSet,
    store_len: u128,
) -> Result<Vec<u8>, WireError> {
    let context = context.encode_v1().map_err(WireError::ContextEncode)?;
    let len = HEADER_LEN as u128 + context.as_bytes().len() as u128 + store_len;
    if len > isize::MAX as u128 {
        return Err(WireError::LengthOverflow);
    }
    let mut out = Vec::new();
    out.try_reserve_exact(len as usize)
        .map_err(|_| WireError::AllocationFailed)?;
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&[VERSION, family, kind]);
    out.extend_from_slice(&identity.object().to_be_bytes());
    out.extend_from_slice(&identity.domain().to_be_bytes());
    out.extend_from_slice(&identity.generation().to_be_bytes());
    out.extend_from_slice(context.as_bytes());
    Ok(out)
}

fn field(count: u128) -> Result<u32, WireError> {
    u32::try_from(count).map_err(|_| WireError::LengthOverflow)
}

fn put_dot(out: &mut Vec<u8>, dot: Dot) {
    out.extend_from_slice(&dot.station().to_be_bytes());
    out.extend_from_slice(&dot.counter().to_be_bytes());
}

fn encode_register<B: OwnedBytes>(
    kind: u8,
    identity: Identity,
    state: &Dotted<DotFun<B>>,
) -> Result<Vec<u8>, WireError> {
    let store = state.store();
    let count = field(store.len() as u128)?;
    let mut len = 4;
    for (_, value) in store {
        len += DOT_LEN as u128 + 4 + u128::from(field(value.len() as u128)?);
    }
    let mut out = header(REGISTER, kind, identity, state.context(), len)?;
    out.extend_from_slice(&count.to_be_bytes());
    for (dot, value) in store {
        put_dot(&mut out, dot);
        out.extend_from_slice(&field(value.len() as u128)?.to_be_bytes());
        out.extend_from_slice(value);
    }
    Ok(out)
}

fn encode_set<B: OwnedBytes>(
    kind: u8,
    identity: Identity,
    state: &Dotted<DotMap<B, DotSet>>,
) -> Result<Vec<u8>, WireError> {
    let store = state.store();
    let count = field(store.len() as u128)?;
    let mut len = 4;
    for (key, dots) in store {
        len += 8
            + u128::from(field(key.len() as u128)?)
            + DOT_LEN as u128 * u128::from(field(context_len(dots))?);
    }
    let mut out = header(SET, kind, identity, state.context(), len)?;
    out.extend_from_slice(&count.to_be_bytes());
    for (key, dots) in store {
        out.extend_from_slice(&field(key.len() as u128)?.to_be_bytes());
        out.extend_from_slice(key);
        out.extend_from_slice(&field(context_len(dots))?.to_be_bytes());
        for dot in dots.dots() {
            put_dot(&mut out, dot);
        }
    }
    Ok(out)
}

struct Reader<'a> {
    rest: &'a [u8],
    limits: WireLimits,
}

impl<'a> Reader<'a> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], WireError> {
        let (field, rest) = self.rest.split_first_chunk().ok_or(WireError::Truncated)?;
        self.rest = rest;
        Ok(*field)
    }

    fn count(&mut self) -> Result<usize, WireError> {
        usize::try_from(u32::from_be_bytes(self.take()?)).map_err(|_| WireError::LengthOverflow)
    }

    fn item(&mut self) -> Result<&'a [u8], WireError> {
        let len = self.count()?;
        if len > self.limits.item_bytes {
            return Err(WireError::ItemTooLarge);
        }
        let (item, rest) = self
            .rest
            .split_at_checked(len)
            .ok_or(WireError::Truncated)?;
        self.rest = rest;
        Ok(item)
    }

    fn dot(&mut self, previous: &mut Option<Dot>) -> Result<Dot, WireError> {
        let station = u32::from_be_bytes(self.take()?);
        let counter = u64::from_be_bytes(self.take()?);
        let dot = Dot::from_parts(station, counter).map_err(|_| WireError::ZeroCounter)?;
        if previous.is_some_and(|last| dot <= last) {
            return Err(WireError::NonAscending);
        }
        *previous = Some(dot);
        Ok(dot)
    }

    fn header(&mut self, family: u8, kind: u8) -> Result<(Identity, DotSet), WireError> {
        if self.rest.len() > self.limits.frame_bytes {
            return Err(WireError::FrameTooLarge);
        }
        if self.take()? != MAGIC {
            return Err(WireError::InvalidMagic);
        }
        let [version, found_family, found_kind] = self.take()?;
        if version != VERSION {
            return Err(WireError::UnknownVersion(version));
        }
        if found_family != family {
            return Err(WireError::WrongFamily);
        }
        if found_kind != kind {
            return Err(WireError::WrongKind);
        }
        let identity = Identity::new(
            u128::from_be_bytes(self.take()?),
            u128::from_be_bytes(self.take()?),
            u64::from_be_bytes(self.take()?),
        );
        // Peek at the v1 station count before Minerva allocates station rows.
        // Its own decoder accounts for all runs before expanding exceptions.
        let context = self.rest;
        let [version] = self.take()?;
        if version != 1 {
            return Err(WireError::ContextDecode(
                HaveSetDecodeError::UnknownVersion(version),
            ));
        }
        let limits = self.limits.structural;
        ensure_count(
            Resource::ContextStations,
            self.count()? as u128,
            limits.context_stations,
        )?;
        let budget = HaveSetDecodeBudget::new(limits.context_exceptions);
        let (context, rest) =
            DotSet::from_prefix_with_budget(context, budget).map_err(|error| {
                match error {
                    HaveSetDecodeError::RunTooLong { len, .. } => {
                        // Minerva reports the offending run, not the preceding charges.
                        WireError::Admission(Error::LimitExceeded {
                            resource: Resource::ContextExceptions,
                            limit: budget.max_dots(),
                            required: u128::from(len).max(budget.max_dots() as u128 + 1),
                        })
                    }
                    other => WireError::ContextDecode(other),
                }
            })?;
        self.rest = rest;
        Ok((identity, context))
    }

    fn finish(self) -> Result<(), WireError> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(WireError::TrailingBytes)
        }
    }

    // Do not reserve from a wire count. Charge even a minimum-sized row
    // against the remaining frame and the live-binding budget first.
    fn rows(&mut self, live: u128, min_width: usize) -> Result<usize, WireError> {
        let count = self.count()?;
        ensure_count(
            Resource::LiveBindings,
            live + count as u128,
            self.limits.structural.live_bindings,
        )?;
        if count > self.rest.len() / min_width {
            return Err(WireError::Truncated);
        }
        Ok(count)
    }

    fn register<B: OwnedBytes>(mut self) -> Result<DotFun<B>, WireError> {
        let count = self.rows(0, DOT_LEN + 4)?;
        let mut store = DotFun::new();
        let mut previous = None;
        for _ in 0..count {
            let dot = self.dot(&mut previous)?;
            if !store.insert(dot, B::from(self.item()?)) {
                return Err(WireError::NonAscending);
            }
        }
        self.finish()?;
        Ok(store)
    }

    fn set<B: OwnedBytes>(mut self, identity: Identity) -> Result<DotMap<B, DotSet>, WireError> {
        let count = self.rows(0, 8 + DOT_LEN)?;
        let mut entries = Vec::new();
        let mut previous = None;
        let mut live = 0;
        for _ in 0..count {
            let key = self.item()?;
            if previous.is_some_and(|last| key <= last) {
                return Err(WireError::NonAscending);
            }
            previous = Some(key);
            let additions = self.rows(live, DOT_LEN)?;
            if additions == 0 {
                return Err(WireError::EmptyAdditions);
            }
            live += additions as u128;
            let mut dots = DotSet::new();
            let mut last_dot = None;
            for _ in 0..additions {
                if !dots.insert(self.dot(&mut last_dot)?) {
                    return Err(WireError::NonAscending);
                }
            }
            entries.push((B::from(key), dots));
        }
        self.finish()?;
        DotMap::from_disjoint(entries).map_err(|collision| {
            WireError::Admission(Error::BindingConflict {
                element: ElementId::new(identity, collision.dot),
            })
        })
    }
}

/// Encodes one register claim.
pub fn encode_register_claim(record: &RegisterClaim) -> Result<Vec<u8>, WireError> {
    header(REGISTER, CLAIM, record.identity(), record.context(), 0)
}

/// Decodes exactly one register claim. Its truth remains a caller premise.
pub fn decode_register_claim(bytes: &[u8], limits: WireLimits) -> Result<RegisterClaim, WireError> {
    let mut reader = Reader {
        rest: bytes,
        limits,
    };
    let (id, context) = reader.header(REGISTER, CLAIM)?;
    reader.finish()?;
    Ok(RegisterClaim::try_from_context(
        id,
        context,
        limits.structural,
    )?)
}

/// Encodes one observed-set claim.
pub fn encode_set_claim(record: &SetClaim) -> Result<Vec<u8>, WireError> {
    header(SET, CLAIM, record.identity(), record.context(), 0)
}

/// Decodes exactly one observed-set claim. Its truth remains a caller premise.
pub fn decode_set_claim(bytes: &[u8], limits: WireLimits) -> Result<SetClaim, WireError> {
    let mut reader = Reader {
        rest: bytes,
        limits,
    };
    let (id, context) = reader.header(SET, CLAIM)?;
    reader.finish()?;
    Ok(SetClaim::try_from_context(id, context, limits.structural)?)
}

/// Encodes a register delta or full-state response.
pub fn encode_register_change<B: OwnedBytes>(
    record: &RegisterChange<B>,
) -> Result<Vec<u8>, WireError> {
    encode_register(CHANGE, record.identity(), record.kernel())
}

/// Decodes exactly one covered register change.
pub fn decode_register_change<B: OwnedBytes>(
    bytes: &[u8],
    limits: WireLimits,
) -> Result<RegisterChange<B>, WireError> {
    let mut reader = Reader {
        rest: bytes,
        limits,
    };
    let (id, context) = reader.header(REGISTER, CHANGE)?;
    Ok(RegisterChange::try_from_parts(
        id,
        reader.register()?,
        context,
        limits.structural,
    )?)
}

/// Encodes an observed-set delta or full-state response.
pub fn encode_set_change<B: OwnedBytes>(record: &SetChange<B>) -> Result<Vec<u8>, WireError> {
    encode_set(CHANGE, record.identity(), record.kernel())
}

/// Decodes exactly one covered observed-set change.
pub fn decode_set_change<B: OwnedBytes>(
    bytes: &[u8],
    limits: WireLimits,
) -> Result<SetChange<B>, WireError> {
    let mut reader = Reader {
        rest: bytes,
        limits,
    };
    let (id, context) = reader.header(SET, CHANGE)?;
    Ok(SetChange::try_from_parts(
        id,
        reader.set(id)?,
        context,
        limits.structural,
    )?)
}

/// Encodes register snapshot data without writer authority.
pub fn encode_register_snapshot<B: OwnedBytes>(
    record: &RegisterSnapshot<B>,
) -> Result<Vec<u8>, WireError> {
    encode_register(SNAPSHOT, record.identity(), record.kernel())
}

/// Decodes exactly one covered register snapshot without resuming a writer.
pub fn decode_register_snapshot<B: OwnedBytes>(
    bytes: &[u8],
    limits: WireLimits,
) -> Result<RegisterSnapshot<B>, WireError> {
    let mut reader = Reader {
        rest: bytes,
        limits,
    };
    let (id, context) = reader.header(REGISTER, SNAPSHOT)?;
    Ok(RegisterSnapshot::try_from_parts(
        id,
        reader.register()?,
        context,
        limits.structural,
    )?)
}

/// Encodes observed-set snapshot data without writer authority.
pub fn encode_set_snapshot<B: OwnedBytes>(record: &SetSnapshot<B>) -> Result<Vec<u8>, WireError> {
    encode_set(SNAPSHOT, record.identity(), record.kernel())
}

/// Decodes exactly one covered observed-set snapshot without resuming a writer.
pub fn decode_set_snapshot<B: OwnedBytes>(
    bytes: &[u8],
    limits: WireLimits,
) -> Result<SetSnapshot<B>, WireError> {
    let mut reader = Reader {
        rest: bytes,
        limits,
    };
    let (id, context) = reader.header(SET, SNAPSHOT)?;
    Ok(SetSnapshot::try_from_parts(
        id,
        reader.set(id)?,
        context,
        limits.structural,
    )?)
}
