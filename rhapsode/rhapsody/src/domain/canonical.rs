//! Records with one encoding as bytes.

use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::sync::Arc;
use alloc::vec::Vec;

use super::{Fingerprint, Record};

/// A record that every replica encodes alike.
///
/// Implementations keep one law, in three parts:
///
/// - [`decode`](Self::decode) inverts [`encode`](Self::encode).
/// - Each value has one encoding, so `decode` refuses every other instead of mending it.
/// - The [fingerprint](Record::fingerprint) is [`Fingerprint::of`] the encoding. One made by
///   [`core::hash::Hash`] would vary with word size and byte order, and peers would report
///   conflicts that are not there.
///
/// A decoder refuses a received record that breaks it.
///
/// ```
/// use rhapsody::domain::{Canonical, Fingerprint, Record};
///
/// #[derive(Debug, PartialEq, Eq)]
/// struct Title(String);
///
/// impl Record for Title {
///     fn fingerprint(&self) -> Fingerprint {
///         Fingerprint::of(self.0.as_bytes())
///     }
/// }
///
/// impl Canonical for Title {
///     fn encode(&self, out: &mut Vec<u8>) {
///         out.extend_from_slice(self.0.as_bytes());
///     }
///
///     fn decode(bytes: &[u8]) -> Option<Self> {
///         String::from_utf8(bytes.to_vec()).ok().map(Self)
///     }
/// }
///
/// assert_eq!(Title::decode("café".as_bytes()), Some(Title("café".into())));
/// assert_eq!(Title::decode(b"\xff"), None);
/// ```
pub trait Canonical: Record + Sized {
    /// Appends the encoding.
    ///
    /// Its length is known only once all of it is written, so whoever refuses a long record has
    /// held it whole.
    fn encode(&self, out: &mut Vec<u8>);

    /// The value with this encoding, if there is one.
    fn decode(bytes: &[u8]) -> Option<Self>;
}

impl<T: Canonical> Canonical for Arc<T> {
    fn encode(&self, out: &mut Vec<u8>) {
        T::encode(self, out);
    }

    fn decode(bytes: &[u8]) -> Option<Self> {
        T::decode(bytes).map(Self::new)
    }
}

// Bytes encode themselves.
macro_rules! bytes {
    ($($owned:ty),+) => {$(
        impl Record for $owned {
            fn fingerprint(&self) -> Fingerprint {
                Fingerprint::of(self)
            }
        }

        impl Canonical for $owned {
            fn encode(&self, out: &mut Vec<u8>) {
                out.extend_from_slice(self);
            }

            fn decode(bytes: &[u8]) -> Option<Self> {
                Some(bytes.into())
            }
        }
    )+};
}

bytes!(Vec<u8>, Box<[u8]>, Rc<[u8]>, Arc<[u8]>);
