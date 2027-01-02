//! Validate before allocating. No case folding, trimming or Unicode normalization.

use alloc::boxed::Box;
use core::fmt;

/// Maximum bytes in a principal name.
pub const MAX_PRINCIPAL_BYTES: usize = 64;
/// A note can be addressed by `note:` and the topic in a 64-byte field.
pub const MAX_TOPIC_BYTES: usize = 59;
/// Maximum bytes in an application-supplied retry key.
pub const MAX_KEY_BYTES: usize = 128;

fn checked(text: &str, limit: usize) -> Option<Box<str>> {
    if !(1..=limit).contains(&text.len()) {
        return None;
    }
    let valid = |byte| matches!(byte, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'-');
    text.bytes().all(valid).then(|| text.into())
}

/// An exact participant name in the alphabet `[a-z0-9._:-]`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Principal(Box<str>);

impl Principal {
    /// Parse a name independently of the kernel's enrolment table.
    ///
    /// # Errors
    ///
    /// Returns [`PrincipalError`] for an empty, oversized or malformed name.
    pub fn new(name: &str) -> Result<Self, PrincipalError> {
        checked(name, MAX_PRINCIPAL_BYTES)
            .map(Self)
            .ok_or(PrincipalError)
    }

    /// The name as it appears in a request.
    #[must_use]
    pub const fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for Principal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The input cannot name a participant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PrincipalError;

impl fmt::Display for PrincipalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a principal is 1 to {MAX_PRINCIPAL_BYTES} bytes of [a-z0-9._:-]"
        )
    }
}

impl core::error::Error for PrincipalError {}

/// A subject in the same alphabet as a principal. Debug output omits the text.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Topic(Box<str>);

impl Topic {
    /// Parse a topic without an implicit default.
    ///
    /// # Errors
    ///
    /// Returns [`TopicError`] for an empty, oversized or malformed topic.
    pub fn new(topic: &str) -> Result<Self, TopicError> {
        checked(topic, MAX_TOPIC_BYTES).map(Self).ok_or(TopicError)
    }

    /// The exact subject.
    #[must_use]
    pub const fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for Topic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Topic({} bytes)", self.0.len())
    }
}

/// The input cannot name a topic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TopicError;

impl fmt::Display for TopicError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a topic is 1 to {MAX_TOPIC_BYTES} bytes of [a-z0-9._:-]")
    }
}

impl core::error::Error for TopicError {}

/// A caller's stable key for one intent. Reuse it only for that exact retry.
///
/// The service combines the principal and key to locate the original receipt.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Idempotency(Box<str>);

impl Idempotency {
    /// Parse a retry key without deriving or truncating its request identity.
    ///
    /// # Errors
    ///
    /// Returns [`KeyError`] for an empty, oversized or malformed key.
    pub fn new(key: &str) -> Result<Self, KeyError> {
        checked(key, MAX_KEY_BYTES).map(Self).ok_or(KeyError)
    }

    /// The caller's original key.
    #[must_use]
    pub const fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Debug for Idempotency {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Key({} bytes)", self.0.len())
    }
}

/// The input cannot identify a retry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeyError;

impl fmt::Display for KeyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a key is 1 to {MAX_KEY_BYTES} bytes of [a-z0-9._:-]")
    }
}

impl core::error::Error for KeyError {}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::{format, string::ToString};
    use proptest::prelude::*;

    #[test]
    fn distinct_boundaries_do_not_shorten_or_disclose_values() {
        let topic = "sensitive".repeat(6);
        let key = "a".repeat(128);
        assert_eq!(Topic::new(&topic).unwrap().as_str(), topic);
        assert_eq!(Idempotency::new(&key).unwrap().as_str(), key);
        assert!(!format!("{:?}", Topic::new(&topic)).contains(&topic));
        assert!(!format!("{:?}", Idempotency::new(&key)).contains(&key));
        for text in ["", " Mixed", "name\n", "é", "a/b", "a,b", "name\0"] {
            assert_eq!(Principal::new(text), Err(PrincipalError));
            assert_eq!(Topic::new(text), Err(TopicError));
            assert_eq!(Idempotency::new(text), Err(KeyError));
        }
        for n in [1, 58, 59, 60, 63, 64, 65, 127, 128, 129] {
            let text = "x".repeat(n);
            assert_eq!(Principal::new(&text).is_ok(), n <= 64);
            assert_eq!(Topic::new(&text).is_ok(), n <= 59);
            assert_eq!(Idempotency::new(&text).is_ok(), n <= 128);
        }
    }

    proptest! {
        #[test]
        fn each_accepted_spelling_is_preserved_exactly(
            input in ".{0,150}|[a-z0-9._:-]{0,150}",
        ) {
            let valid = !input.is_empty()
                && input.bytes().all(|b| b"abcdefghijklmnopqrstuvwxyz0123456789._:-".contains(&b));
            let principal = Principal::new(&input);
            let topic = Topic::new(&input);
            let key = Idempotency::new(&input);
            prop_assert_eq!(principal.is_ok(), valid && input.len() <= 64);
            prop_assert_eq!(topic.is_ok(), valid && input.len() <= 59);
            prop_assert_eq!(key.is_ok(), valid && input.len() <= 128);
            if let Ok(name) = principal {
                prop_assert_eq!(name.to_string(), input.as_str());
            }
            if let Ok(topic) = topic {
                prop_assert_eq!(topic.as_str(), input.as_str());
            }
            if let Ok(key) = key {
                prop_assert_eq!(key.as_str(), input.as_str());
            }
        }
    }
}
