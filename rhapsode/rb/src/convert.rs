//! Checked conversions. None of them calls a method such as `to_str`, but finding
//! a record's class can run Ruby code, so convert before borrowing a replica.

use magnus::{
    Error, ExceptionClass, Integer, RBignum, RClass, RString, Ruby, Symbol, TryConvert, Value,
    encoding::EncodingCapable,
    method,
    prelude::*,
    rb_sys::{AsRawValue, protect},
};
use rhapsode::FrameError;
use rhapsode::domain::Scope;
use rhapsode::durable::ViewVersion;
use rhapsode::text::{Anchor, Bias, DocumentId, TextLimits};

use crate::{collections::records, error};

/// An Integer in range. Floats and `to_int` are refused.
pub(crate) struct Int<T>(pub T);

impl<T: TryFrom<u128>> TryConvert for Int<T> {
    fn try_convert(value: Value) -> Result<Self, Error> {
        let ruby = Ruby::get_with(value);
        let integer = Integer::from_value(value).ok_or_else(|| expected(&ruby, "Integer"))?;
        // Magnus reads a bignum by its decimal digits, so reject negative or
        // oversized bignums inside `rb_protect` before calling `to_u128`.
        let out_of_range = if RBignum::from_value(value).is_some() {
            let zero = protected_u64(&ruby, 0)?;
            let max = self::integer(&ruby, u128::MAX)?;
            let mut bounded_out = false;
            protect(|| {
                bounded_out = integer < zero || integer > max;
                ruby.qnil().as_raw()
            })?;
            bounded_out
        } else {
            false
        };
        (!out_of_range)
            .then(|| integer.to_u128().ok())
            .flatten()
            .and_then(|number| T::try_from(number).ok())
            .map(Self)
            .ok_or_else(|| {
                let class = ruby.exception_range_error();
                Error::new(class, "integer is negative or too large")
            })
    }
}

/// A `Rhapsode::ViewVersion` whose members are in range.
pub(crate) fn view(value: Value) -> Result<ViewVersion, Error> {
    let record = records::given(value, "ViewVersion")?;
    let Int(document) = record.getmember("document")?;
    let Int(station) = record.getmember("station")?;
    let Int(revision) = record.getmember("revision")?;
    Ok(ViewVersion {
        document: DocumentId(document),
        station,
        revision,
    })
}

/// Attaches the check that `ViewVersion.new` runs.
pub(crate) fn define_view(class: RClass) -> Result<(), Error> {
    fn check(this: Value) -> Result<(), Error> {
        view(this).map(drop)
    }
    class.define_private_method("check", method!(check, 0))
}

/// A `Rhapsode::Scope` whose members are in range, or an Integer for the object of that number.
pub(crate) struct Place(pub Scope);

impl TryConvert for Place {
    fn try_convert(value: Value) -> Result<Self, Error> {
        if Integer::from_value(value).is_some() {
            let Int(object) = Int::try_convert(value)?;
            return Ok(Self(Scope {
                object,
                domain: 0,
                generation: 0,
            }));
        }
        scope(value).map(Self)
    }
}

fn scope(value: Value) -> Result<Scope, Error> {
    let record = records::given(value, "Scope")?;
    let Int(object) = record.getmember("object")?;
    let Int(domain) = record.getmember("domain")?;
    let Int(generation) = record.getmember("generation")?;
    Ok(Scope {
        object,
        domain,
        generation,
    })
}

/// Attaches the check that `Scope.new` runs.
pub(crate) fn define_scope(class: RClass) -> Result<(), Error> {
    fn check(this: Value) -> Result<(), Error> {
        scope(this).map(drop)
    }
    class.define_private_method("check", method!(check, 0))
}

/// An Integer from native arithmetic inside `rb_protect` so Bignum OOM unwinds cleanly.
pub(crate) fn integer(ruby: &Ruby, number: u128) -> Result<Integer, Error> {
    let mut out = None;
    protect(|| {
        let word = |bits: u128| ruby.integer_from_u64(bits as u64);
        let int = match number >> 64 {
            0 => word(number),
            high => word(high) * (word(u64::MAX.into()) + word(1)) + word(number),
        };
        out = Some(int);
        int.as_raw()
    })?;
    Ok(out.expect("protected closure returned"))
}

/// Converts a `u64` to a Ruby `Integer` inside `rb_protect` so Bignum OOM unwinds cleanly.
pub(crate) fn protected_u64(ruby: &Ruby, number: u64) -> Result<Integer, Error> {
    let mut out = None;
    protect(|| {
        let int = ruby.integer_from_u64(number);
        out = Some(int);
        int.as_raw()
    })?;
    Ok(out.expect("protected closure returned"))
}

// Naming the class of what was given would call its `to_s`.
pub(crate) fn expected(ruby: &Ruby, what: &str) -> Error {
    Error::new(ruby.exception_type_error(), format!("expected {what}"))
}

pub(crate) fn at_most(ruby: &Ruby, name: &str, value: usize, max: usize) -> Result<usize, Error> {
    if value > max {
        let message = format!("{name} must be at most {max}");
        return Err(Error::new(ruby.exception_range_error(), message));
    }
    Ok(value)
}

/// The limits of a text that retains at most this much.
pub(crate) fn text_limits(ruby: &Ruby, max: usize) -> Result<TextLimits, Error> {
    let max = at_most(ruby, "max_retained", max, TextLimits::MAX.max_retained())?;
    Ok(TextLimits::MAX.with_max_retained(max))
}

fn string(ruby: &Ruby, value: Value) -> Result<RString, Error> {
    RString::from_value(value).ok_or_else(|| expected(ruby, "String"))
}

pub(crate) fn too_long(ruby: &Ruby, max: usize, unit: &str) -> Error {
    let class: ExceptionClass = ruby.exception_arg_error();
    Error::new(class, format!("expected at most {max} {unit}"))
}

/// Copies a String's bytes, whatever its encoding.
pub(crate) fn bytes(ruby: &Ruby, value: Value, max: usize) -> Result<Vec<u8>, Error> {
    let string = string(ruby, value)?;
    if string.len() > max {
        return Err(too_long(ruby, max, "bytes"));
    }
    Ok(raw_bytes(string))
}

/// Copies an already-validated String's raw bytes without running Ruby code.
pub(crate) fn raw_bytes(string: RString) -> Vec<u8> {
    lend(string, <[u8]>::to_vec)
}

/// Snapshots a bounded String's bytes into a frozen binary Ruby String, dropping the
/// intermediate Rust buffer immediately.
pub(crate) fn frozen_bytes(ruby: &Ruby, value: Value, max: usize) -> Result<RString, Error> {
    let copied = bytes(ruby, value, max)?;
    frame(ruby, &copied)
}

/// Snapshots a bounded replacement String as a frozen UTF-8 Ruby String, dropping the
/// intermediate Rust String immediately.
#[cfg(unix)]
pub(crate) fn frozen_replacement(ruby: &Ruby, value: Value) -> Result<RString, Error> {
    let copied = replacement(ruby, value)?;
    let frozen = text(ruby, &copied)?;
    frozen.freeze();
    Ok(frozen)
}

/// `Rhapsode.peek`.
pub(crate) fn peek(ruby: &Ruby, frame: Value) -> Result<Value, Error> {
    let header = lend(string(ruby, frame)?, rhapsode::peek);
    records::header(ruby, header.map_err(|e| error::frame(ruby, e))?)
}

/// Parses `:left`/`:right` or `"left"`/`"right"` without allocating on oversized strings
/// or accepting NUL-truncated symbol names.
pub(crate) fn bias(ruby: &Ruby, value: Value) -> Result<Bias, Error> {
    if let Some(symbol) = Symbol::from_value(value) {
        if symbol == ruby.sym_new("left") {
            return Ok(Bias::Left);
        }
        if symbol == ruby.sym_new("right") {
            return Ok(Bias::Right);
        }
        return Err(Error::new(
            ruby.exception_arg_error(),
            "bias must be :left or :right",
        ));
    }
    if let Some(string) = RString::from_value(value) {
        if !(4..=5).contains(&string.len()) {
            return Err(Error::new(
                ruby.exception_arg_error(),
                "bias must be :left or :right",
            ));
        }
        let enc = string.enc_get();
        let ascii_compat = enc == ruby.utf8_encindex()
            || enc == ruby.usascii_encindex()
            || enc == ruby.ascii8bit_encindex();
        let matched = if ascii_compat {
            lend(string, |bytes| match bytes {
                b"left" => Some(Bias::Left),
                b"right" => Some(Bias::Right),
                _ => None,
            })
        } else {
            None
        };
        return matched
            .ok_or_else(|| Error::new(ruby.exception_arg_error(), "bias must be :left or :right"));
    }
    Err(expected(ruby, "Symbol or String"))
}

/// Decodes a 38-byte opaque `Anchor` without copying the String's bytes.
pub(crate) fn anchor(ruby: &Ruby, value: Value) -> Result<Anchor, Error> {
    let parsed = lend(string(ruby, value)?, Anchor::from_bytes);
    parsed.map_err(|e| error::frame(ruby, e))
}

/// Validates a bounded Ruby String and lends its raw bytes to `decode` without
/// copying into an intermediate `Vec<u8>`.
///
/// Returns `Ok(Err(frame_err))` on decode failure so callers holding live Rust
/// buffers (such as `Manifest` quotas) can drop them before constructing a Ruby
/// `Rhapsode::Error`.
pub(crate) fn try_decode_bytes<T>(
    ruby: &Ruby,
    value: Value,
    max: usize,
    decode: impl FnOnce(&[u8]) -> Result<T, FrameError>,
) -> Result<Result<T, FrameError>, Error> {
    let string = string(ruby, value)?;
    if string.len() > max {
        return Err(too_long(ruby, max, "bytes"));
    }
    Ok(lend(string, decode))
}

/// Decodes a bounded frame directly from a borrowed Ruby String without copying
/// into an intermediate `Vec<u8>`.
pub(crate) fn decode_bytes<T>(
    ruby: &Ruby,
    value: Value,
    max: usize,
    decode: impl FnOnce(&[u8]) -> Result<T, FrameError>,
) -> Result<T, Error> {
    try_decode_bytes(ruby, value, max, decode)?.map_err(|e| error::frame(ruby, e))
}

/// Decodes an already-validated Ruby String's raw bytes directly via `lend`.
pub(crate) fn decode_rstring<T>(
    ruby: &Ruby,
    string: RString,
    decode: impl FnOnce(&[u8]) -> Result<T, FrameError>,
) -> Result<T, Error> {
    lend(string, decode).map_err(|e| error::frame(ruby, e))
}

/// Lends a String's bytes to `read`, which must not run Ruby code.
#[expect(unsafe_code, reason = "magnus only lends String bytes")]
fn lend<T>(string: RString, read: impl FnOnce(&[u8]) -> T) -> T {
    // SAFETY: The caller's `string` keeps the String alive on the stack, and `read` neither runs
    // Ruby code nor lets another thread change the String.
    read(unsafe { string.as_slice() })
}

/// Text to insert, transcoded to UTF-8 if it has another encoding.
pub(crate) fn replacement(ruby: &Ruby, value: Value) -> Result<String, Error> {
    let string = string(ruby, value)?;
    let max = TextLimits::MAX.max_retained();
    // Bounds the copy before the characters can be counted. Without redundant
    // escapes, no encoding that Ruby converts spends over nine bytes on one: a
    // Hangul syllable that UTF8-MAC decomposes.
    let input = 9 * max;
    if string.len() > input {
        return Err(too_long(ruby, input, "bytes"));
    }
    let text = string.to_string()?;
    if text.chars().nth(max).is_some() {
        return Err(too_long(ruby, max, "characters"));
    }
    Ok(text)
}

// Protects every underlying Ruby C allocation/concatenation so OOM unwinds Rust cleanly.
fn buffer(ruby: &Ruby, bytes: &[u8]) -> Result<RString, Error> {
    let mut out = None;
    protect(|| {
        let string = ruby.str_buf_new(0);
        out = Some(string);
        string.as_raw()
    })?;
    let string = out.expect("protected closure returned");
    string.modify_expand(bytes.len())?;
    protect(|| {
        string.cat(bytes);
        string.as_raw()
    })?;
    Ok(string)
}

/// A frozen binary String.
pub(crate) fn frame(ruby: &Ruby, bytes: &[u8]) -> Result<RString, Error> {
    let string = buffer(ruby, bytes)?;
    string.freeze();
    Ok(string)
}

/// A UTF-8 String for the caller to keep.
pub(crate) fn text(ruby: &Ruby, text: &str) -> Result<RString, Error> {
    let string = buffer(ruby, text.as_bytes())?;
    string.enc_associate(ruby.utf8_encindex())?;
    Ok(string)
}
