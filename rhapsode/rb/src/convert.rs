//! Checked conversions. None of them calls back into Ruby code such as `to_str`.

use magnus::{
    Error, ExceptionClass, Integer, RBignum, RString, Ruby, TryConvert, Value,
    encoding::EncodingCapable, prelude::*,
};
use rhapsode::Limits;

/// An Integer in range. Floats and `to_int` are refused.
pub(crate) struct Int<T>(pub T);

impl<T: TryFrom<u128>> TryConvert for Int<T> {
    fn try_convert(value: Value) -> Result<Self, Error> {
        let ruby = Ruby::get_with(value);
        let integer = Integer::from_value(value).ok_or_else(|| expected(&ruby, "Integer"))?;
        // Magnus reads a bignum by its decimal digits, so bound their number first.
        let huge =
            RBignum::from_value(value).is_some() && integer > self::integer(&ruby, u128::MAX);
        (!huge)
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

/// An Integer from native arithmetic. `integer_from_u128` would call
/// `Kernel#Integer`, and panic if that raised.
pub(crate) fn integer(ruby: &Ruby, number: u128) -> Integer {
    let word = |bits: u128| ruby.integer_from_u64(bits as u64);
    match number >> 64 {
        0 => word(number),
        high => word(high) * (word(u64::MAX.into()) + word(1)) + word(number),
    }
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

fn string(ruby: &Ruby, value: Value) -> Result<RString, Error> {
    RString::from_value(value).ok_or_else(|| expected(ruby, "String"))
}

fn too_long(ruby: &Ruby, max: usize, unit: &str) -> Error {
    let class: ExceptionClass = ruby.exception_arg_error();
    Error::new(class, format!("expected at most {max} {unit}"))
}

/// Copies a String's bytes, whatever its encoding.
#[expect(unsafe_code, reason = "magnus only lends String bytes")]
pub(crate) fn bytes(ruby: &Ruby, value: Value, max: usize) -> Result<Vec<u8>, Error> {
    let string = string(ruby, value)?;
    if string.len() > max {
        return Err(too_long(ruby, max, "bytes"));
    }
    // SAFETY: `value` keeps the String alive on the stack, and the copy neither
    // runs Ruby code nor lets another thread change the String.
    Ok(unsafe { string.as_slice() }.to_vec())
}

/// Text to insert, transcoded to UTF-8 if it has another encoding.
pub(crate) fn replacement(ruby: &Ruby, value: Value) -> Result<String, Error> {
    let string = string(ruby, value)?;
    let max = Limits::MAX_RETAINED;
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

// Unlike `str_from_slice`, a failed allocation returns here as an error.
fn buffer(ruby: &Ruby, bytes: &[u8]) -> Result<RString, Error> {
    let string = ruby.str_buf_new(0);
    string.modify_expand(bytes.len())?;
    string.cat(bytes);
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
