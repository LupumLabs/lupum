//! Compact JSON spellings for the mixed binary/JSON product.
//! A branch writes its first alternative on the stack and returns the rest.

use super::{Field, Kind, Shape};
use crate::horizon::{Budget, Class, Part, Part::*, WorkLimit};
use alloc::vec::Vec;

mod skip;

const HEX: Class = Class::Set(b"0123456789abcdef");
const DIGIT: Class = Class::Range(b'0', b'9');

#[derive(Clone, Copy)]
pub(crate) enum Emit<'a> {
    Value(&'a Shape),
    Alternatives(&'static [Shape]),
    Names(&'static [&'static str]),
    List(usize, &'static Shape, bool),
    Record(&'static [Field], bool, u128),
    Text(usize),
    Char(u8),
    Decimal(&'static [u8], usize, bool),
    Limited(&'static [u8], u8),
    Smaller(u8, u8, usize),
}

// Include a comma per field. Summing capped field widths in a slice fits
// u128 even on 64-bit targets, so removing a large field recovers the tail.
fn width(f: &Field) -> u128 {
    f.name.len() as u128 + 4 + f.shape.longest() as u128
}

impl<'a> Emit<'a> {
    /// Only a spelling longer than the opaque run can improve the answer.
    /// Reserve room for the continuation, then skip wholly covered items.
    pub(crate) fn skip(parts: &mut [Part<'a>], opaque: usize, slack: usize) -> usize {
        let Some((Json(next), rest)) = parts.split_last_mut() else {
            return 0;
        };
        let room = opaque.saturating_sub(Self::remaining(rest).unwrap_or(usize::MAX));
        match next {
            Self::Text(chars) => {
                let step = skip::text_skip(*chars, room);
                *chars = step.left;
                step.bytes
            }
            Self::List(count, item, comma) => {
                let (step, next) =
                    skip::list_skip(*count, item.longest(), item.fixed, *comma, room, slack);
                *count = step.left;
                *comma = next;
                step.bytes
            }
            _ => 0,
        }
    }

    /// A binary writer with an opaque tail can match the longest spelling
    /// of the remaining JSON directly, including repeated elements.
    pub(crate) fn remaining(parts: &[Part<'_>]) -> Option<usize> {
        use Emit::*;
        let mut bytes = 0usize;
        for &part in parts {
            let len = match part {
                Literal(s) => s.len(),
                Run(_, n) => n,
                Scalar(_, None) => 4,
                Json(Value(x)) => x.longest(),
                Json(List(n, item, comma)) => item
                    .longest()
                    .saturating_add(1)
                    .saturating_mul(n)
                    .saturating_sub(usize::from(!comma)),
                Json(Record([], ..)) => 0,
                Json(Record(_, comma, n)) => {
                    usize::try_from(n - u128::from(!comma)).unwrap_or(usize::MAX)
                }
                Json(Text(n)) => n.saturating_mul(6),
                Json(Char(_)) => 6,
                Json(Decimal(_, n, _)) => n,
                Json(Limited(digits, _)) => digits.len(),
                Json(Smaller(_, _, n)) => n + 1,
                // Expand alternatives normally. Rescanning pending names
                // for their maximum would be quadratic.
                _ => return None,
            };
            bytes = bytes.saturating_add(len);
        }
        Some(bytes)
    }

    pub(crate) fn expand(
        self,
        out: &mut Vec<Part<'a>>,
        work: &mut Budget,
    ) -> Result<Option<Part<'a>>, WorkLimit> {
        use Emit::*;
        match self {
            Value(value) => match value.kind {
                Kind::Bool => {
                    out.push(Literal(b"false"));
                    return Ok(Some(Literal(b"true")));
                }
                Kind::Nullable(x) => {
                    out.push(Literal(b"null"));
                    return Ok(Some(Json(Value(x))));
                }
                Kind::AnyOf(xs) => out.push(Json(Alternatives(xs))),
                Kind::Name(xs) => out.push(Json(Names(xs))),
                Kind::Count => out.push(Json(Decimal(b"18446744073709551615", 20, true))),
                Kind::Int => {
                    out.push(Json(Decimal(b"9223372036854775808", 19, false)));
                    out.push(Literal(b"-"));
                    return Ok(Some(Json(Decimal(b"9223372036854775807", 19, true))));
                }
                Kind::Text(n) => out.extend([Literal(b"\""), Json(Text(n)), Literal(b"\"")]),
                Kind::Hex(n) => out.extend([Literal(b"\""), Run(HEX, n), Literal(b"\"")]),
                Kind::List(n, x) => {
                    out.extend([Literal(b"]"), Json(List(n, x, false)), Literal(b"[")])
                }
                Kind::Record(xs) => {
                    let n = if value.longest() == usize::MAX {
                        work.spend(xs.len())?;
                        xs.iter().map(width).sum()
                    } else {
                        (value.longest() - 1) as u128
                    };
                    out.extend([Literal(b"}"), Json(Record(xs, false, n)), Literal(b"{")])
                }
            },
            Alternatives(xs) => {
                out.push(Json(Value(&xs[0])));
                return Ok((xs.len() > 1).then(|| Json(Alternatives(&xs[1..]))));
            }
            Names(xs) => {
                out.extend([Literal(b"\""), Literal(xs[0].as_bytes()), Literal(b"\"")]);
                return Ok((xs.len() > 1).then(|| Json(Names(&xs[1..]))));
            }
            List(0, _, _) | Record([], ..) | Text(0) | Limited([], _) => {}
            List(n, item, comma) => {
                out.push(Json(List(n - 1, item, true)));
                out.push(Json(Value(item)));
                if comma {
                    out.push(Literal(b","));
                }
                return Ok(Some(Literal(b"")));
            }
            Record([f, rest @ ..], comma, n) => {
                let tail = n - width(f);
                out.extend([
                    Json(Record(rest, true, tail)),
                    Json(Value(&f.shape)),
                    Literal(b"\":"),
                    Literal(f.name.as_bytes()),
                    Literal(b"\""),
                ]);
                if comma {
                    out.push(Literal(b","));
                }
                return Ok((!f.always).then_some(Json(Record(rest, comma, tail))));
            }
            Text(n) => {
                out.push(Json(Text(n - 1)));
                out.push(Json(Char(0)));
                return Ok(Some(Literal(b"")));
            }
            Char(i) => {
                match i {
                    0 => out.push(Run(Class::Plain, 1)),
                    1 => out.extend([Run(Class::Set(b"\"\\bfnrt"), 1), Literal(b"\\")]),
                    2 => out.extend([Run(Class::Set(b"01234567bef"), 1), Literal(b"\\u000")]),
                    _ => {
                        out.extend([Run(HEX, 1), Literal(b"\\u001")]);
                        return Ok(Some(Scalar(0, None)));
                    }
                }
                return Ok(Some(Json(Char(i + 1))));
            }
            Decimal(max, n, zero) => {
                if n == max.len() {
                    out.push(Json(Limited(max, b'1')));
                } else {
                    out.push(Run(DIGIT, n - 1));
                    out.push(Run(Class::Range(b'1', b'9'), 1));
                }
                return Ok(if n > 1 {
                    Some(Json(Decimal(max, n - 1, zero)))
                } else {
                    zero.then_some(Literal(b"0"))
                });
            }
            Limited([d, rest @ ..], lo) => {
                out.push(Json(Limited(rest, b'0')));
                out.push(Part::byte(*d));
                return Ok((*d > lo).then(|| Json(Smaller(lo, d - 1, rest.len()))));
            }
            Smaller(lo, hi, n) => {
                out.extend([Run(DIGIT, n), Run(Class::Range(lo, hi), 1)]);
            }
        }
        Ok(None)
    }
}
