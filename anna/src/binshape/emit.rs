//! Symbolic writes for one tag path. Each pending field carries the interval
//! of offsets where it can end. Its siblings subtract their sizes from that
//! interval before any of their lengths have to be chosen.

use super::{BinShape, Kind, Length, Payload, Size, Word};
use crate::horizon::{Budget, Class, Part, Part::*, WorkLimit, binary, product};
use crate::paths::{Scan, branch};
use crate::prefix;
use alloc::vec::Vec;

mod boxes;

#[derive(Clone, Copy)]
pub(crate) struct Field<'a> {
    shape: &'a BinShape,
    path: u32,
    end: Size,
}

fn on_path(shape: &BinShape, path: u32, end: Size) -> Part<'_> {
    Binary(Field { shape, path, end })
}

impl BinShape {
    pub(crate) fn paths(&self) -> impl Iterator<Item = (Part<'_>, usize)> {
        (0..self.limits.paths).map(|path| {
            let end = self.size_on(path).expect("constructed path");
            (on_path(self, path, end), end.max)
        })
    }

    pub(crate) fn unrestricted(&self) -> bool {
        match self.kind {
            Kind::Bytes | Kind::Literal([]) => true,
            Kind::Record(fields) => fields.iter().all(Self::unrestricted),
            Kind::Uint(w, 0, hi) | Kind::Flags(w, hi) => hi == w.max(),
            _ => false,
        }
    }

    /// A common length word forces a common field boundary. In a run of
    /// such fields we can choose the longest equal spelling independently.
    pub(crate) fn align(&self, other: &Self, work: &mut Budget) -> Result<Aligned, WorkLimit> {
        use Aligned::*;
        Ok(match (self.kind, other.kind) {
            (Kind::Counted(w, a), Kind::Counted(v, b)) if w == v => {
                let min = self.size.min.max(other.size.min);
                let max = self.size.max.min(other.size.max);
                if min > max {
                    return Ok(Unknown);
                }
                if let (Payload::Utf8, Payload::Run(Class::Set(bytes)))
                | (Payload::Run(Class::Set(bytes)), Payload::Utf8) = (a, b)
                    && !bytes.iter().any(u8::is_ascii)
                {
                    return Ok(Unknown);
                }
                if a.class().intersects(b.class()) {
                    Whole(max)
                } else if min == w.width() {
                    Whole(min)
                } else {
                    Diverge(w.width())
                }
            }
            (Kind::Frame(x, a), Kind::Frame(y, b))
                if x.word == y.word && x.complemented == y.complemented =>
            {
                // A payload conflict bounds the answer. Check that equal
                // declarations permit attaining it before using it as exact.
                match a.align(b, work)? {
                    Whole(n) => Whole(x.width() + n),
                    Diverge(n) => Diverge(product(self, other, x.width() + n, work)?),
                    Partial(n) => Partial(product(self, other, x.width() + n, work)?),
                    Unknown => Unknown,
                }
            }
            (Kind::Record(xs), Kind::Record(ys)) => {
                let mut common = 0;
                for (i, (x, y)) in xs.iter().zip(ys).enumerate() {
                    let width = x.longest();
                    if x.shortest() == width && y.shortest() == width && y.longest() == width {
                        let n = binary(x, y, work)?;
                        if n < width {
                            return Ok(Diverge(common + n));
                        }
                        common += n;
                    } else {
                        match x.align(y, work)? {
                            Whole(n) => common += n,
                            Diverge(k) => return Ok(Diverge(common + k)),
                            Partial(k) if i + 1 == xs.len() && i + 1 == ys.len() => {
                                return Ok(Partial(common + k));
                            }
                            _ if i == 0 => return Ok(Unknown),
                            _ => {
                                // Widths may cease to agree after a common boundary.
                                // Search only the two tails, independent of earlier lengths.
                                let rest = product(
                                    &Self::record(&xs[i..]),
                                    &Self::record(&ys[i..]),
                                    usize::MAX,
                                    work,
                                )?;
                                return Ok(Partial(common + rest));
                            }
                        }
                    }
                }
                if xs.len() == ys.len() {
                    Whole(common)
                } else {
                    Partial(common)
                }
            }
            _ => Unknown,
        })
    }
}

pub(crate) enum Aligned {
    Unknown,
    /// The maximum is an equal whole. Neither side can end first.
    Whole(usize),
    /// Neither side can finish before the first mismatch.
    Diverge(usize),
    /// One side may finish first, so a parent cannot advance in lockstep.
    Partial(usize),
}

impl<'a> Field<'a> {
    pub(crate) fn opaque(self) -> Option<usize> {
        self.shape.unrestricted().then_some(self.shape.longest())
    }

    pub(crate) fn same(self, other: Self) -> bool {
        core::ptr::eq(self.shape, other.shape)
            && self.path == other.path
            && self.end.min == other.end.min
            && self.end.max == other.end.max
    }

    pub(crate) fn expand(self, at: usize, out: &mut Vec<Part<'a>>) {
        let Self { shape, path, end } = self;
        let intrinsic = shape.size_on(path).expect("constructed path");
        let size = Size {
            min: intrinsic.min.max(end.min.saturating_sub(at)),
            max: intrinsic.max.min(end.max - at),
        };
        match shape.kind {
            Kind::Literal(s) => out.push(Literal(s)),
            Kind::Bytes => out.push(Run(Class::ANY, size.max)),
            Kind::Uint(word, lo, hi) => out.push(Integer(word, lo, hi)),
            Kind::Flags(word, mask) => word.emit(out, |shift| Class::Mask((mask >> shift) as u8)),
            Kind::Record(fields) => {
                let mut divisor = shape.limits.paths;
                let mut end = Size {
                    min: at + size.min,
                    max: at + size.max,
                };
                for field in fields.iter().rev() {
                    divisor /= field.limits.paths;
                    let child = (path / divisor) % field.limits.paths;
                    out.push(on_path(field, child, end));
                    let tail = field.size_on(child).expect("constructed path");
                    end.min = end.min.saturating_sub(tail.max);
                    end.max -= tail.min;
                }
            }
            Kind::Tagged(cases) => {
                let (tag, value, path) = branch(cases, path).expect("constructed path");
                out.push(on_path(value, path, end));
                out.push(Part::byte(tag));
            }
            Kind::Frame(length, payload) => {
                let body = Body::Frame(payload, path);
                out.push(Count(Counted::new(length, size, body)));
            }
            Kind::Counted(word, content) => {
                let length = Length {
                    word,
                    complemented: false,
                };
                out.push(Count(Counted::new(length, size, Body::Data(content))));
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Body<'a> {
    Frame(&'a BinShape, u32),
    Data(Payload<'static>),
}

/// Length digits are the only byte choices that must be remembered individually.
#[derive(Clone, Copy)]
pub(crate) struct Counted<'a> {
    length: Length,
    size: Size,
    body: Body<'a>,
    value: u64,
    seen: usize,
}

impl<'a> Counted<'a> {
    fn new(length: Length, size: Size, body: Body<'a>) -> Self {
        Self {
            length,
            size: size.after(length.width()),
            body,
            value: 0,
            seen: 0,
        }
    }

    fn append(self, byte: u8) -> u64 {
        if self.length.word.little() {
            self.value | (u64::from(byte) << (8 * self.seen))
        } else {
            self.value << 8 | u64::from(byte)
        }
    }

    /// Try the largest length first, even when the low byte comes first.
    pub(crate) fn preferred(self, other: Option<Self>) -> u8 {
        let word = self.length.word;
        let largest = match other {
            Some(b) if word == b.length.word && self.seen == b.seen => {
                self.size.max.min(b.size.max)
            }
            _ => self.size.max,
        };
        ((largest as u64) >> word.shift(self.seen)) as u8
    }

    /// Disjoint counts in the same encoding can only match within the word.
    pub(crate) fn disjoint(self, other: Self) -> Option<[Part<'a>; 2]> {
        (self.seen == 0
            && other.seen == 0
            && self.length.word == other.length.word
            && self.size.min.max(other.size.min) > self.size.max.min(other.size.max))
        .then(|| {
            [self, other].map(|c| Integer(c.length.word, c.size.min as u64, c.size.max as u64))
        })
    }

    /// Drop correlations to get an upper bound. Field positions stay fixed
    /// only up to the first variable-width body.
    pub(crate) fn relax(self, at: usize, out: &mut Vec<Part<'a>>) {
        let header = self.length.width();
        match self.body {
            Body::Frame(shape, path) => {
                let end = Size {
                    min: at + header + self.size.min,
                    max: at + header + self.size.max,
                };
                out.push(on_path(shape, path, end));
            }
            Body::Data(content) => {
                if self.size.min != self.size.max {
                    out.clear();
                }
                out.push(Run(content.class(), self.size.min));
            }
        }
        out.push(Run(Class::ANY, header));
    }

    pub(crate) fn allows(self, byte: u8) -> bool {
        let n = self.append(byte);
        let (lo, hi) = (self.size.min as u64, self.size.max as u64);
        let seen = self.seen + 1;
        let width = self.length.word.width();
        if seen == width {
            (lo..=hi).contains(&n)
        } else if self.length.word.little() {
            prefix::little(lo, hi, n, 1 << (8 * seen))
        } else {
            prefix::big(lo, hi, n, 1 << (8 * (width - seen)))
        }
    }

    pub(crate) fn write(mut self, byte: u8, at: usize, out: &mut Vec<Part<'a>>) {
        self.value = self.append(byte);
        self.seen += 1;
        let word = self.length.word;
        if self.seen < word.width() {
            out.push(Count(self));
            return;
        }
        let len = self.value as usize;
        match self.body {
            Body::Frame(shape, path) => {
                let end = at + 1 + (self.length.width() - word.width()) + len;
                out.push(on_path(shape, path, Size::fixed(end)));
            }
            Body::Data(Payload::Utf8) => out.push(Utf8(len)),
            Body::Data(Payload::Run(class)) => out.push(Run(class, len)),
        }
        if self.length.complemented {
            word.emit(out, |shift| Class::single((!self.value >> shift) as u8));
        }
    }
}

impl Payload<'static> {
    /// Relax scalar transitions to independent bytes.
    fn class(self) -> Class {
        match self {
            Self::Utf8 => Class::ANY,
            Self::Run(class) => class,
        }
    }
}

impl Word {
    fn shift(self, byte: usize) -> u32 {
        let place = if self.little() {
            byte
        } else {
            self.width() - 1 - byte
        };
        8 * place as u32
    }

    fn emit(self, out: &mut Vec<Part<'_>>, at: impl Fn(u32) -> Class) {
        for i in (0..self.width()).rev() {
            out.push(Run(at(self.shift(i)), 1));
        }
    }

    /// Peel off one box of independent byte ranges: fixed high digits,
    /// one interval, then arbitrary low digits. At most twice the width.
    pub(crate) fn interval(
        self,
        lo: u64,
        hi: u64,
        out: &mut Vec<Part<'_>>,
    ) -> Option<Part<'static>> {
        let step = boxes::BoxStep::peel(self, lo, hi);
        self.emit(out, |k| step.at(k));
        step.next(hi).map(|next| Integer(self, next, hi))
    }
}
