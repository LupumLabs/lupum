//! Longest common prefix of two finite languages. A branch represents two
//! nonempty sets of possible suffixes. Consume independent bytes in runs,
//! branching only for different continuations. No input or I/O is involved.

use crate::binshape::{
    BinShape, Word,
    emit::{Aligned::*, Counted, Field},
};
use crate::discriminate::Format;
use crate::shape::emit::Emit;
use alloc::{collections::BTreeMap, vec, vec::Vec};

mod budget;

use crate::classes::{self, Advance, SCALARS};
pub(crate) type Class = classes::Class<'static>;

pub(crate) use budget::Budget;
pub use budget::{Horizon, WorkLimit};

impl core::fmt::Display for WorkLimit {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("horizon search budget exhausted")
    }
}

impl core::error::Error for WorkLimit {}

/// Find the longest prefix admitted by both formats, including whole values.
///
/// Static analysis for tests and schema design. Unlike [`super::discriminate::classify`],
/// this uses allocation. Search can be exponential in independent length and
/// spelling choices. Retry [`WorkLimit`] with [`horizon_with_budget`] to raise
/// the default budget of 1,048,576 units.
/// Only prefixes presentable as a Rust byte slice count.
///
/// ```
/// use anna::{binshape::BinShape, discriminate::{Format::*, horizon, Horizon}};
/// const A: BinShape = BinShape::literal(b"WAL1");
/// const B: BinShape = BinShape::literal(b"WAL2");
/// assert_eq!(horizon(Binary(&A), Binary(&B)), Ok(Horizon::Finite(3)));
/// ```
pub fn horizon(first: Format<'_>, second: Format<'_>) -> Result<Horizon, WorkLimit> {
    horizon_with_budget(first, second, 1 << 20)
}

/// As [`horizon`], with an explicit work budget for symbolic search. Units
/// count transitions and saved stack entries, not bytes or elapsed time.
/// Two JSON shapes use [`crate::shape::Shape::shared_prefix`] without search.
/// Swapping two binary shapes can change how many units the search
/// needs. With a tight budget, only one order may return a horizon.
pub fn horizon_with_budget(
    first: Format<'_>,
    second: Format<'_>,
    units: usize,
) -> Result<Horizon, WorkLimit> {
    let mut work = Budget::new(units);
    let answer = shared(first, second, &mut work);
    work.finish(answer)
}

fn shared(first: Format<'_>, second: Format<'_>, work: &mut Budget) -> Result<usize, WorkLimit> {
    use Format::*;
    match (first, second) {
        (Json(a), Json(b)) => Ok(a.shared_prefix(b)),
        (Binary(a), Json(b)) | (Json(b), Binary(a)) => {
            let mut best = 0;
            let limit = a.longest().min(b.longest());
            for (left, n) in a.paths() {
                // Compact JSON escapes every control byte. Even a multibyte
                // UTF-8 scalar has no byte above F4.
                let bound = limit.min(n);
                let upper =
                    Pair::new(left, Run(Class::Range(32, 0xf4), bound)).upper_bound(bound, work)?;
                best = search(left, Part::Json(Emit::Value(b)), best, upper, work)?;
                if best == limit {
                    break;
                }
            }
            Ok(best)
        }
        (Binary(a), Binary(b)) => binary(a, b, work),
    }
}

pub(crate) fn binary(a: &BinShape, b: &BinShape, work: &mut Budget) -> Result<usize, WorkLimit> {
    if a.unrestricted() || b.unrestricted() {
        return Ok(a.longest().min(b.longest()));
    }
    match a.align(b, work)? {
        Whole(n) | Diverge(n) | Partial(n) => Ok(n),
        Unknown => product(a, b, usize::MAX, work),
    }
}

/// General search. Never re-enter alignment on a suffix that already failed it.
pub(crate) fn product(
    a: &BinShape,
    b: &BinShape,
    limit: usize,
    work: &mut Budget,
) -> Result<usize, WorkLimit> {
    let limit = limit.min(a.longest()).min(b.longest());
    let mut best = 0;
    for (left, n) in a.paths() {
        for (right, m) in b.paths() {
            if best < n.min(m) {
                let upper = Pair::new(left, right).upper_bound(limit.min(n).min(m), work)?;
                best = search(left, right, best, upper, work)?;
                if best == limit {
                    return Ok(best);
                }
            }
        }
    }
    Ok(best)
}

#[derive(Clone, Copy)]
pub(crate) enum Part<'a> {
    Run(Class, usize),
    Literal(&'static [u8]),
    Integer(Word, u64, u64),
    Binary(Field<'a>),
    Count(Counted<'a>),
    Json(Emit<'a>),
    Utf8(usize),
    // One multibyte scalar. A binary slice has an exact remaining byte budget.
    Scalar(usize, Option<usize>),
}

use Part::*;

impl Part<'_> {
    pub(crate) fn byte(b: u8) -> Self {
        Run(Class::single(b), 1)
    }

    // Compare only at JSON value boundaries. Unrecognized pairs stay distinct.
    fn covers(self, other: Self) -> bool {
        match (self, other) {
            (Run(c, n), Run(d, m)) => c == d && n == m,
            (Literal(a), Literal(b)) => core::ptr::eq(a, b),
            (Binary(a), Binary(b)) => a.same(b),
            (Utf8(n), Utf8(m)) => n == m,
            (Json(Emit::Text(n)), Json(Emit::Text(m))) => n >= m,
            (Json(Emit::List(n, x, c)), Json(Emit::List(m, y, d))) => {
                n >= m && core::ptr::eq(x, y) && c == d
            }
            (Json(Emit::Record(x, c, _)), Json(Emit::Record(y, d, _))) => {
                core::ptr::eq(x, y) && c == d
            }
            _ => false,
        }
    }
}

#[derive(Clone, Copy)]
enum Head<'a> {
    Bytes(Class, usize),
    Text(usize),
    Length(Counted<'a>),
}
use Head::*;

impl Head<'_> {
    fn allows(self, b: u8) -> bool {
        match self {
            Bytes(c, _) => c.allows(b),
            Length(length) => length.allows(b),
            Text(_) => false,
        }
    }
}

#[derive(Clone)]
struct Pair<'a> {
    at: usize,
    todo: [Vec<Part<'a>>; 2],
    before: u16,
}

impl<'a> Pair<'a> {
    fn weight(&self) -> usize {
        1 + self.todo[0].len() + self.todo[1].len()
    }

    /// At the same offset a larger remaining character or list allowance
    /// subsumes a smaller one when both continuations otherwise agree.
    fn covers(&self, next: &Self) -> bool {
        self.todo
            .iter()
            .zip(&next.todo)
            .all(|(xs, ys)| xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| x.covers(y)))
    }

    fn revisited(
        &self,
        seen: &mut BTreeMap<usize, Vec<Self>>,
        work: &mut Budget,
    ) -> Result<bool, WorkLimit> {
        if !matches!(
            self.todo[1].last(),
            Some(Json(Emit::Text(_) | Emit::List(..) | Emit::Record(..)))
        ) || matches!(self.todo[0].last(), Some(Count(_)))
        {
            return Ok(false);
        }
        let peers = seen.entry(self.at).or_default();
        work.spend(self.weight() + peers.len())?;
        if peers.iter().any(|prior| prior.covers(self)) {
            return Ok(true);
        }
        peers.retain(|prior| !self.covers(prior));
        peers.push(self.clone());
        Ok(false)
    }

    fn new(left: Part<'a>, right: Part<'a>) -> Self {
        Self {
            at: 0,
            todo: [vec![left], vec![right]],
            before: 256,
        }
    }

    /// A conflict at a fixed offset bounds all length assignments, even
    /// when the two formats admit billions of distinct payload lengths.
    fn upper_bound(mut self, limit: usize, work: &mut Budget) -> Result<usize, WorkLimit> {
        let mut pending = Vec::new();
        while let (Some(x @ Bytes(a, n)), Some(y @ Bytes(b, m))) = (
            self.expose(0, &mut pending, true, work)?,
            self.expose(1, &mut pending, true, work)?,
        ) {
            if !a.intersects(b) {
                return Ok(self.at.min(limit));
            }
            self.consume([x, y], n.min(m), 0);
        }
        Ok(limit)
    }

    fn branch(&self, side: usize, depth: usize, part: Part<'a>, pending: &mut Vec<Self>) {
        let mut other = self.clone();
        other.todo[side].truncate(depth);
        other.todo[side].push(part);
        pending.push(other);
    }

    /// Expose the next nonempty run, UTF-8 slice or coupled length.
    fn expose(
        &mut self,
        side: usize,
        pending: &mut Vec<Self>,
        relaxed: bool,
        work: &mut Budget,
    ) -> Result<Option<Head<'a>>, WorkLimit> {
        loop {
            work.spend(1)?;
            let out = &mut self.todo[side];
            let Some(part) = out.pop() else {
                return Ok(None);
            };
            let depth = out.len();
            let alternative = match part {
                Run(_, 0) | Utf8(0) | Literal([]) => continue,
                Count(length) if relaxed => {
                    length.relax(self.at, out);
                    continue;
                }
                Run(Class::ANY, mut n) => {
                    loop {
                        n += match out.last() {
                            Some(Run(Class::ANY, m)) => *m,
                            Some(Binary(field)) if let Some(width) = field.opaque() => width,
                            _ => break,
                        };
                        out.pop();
                    }
                    out.push(Run(Class::ANY, n));
                    return Ok(Some(Bytes(Class::ANY, n)));
                }
                Run(c, n) => {
                    out.push(part);
                    return Ok(Some(Bytes(c, n)));
                }
                Count(length) => {
                    out.push(part);
                    return Ok(Some(Length(length)));
                }
                Utf8(n) => {
                    out.push(part);
                    return Ok(Some(Text(n)));
                }
                Literal([b, rest @ ..]) => {
                    out.extend([Literal(rest), Part::byte(*b)]);
                    None
                }
                Integer(word, _, _) if relaxed => {
                    out.push(Run(Class::ANY, word.width()));
                    None
                }
                Integer(word, lo, hi) => word.interval(lo, hi, out),
                Binary(field) => {
                    field.expand(self.at, out);
                    None
                }
                Json(value) => value.expand(out, work)?,
                Scalar(i, room) => {
                    let (a, b, c, d, width) = SCALARS[i];
                    if let Some(n) = room {
                        out.push(Utf8(n - width));
                    }
                    out.push(Run(Class::Range(0x80, 0xbf), width - 2));
                    out.push(Run(Class::Range(c, d), 1));
                    out.push(Run(Class::Range(a, b), 1));
                    SCALARS.get(i + 1).and_then(|next| {
                        room.is_none_or(|n| n >= next.4)
                            .then_some(Scalar(i + 1, room))
                    })
                }
            };
            if let Some(alt) = alternative {
                work.spend(self.weight())?;
                self.branch(side, depth, alt, pending);
            }
        }
    }

    fn consume(&mut self, heads: [Head<'a>; 2], n: usize, byte: u8) {
        for (out, head) in self.todo.iter_mut().zip(heads) {
            out.pop();
            match head {
                Bytes(c, len) => out.push(Run(c, len - n)),
                Text(len) => out.push(Utf8(len - n)),
                Length(length) => length.write(byte, self.at, out),
            }
        }
        self.before = 256;
        self.at += n;
    }

    fn utf8(&mut self, side: usize, len: usize, heads: [Head<'a>; 2], pending: &mut Vec<Self>) {
        // Equal byte streams have the same character boundaries. Across an
        // arbitrary run, at most three bytes of a scalar can straddle its end.
        let skip = match heads[1 - side] {
            Text(n) => n.min(len),
            Bytes(c, n) => match c.step(n, len) {
                Advance::Bytewise => 0,
                Advance::Bulk(bytes) => bytes,
                Advance::Branch(first) => {
                    for width in first + 1..=4 {
                        if c.scalar(width) {
                            let mut next = self.clone();
                            next.consume(heads, width, 0);
                            pending.push(next);
                        }
                    }
                    first
                }
            },
            _ => 0,
        };
        if skip > 0 {
            self.consume(heads, skip, 0);
        } else {
            let depth = self.todo[side].len() - 1;
            if len >= 2 {
                self.branch(side, depth, Scalar(0, Some(len)), pending);
            }
            self.todo[side][depth] = Utf8(len - 1);
            self.todo[side].push(Run(Class::ASCII, 1));
        }
    }
}

fn search<'a>(
    left: Part<'a>,
    right: Part<'a>,
    mut best: usize,
    limit: usize,
    work: &mut Budget,
) -> Result<usize, WorkLimit> {
    if best >= limit {
        return Ok(best);
    }
    let mut pending = vec![Pair::new(left, right)];
    let mut seen = BTreeMap::new();
    while let Some(mut pair) = pending.pop() {
        loop {
            best = best.max(pair.at);
            if best == limit {
                return Ok(best);
            }
            let Some(a) = pair.expose(0, &mut pending, false, work)? else {
                break;
            };
            if matches!(right, Json(_)) {
                while matches!(pair.todo[1].last(), Some(Run(_, 0) | Literal([]))) {
                    pair.todo[1].pop();
                }
                if let Bytes(Class::ANY, n) = a
                    && let Some(m) = Emit::remaining(&pair.todo[1])
                {
                    best = best.max(pair.at + n.min(m));
                    if best == limit {
                        return Ok(best);
                    }
                    if pair.todo[0].len() == 1 || m <= n {
                        break;
                    }
                    let used = Emit::skip(&mut pair.todo[1], n, m - n - 1);
                    if used > 0 {
                        pair.todo[0].pop();
                        pair.todo[0].push(Run(Class::ANY, n - used));
                        pair.at += used;
                        continue;
                    }
                }
                if pair.revisited(&mut seen, work)? {
                    break;
                }
            }
            let Some(b) = pair.expose(1, &mut pending, false, work)? else {
                break;
            };
            let saved = pending.len();
            match (a, b) {
                (Text(n), _) => pair.utf8(0, n, [a, b], &mut pending),
                (_, Text(n)) => pair.utf8(1, n, [a, b], &mut pending),
                (Bytes(c, n), Bytes(d, m)) => {
                    if !c.intersects(d) {
                        break;
                    }
                    pair.consume([a, b], n.min(m), 0);
                }
                (Length(x), Length(y)) if let Some(words) = x.disjoint(y) => {
                    pair.todo = words.map(|word| vec![word]);
                }
                (Length(length), other) | (other, Length(length)) => {
                    // At least one length depends on the actual next byte.
                    let start = length
                        .preferred(if let Length(y) = other { Some(y) } else { None })
                        .wrapping_add(1);
                    let Some((i, byte)) = (0..pair.before)
                        .rev()
                        .map(|i| (i, start.wrapping_add(i as u8)))
                        .find(|&(_, v)| a.allows(v) && b.allows(v))
                    else {
                        break;
                    };
                    if i > 0 {
                        pair.before = i;
                        pending.push(pair.clone());
                    }
                    pair.consume([a, b], 1, byte);
                }
            }
            for next in &pending[saved..] {
                work.spend(next.weight())?;
            }
        }
    }
    Ok(best)
}
