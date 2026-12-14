//! One selected head-choice reassociation with retained source-owned records.
//!
//! The supported source is ((captured A + captured B) + captured C). Each
//! captured row ends in one emission. Cut zero retains the initial record;
//! cut one retains the selected row's whole record, even if its tail is empty.

#![cfg_attr(minerva_verify, feature(register_tool))]
#![cfg_attr(minerva_verify, register_tool(charon))]

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Forward,
    Backward,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Branch {
    A,
    B,
    C,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    Left,
    Right,
    Capture(usize),
    Stop,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Address {
    pub scope: usize,
    pub cut: usize,
    pub tags: Vec<Tag>,
}

/// P is an existing whole record, including any native provenance it owns.
/// Execution borrows it; it neither synthesizes nor clones a replacement.
#[derive(Debug)]
pub struct Row<P> {
    pub release: usize,
    pub prefix: P,
}

#[derive(Debug)]
pub struct Source<P> {
    /// Caller-assigned namespace label, not a generative source identity.
    /// Callers must keep this label bound to the exact source instance.
    pub scope: usize,
    pub initial: P,
    pub a: Vec<Row<P>>,
    pub b: Vec<Row<P>>,
    pub c: Vec<Row<P>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Work {
    pub consumed: usize,
    pub emitted: usize,
    pub row_reads: usize,
}

#[derive(Debug)]
pub struct Selected<'a, P> {
    pub address: Address,
    pub prefix: &'a P,
    pub release: usize,
    pub work: Work,
    pub remaining: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Scope,
    /// A valid later semantic cut can lie outside this execution profile.
    UnsupportedCut,
    Path,
    Capture,
    Resource {
        needed: usize,
    },
}

/// A fixed constructor trie: no enumeration of source rows or other branches.
pub fn parse(direction: Direction, tags: &Vec<Tag>) -> Result<(Branch, usize), Error> {
    if tags.len() == 3 {
        return match (direction, tags[0], tags[1], tags[2]) {
            (Direction::Forward, Tag::Right, Tag::Capture(index), Tag::Stop) => {
                Ok((Branch::C, index))
            }
            (Direction::Backward, Tag::Left, Tag::Capture(index), Tag::Stop) => {
                Ok((Branch::A, index))
            }
            _ => Err(Error::Path),
        };
    }
    if tags.len() == 4 {
        return match (direction, tags[0], tags[1], tags[2], tags[3]) {
            (Direction::Forward, Tag::Left, Tag::Left, Tag::Capture(index), Tag::Stop) => {
                Ok((Branch::A, index))
            }
            (Direction::Forward, Tag::Left, Tag::Right, Tag::Capture(index), Tag::Stop) => {
                Ok((Branch::B, index))
            }
            (Direction::Backward, Tag::Right, Tag::Left, Tag::Capture(index), Tag::Stop) => {
                Ok((Branch::B, index))
            }
            (Direction::Backward, Tag::Right, Tag::Right, Tag::Capture(index), Tag::Stop) => {
                Ok((Branch::C, index))
            }
            _ => Err(Error::Path),
        };
    }
    Err(Error::Path)
}

pub fn encode(direction: Direction, branch: Branch, index: usize) -> Vec<Tag> {
    let mut tags = Vec::new();
    match (direction, branch) {
        (Direction::Forward, Branch::A) => tags.push(Tag::Left),
        (Direction::Forward, Branch::B) => {
            tags.push(Tag::Right);
            tags.push(Tag::Left);
        }
        (Direction::Forward, Branch::C) => {
            tags.push(Tag::Right);
            tags.push(Tag::Right);
        }
        (Direction::Backward, Branch::A) => {
            tags.push(Tag::Left);
            tags.push(Tag::Left);
        }
        (Direction::Backward, Branch::B) => {
            tags.push(Tag::Left);
            tags.push(Tag::Right);
        }
        (Direction::Backward, Branch::C) => tags.push(Tag::Right),
    }
    tags.push(Tag::Capture(index));
    tags.push(Tag::Stop);
    tags
}

pub fn row<P>(source: &Source<P>, branch: Branch, index: usize) -> Option<&Row<P>> {
    match branch {
        Branch::A => source.a.get(index),
        Branch::B => source.b.get(index),
        Branch::C => source.c.get(index),
    }
}

/// The charge counts address tags plus the one selected row access. It is not
/// a machine-time or allocator bound. No row access precedes resource admission.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn execute<P>(
    source: &Source<P>,
    direction: Direction,
    address: Address,
    remaining: usize,
) -> Result<Selected<'_, P>, Error> {
    if address.scope != source.scope {
        return Err(Error::Scope);
    }
    if address.cut > 1 {
        return Err(Error::UnsupportedCut);
    }
    if address.cut == 0 {
        if address.tags.len() != 1 || !matches!(address.tags[0], Tag::Stop) {
            return Err(Error::Path);
        }
        if remaining < 2 {
            return Err(Error::Resource { needed: 2 });
        }
        return Ok(Selected {
            address,
            prefix: &source.initial,
            release: 0,
            work: Work {
                consumed: 1,
                emitted: 1,
                row_reads: 0,
            },
            remaining: remaining - 2,
        });
    }
    let (branch, index) = parse(direction, &address.tags)?;
    let emitted = match (direction, branch) {
        (Direction::Forward, Branch::A) | (Direction::Backward, Branch::C) => 3,
        _ => 4,
    };
    let consumed = address.tags.len();
    // parse admitted exactly three or four tags; use bounded constants so the
    // resource arithmetic is independent of an attacker-supplied vector length.
    let needed = match branch {
        Branch::B => 9,
        _ => 8,
    };
    if remaining < needed {
        return Err(Error::Resource { needed });
    }
    let selected = match row(source, branch, index) {
        Some(selected) => selected,
        None => return Err(Error::Capture),
    };
    Ok(Selected {
        address: Address {
            scope: address.scope,
            cut: address.cut,
            tags: encode(direction, branch, index),
        },
        prefix: &selected.prefix,
        release: selected.release,
        work: Work {
            consumed,
            emitted,
            row_reads: 1,
        },
        remaining: remaining - needed,
    })
}

#[cfg(test)]
#[path = "occurrence_tests.rs"]
mod tests;
