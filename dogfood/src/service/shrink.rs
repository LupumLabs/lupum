use super::choice::{Path, Source};
use super::drive::{Break, Driver};
use super::{Failure, Mark, Service};
#[cfg(test)]
use crate::planted::{self, Bug};
use alloc::vec::Vec;
use core::{iter, ops::Range};

/// The most runs that shrinking one break may take.
const SHRINK_RUNS: u32 = 1 << 11;

/// Fewer marks, then lower ways, then fewer steps.
fn size(path: &Path) -> (usize, u64, u32) {
    let ways = path.marks.iter().map(|mark| u64::from(mark.way)).sum();
    (path.marks.len(), ways, path.steps)
}

/// A break that no single edit makes less, or the least one in [`SHRINK_RUNS`]. Each
/// is strictly less than the one before, so this ends, and never at a larger one.
pub(super) fn shrink<E, B: FnMut(&mut Service) -> Result<(), E>>(
    driver: &mut Driver<B>,
    mut least: Break<E>,
) -> Result<Break<E>, Failure<E>> {
    let mut left = SHRINK_RUNS;
    loop {
        let bar = size(&least.path);
        #[cfg(test)]
        let bar = planted::or(bar, Bug::ShrinkGrows, (usize::MAX, 0, 0));
        let less = edits(&least.path)
            .take_while(|_| left.checked_sub(1).inspect(|rest| left = *rest).is_some())
            .filter_map(|plan| {
                let source = Source::Loose(plan.into_iter().peekable());
                driver.attempt(source).transpose()
            })
            .find(|found| {
                let found = found.as_ref();
                found.map_or(true, |found| size(&found.path) < bar)
            });
        match less {
            Some(less) => least = less?,
            None => return Ok(least),
        }
    }
}

/// Plans near a path which may break with less, the boldest first.
fn edits(path: &Path) -> impl Iterator<Item = Vec<Mark>> {
    let marks = path.marks.as_slice();
    // No more marks than steps, so both fit.
    let count = marks.len();
    let steps = path.steps as i32;
    let drops = halves(path.marks.len() as u32).flat_map(move |chunk| {
        let chunk = chunk as usize;
        (0..count)
            .step_by(chunk)
            .filter_map(move |from| moved(marks, from..from + chunk, 0))
    });
    let lower = marks.iter().enumerate().flat_map(move |(index, mark)| {
        halves(mark.way - 1).map(move |cut| {
            let mut plan = marks.to_vec();
            if let Some(mark) = plan.get_mut(index) {
                mark.way -= cut;
            }
            plan
        })
    });
    let earlier = marks.iter().enumerate().flat_map(move |(index, mark)| {
        halves(mark.at).filter_map(move |by| moved(marks, index..index, -(by as i32)))
    });
    // Without a mark the later ones may belong to other steps, most likely near ones.
    let aimed = (1..steps).flat_map(move |by| {
        (1..count).flat_map(move |next| {
            [-by, by]
                .into_iter()
                .filter_map(move |by| moved(marks, next - 1..next, by))
        })
    });
    drops.chain(lower).chain(earlier).chain(aimed)
}

/// `n`, half of it, and so on down to 1.
fn halves(n: u32) -> impl Iterator<Item = u32> {
    iter::successors(Some(n), |n| Some(n / 2)).take_while(|n| *n > 0)
}

/// The marks without `cut`, and those after it `by` steps later, if they still ascend.
fn moved(marks: &[Mark], cut: Range<usize>, by: i32) -> Option<Vec<Mark>> {
    let mut plan: Vec<Mark> = marks.iter().take(cut.start).copied().collect();
    for mark in marks.iter().skip(cut.end) {
        let at = mark.at.checked_add_signed(by)?;
        if plan.last().is_some_and(|last| last.at >= at) {
            return None;
        }
        plan.push(Mark { at, ..*mark });
    }
    Some(plan)
}
