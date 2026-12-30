use super::choice::{Path, Plan, Site, Source};
use super::shrink::shrink;
use super::{Failure, Mark, STEP_LIMIT, Seed, Service, Survey, Ticket};
#[cfg(test)]
use crate::planted::{self, Bug};
use alloc::vec::Vec;

/// A run that broke a promise.
pub(super) struct Break<E> {
    pub(super) path: Path,
    pub(super) error: E,
}

/// Runs the body, and keeps count.
pub(super) struct Driver<B> {
    body: B,
    runs: u64,
    survey: Survey,
    /// Whether any run had a fault to take, and whether any left way 0.
    has_sites: bool,
    has_marks: bool,
}

impl<E, B: FnMut(&mut Service) -> Result<(), E>> Driver<B> {
    fn new(runs: u64, body: B) -> Self {
        Self {
            body,
            runs,
            survey: Survey::default(),
            has_sites: false,
            has_marks: false,
        }
    }

    /// One run, if it breaks. Counts nothing. A lost service ends the search, since a
    /// hook may still hold it.
    pub(super) fn attempt(&mut self, source: Source) -> Result<Option<Break<E>>, Failure<E>> {
        match Service::run(source, &mut self.body) {
            Ok((path, result)) => Ok(result.err().map(|error| Break { path, error })),
            Err(Failure::Astray) => Err(Failure::Astray),
            // Too long, but no promise is broken.
            Err(_) => Ok(None),
        }
    }

    /// One run out of the budget. A break is judged at once.
    fn run(&mut self, source: Source) -> Result<Path, Failure<E>> {
        if self.survey.runs == self.runs {
            return Err(Failure::Unfinished);
        }
        self.survey.runs += 1;
        let is_luck = matches!(source, Source::Dice { .. } | Source::Bytes(_));
        let (path, result) = Service::run(source, &mut self.body)?;
        self.survey.steps = self.survey.steps.max(path.steps);
        self.survey.faults = self.survey.faults.saturating_add(path.faults);
        self.has_sites |= path.has_sites;
        self.has_marks |= !path.marks.is_empty();
        match result {
            Ok(()) => Ok(path),
            Err(error) => {
                let mut found = Break { path, error };
                if is_luck {
                    found = shrink(self, found)?;
                }
                Err(self.judge(found))
            }
        }
    }

    /// Runs a break once more. Marks land alike where the steps are alike.
    fn judge(&mut self, Break { path, error }: Break<E>) -> Failure<E> {
        let again = match self.attempt(Source::Strict(plan(&path.marks))) {
            Ok(again) => again,
            Err(lost) => return lost,
        };
        let is_same = again.is_some_and(|again| again.path.fold == path.fold);
        #[cfg(test)]
        let is_same = is_same || planted::is(Bug::BelievedAtOnce);
        let Path { marks, seal, .. } = path;
        let ticket = Ticket { marks, seal };
        if is_same {
            Failure::Broke { ticket, error }
        } else {
            Failure::Flaky { ticket, error }
        }
    }

    /// The verdict on a search that broke nothing.
    fn finish(self) -> Result<Survey, Failure<E>> {
        let is_vacuous = self.survey.faults == 0 && (self.has_sites || !self.has_marks);
        #[cfg(test)]
        let is_vacuous = is_vacuous && !planted::is(Bug::VacuousPasses);
        if is_vacuous {
            Err(Failure::Vacuous)
        } else {
            Ok(self.survey)
        }
    }
}

/// Runs the clean world, then every set of one fault, then every set of two, up to `depth`.
///
/// So the first break has the fewest faults. Every pick is way 0. The survey is
/// complete: out of `runs` is [`Failure::Unfinished`]. Each size also repeats every
/// smaller set once, to learn where its fault sites end; those runs count too.
/// State is linear in `depth`. A fault that does not land again where the run before
/// met it is [`Failure::Drift`]. At depth 0 a clean world that passes is
/// [`Failure::Vacuous`].
pub fn sweep<E>(
    depth: u8,
    runs: u64,
    body: impl FnMut(&mut Service) -> Result<(), E>,
) -> Result<Survey, Failure<E>> {
    let mut driver = Driver::new(runs, body);
    let _ = driver.run(sites(&[]))?;
    for size in 1..=usize::from(depth) {
        #[cfg(test)]
        let size = planted::or(size, Bug::PairsFirst, usize::from(depth) + 1 - size);
        let mut plan: Vec<Site> = Vec::with_capacity(size);
        // The marks which the plan shares with the run before, so they must land again.
        let mut known: Vec<Mark> = Vec::new();
        let mut is_reached = false;
        loop {
            while plan.len() < size {
                let index = plan.last().map_or(0, |site| site.index + 1);
                #[cfg(test)]
                let index = planted::or(index, Bug::SiteSkipped, index + 1);
                plan.push(Site { index, way: 1 });
            }
            let path = driver.run(sites(&plan))?;
            let pairs = known.iter().zip(&path.marks);
            let landed = pairs.take_while(|(old, new)| old == new).count();
            if let Some(mark) = known.get(landed) {
                return Err(Failure::Drift(*mark));
            }
            // A site that is not there ends the plan early: that run was the parent.
            is_reached |= path.marks.len() == size;
            known = path.marks;
            plan.truncate(known.len());
            let (Some(site), Some(mark)) = (plan.last_mut(), known.last_mut()) else {
                break;
            };
            let last = mark.ways - 1;
            #[cfg(test)]
            let last = planted::or(last, Bug::WaySkipped, last - 1);
            if mark.way < last {
                site.way += 1;
                mark.way += 1;
            } else {
                site.index += 1;
                site.way = 1;
                let _ = known.pop();
            }
        }
        if !is_reached {
            break;
        }
    }
    driver.finish()
}

fn plan<T: Clone>(steps: &[T]) -> Plan<T> {
    Vec::from(steps).into_iter().peekable()
}

fn sites(sites: &[Site]) -> Source {
    Source::Sites {
        plan: plan(sites),
        seen: 0,
    }
}

/// Runs the body `runs` times on seeded luck.
///
/// Every pick is even. Faults are rare, at odds drawn afresh for each run: some
/// runs are nearly clean, and some are stormy. A break is shrunk within a fixed
/// number of runs, and may end as another break of the same body. Few runs of a
/// body with few fault sites may take no fault, which is [`Failure::Vacuous`]. A
/// body without fault sites is a random workload, and may pass with no faults.
///
/// Which runs a seed gives may change between versions.
pub fn explore<E>(
    mut seed: Seed,
    runs: u64,
    body: impl FnMut(&mut Service) -> Result<(), E>,
) -> Result<Survey, Failure<E>> {
    let mut driver = Driver::new(runs, body);
    for _ in 0..runs {
        let rarity = 1 + (seed.draw() % 10) as u32;
        let seed = Seed::new(seed.draw());
        #[cfg(test)]
        let seed = planted::or(seed, Bug::SameLuck, Seed::new(0));
        let _ = driver.run(Source::Dice { seed, rarity })?;
    }
    driver.finish()
}

/// Runs the path of `ticket`: red while the bug is there, green once it is mended.
///
/// One run if it is green, and one more to confirm a break.
///
/// Each mark must land on a step that offers the same `ways`, and the steps up to the
/// last mark must be those of the ticket, or the answer is [`Failure::Drift`]. After
/// the last mark every choice is way 0, and the body is free to go on as it likes. A
/// break is a break on any path; its ticket holds the marks really taken.
pub fn replay<E>(
    ticket: &Ticket,
    body: impl FnMut(&mut Service) -> Result<(), E>,
) -> Result<Survey, Failure<E>> {
    let mut driver = Driver::new(1, body);
    let source = Source::Strict(plan(&ticket.marks));
    #[cfg(test)]
    let source = planted::or(source, Bug::WaysIgnored, Source::Loose(plan(&ticket.marks)));
    let path = driver.run(source)?;
    let is_stale = path.seal != ticket.seal;
    #[cfg(test)]
    let is_stale = is_stale && !planted::is(Bug::SealIgnored);
    let last = ticket.marks.last().filter(|_| is_stale);
    // Marks land in order and without a gap.
    match ticket.marks.get(path.marks.len()).or(last) {
        Some(mark) => Err(Failure::Drift(*mark)),
        None => Ok(driver.survey),
    }
}

/// Runs the body on the choices that `bytes` spell.
///
/// A choice takes as many bytes as its ways need. Zeros, and all that follows the
/// last byte, are the world behaving. A break is shrunk as in [`explore`].
pub fn fuzz<E>(
    bytes: &[u8],
    body: impl FnMut(&mut Service) -> Result<(), E>,
) -> Result<Survey, Failure<E>> {
    let mut driver = Driver::new(1, body);
    // A step takes four bytes at most.
    let most = 4 * STEP_LIMIT as usize;
    let bytes: Vec<u8> = bytes.iter().take(most).copied().collect();
    let _ = driver.run(Source::Bytes(bytes.into_iter()))?;
    Ok(driver.survey)
}
