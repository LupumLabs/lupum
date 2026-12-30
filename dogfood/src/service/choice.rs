use super::{Failure, Mark, Seed};
use alloc::{sync::Arc, vec, vec::Vec};
use core::{fmt, iter::Peekable, num::NonZeroU32};

/// The most steps of one run. Beyond it every choice is way 0, and a body that keeps
/// its promises there is still [`Failure::Overrun`].
pub const STEP_LIMIT: u32 = 1 << 20;

/// A fault site by its ordinal among the fault sites of a run, and the way to take there.
#[derive(Clone, Copy)]
pub(super) struct Site {
    pub(super) index: u32,
    pub(super) way: u32,
}

/// The part of a plan still to come, ascending.
pub(super) type Plan<T> = Peekable<vec::IntoIter<T>>;

/// Where the answers of a run come from.
pub(super) enum Source {
    /// Faults by site; a pick is way 0. `seen` counts the sites so far.
    Sites { plan: Plan<Site>, seen: u32 },
    /// Marks that land on a step with the same `ways`. One that does not holds up the rest.
    Strict(Plan<Mark>),
    /// Marks that land wherever `way` fits, and are skipped elsewhere.
    Loose(Plan<Mark>),
    /// Even picks, and a fault once in `2^rarity`.
    Dice { seed: Seed, rarity: u32 },
    /// As many bytes as `ways` needs, and zeros after the last.
    Bytes(vec::IntoIter<u8>),
}

impl Source {
    /// How many marks a run can take, where that is known ahead.
    fn room(&self) -> usize {
        match self {
            Self::Sites { plan, .. } => plan.len(),
            Self::Strict(plan) | Self::Loose(plan) => plan.len(),
            Self::Dice { .. } | Self::Bytes(_) => 0,
        }
    }

    /// The way of step `at`, below `ways`, of which there are two or more. Never allocates.
    fn answer(&mut self, at: u32, ways: u32, is_fault: bool) -> u32 {
        match self {
            Self::Sites { .. } if !is_fault => 0,
            Self::Sites { plan, seen } => {
                let index = *seen;
                *seen += 1;
                plan.next_if(|site| site.index == index && site.way < ways)
                    .map_or(0, |site| site.way)
            }
            Self::Strict(plan) => plan
                .next_if(|mark| mark.at == at && mark.ways == ways)
                .map_or(0, |mark| mark.way),
            Self::Loose(plan) => plan
                .next_if(|mark| mark.at == at)
                .filter(|mark| mark.way < ways)
                .map_or(0, |mark| mark.way),
            Self::Dice { seed, rarity } => {
                if !is_fault {
                    NonZeroU32::new(ways).map_or(0, |ways| seed.below(ways))
                } else if seed.draw() >> (64 - *rarity) == 0 {
                    NonZeroU32::new(ways - 1).map_or(0, |ways| 1 + seed.below(ways))
                } else {
                    0
                }
            }
            Self::Bytes(bytes) => {
                let mut word = 0;
                let mut rest = ways - 1;
                while rest > 0 {
                    word = word << 8 | u32::from(bytes.next().unwrap_or(0));
                    rest >>= 8;
                }
                word % ways
            }
        }
    }
}

/// What a run did.
pub(super) struct Path {
    pub(super) marks: Vec<Mark>,
    pub(super) steps: u32,
    /// How many of the marks are faults and not picks.
    pub(super) faults: u64,
    /// Whether the world had a choice.
    pub(super) has_sites: bool,
    /// What each step was, in order. [`Ticket`](super::Ticket) says how.
    pub(super) fold: u64,
    /// The high half of the fold at the last mark.
    pub(super) seal: u32,
}

struct Live {
    /// Tells this run from every other. The driver holds the other end, so the
    /// address is not used again before the run is judged.
    run: Arc<()>,
    source: Source,
    path: Path,
    is_over: bool,
}

/// Answers the choices of one run. Way 0 is the world behaving.
///
/// A driver lends a live one to the body for one run; [`Service::inert`] makes the
/// stand-in that waits in a hook. A benign answer never allocates, and in a
/// [`sweep`](super::sweep) neither does a fault.
pub struct Service(Option<Live>);

impl Service {
    /// Answers way 0 to every choice, and counts nothing.
    pub const fn inert() -> Self {
        Self(None)
    }

    /// Runs `body` on a live service: the path and the verdict, unless the path is lost.
    pub(super) fn run<E>(
        source: Source,
        body: impl FnOnce(&mut Self) -> Result<(), E>,
    ) -> Result<(Path, Result<(), E>), Failure<E>> {
        let run = Arc::new(());
        let path = Path {
            marks: Vec::with_capacity(source.room()),
            steps: 0,
            faults: 0,
            has_sites: false,
            fold: 0,
            seal: 0,
        };
        let mut service = Self(Some(Live {
            run: Arc::clone(&run),
            source,
            path,
            is_over: false,
        }));
        let result = body(&mut service);
        match service.0.filter(|live| Arc::ptr_eq(&live.run, &run)) {
            None => Err(Failure::Astray),
            Some(live) if live.is_over && result.is_ok() => Err(Failure::Overrun),
            Some(live) => Ok((live.path, result)),
        }
    }

    /// A choice of the workload, below `ways`. One way or none is no choice: 0, and no step.
    ///
    /// Way 0 should be the usual case, since a [`sweep`](super::sweep) sees no other.
    #[must_use]
    pub fn pick(&mut self, ways: u32) -> u32 {
        self.choose(ways, false)
    }

    /// A choice of the world: `None` when it behaves, or which of `ways` faults to act out.
    ///
    /// `Some(i)` has `i < ways` and is way `i + 1` of `ways + 1`. No ways is no
    /// choice: `None`, and no step. `u32::MAX` ways count as one fewer, so that
    /// the sum fits.
    #[must_use]
    pub fn fault(&mut self, ways: u32) -> Option<u32> {
        self.choose(ways.saturating_add(1), true).checked_sub(1)
    }

    fn choose(&mut self, ways: u32, is_fault: bool) -> u32 {
        let Some(live) = &mut self.0 else {
            return 0;
        };
        if ways <= 1 {
            return 0;
        }
        let path = &mut live.path;
        let step = u64::from(ways) << 1 | u64::from(is_fault);
        path.fold = Seed::new(path.fold ^ step).draw();
        let at = path.steps;
        if at == STEP_LIMIT {
            // Folded all the same: a run that goes on for longer is another path.
            live.is_over = true;
            return 0;
        }
        path.steps += 1;
        path.has_sites |= is_fault;
        let way = live.source.answer(at, ways, is_fault);
        if way > 0 {
            path.faults += u64::from(is_fault);
            path.seal = (path.fold >> 32) as u32;
            path.marks.push(Mark { at, way, ways });
        }
        way
    }

    /// Lends the service to a `'static` hook while `body` runs.
    ///
    /// `swap` exchanges it with the [`inert`](Self::inert) one in the hook. It is
    /// called once before `body` and once after, also when `body` panics. A panic in
    /// `swap` would then abort the process, so `swap` must not panic: where the hook
    /// is behind a lock, it takes a poisoned one too. What `body` returns must not hold
    /// that lock, since it is still alive when `swap` asks for it.
    pub fn lend<R>(&mut self, swap: impl Fn(&mut Self), body: impl FnOnce() -> R) -> R {
        struct Home<'a, F: Fn(&mut Service)>(&'a mut Service, F);
        impl<F: Fn(&mut Service)> Drop for Home<'_, F> {
            fn drop(&mut self) {
                (self.1)(self.0);
            }
        }
        swap(self);
        let _home = Home(self, swap);
        body()
    }
}

/// Shows counts only.
impl fmt::Debug for Service {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let path = self.0.as_ref().map(|live| &live.path);
        f.debug_struct("Service")
            .field("steps", &path.map_or(0, |path| path.steps))
            .field("marks", &path.map_or(0, |path| path.marks.len()))
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::service::{explore, fuzz, replay, sweep};

    /// The list of marks is the only thing on the heap that a choice can write to.
    fn heap(service: &Service) -> (*const Mark, usize) {
        let marks = &service.0.as_ref().unwrap().path.marks;
        (marks.as_ptr(), marks.capacity())
    }

    #[test]
    fn a_benign_choice_never_allocates() {
        let mut runs = 0;
        let mut body = |s: &mut Service| {
            for _ in 0..200 {
                let (before, marks) = (heap(s), s.0.as_ref().unwrap().path.marks.len());
                let is_benign = s.pick(3) == 0 && s.fault(2).is_none();
                if is_benign {
                    assert_eq!(s.0.as_ref().unwrap().path.marks.len(), marks);
                    assert_eq!(heap(s), before);
                    runs += 1;
                }
            }
            Ok::<_, ()>(())
        };
        let _ = sweep(1, 9, &mut body);
        let _ = explore(Seed::new(1), 9, &mut body);
        let _ = replay(&"dogfood1:3.1/3#00000000".parse().unwrap(), &mut body);
        let _ = fuzz(&[0, 0, 0, 7, 1, 1], &mut body);
        assert!(runs > 1000);
    }

    #[test]
    fn a_fault_in_a_sweep_never_allocates() {
        let mut most = 0;
        let survey = sweep(3, u64::MAX, |s| {
            let before = heap(s);
            let faults = (0..8).filter(|_| s.fault(2).is_some()).count();
            assert_eq!(heap(s), before);
            most = most.max(faults);
            Ok::<_, ()>(())
        });
        assert!(survey.is_ok() && most == 3);
    }
}
