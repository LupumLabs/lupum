//! A [`Suite`] plants bugs, to see that its checks can fail.
//!
//! The world's faults must be survived; planted faults must be caught. Every fault
//! names its catcher, and every check catches something: a check that never fails
//! proves nothing.
//!
//! The code under test asks a [`Probe`] whether a bug is planted, and acts it out. A
//! check returns a [`Verdict`], and the result of a driver of
//! [`service`](crate::service) converts into one. A check is a function of its probe
//! alone. A panic passes through [`Suite::run`], so a check that may panic catches it.

use crate::Verdict;
use alloc::sync::Arc;
use alloc::{boxed::Box, vec::Vec};
use core::fmt;
use core::sync::atomic::{AtomicU8, Ordering::AcqRel};

/// A bug to plant, and the name of the check that must catch it.
#[derive(Clone, Copy, Debug)]
pub struct Fault<F> {
    bug: F,
    caught_by: &'static str,
}

impl<F> Fault<F> {
    /// Declares that the check named `caught_by` breaks on `bug`.
    pub const fn new(bug: F, caught_by: &'static str) -> Self {
        Self { bug, caught_by }
    }

    /// The bug.
    pub const fn bug(&self) -> &F {
        &self.bug
    }

    /// The name of the check that must catch it.
    pub const fn caught_by(&self) -> &'static str {
        self.caught_by
    }
}

/// The check has not returned yet.
const OPEN: u8 = 1;
/// A probe was asked about the planted bug.
const REACHED: u8 = 2;
/// A probe was asked about a bug that is not declared.
const STRAYED: u8 = 4;

/// One run of one check.
struct Run<F> {
    planted: Option<F>,
    declared: Arc<[F]>,
    /// One word, so that a question falls either before the end of the run or after it.
    state: AtomicU8,
}

impl<F> Run<F> {
    /// Ends the run, and tells what its probes were asked until now.
    fn close(&self) -> u8 {
        self.state.fetch_and(!OPEN, AcqRel)
    }
}

/// Ends the run also when the check panics.
struct Closing<'a, F>(&'a Run<F>);

impl<F> Drop for Closing<'_, F> {
    fn drop(&mut self) {
        let _ = self.0.close();
    }
}

/// Tells the code under test which bug is planted, if any.
///
/// Each run has its own. A clone may go anywhere, and also outlive its run: from then
/// on it answers no, and nothing it is asked counts.
pub struct Probe<F>(Arc<Run<F>>);

impl<F> Clone for Probe<F> {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<F: Copy + Eq> Probe<F> {
    /// Whether to act out `bug`. To ask about the planted bug is to reach it, so ask
    /// where the bug would do its harm.
    #[must_use]
    pub fn is(&self, bug: F) -> bool {
        let run = &self.0;
        let is_planted = run.planted == Some(bug);
        let note = if is_planted {
            REACHED
        } else if run.declared.contains(&bug) {
            0
        } else {
            STRAYED
        };
        // The run may have ended since the call, and then the answer is no.
        let is_open = run.state.fetch_or(note, AcqRel) & OPEN != 0;
        is_open && is_planted
    }
}

type Check<'a, F> = Box<dyn Fn(&Probe<F>) -> Verdict + 'a>;

/// Named checks, each of which must hold on clean code and catch a planted bug.
pub struct Suite<'a, F> {
    checks: Vec<(&'static str, Check<'a, F>)>,
}

impl<'a, F: Copy + Eq> Suite<'a, F> {
    /// Without checks, which proves nothing.
    #[expect(clippy::new_without_default, reason = "an empty suite is no default")]
    pub const fn new() -> Self {
        Self { checks: Vec::new() }
    }

    /// Adds a check. A [`Fault`] calls it by its name, so no two share one.
    #[must_use]
    pub fn check(mut self, name: &'static str, check: impl Fn(&Probe<F>) -> Verdict + 'a) -> Self {
        self.checks.push((name, Box::new(check)));
        self
    }

    /// Runs every check on clean code, then on each bug alone, then on clean code again.
    ///
    /// A check that does not hold at first is not run on the bugs. One that does is run
    /// on all of them, and not only on those that name it.
    pub fn run(&self, faults: &[Fault<F>]) -> Report<F> {
        let declared: Arc<[F]> = faults.iter().map(|fault| fault.bug).collect();
        let checks = self.checks.iter();
        let mut rows: Vec<Row<'_, F>> = checks
            .map(|(name, check)| Row::new(name, check, &declared))
            .collect();
        let mut findings = Vec::with_capacity(faults.len());
        for (index, fault) in faults.iter().enumerate() {
            let is_repeated = declared.iter().take(index).any(|bug| *bug == fault.bug);
            findings.push(if is_repeated {
                Finding::Repeated(fault.bug)
            } else {
                plant(fault, &mut rows)
            });
        }
        for (index, row) in rows.iter_mut().enumerate() {
            let name = row.name;
            let is_clean = row.ask(None).0 == Verdict::Held && row.is_sound;
            let is_same = self
                .checks
                .iter()
                .take(index)
                .any(|(other, _)| *other == name);
            // Where a fault names the check, the finding on its bug tells the rest.
            let has_run = row.is_sound && !faults.is_empty();
            let is_idle = has_run && !row.has_caught && (row.has_held || !row.is_named);
            let all = [
                (is_same, Finding::SameName(name)),
                (!is_clean, Finding::Baseline(name)),
                (row.has_strayed, Finding::Undeclared(name)),
                (is_idle, Finding::Idle(name)),
            ];
            findings.extend(
                all.into_iter()
                    .filter_map(|(is, found)| is.then_some(found)),
            );
        }
        Report { findings }
    }
}

/// A check, and what its runs came to so far.
struct Row<'a, F> {
    name: &'static str,
    check: &'a dyn Fn(&Probe<F>) -> Verdict,
    declared: Arc<[F]>,
    /// Whether it held on clean code at first.
    is_sound: bool,
    has_strayed: bool,
    /// Whether it held on every planted bug, and whether it caught one.
    has_held: bool,
    has_caught: bool,
    /// Whether a planted bug calls it. A bug declared again is not planted again.
    is_named: bool,
}

impl<'a, F: Copy + Eq> Row<'a, F> {
    fn new(name: &'static str, check: &'a Check<'_, F>, declared: &Arc<[F]>) -> Self {
        let mut row = Self {
            name,
            check,
            declared: Arc::clone(declared),
            is_sound: false,
            has_strayed: false,
            has_held: true,
            has_caught: false,
            is_named: false,
        };
        row.is_sound = row.ask(None).0 == Verdict::Held;
        row
    }

    /// One run on a fresh probe: the verdict, and whether it reached the bug.
    fn ask(&mut self, planted: Option<F>) -> (Verdict, bool) {
        let run = Arc::new(Run {
            planted,
            declared: Arc::clone(&self.declared),
            state: AtomicU8::new(OPEN),
        });
        let closing = Closing(&run);
        let verdict = (self.check)(&Probe(Arc::clone(&run)));
        let state = run.close();
        drop(closing);
        self.has_strayed |= state & STRAYED != 0;
        (verdict, state & REACHED != 0)
    }
}

/// Runs the sound checks on one bug.
fn plant<F: Copy + Eq>(fault: &Fault<F>, rows: &mut [Row<'_, F>]) -> Finding<F> {
    let bug = fault.bug;
    let mut named = None;
    let mut by = Vec::new();
    for row in rows {
        // A check that is not run cannot tell.
        let mut said = (Verdict::Undecided, true);
        if row.is_sound {
            said = row.ask(Some(bug));
            row.has_held &= said.0 == Verdict::Held;
        }
        if said == (Verdict::Broke, true) {
            row.has_caught = true;
            by.push(row.name);
        }
        if named.is_none() && row.name == fault.caught_by {
            row.is_named = true;
            named = Some(said);
        }
    }
    match named {
        None => Finding::NoSuchCheck(bug),
        Some((_, false)) => Finding::Unreached(bug),
        Some((Verdict::Held, true)) => Finding::Escaped(bug),
        Some((Verdict::Broke, true)) => Finding::Caught { bug, by },
        Some((Verdict::Undecided, true)) => Finding::Undecided(bug),
    }
}

/// What a [`Suite`] found: by fault as declared, then by check as added.
#[must_use]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report<F> {
    findings: Vec<Finding<F>>,
}

impl<F> Report<F> {
    /// One finding for each fault, then what is wrong with the checks.
    pub const fn findings(&self) -> &[Finding<F>] {
        self.findings.as_slice()
    }

    /// `Held` if there is a fault, and all findings are [`Finding::Caught`]: then each
    /// check has caught a bug. `Broke` if any is [`Finding::Escaped`] or
    /// [`Finding::Idle`]. Otherwise `Undecided`, also without faults or checks.
    pub fn verdict(&self) -> Verdict {
        let mut verdict = match self.findings.as_slice() {
            [] => Verdict::Undecided,
            _ => Verdict::Held,
        };
        for finding in &self.findings {
            match finding {
                Finding::Caught { .. } => {}
                Finding::Escaped(_) | Finding::Idle(_) => return Verdict::Broke,
                _ => verdict = Verdict::Undecided,
            }
        }
        verdict
    }
}

/// One line for each finding, if the `Debug` of a bug is one line.
impl<F: fmt::Debug> fmt::Display for Report<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, finding) in self.findings.iter().enumerate() {
            let end = if index == 0 { "" } else { "\n" };
            write!(f, "{end}{finding}")?;
        }
        Ok(())
    }
}

/// What a [`Suite`] found on a bug or on a check. Only [`Finding::Caught`] is good news.
///
/// A bug is shown by its `Debug`, and a check by its name.
#[non_exhaustive]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Finding<F> {
    /// The named check broke, and reached the bug in that run.
    Caught {
        /// The bug.
        bug: F,
        /// Every check that did so, the named one included.
        by: Vec<&'static str>,
    },
    /// The named check reached the bug and held.
    Escaped(F),
    /// The named check never asked about the bug while it was planted, whatever it said.
    Unreached(F),
    /// The named check could not tell, or was not run since it does not hold on clean code.
    Undecided(F),
    /// The bug is declared twice. The first fault counts.
    Repeated(F),
    /// The fault names no check of the suite.
    NoSuchCheck(F),
    /// An earlier check has the same name. A fault calls the first one.
    SameName(&'static str),
    /// The check does not hold on clean code, before the planted runs or after them.
    Baseline(&'static str),
    /// While the check ran, a probe was asked about a bug that is not declared.
    Undeclared(&'static str),
    /// The check caught no planted bug: it held on all of them, or no fault names it. It
    /// may still have broken without reaching a bug, which catches none.
    Idle(&'static str),
}

impl<F: fmt::Debug> fmt::Display for Finding<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Caught { bug, by } => write!(f, "{bug:?}: caught by {by:?}"),
            Self::Escaped(bug) => write!(f, "{bug:?}: escaped, since its check held"),
            Self::Unreached(bug) => write!(f, "{bug:?}: its check never reached it"),
            Self::Undecided(bug) => write!(f, "{bug:?}: its check could not tell"),
            Self::Repeated(bug) => write!(f, "{bug:?}: declared twice"),
            Self::NoSuchCheck(bug) => write!(f, "{bug:?}: names no check of the suite"),
            Self::SameName(name) => write!(f, "{name:?}: two checks have this name"),
            Self::Baseline(name) => write!(f, "{name:?}: does not hold on clean code"),
            Self::Undeclared(name) => write!(f, "{name:?}: asks about an undeclared bug"),
            Self::Idle(name) => write!(f, "{name:?}: caught no planted bug"),
        }
    }
}
