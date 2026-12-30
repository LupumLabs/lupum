//! A [`Tasting`] compares two implementations on the same choices, and keeps evidence,
//! not payloads.
//!
//! One question decides a promotion: is the candidate the same as the reference, or
//! better than it, on enough pairs? The caller runs both and records how each pair
//! compares; [`Evidence::evaluate`] holds the counts against a [`Claim`].
//!
//! # What a bit is worth
//!
//! Picture two bets on the candidate, at even odds on each pair that differs. The bold one
//! stakes half of what it has, and the careful one a quarter. [`Evidence::bits`] is a lower
//! bound on how often the better of the two has doubled, less one bit for the choice between
//! them.
//!
//! One assumption: at each differing pair the candidate is no likelier to win than to lose,
//! whatever came before. Both bets start at 1, and after `w` wins and `l` losses they are
//! worth (3/2)^w (1/2)^l and (5/4)^w (3/4)^l. Each is a nonnegative supermartingale: it
//! never expects to gain. So is their average, and by Ville's inequality the chance that it
//! ever reaches 2^b is at most 2^-b, however often one looks and whenever one stops. To
//! look and go on, finish a clone.
//!
//! The average is at least half the larger bet, so the larger log2 less one never exceeds
//! the log2 of the average. `bits` rounds against the candidate twice, each pair to five
//! digits and then the sum to a whole number, and stops at 0. So it may be one short of the
//! exact floor, and over very many pairs more. A skipped pair counts as lost, which only
//! lowers it.
//!
//! That is all. It says nothing about cases unlike those tasted, nor about picking the
//! best of many candidates, or of many tastings of one. A pair that comes again is no new
//! evidence, and a [`sweep`](crate::service::sweep) repeats its smaller sets: weigh a gain
//! on an [`explore`](crate::service::explore).
//!
//! 19 wins and no loss make 10 bits. With 60 wins in 100 differing pairs it takes about 400
//! of them. While fewer than about 56 in 100 are won there are no bits, however many pairs:
//! a candidate whose true odds are that small may have bits after a lucky start, and loses
//! them in the long run. The counts are public for a caller with a finer test.

use crate::Verdict;
#[cfg(all(test, feature = "alloc"))]
use crate::planted::{self, Bug};
use core::cmp::Ordering;
use core::fmt;
use core::num::{NonZeroU32, NonZeroU64};

/// How the pairs came out. Each count stops at `u64::MAX`.
#[derive(Clone, Copy)]
struct Counts {
    same: u64,
    better: u64,
    worse: u64,
    skipped: u64,
    first_worse: Option<u64>,
}

impl Counts {
    /// The index of the next pair.
    fn pairs(&self) -> u64 {
        let counts = [self.same, self.better, self.worse, self.skipped];
        counts.into_iter().fold(0, u64::saturating_add)
    }

    fn show(&self, name: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct(name)
            .field("same", &self.same)
            .field("better", &self.better)
            .field("worse", &self.worse)
            .field("skipped", &self.skipped)
            .finish()
    }
}

/// Counts how a candidate compares with its reference, pair by pair.
///
/// `S` is the caller's name for what is compared, such as a pair of versions. Evidence is
/// as good as that name: it must change when either side does. Recording never allocates.
/// The runs in which a driver confirms and shrinks a break are recorded like any others.
/// Every count and every index stops at `u64::MAX`. `Debug` shows counts, and never the
/// subject.
#[derive(Clone)]
pub struct Tasting<S> {
    subject: S,
    counts: Counts,
}

impl<S> Tasting<S> {
    /// No pairs yet.
    pub const fn new(subject: S) -> Self {
        let counts = Counts {
            same: 0,
            better: 0,
            worse: 0,
            skipped: 0,
            first_worse: None,
        };
        Self { subject, counts }
    }

    /// Records one pair: `Greater` where the candidate is better, and `None` where the two
    /// could not be compared. Of two costs, that is the order of the reference's to the
    /// candidate's.
    pub fn record(&mut self, candidate_to_baseline: Option<Ordering>) {
        #[cfg(all(test, feature = "alloc"))]
        if candidate_to_baseline.is_none() && planted::is(Bug::SkipForgotten) {
            return;
        }
        let index = self.counts.pairs();
        let counts = &mut self.counts;
        let count = match candidate_to_baseline {
            Some(Ordering::Equal) => &mut counts.same,
            Some(Ordering::Greater) => &mut counts.better,
            Some(Ordering::Less) => {
                let _ = counts.first_worse.get_or_insert(index);
                &mut counts.worse
            }
            None => &mut counts.skipped,
        };
        *count = count.saturating_add(1);
    }

    /// Records a pair as same where `real` equals `oracle`, and else as worse.
    ///
    /// The error is the index of the pair, from 0 and over all pairs recorded.
    pub fn agree<T: PartialEq + ?Sized>(&mut self, oracle: &T, real: &T) -> Result<(), u64> {
        let index = self.counts.pairs();
        let is_same = oracle == real;
        self.record(Some(if is_same {
            Ordering::Equal
        } else {
            Ordering::Less
        }));
        if is_same { Ok(()) } else { Err(index) }
    }

    /// Ends the tasting. There is no other way to make [`Evidence`].
    pub fn finish(self) -> Evidence<S> {
        let Self { subject, counts } = self;
        Evidence { subject, counts }
    }
}

impl<S> fmt::Debug for Tasting<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.counts.show("Tasting", f)
    }
}

/// What to hold evidence against.
///
/// Exhaustive on purpose: there are no other claims.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Claim {
    /// The two never differ. One pair that does is `Broke`, for better or worse.
    Same {
        /// At least so many pairs are the same.
        pairs: NonZeroU64,
        /// At most so many could not be compared. `u64::MAX` is no limit.
        skips: u64,
    },
    /// The candidate is ahead by so many bits. `Broke` where the reference is instead.
    Better {
        /// The least [`bits`](Evidence::bits) that will do.
        bits: NonZeroU32,
    },
}

/// What a [`Tasting`] came to: counts, and the subject they are about.
///
/// `Debug` shows counts, and never the subject.
#[must_use]
pub struct Evidence<S> {
    subject: S,
    counts: Counts,
}

impl<S> Evidence<S> {
    /// Pairs without a difference.
    pub const fn same(&self) -> u64 {
        self.counts.same
    }

    /// Pairs where the candidate is better.
    pub const fn better(&self) -> u64 {
        self.counts.better
    }

    /// Pairs where the candidate is worse.
    pub const fn worse(&self) -> u64 {
        self.counts.worse
    }

    /// Pairs that could not be compared.
    pub const fn skipped(&self) -> u64 {
        self.counts.skipped
    }

    /// The index of the first worse pair, from 0 and over all pairs recorded.
    pub const fn first_worse(&self) -> Option<u64> {
        self.counts.first_worse
    }

    /// The whole bits for the candidate. See [the module](self) for what they are worth.
    ///
    /// A better pair adds 0.58496 to the bold bet and 0.32192 to the careful one; a worse
    /// pair takes 1 and 0.41504. So does a skipped one: what could not be compared counts
    /// against the claim. The larger sum, rounded down, less one is the answer, or 0 where
    /// that is below 0.
    pub fn bits(&self) -> u64 {
        bits(self.better(), self.worse(), self.skipped())
    }

    /// What was compared.
    pub const fn subject(&self) -> &S {
        &self.subject
    }
}

impl<S: PartialEq> Evidence<S> {
    /// Judges a claim about `subject`.
    ///
    /// The first that applies:
    /// - Evidence about another subject is `Undecided`, whatever the counts.
    /// - [`Claim::Same`] is `Broke` by any pair that differs, however few pairs there are,
    ///   and `Undecided` with too few that are the same or too many skips.
    /// - [`Claim::Better`] is `Held` or `Broke` once one side has the bits, and `Undecided`
    ///   until then.
    pub fn evaluate(&self, subject: &S, claim: Claim) -> Verdict {
        let is_other = self.subject != *subject;
        #[cfg(all(test, feature = "alloc"))]
        let is_other = is_other && !planted::is(Bug::SubjectIgnored);
        if is_other {
            return Verdict::Undecided;
        }
        let (better, worse, skipped) = (self.better(), self.worse(), self.skipped());
        match claim {
            Claim::Same { pairs, skips } => {
                let pairs = pairs.get();
                #[cfg(all(test, feature = "alloc"))]
                let pairs = planted::or(pairs, Bug::NoMinimum, 0);
                if better > 0 || worse > 0 {
                    Verdict::Broke
                } else if self.same() >= pairs && skipped <= skips {
                    Verdict::Held
                } else {
                    Verdict::Undecided
                }
            }
            Claim::Better { bits: goal } => {
                let goal = u64::from(goal.get());
                if self.bits() >= goal {
                    Verdict::Held
                } else if bits(worse, better, skipped) >= goal {
                    Verdict::Broke
                } else {
                    Verdict::Undecided
                }
            }
        }
    }
}

impl<S> fmt::Debug for Evidence<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.counts.show("Evidence", f)
    }
}

/// What a pair won adds to a bet and a pair lost takes from it, in 1/100_000 bit. For a
/// stake of 1/2 and of 1/4 that is log2(1 + stake), rounded down, and -log2(1 - stake),
/// rounded up.
const BETS: [(i128, i128); 2] = [(58_496, 100_000), (32_192, 41_504)];

/// A lower bound of log2 of the mean of both bets, which is at least half of either.
fn bits(won: u64, lost: u64, skipped: u64) -> u64 {
    let won = i128::from(won);
    let lost = i128::from(lost) + i128::from(skipped);
    #[cfg(all(test, feature = "alloc"))]
    let lost = planted::or(lost, Bug::HalfPrice, lost / 2);
    let [bold, careful] = BETS.map(|(win, loss)| win * won - loss * lost);
    let best = bold.max(careful) / 100_000;
    let choice = 1;
    #[cfg(all(test, feature = "alloc"))]
    let choice = planted::or(choice, Bug::FreeChoice, 0);
    // Fewer bits than pairs won, so they fit.
    (best - choice).max(0) as u64
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::format;

    const MAX: u64 = u64::MAX;

    fn at(same: u64, better: u64, worse: u64, skipped: u64) -> Tasting<()> {
        let mut tasting = Tasting::new(());
        tasting.counts = Counts {
            same,
            better,
            worse,
            skipped,
            first_worse: None,
        };
        tasting
    }

    #[test]
    fn counts_stop_at_the_top_and_nothing_panics() {
        let mut tasting = at(MAX - 1, MAX - 1, MAX - 1, MAX - 1);
        for _ in 0..3 {
            tasting.record(Some(Ordering::Greater));
            tasting.record(None);
            assert_eq!(tasting.agree(&1, &1), Ok(()));
            assert_eq!(tasting.agree(&1, &2), Err(MAX));
        }
        let top = format!("{{ same: {MAX}, better: {MAX}, worse: {MAX}, skipped: {MAX} }}");
        assert_eq!(format!("{tasting:?}"), format!("Tasting {top}"));
        assert_eq!(tasting.finish().first_worse(), Some(MAX));
    }

    #[test]
    fn claims_are_judged_at_the_top() {
        let same = |skips| Claim::Same {
            pairs: NonZeroU64::MAX,
            skips,
        };
        let better = |bits| Claim::Better { bits };
        for (tasting, claim, verdict) in [
            (at(MAX, 0, 0, MAX), same(MAX), Verdict::Held),
            (at(MAX, 0, 0, MAX), same(MAX - 1), Verdict::Undecided),
            (at(MAX - 1, 0, 0, 0), same(MAX), Verdict::Undecided),
            (at(MAX, MAX, MAX, MAX), same(MAX), Verdict::Broke),
            (at(0, MAX, 0, 0), better(NonZeroU32::MAX), Verdict::Held),
            (at(0, 0, MAX, 0), better(NonZeroU32::MAX), Verdict::Broke),
            (
                at(0, MAX, MAX, MAX),
                better(NonZeroU32::MIN),
                Verdict::Undecided,
            ),
        ] {
            assert_eq!(tasting.finish().evaluate(&(), claim), verdict, "{claim:?}");
        }
    }

    #[test]
    fn bits_fit_at_the_top() {
        let most = (58_496 * u128::from(MAX) / 100_000) as u64 - 1;
        assert_eq!(bits(MAX, 0, 0), most);
        assert_eq!(bits(MAX, 1, 0), most - 1);
        assert_eq!(bits(MAX, MAX, MAX), 0);
        assert_eq!(bits(0, MAX, MAX), 0);
    }
}
