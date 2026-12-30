//! The rules of a tasting, one test or more for each. All of them hold without `alloc`.

use dogfood::Verdict::{self, Broke, Held, Undecided};
use dogfood::tasting::{Claim, Evidence, Tasting};
use proptest::prelude::*;
use std::cmp::Ordering::{self, Equal, Greater, Less};
use std::mem::needs_drop;
use std::num::{NonZeroU32, NonZeroU64};

fn tasted<S>(subject: S, pairs: impl IntoIterator<Item = Option<Ordering>>) -> Evidence<S> {
    let mut tasting = Tasting::new(subject);
    for pair in pairs {
        tasting.record(pair);
    }
    tasting.finish()
}

/// So many pairs that are the same, better, worse and skipped.
fn counted([same, better, worse, skipped]: [usize; 4]) -> Evidence<()> {
    let kinds = [
        (Some(Equal), same),
        (Some(Greater), better),
        (Some(Less), worse),
        (None, skipped),
    ];
    let pairs = kinds
        .into_iter()
        .flat_map(|(pair, count)| std::iter::repeat_n(pair, count));
    tasted((), pairs)
}

fn same(pairs: u64, skips: u64) -> Claim {
    let pairs = NonZeroU64::new(pairs).unwrap();
    Claim::Same { pairs, skips }
}

fn better(bits: u32) -> Claim {
    let bits = NonZeroU32::new(bits).unwrap();
    Claim::Better { bits }
}

// Rule 1.

#[test]
fn evidence_for_one_subject_decides_nothing_about_another() {
    let subject = ("lru 1", "lru 2");
    let others = [("lru 1", "lru 3"), ("lru 0", "lru 2"), ("lru 2", "lru 1")];
    for (pair, claim, verdict) in [
        (Equal, same(9, 0), Held),
        (Less, same(9, 0), Broke),
        (Greater, better(5), Held),
        (Less, better(5), Broke),
    ] {
        let evidence = tasted(subject, [Some(pair); 11]);
        assert_eq!(evidence.subject(), &subject);
        assert_eq!(evidence.evaluate(&subject, claim), verdict);
        for other in others {
            assert_eq!(evidence.evaluate(&other, claim), Undecided);
        }
    }
}

// Rule 2.

#[test]
fn same_takes_enough_pairs_few_skips_and_no_difference() {
    for (counts, verdict) in [
        ([3, 0, 0, 0], Held),
        ([3, 0, 0, 2], Held),
        ([9, 0, 0, 2], Held),
        ([2, 0, 0, 0], Undecided),
        ([3, 0, 0, 3], Undecided),
        ([0, 0, 0, 0], Undecided),
        ([9, 1, 0, 0], Broke),
        ([9, 0, 1, 0], Broke),
        ([0, 1, 0, 9], Broke),
        ([0, 0, 1, 9], Broke),
    ] {
        let evidence = counted(counts);
        assert_eq!(evidence.evaluate(&(), same(3, 2)), verdict, "{evidence:?}");
    }
}

// Rule 3.

/// The worth of each bet as a whole number and a power of two to divide it by. More pairs
/// than these do not fit in a `u128`, and up to here five digits lose nothing.
#[test]
fn bits_are_the_floor_of_the_log_of_the_better_bet_less_one() {
    let mut careful_wins = 0;
    for won in 0..=40 {
        for lost in 0..=20 {
            // (3/2)^won (1/2)^lost and (5/4)^won (3/4)^lost. The log of the whole part has the
            // same floor.
            let bold = 3u128.pow(won) >> (won + lost);
            let careful = (5u128.pow(won) * 3u128.pow(lost)) >> (2 * (won + lost));
            careful_wins += u32::from(careful > bold);
            let floor = bold.max(careful).checked_ilog2().unwrap_or(0);
            for skipped in [0, lost / 2, lost] {
                let counts = [7, won, lost - skipped, skipped].map(|count| count as usize);
                let bits = u64::from(floor).saturating_sub(1);
                assert_eq!(counted(counts).bits(), bits, "{counts:?}");
            }
        }
    }
    assert!(careful_wins > 50, "{careful_wins}");
}

/// So bits are a lower bound beyond the pairs above too, however many there are.
#[test]
fn a_win_counts_for_no_more_than_its_log_and_a_loss_for_no_less() {
    // log2(x) in units of 2^-24, one binary digit for each square, all rounded down. `x` is
    // in units of 2^-63.
    let log = |mut x: u128| {
        (0..24).fold(0u128, |log, _| {
            x = (x * x) >> 63;
            let digit = x >> 64;
            x >>= digit;
            log << 1 | digit
        })
    };
    for (win, log) in [(58_496, log(3 << 62)), (32_192, log(5 << 61))] {
        assert!(win << 24 <= log * 100_000);
        assert!(
            (win + 1) << 24 > (log + 1) * 100_000,
            "the best of five digits"
        );
    }
    // -log2(1 - 1/2) is 1, and -log2(1 - 1/4) is 1 - log2(3/2).
    assert!((100_000 - 41_504) << 24 <= log(3 << 62) * 100_000);
    // Those are the numbers in use, less one bit for the choice.
    assert_eq!(counted([0, 100_000, 0, 0]).bits(), 58_496 - 1);
    assert_eq!(counted([0, 100_000, 10_000, 0]).bits(), 58_496 - 10_000 - 1);
    assert_eq!(
        counted([0, 200_000, 100_000, 0]).bits(),
        64_384 - 41_504 - 1
    );
}

#[test]
fn clean_wins_and_a_real_gain_have_these_bits() {
    for (won, bits) in [(11, 5), (14, 7), (19, 10)] {
        assert_eq!(counted([0, won, 0, 0]).bits(), bits);
        assert_eq!(counted([0, won - 1, 0, 0]).bits(), bits - 1);
    }
    // Five digits cost a bit: the careful bet has doubled 7.0003 times, and 6.9997 are counted.
    assert_eq!(counted([0, 63, 32, 0]).bits(), 5);
    // 59 of 100, on the careful bet alone.
    assert_eq!(counted([16, 167, 117, 0]).bits(), 4);
}

// Rule 4.

#[test]
fn better_is_decided_once_one_side_has_the_bits() {
    for (counts, verdict) in [
        ([0, 4, 0, 0], Held),
        ([9, 4, 0, 0], Held),
        ([0, 0, 4, 0], Broke),
        ([0, 3, 0, 0], Undecided),
        ([0, 0, 3, 0], Undecided),
        // What is skipped counts against either side.
        ([0, 4, 0, 1], Undecided),
        ([0, 0, 4, 1], Undecided),
        ([0, 0, 0, 9], Undecided),
        ([9, 0, 0, 0], Undecided),
    ] {
        let evidence = counted(counts);
        assert_eq!(evidence.evaluate(&(), better(1)), verdict, "{evidence:?}");
    }
    let mut seen = [0; 3];
    for won in 0..20 {
        for lost in 0..20 {
            for skipped in 0..4 {
                let evidence = counted([5, won, lost, skipped]);
                let (gain, loss) = (evidence.bits(), counted([5, lost, won, skipped]).bits());
                for bits in 1..12 {
                    let verdict = match (gain >= bits, loss >= bits) {
                        (true, _) => Held,
                        (_, true) => Broke,
                        _ => Undecided,
                    };
                    seen[verdict as usize] += 1;
                    assert_eq!(evidence.evaluate(&(), better(bits as u32)), verdict);
                }
            }
        }
    }
    assert!(seen.iter().all(|count| *count > 100), "{seen:?}");
}

// Rule 5.

/// Pairs in the exact tests of luck. 2^100 leaves room in a `u128`.
const N: usize = 100;

/// The bits by pairs won and lost, up to `N` in all.
fn table() -> Vec<Vec<u64>> {
    let row = |won| (0..=N - won).map(move |lost| counted([0, won, lost, 0]).bits());
    (0..=N).map(|won| row(won).collect()).collect()
}

/// Counts each of the 2^100 ways that 100 fair bets can fall: how many ever reach `goal`.
#[test]
fn luck_ever_reaches_b_bits_at_most_once_in_2_to_the_b() {
    let bits = table();
    for goal in 1..=57 {
        // By pairs won, the ways that have not reached it yet.
        let mut open = vec![1u128];
        let mut reached = 0u128;
        for pairs in 1..=N {
            let mut next = vec![0; pairs + 1];
            for (won, ways) in open.iter().enumerate() {
                next[won] += ways;
                next[won + 1] += ways;
            }
            for (won, ways) in next.iter_mut().enumerate() {
                if bits[won][pairs - won] >= goal {
                    // However the rest falls.
                    reached += std::mem::take(ways) << (N - pairs);
                }
            }
            open = next;
        }
        let most = 1u128 << (N - goal as usize);
        assert!(
            0 < reached && reached <= most,
            "{goal}: {reached}, not {most}"
        );
    }
}

/// Whoever knows all pairs before may choose the odds of the next, as long as the candidate
/// is no likelier to win than to lose, and may stop or skip at will. At its best that is
/// a pair that is the same, one that is lost, or a fair bet: the corners of all such odds.
#[test]
fn no_play_on_the_pairs_before_beats_luck() {
    let bits = table();
    for goal in [1, 2, 3, 5, 8, 13, 21, 34, 55] {
        // The best chance by pairs won and lost, in units of 2^-left with `left` pairs to go.
        let mut best: Vec<Vec<u128>> = bits
            .iter()
            .map(|row| row.iter().map(|b| u128::from(*b >= goal)).collect())
            .collect();
        for left in 1..=N {
            for won in 0..=N - left {
                for lost in 0..=N - left - won {
                    let (stay, win, lose) =
                        (best[won][lost], best[won + 1][lost], best[won][lost + 1]);
                    best[won][lost] = if bits[won][lost] >= goal {
                        1 << left
                    } else {
                        (win + lose).max(2 * stay).max(2 * lose)
                    };
                }
            }
        }
        let most = 1u128 << (N - goal as usize);
        assert!(0 < best[0][0] && best[0][0] <= most, "{goal}");
    }
}

/// With 56 wins in 100 there are none, with 57 they grow, and with 60 some 400 pairs make 10.
#[test]
fn a_small_share_of_wins_makes_bits_slowly_and_a_smaller_one_none() {
    for hundreds in 1..=1000 {
        assert_eq!(counted([0, 56 * hundreds, 44 * hundreds, 0]).bits(), 0);
    }
    assert_eq!(counted([0, 57_000, 43_000, 0]).bits(), 501);
    assert_eq!(counted([0, 240, 160, 0]).bits(), 9);
    assert_eq!(counted([0, 246, 164, 0]).bits(), 10);
}

// Rule 6. The counts at their top are tested in src/tasting.rs, which can put them there.

#[test]
fn debug_shows_counts_and_never_the_subject() {
    /// It has no `Debug`, so nothing could show it.
    struct Secret;
    let mut tasting = Tasting::new(Secret);
    for pair in [None, Some(Less), Some(Equal), Some(Equal), Some(Greater)] {
        tasting.record(pair);
    }
    let counts = "{ same: 2, better: 1, worse: 1, skipped: 1 }";
    assert_eq!(format!("{tasting:?}"), format!("Tasting {counts}"));
    let evidence = tasting.finish();
    assert_eq!(format!("{evidence:?}"), format!("Evidence {counts}"));
}

// Rule 7.

/// The payloads are gone before the tasting is, and it has nothing to free. That it
/// allocates nothing on the way either shows without `alloc`, where it has no allocator.
#[test]
fn a_tasting_keeps_no_payload() {
    let mut tasting = Tasting::new(());
    for size in 0..100 {
        let (oracle, real) = (vec![7u8; size], vec![7u8; size]);
        assert_eq!(tasting.agree(oracle.as_slice(), real.as_slice()), Ok(()));
    }
    assert_eq!(tasting.finish().same(), 100);
    assert!(!needs_drop::<Tasting<()>>() && !needs_drop::<Evidence<()>>());
    let sizes = [size_of::<Tasting<()>>(), size_of::<Evidence<()>>()];
    assert!(sizes.iter().all(|size| *size <= 6 * size_of::<u64>()));
}

// The rest of the surface.

#[test]
fn agree_tells_the_pair_that_differs() {
    let mut tasting = Tasting::new(());
    tasting.record(None);
    assert_eq!(tasting.agree("a", "a"), Ok(()));
    tasting.record(Some(Greater));
    assert_eq!(tasting.agree("a", "b"), Err(3));
    // Not even equal to itself.
    assert_eq!(tasting.agree(&f32::NAN, &f32::NAN), Err(4));
    let evidence = tasting.finish();
    assert_eq!(evidence.first_worse(), Some(3));
    assert_eq!((evidence.same(), evidence.worse()), (1, 2));
}

/// To look and go on: the clone is judged, and the tasting is as before.
#[test]
fn a_look_at_a_clone_changes_nothing() {
    let mut tasting = Tasting::new(());
    let looks: Vec<Verdict> = (0..4)
        .map(|_| {
            tasting.record(Some(Greater));
            tasting.clone().finish().evaluate(&(), better(1))
        })
        .collect();
    assert_eq!(looks, [Undecided, Undecided, Undecided, Held]);
    assert_eq!(tasting.finish().better(), 4);
}

proptest! {
    #[test]
    fn a_tasting_counts_what_was_recorded(
        pairs in proptest::collection::vec(
            prop_oneof![Just(None), Just(Some(Less)), Just(Some(Equal)), Just(Some(Greater))],
            0..60,
        )
    ) {
        let evidence = tasted((), pairs.iter().copied());
        let count = |kind| pairs.iter().filter(|pair| **pair == kind).count() as u64;
        prop_assert_eq!(evidence.same(), count(Some(Equal)));
        prop_assert_eq!(evidence.better(), count(Some(Greater)));
        prop_assert_eq!(evidence.worse(), count(Some(Less)));
        prop_assert_eq!(evidence.skipped(), count(None));
        let first = pairs.iter().position(|pair| *pair == Some(Less));
        prop_assert_eq!(evidence.first_worse(), first.map(|index| index as u64));
    }
}
