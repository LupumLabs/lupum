//! Test finite station observations against a dense maximum and exact antichains.
//! All labels here are synthetic test values, never causal evidence.

use minerva::metis::VersionVector;
use proptest::prelude::*;

type Triple = [u64; 3];
const KEYS: [u32; 3] = [0, 17, u32::MAX];

fn label(values: Triple) -> VersionVector {
    let mut vector = VersionVector::new();
    for (station, count) in KEYS.into_iter().zip(values) {
        vector.observe(station, count);
    }
    vector
}

fn run(events: impl DoubleEndedIterator<Item = Triple>) -> VersionVector {
    events.rfold(VersionVector::new(), |prior, row| label(row).merge(&prior))
}

fn count() -> impl Strategy<Value = u64> {
    prop_oneof![Just(0), Just(u64::MAX), any::<u64>()]
}

proptest! {
    #[test]
    fn the_fact_set_determines_sparse_storage(
        facts in prop::collection::vec([count(), count(), count()], 0..24)
    ) {
        let mut expected = [0; 3];
        for fact in &facts {
            for (slot, value) in expected.iter_mut().zip(fact) {
                *slot = (*slot).max(*value);
            }
        }
        let events = facts.iter().copied();
        let once = run(events.clone());
        let replay = run(events.clone().rev().chain(events));
        prop_assert_eq!(once.get(1), 0);
        prop_assert_eq!(KEYS.map(|key| once.get(key)), expected);
        prop_assert_eq!(once.iter().count(), expected.iter().filter(|&&n| n != 0).count());
        prop_assert_eq!(once, replay);
    }
}

// Independent exact search over the small, deduplicated test images.
fn width(rows: &[VersionVector]) -> usize {
    fn extend<'a>(chosen: &mut Vec<&'a VersionVector>, rows: &'a [VersionVector]) -> usize {
        let mut best = chosen.len();
        for (i, candidate) in rows.iter().enumerate() {
            if chosen.len() + rows.len() - i <= best {
                break;
            }
            if chosen
                .iter()
                .all(|row| candidate.partial_cmp(row).is_none())
            {
                chosen.push(candidate);
                best = best.max(extend(chosen, &rows[i + 1..]));
                chosen.pop();
            }
        }
        best
    }
    extend(&mut Vec::new(), rows)
}

fn images(
    atoms: &[Triple],
    wins: impl Fn(u32) -> bool,
) -> (Vec<VersionVector>, Vec<VersionVector>) {
    assert!(atoms.len() <= 8);
    let mut successes = Vec::new();
    let mut losses = Vec::new();
    for mask in 0..(1_u32 << atoms.len()) {
        let row = run(atoms
            .iter()
            .enumerate()
            .filter_map(|(i, &atom)| (mask & (1 << i) != 0).then_some(atom)));
        let image = if wins(mask) {
            &mut successes
        } else {
            &mut losses
        };
        if !image.contains(&row) {
            image.push(row);
        }
    }
    (successes, losses)
}

#[test]
fn pair_checks_miss_a_three_fact_obstruction() {
    let atoms = [
        [3, 0, 0],
        [1, 1, 2],
        [1, 0, 4],
        [2, 0, 1],
        [0, 1, 3],
        [1, 2, 1],
    ];
    let (pairs, _) = images(&atoms, |m| m.count_ones() == 2);
    let (all, failures) = images(&atoms, |m| m.count_ones() >= 2);
    assert!(failures.iter().all(|x| !all.contains(x)));
    assert_eq!((pairs.len(), width(&pairs)), (14, 6));
    assert_eq!((all.len(), width(&all)), (22, 7));
    let missing = label([2, 2, 2]);
    assert!(all.contains(&missing) && !pairs.contains(&missing));
}

#[test]
fn higher_labels_preserve_failure_targets_but_raise_width() {
    let mut atoms = [
        [1, 1, 3],
        [0, 2, 2],
        [4, 0, 0],
        [2, 2, 0],
        [3, 0, 1],
        [2, 0, 0],
        [0, 1, 1],
    ];
    // Facts 0 and 1 share the last fact. Facts 2 through 4 share the penultimate one.
    let failures = [(0, 6), (1, 6), (2, 5), (3, 5), (4, 5)];
    let wins = |mask: u32| {
        failures
            .iter()
            .all(|&(i, j)| mask & !((1_u32 << i) | (1_u32 << j)) != 0)
    };
    let targets =
        |labels: &[Triple]| failures.map(|(i, j)| label(labels[i]).merge(&label(labels[j])));
    let before = targets(&atoms);
    for (value, expected) in [(1, (18, 6)), (2, (17, 7))] {
        atoms[6][2] = value;
        assert_eq!(targets(&atoms), before);
        let (successes, losses) = images(&atoms, wins);
        assert!(losses.iter().all(|x| !successes.contains(x)));
        assert_eq!((successes.len(), width(&successes)), expected);
    }
}

#[test]
fn eight_atoms_fit_five_chains() {
    let atoms = [
        [3, 3, 0],
        [3, 2, 1],
        [3, 1, 2],
        [3, 0, 3],
        [2, 3, 1],
        [2, 2, 2],
        [2, 1, 3],
        [1, 3, 2],
    ];
    let (successes, losses) = images(&atoms, |m| m.count_ones() >= 2);
    assert!(losses.iter().all(|x| !successes.contains(x)));
    assert_eq!((successes.len(), width(&successes)), (9, 5));
}

#[test]
fn revealing_both_votes_does_not_prevent_absorption() {
    // Two public tags, one test. A legal pair must agree, but a singleton
    // never completes the test. All four singleton labels are distinct.
    let left = [label([1, 0, 0]), label([2, 0, 0])];
    let right = [label([3, 0, 0]), label([4, 0, 0])];
    let labels = [&left[0], &left[1], &right[0], &right[1]];
    assert_eq!(labels.map(|v| v.get(KEYS[0])), [1, 2, 3, 4]);
    let success = left[1].merge(&right[1]);
    assert_eq!(success, right[1]);

    // Separate stations keep completion visible, even on an overlapping replay.
    for vote in [false, true] {
        let count = 1 + u64::from(vote);
        let a = label([count, 0, 0]);
        let b = label([0, count, 0]);
        let yes = |v: &VersionVector| v.get(KEYS[0]) == 2 && v.get(KEYS[1]) == 2;
        assert!(!yes(&a) && !yes(&b));
        let pair = a.merge(&b);
        assert_eq!(yes(&pair), vote);
        assert_eq!(pair.merge(&a), pair);
    }
}

// Each removal challenges one of sixteen facts. Compute the protected
// mask from the actual decoder without assuming that it equals the row.
fn protected_omissions(row: u16) -> u16 {
    let labels: [VersionVector; 16] = std::array::from_fn(|i| {
        let mut label = VersionVector::new();
        if row & (1 << i) != 0 {
            label.observe(i as u32, 1);
        }
        label
    });
    let accepts = |facts: u16| {
        let state = labels
            .iter()
            .enumerate()
            .filter(|(i, _)| facts & (1 << i) != 0)
            .rfold(VersionVector::new(), |acc, (_, label)| label.merge(&acc));
        (0..16).all(|i| row & (1 << i) == 0 || state.get(i) == 1)
    };
    assert!(accepts(u16::MAX));
    (0..16).fold(0, |mask, i| mask | (u16::from(!accepts(!(1 << i))) << i))
}

#[test]
fn every_eight_station_row_is_realizable() {
    for row in (0..=u16::MAX).filter(|row| row.count_ones() == 8) {
        assert_eq!(protected_omissions(row), row, "row {row:04x}");
    }
}

#[test]
fn four_choice_counts_can_hide_a_five_choice_difference() {
    // Choose one fact per pair, plus three common facts. A menu of size
    // four leaves a pair untouched, so toggling that pair reverses parity.
    let rows: [u16; 32] = std::array::from_fn(|word| {
        let row = (0..5).fold(0b111 << 10, |row, pair| {
            row | (1 << (2 * pair + ((word >> pair) & 1)))
        });
        protected_omissions(row)
    });
    let hits = |menu: u16| {
        let mut counts = [0; 2];
        for (word, row) in rows.iter().enumerate() {
            if row & menu == menu {
                counts[(word.count_ones() & 1) as usize] += 1;
            }
        }
        counts
    };
    for menu in (0..=u16::MAX).filter(|menu| menu.count_ones() <= 4) {
        let [even, odd] = hits(menu);
        assert_eq!(even, odd, "menu {menu:04x}");
    }
    assert_eq!(hits(0b01_01_01_01_01), [1, 0]);
}
