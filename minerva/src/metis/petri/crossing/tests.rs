extern crate alloc;
extern crate std;

use alloc::vec;
use alloc::vec::Vec;
use proptest::prelude::*;

use crate::metis::{
    CROSSING_MAX_GUARDS, CrossingBracket, CrossingError as Refused, CrossingFlow, CrossingOutcome,
    CrossingSearch,
};

type Outcome<F> = Result<CrossingOutcome<F>, Refused<<F as CrossingFlow>::Error>>;

/// Integer readings, one row per guard, with a log of the read ticks.
#[derive(Clone)]
struct Table {
    rows: Vec<Vec<i64>>,
    log: Vec<u64>,
}

impl Table {
    fn new(rows: Vec<Vec<i64>>) -> Self {
        Self {
            rows,
            log: Vec::new(),
        }
    }

    fn column(&self, tick: u64) -> Vec<i64> {
        let tick = usize::try_from(tick).unwrap();
        self.rows.iter().map(|row| row[tick]).collect()
    }
}

impl CrossingFlow for Table {
    type Value = i64;
    type Error = u64;

    fn read(&mut self, tick: u64, readings: &mut [i64]) -> Result<(), u64> {
        self.log.push(tick);
        let index = usize::try_from(tick).map_err(|_| tick)?;
        for (reading, row) in readings.iter_mut().zip(&self.rows) {
            *reading = *row.get(index).ok_or(tick)?;
        }
        Ok(())
    }
}

/// One guard that reads `1` before tick `at` and `0` from it on.
struct Step {
    at: u64,
}

impl CrossingFlow for Step {
    type Value = u8;
    type Error = core::convert::Infallible;

    fn read(&mut self, tick: u64, readings: &mut [u8]) -> Result<(), Self::Error> {
        readings[0] = u8::from(tick < self.at);
        Ok(())
    }
}

/// One guard with binary64 readings, indexed by tick.
struct Floats(Vec<f64>);

impl CrossingFlow for Floats {
    type Value = f64;
    type Error = core::convert::Infallible;

    fn read(&mut self, tick: u64, readings: &mut [f64]) -> Result<(), Self::Error> {
        readings[0] = self.0[usize::try_from(tick).unwrap()];
        Ok(())
    }
}

fn found<F: CrossingFlow>(outcome: Outcome<F>) -> CrossingSearch<F>
where
    F::Error: core::fmt::Debug,
{
    match outcome {
        Ok(CrossingOutcome::Found(search)) => search,
        Ok(CrossingOutcome::Clear(_)) => panic!("expected a bracket, found clearance"),
        Err(error) => panic!("expected a bracket, found {error:?}"),
    }
}

fn refused<F: CrossingFlow>(outcome: Outcome<F>) -> Refused<F::Error> {
    match outcome {
        Err(error) => error,
        Ok(_) => panic!("expected a refusal"),
    }
}

fn table(rows: &[&[i64]], thresholds: &[i64], source: u64, horizon: u64) -> Outcome<Table> {
    let rows = rows.iter().map(|row| row.to_vec()).collect();
    CrossingSearch::locate(Table::new(rows), thresholds, source, horizon)
}

const fn rise(guard: usize, from: u64, to: u64) -> Refused<u64> {
    Refused::Increasing { guard, from, to }
}

fn contact(readings: &[i64], thresholds: &[i64]) -> u64 {
    (0..readings.len())
        .filter(|&guard| readings[guard] <= thresholds[guard])
        .fold(0, |mask, guard| mask | 1 << guard)
}

fn first(row: &[i64], threshold: i64) -> Option<u64> {
    row.iter()
        .position(|&value| value <= threshold)
        .map(|tick| u64::try_from(tick).unwrap())
}

/// The bracket's recorded readings are the table's, with the invariant intact.
fn checked(
    bracket: &CrossingBracket<i64>,
    table: &Table,
    thresholds: &[i64],
) -> Result<(), TestCaseError> {
    prop_assert!(bracket.lo() < bracket.hi());
    prop_assert_eq!(bracket.lower().to_vec(), table.column(bracket.lo()));
    prop_assert_eq!(bracket.upper().to_vec(), table.column(bracket.hi()));
    prop_assert_eq!(contact(bracket.lower(), thresholds), 0);
    prop_assert_eq!(bracket.crossed(), contact(bracket.upper(), thresholds));
    prop_assert_ne!(bracket.crossed(), 0);
    prop_assert_eq!(bracket.reads(), u64::try_from(table.log.len()).unwrap());
    Ok(())
}

/// Rows start at `start` and fall by each drop in turn.
fn antitone(guards: &[(i64, Vec<i64>, i64)], ticks: usize) -> (Vec<Vec<i64>>, Vec<i64>) {
    let rows = guards
        .iter()
        .map(|(start, drops, _)| {
            let mut row = vec![*start];
            for drop in &drops[..ticks - 1] {
                row.push(row[row.len() - 1] - drop);
            }
            row
        })
        .collect();
    (rows, guards.iter().map(|guard| guard.2).collect())
}

#[test]
fn an_observed_increase_is_refused_and_the_bracket_is_kept() {
    let row: &[i64] = &[5, 4, 6, 3, 2, 1, -3, -1, -2];
    let mut search = found(table(&[row], &[0], 0, 8));
    search.split(4).unwrap();
    let before = search.bracket().clone();
    assert_eq!(search.split(2), Err(Refused::Order));
    assert_eq!(search.split(8), Err(Refused::Order));
    assert_eq!(search.bracket(), &before);
    assert_eq!(search.split(6), Err(rise(0, 6, 8)));
    assert_eq!(search.bracket().reads(), before.reads() + 1);
    assert_eq!((search.bracket().lo(), search.bracket().hi()), (4, 8));
    assert_eq!(search.bracket().lower(), before.lower());
    assert_eq!(search.bracket().upper(), before.upper());

    let mut again = found(table(&[row], &[0], 0, 8));
    assert_eq!(again.split(2), Err(rise(0, 0, 2)));
    assert_eq!((again.bracket().lo(), again.bracket().reads()), (0, 3));

    assert_eq!(refused(table(&[&[1, 0, 2]], &[-1], 0, 2)), rise(0, 0, 2));
}

#[test]
fn incomparable_readings_are_refused() {
    let nan = f64::NAN;
    let source = refused(CrossingSearch::locate(Floats(vec![nan, 0.0]), &[0.5], 0, 1));
    assert_eq!(source, Refused::Incomparable { guard: 0, tick: 0 });
    let horizon = refused(CrossingSearch::locate(Floats(vec![1.0, nan]), &[0.5], 0, 1));
    assert_eq!(horizon, Refused::Incomparable { guard: 0, tick: 1 });
    let threshold = refused(CrossingSearch::locate(Floats(vec![1.0, 0.0]), &[nan], 0, 1));
    assert_eq!(threshold, Refused::Incomparable { guard: 0, tick: 0 });

    let flow = Floats(vec![1.0, 0.8, nan, 0.0]);
    let mut search = found(CrossingSearch::locate(flow, &[0.5], 0, 3));
    let refusal = Refused::Incomparable { guard: 0, tick: 2 };
    assert_eq!(search.bisect(64), Err(refusal));
    assert_eq!(search.split(2), Err(refusal));
    let bracket = search.bracket();
    assert_eq!((bracket.lo(), bracket.hi(), bracket.reads()), (1, 3, 5));
    assert!(bracket.lower()[0] > 0.5 && bracket.upper()[0] <= 0.5);
}

#[test]
fn contact_at_the_source_is_refused() {
    let one = refused(table(&[&[3, 2], &[0, -1]], &[0, 0], 0, 1));
    assert_eq!(one, Refused::Crossed { guard: 1 });
    let both = refused(table(&[&[0, -1], &[0, -1]], &[0, 0], 0, 1));
    assert_eq!(both, Refused::Crossed { guard: 0 });
}

#[test]
fn family_size_ticks_and_flow_failures_are_refused() {
    let one = |thresholds: &[i64], source, horizon| {
        refused(table(&[&[1, 0]], thresholds, source, horizon))
    };
    let wide = [0; CROSSING_MAX_GUARDS + 1];
    assert_eq!(one(&[], 0, 1), Refused::Guards);
    assert_eq!(one(&wide, 0, 1), Refused::Guards);
    assert_eq!(one(&[0], 1, 1), Refused::Order);
    assert_eq!(one(&[0], 1, 0), Refused::Order);
    assert_eq!(one(&[0], 0, 2), Refused::Flow(2));

    let row: &[i64] = &[1, 0];
    let widest = found(table(&[row; CROSSING_MAX_GUARDS], &wide[1..], 0, 1));
    let bracket = widest.bracket();
    assert_eq!(
        (bracket.crossed(), bracket.least(), bracket.sole()),
        (u64::MAX, 0, None)
    );
}

#[test]
fn bisection_uses_the_logarithm_of_the_width() {
    for k in 0..=62 {
        let width = 1_u64 << k;
        let mut search = found(CrossingSearch::locate(Step { at: width }, &[0], 0, width));
        assert_eq!(search.bisect(64), Ok(k));
        let (_, bracket) = search.finish();
        assert_eq!(
            (bracket.lo(), bracket.hi(), bracket.reads()),
            (width - 1, width, 2 + u64::from(k))
        );
    }
    let at = (1 << 63) + 12_345;
    let mut search = found(CrossingSearch::locate(Step { at }, &[0], 0, u64::MAX));
    let splits = search.bisect(64).unwrap();
    assert!(search.bracket().is_tight() && (63..=64).contains(&splits));
    assert_eq!((search.bracket().lo(), search.bracket().hi()), (at - 1, at));

    let mut top = found(CrossingSearch::locate(
        Step { at: u64::MAX },
        &[0],
        u64::MAX - 1,
        u64::MAX,
    ));
    assert_eq!(top.bisect(64), Ok(0));
    let mut short = found(CrossingSearch::locate(Step { at: 1000 }, &[0], 0, 1024));
    assert_eq!(short.bisect(3), Ok(3));
    assert!(!short.bracket().is_tight());
    assert!(matches!(
        CrossingSearch::locate(Step { at: 11 }, &[0], 0, 10),
        Ok(CrossingOutcome::Clear(clear)) if clear.upper() == [1] && clear.reads() == 2
    ));
}

#[test]
fn the_least_index_is_a_priority_and_a_sole_contact_is_a_finding() {
    // Guard 0 reaches contact at tick 9, guard 1 at tick 6.
    let (late, early): (Vec<i64>, Vec<i64>) = (0..=10).map(|tick| (9 - tick, 6 - tick)).unzip();
    let rows: &[&[i64]] = &[&late, &early];
    let coarse = found(table(rows, &[0, 0], 5, 10));
    let mask = |b: &CrossingBracket<i64>| (b.hi(), b.crossed(), b.least(), b.sole());
    assert_eq!(mask(coarse.bracket()), (10, 0b11, 0, None));

    let mut fine = found(table(rows, &[0, 0], 0, 10));
    assert_eq!(fine.bisect(64), Ok(3));
    assert_eq!(mask(fine.bracket()), (6, 0b10, 1, Some(1)));

    let mut tie = found(table(&[&[2, 1, 0, -1], &[1, 1, 0, 0]], &[0, 0], 0, 3));
    assert_eq!(tie.bisect(64), Ok(2));
    assert_eq!(mask(tie.bracket()), (2, 0b11, 0, None));
}

proptest! {
    #[test]
    fn antitone_tables_bisect_to_the_first_contact(
        guards in prop::collection::vec(
            (-2..10_i64, prop::collection::vec(0..3_i64, 39), 0..3_i64),
            1..4,
        ),
        ticks in 2..40_usize,
    ) {
        let (rows, thresholds) = antitone(&guards, ticks);
        let horizon = u64::try_from(ticks - 1).unwrap();
        let truth: Vec<_> = rows.iter().zip(&thresholds).map(|(row, &at)| first(row, at)).collect();
        let family = truth.iter().flatten().min().copied();
        let outcome = CrossingSearch::locate(Table::new(rows.clone()), &thresholds, 0, horizon);
        let mut search = match outcome {
            Err(error) => {
                let guard = truth.iter().position(|&tick| tick == Some(0));
                prop_assert_eq!(Some(error), guard.map(|guard| Refused::Crossed { guard }));
                return Ok(());
            }
            Ok(CrossingOutcome::Clear(clear)) => {
                prop_assert_eq!(family, None);
                prop_assert_eq!((clear.source(), clear.horizon(), clear.reads()), (0, horizon, 2));
                prop_assert_eq!(clear.upper().to_vec(), Table::new(rows).column(horizon));
                return Ok(());
            }
            Ok(CrossingOutcome::Found(search)) => search,
        };
        let mut twin = found(CrossingSearch::locate(Table::new(rows), &thresholds, 0, horizon));
        let bound = (horizon - 1).bit_width();
        let mut splits = 0;
        while !search.bracket().is_tight() {
            let (lo, hi) = (search.bracket().lo(), search.bracket().hi());
            search.split(lo + (hi - lo) / 2).unwrap();
            splits += 1;
            let (flow, bracket) = (&search.flow, search.bracket());
            checked(bracket, flow, &thresholds)?;
        }
        prop_assert!(splits <= bound);
        prop_assert_eq!(twin.bisect(64), Ok(splits));
        prop_assert_eq!(twin.bracket(), search.bracket());
        let (flow, bracket) = search.finish();
        checked(&bracket, &flow, &thresholds)?;
        prop_assert_eq!(Some(bracket.hi()), family);
        let expected = (0..truth.len())
            .filter(|&guard| truth[guard] == family)
            .fold(0, |mask, guard| mask | 1 << guard);
        prop_assert_eq!(bracket.crossed(), expected);
        prop_assert_eq!(bracket.least(), usize::try_from(expected.trailing_zeros()).unwrap());
        if let Some(sole) = bracket.sole() {
            prop_assert_eq!(truth[sole], family);
            prop_assert_eq!(expected.count_ones(), 1);
        }
        let mut read = flow.log.clone();
        read.sort_unstable();
        read.dedup();
        prop_assert_eq!(read.len(), flow.log.len());
    }

    #[test]
    fn every_read_increase_is_refused(
        rows in prop::collection::vec(prop::collection::vec(-3..4_i64, 24), 1..3),
        thresholds in prop::collection::vec(-1..2_i64, 2),
        ticks in 2..24_usize,
    ) {
        let rows: Vec<Vec<i64>> = rows.iter().map(|row| row[..ticks].to_vec()).collect();
        let thresholds = &thresholds[..rows.len()];
        let horizon = u64::try_from(ticks - 1).unwrap();
        let increase = |refusal: Refused<u64>| match refusal {
            Refused::Increasing { guard, from, to } => {
                let (from, to) = (usize::try_from(from).unwrap(), usize::try_from(to).unwrap());
                from < to && rows[guard][to] > rows[guard][from]
            }
            _ => false,
        };
        let mut search = match CrossingSearch::locate(Table::new(rows.clone()), thresholds, 0, horizon) {
            Err(Refused::Crossed { guard }) => {
                prop_assert_eq!(Some(guard), (0..rows.len()).position(|g| rows[g][0] <= thresholds[g]));
                return Ok(());
            }
            Err(refusal) => {
                prop_assert!(increase(refusal));
                return Ok(());
            }
            Ok(CrossingOutcome::Clear(clear)) => {
                prop_assert_eq!(contact(clear.upper(), thresholds), 0);
                return Ok(());
            }
            Ok(CrossingOutcome::Found(search)) => search,
        };
        let mut refusal = None;
        while refusal.is_none() && !search.bracket().is_tight() {
            let before = search.bracket().clone();
            refusal = search.split(before.lo() + (before.hi() - before.lo()) / 2).err();
            if let Some(refusal) = refusal {
                prop_assert!(increase(refusal));
                let after = search.bracket();
                prop_assert_eq!((after.lo(), after.hi(), after.crossed()), (before.lo(), before.hi(), before.crossed()));
                prop_assert_eq!((after.lower(), after.upper()), (before.lower(), before.upper()));
                prop_assert_eq!(after.reads(), before.reads() + 1);
            }
        }
        if refusal.is_none() {
            let (flow, bracket) = search.finish();
            checked(&bracket, &flow, thresholds)?;
            let mut read = flow.log.clone();
            read.sort_unstable();
            for guard in 0..rows.len() {
                let column: Vec<_> = read.iter().map(|&tick| flow.column(tick)[guard]).collect();
                prop_assert!(column.windows(2).all(|pair| pair[0] >= pair[1]));
            }
        }
    }
}
