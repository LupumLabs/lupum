//! The sweep against a brute-force walk of the whole tree of choices.
#![cfg(feature = "alloc")]

use dogfood::Seed;
use dogfood::service::{Failure, Service, sweep};
use std::collections::BTreeSet;

/// `(ways, way, is_fault)` of each step, steps with one way included.
type Run = Vec<(u32, u32, bool)>;

fn hash(world: u64, run: &Run) -> u64 {
    let step = |x, &(ways, way, is_fault): &(u32, u32, bool)| {
        Seed::new(x ^ u64::from(ways * 64 + way * 2 + u32::from(is_fault))).draw()
    };
    Seed::new(run.iter().fold(world, step)).draw()
}

fn faults(run: &Run) -> usize {
    run.iter().filter(|(_, way, _)| *way > 0).count()
}

/// The next step of a world whose every step, kind and end hangs on all that went before.
fn next(world: u64, run: &Run) -> Option<(u32, bool)> {
    let taken: Run = run.iter().copied().filter(|(_, way, _)| *way > 0).collect();
    let end = hash(world, &taken) % 7;
    let word = hash(!world, run);
    let step = (1 + (word % 4) as u32, word >> 32 & 3 > 0);
    ((run.len() as u64) < end).then_some(step)
}

fn brute(world: u64, depth: usize, run: &mut Run, all: &mut BTreeSet<Run>) {
    let Some((ways, is_fault)) = next(world, run) else {
        assert!(all.insert(run.clone()));
        return;
    };
    for way in 0..if is_fault { ways } else { 1 } {
        run.push((ways, way, is_fault));
        if faults(run) <= depth {
            brute(world, depth, run, all);
        }
        let _ = run.pop();
    }
}

fn act(world: u64, s: &mut Service) -> Run {
    let mut run = Run::new();
    while let Some((ways, is_fault)) = next(world, &run) {
        let way = if is_fault {
            s.fault(ways - 1).map_or(0, |way| way + 1)
        } else {
            s.pick(ways)
        };
        run.push((ways, way, is_fault));
    }
    run
}

#[test]
fn a_sweep_runs_every_set_of_faults_once_a_level_and_small_sets_first() {
    let (mut total, mut deepest) = (0, 0);
    for world in 0..150 {
        let levels: Vec<BTreeSet<Run>> = (0..=6)
            .map(|depth| {
                let mut all = BTreeSet::new();
                brute(world, depth, &mut Run::new(), &mut all);
                all
            })
            .collect();
        for depth in 0..=5usize {
            let mut seen = Vec::new();
            let result = sweep(depth as u8, u64::MAX, |s| {
                seen.push(act(world, s));
                Ok::<_, ()>(())
            });
            total += seen.len();
            let mut rest = seen.as_slice();
            for size in 0..=depth {
                // All sets of `size` and, to find the way, each smaller one: once.
                let (level, after) = rest.split_at(levels[size].len());
                let set: BTreeSet<Run> = level.iter().cloned().collect();
                assert_eq!((set.len(), &set), (level.len(), &levels[size]));
                rest = after;
                // Where there is no set of `size` there is no larger one.
                if size > 0 && levels[size].len() == levels[size - 1].len() {
                    break;
                }
                deepest = deepest.max(size);
            }
            assert!(rest.is_empty(), "world {world}, depth {depth}");
            match result {
                Ok(survey) => {
                    assert_eq!(survey.runs(), seen.len() as u64);
                    assert_eq!(
                        survey.faults(),
                        seen.iter().map(|run| faults(run) as u64).sum()
                    );
                    let steps = |run: &Run| run.iter().filter(|(ways, ..)| *ways > 1).count();
                    assert_eq!(
                        survey.steps() as usize,
                        seen.iter().map(steps).max().unwrap()
                    );
                }
                Err(failure) => {
                    assert!(matches!(failure, Failure::Vacuous));
                    assert!(seen.iter().all(|run| faults(run) == 0));
                }
            }
        }
    }
    assert!(
        total > 10_000 && deepest == 5,
        "{total} runs, {deepest} deep"
    );
}

/// Any set of runs may break: the first break has the fewest faults of all.
#[test]
fn the_first_break_of_a_sweep_has_the_fewest_faults() {
    let mut sizes = [0; 6];
    for world in 0..400 {
        let mut all = BTreeSet::new();
        brute(world, 5, &mut Run::new(), &mut all);
        let is_bad = |run: &Run| hash(world ^ 0xBAD, run).is_multiple_of(24);
        let least = all.iter().filter(|run| is_bad(run)).map(faults).min();
        let result = sweep(5, u64::MAX, |s| {
            let run = act(world, s);
            if is_bad(&run) { Err(run) } else { Ok(()) }
        });
        match (result, least) {
            (Err(Failure::Broke { ticket, error }), Some(least)) => {
                assert_eq!((ticket.marks().len(), faults(&error)), (least, least));
                sizes[least] += 1;
            }
            (Ok(_) | Err(Failure::Vacuous), None) => {}
            (result, least) => panic!("world {world}: {result:?}, not {least:?}"),
        }
    }
    assert!(sizes[..4].iter().all(|n| *n > 0), "{sizes:?}");
}

/// Every budget short of the whole is `Unfinished`, and never a pass.
#[test]
fn a_sweep_out_of_runs_is_unfinished() {
    let body = |s: &mut Service| {
        for _ in 0..4 {
            let _ = s.fault(2);
        }
        Ok::<_, ()>(())
    };
    let whole = sweep(2, u64::MAX, body).unwrap();
    // The clean world; it again and 8 single faults; all 9 again and 24 pairs.
    assert_eq!((whole.runs(), whole.faults()), (1 + 9 + 33, 8 + 8 + 48));
    for runs in 0..whole.runs() {
        assert!(matches!(sweep(2, runs, body), Err(Failure::Unfinished)));
    }
    assert_eq!(sweep(2, whole.runs(), body).unwrap(), whole);
}
