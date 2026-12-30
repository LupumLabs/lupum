//! Both halves at once: a sweep acts out the world's faults, which the store survives,
//! and a suite plants bugs, which the sweeps catch.
#![cfg(feature = "alloc")]

use dogfood::Verdict;
use dogfood::inspect::{Fault, Finding, Probe, Suite};
use dogfood::service::{Service, sweep};
use std::mem;
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Bug {
    /// The store promises a value before it is safe.
    EarlyPromise,
    /// The store reads back both copies of a value it had to write again.
    KeepsCopies,
    /// The store gives up at the first lost reply.
    GivesUp,
    /// The disk says that all is safe, and does nothing.
    IdleSync,
}

/// What the store stands on.
trait Disk {
    /// False without a reply: refused, or done all the same.
    fn append(&self, record: (u32, u8)) -> bool;
    fn sync(&self);
    fn read(&self) -> Vec<(u32, u8)>;
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A disk whose world is swept. Its records are safe up to the last sync.
struct Memory {
    world: Mutex<Service>,
    records: Mutex<(Vec<(u32, u8)>, usize)>,
}

impl Memory {
    /// The power may fail, and take what is not safe.
    fn blink(&self) {
        if lock(&self.world).fault(1).is_some() {
            let (records, safe) = &mut *lock(&self.records);
            records.truncate(*safe);
        }
    }
}

impl Disk for Memory {
    fn append(&self, record: (u32, u8)) -> bool {
        let fault = lock(&self.world).fault(2);
        if fault != Some(0) {
            lock(&self.records).0.push(record);
        }
        fault.is_none()
    }
    fn sync(&self) {
        let (records, safe) = &mut *lock(&self.records);
        *safe = records.len();
    }
    fn read(&self) -> Vec<(u32, u8)> {
        lock(&self.records).0.clone()
    }
}

/// The planted variant, which stands wherever a disk does.
struct Planted {
    disk: Arc<Memory>,
    probe: Probe<Bug>,
}

impl Disk for Planted {
    fn append(&self, record: (u32, u8)) -> bool {
        self.disk.append(record)
    }
    fn sync(&self) {
        if !self.probe.is(Bug::IdleSync) {
            self.disk.sync();
        }
    }
    fn read(&self) -> Vec<(u32, u8)> {
        self.disk.read()
    }
}

struct Store {
    disk: Arc<dyn Disk + Send + Sync>,
    probe: Probe<Bug>,
    next: u32,
}

impl Store {
    /// Whether the value is safe.
    fn put(&mut self, value: u8) -> bool {
        self.next += 1;
        for _ in 0..3 {
            if self.disk.append((self.next, value)) {
                if !self.probe.is(Bug::EarlyPromise) {
                    self.disk.sync();
                }
                return true;
            }
            if self.probe.is(Bug::GivesUp) {
                break;
            }
        }
        false
    }

    fn values(&self) -> Vec<u8> {
        let mut records = self.disk.read();
        if !self.probe.is(Bug::KeepsCopies) {
            records.dedup_by_key(|(number, _)| *number);
        }
        records.into_iter().map(|(_, value)| value).collect()
    }
}

/// Puts 1 and 2 under a power that may fail: what was promised, and what is there.
fn work(world: &mut Service, probe: &Probe<Bug>) -> (Vec<u8>, Vec<u8>) {
    let disk = Arc::new(Memory {
        world: Mutex::new(Service::inert()),
        records: Mutex::default(),
    });
    let hook = Arc::clone(&disk);
    let probe = probe.clone();
    let body = move || {
        let planted = Planted {
            disk: Arc::clone(&disk),
            probe: probe.clone(),
        };
        let mut store = Store {
            disk: Arc::new(planted),
            probe,
            next: 0,
        };
        let mut promised = Vec::new();
        for value in [1, 2] {
            if store.put(value) {
                promised.push(value);
            }
            disk.blink();
        }
        (promised, store.values())
    };
    world.lend(|world| mem::swap(world, &mut lock(&hook.world)), body)
}

/// A sweep of the work, up to `depth` faults.
fn swept(depth: u8, is_kept: fn(&[u8], &[u8]) -> bool) -> impl Fn(&Probe<Bug>) -> Verdict {
    move |probe| {
        let body = |world: &mut Service| {
            let (promised, found) = work(world, probe);
            if is_kept(&promised, &found) {
                Ok(())
            } else {
                Err((promised, found))
            }
        };
        sweep(depth, 10_000, body).into()
    }
}

fn suite() -> Suite<'static, Bug> {
    Suite::new()
        .check(
            "what is promised is there",
            swept(3, |promised, found| {
                promised.iter().all(|value| found.contains(value))
            }),
        )
        .check(
            "nothing is there twice",
            swept(3, |_, found| found.is_sorted_by(|a, b| a < b)),
        )
        .check(
            "two lost replies are survived",
            swept(2, |promised, _| promised == [1, 2]),
        )
}

const FAULTS: [Fault<Bug>; 4] = [
    Fault::new(Bug::EarlyPromise, "what is promised is there"),
    Fault::new(Bug::KeepsCopies, "nothing is there twice"),
    Fault::new(Bug::GivesUp, "two lost replies are survived"),
    Fault::new(Bug::IdleSync, "what is promised is there"),
];

#[test]
fn the_store_survives_the_world_and_its_checks_catch_the_bugs() {
    let report = suite().run(&FAULTS);
    assert_eq!(report.verdict(), Verdict::Held, "{report}");
}

/// Too few runs to finish a sweep are no reason to say that a bug escaped, or was caught.
#[test]
fn a_sweep_out_of_runs_decides_nothing() {
    let report = Suite::new()
        .check("short", |probe| {
            sweep(3, 5, |world| {
                let _ = work(world, probe);
                Ok::<_, ()>(())
            })
            .into()
        })
        .run(&FAULTS.map(|fault| Fault::new(*fault.bug(), "short")));
    let mut expected = FAULTS
        .map(|fault| Finding::Undecided(*fault.bug()))
        .to_vec();
    expected.push(Finding::Baseline("short"));
    assert_eq!(report.findings(), expected);
    assert_eq!(report.verdict(), Verdict::Undecided);
}
