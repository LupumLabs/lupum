//! Fifty crates under hostile input, and every table at its limit.

#![cfg(feature = "serde")]

use std::collections::BTreeSet;

use serde::de::DeserializeOwned;
use wolves::{PrincipalId, security::Severity};
use wolves_stack::{
    assessment::{Assessment, GatePolicy, MAX_FINDINGS, MAX_WAIVERS},
    date::{CalendarDate, DateWindow},
    stack::{
        ExceptionEntry, ExceptionSubject, LicenseClass, MAX_BRIEF_BYTES, MAX_DEPENDENCIES,
        MAX_EXCEPTIONS, MAX_OWNERS, MAX_PACKAGES, PackageEntry, PackageName, StackFinding,
        StackLedger, render_brief,
    },
};

const CRATES: usize = 50;

fn principal(name: impl AsRef<str>) -> PrincipalId {
    PrincipalId::new(name).unwrap()
}

fn package(name: impl AsRef<str>) -> PackageName {
    PackageName::new(name).unwrap()
}

fn day(day: u8) -> CalendarDate {
    CalendarDate::new(2026, 6, day).unwrap()
}

/// Numbers that look random and are the same in every run.
struct Numbers(u64);

impl Numbers {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1);
        (self.0 >> 33) as usize % limit
    }
}

/// A workspace whose first ten crates are permissive and whose last twenty are under a network
/// copyleft. Each crate builds on some of those before it.
#[derive(Clone)]
struct Workspace(Vec<(LicenseClass, BTreeSet<usize>)>);

impl Workspace {
    fn new() -> Self {
        let mut numbers = Numbers(1);
        let crates = (0..CRATES).map(|index| {
            let license = match index {
                0..10 => LicenseClass::Permissive,
                10..20 => LicenseClass::WeakCopyleft,
                20..30 => LicenseClass::StrongCopyleft,
                _ => LicenseClass::NetworkCopyleft,
            };
            let below = (0..index.min(4)).map(|_| numbers.below(index));
            (license, below.collect())
        });
        Self(crates.collect())
    }

    fn name(index: usize) -> PackageName {
        package(format!("crate-{index:02}"))
    }

    fn ledger(&self, exceptions: impl IntoIterator<Item = ExceptionEntry>) -> StackLedger {
        let entries = self.0.iter().enumerate().map(|(index, (license, below))| {
            let below = below.iter().copied().map(Self::name);
            PackageEntry::new(Self::name(index), *license, below).unwrap()
        });
        StackLedger::new(entries, [], exceptions).unwrap()
    }

    /// Everything that `from` builds on, directly or not.
    fn reach(&self, from: usize) -> BTreeSet<usize> {
        let mut seen = BTreeSet::new();
        let mut next = vec![from];
        while let Some(index) = next.pop() {
            next.extend(self.0[index].1.iter().filter(|&&below| seen.insert(below)));
        }
        seen
    }
}

#[test]
fn one_bad_crate_among_fifty_is_found_wherever_it_is() {
    let gate = GatePolicy::tolerating(Severity::Low);
    let passes = |ledger: &StackLedger, on| gate.evaluate(&ledger.assess(on), on).passes();
    let workspace = Workspace::new();
    assert_eq!(workspace.ledger([]).audit(day(1)), []);
    assert!(passes(&workspace.ledger([]), day(1)));

    for index in 0..CRATES {
        let mut unknown = workspace.clone();
        unknown.0[index].0 = LicenseClass::Unknown;
        let ledger = unknown.ledger([]);
        let [StackFinding::UnknownLicense { package, .. }] = &ledger.audit(day(1))[..] else {
            panic!("{index}");
        };
        assert_eq!(package, &Workspace::name(index));
        assert!(!passes(&ledger, day(1)));

        let mut closed = workspace.clone();
        closed.0[index].0 = LicenseClass::Proprietary;
        let edges = |(from, (license, below)): (usize, &(LicenseClass, BTreeSet<usize>))| {
            let bad = below
                .iter()
                .filter(|&&to| !license.may_depend_on(closed.0[to].0));
            let named = bad.map(|&to| (Workspace::name(from), Workspace::name(to)));
            named.collect::<Vec<_>>()
        };
        let expected: Vec<_> = closed.0.iter().enumerate().flat_map(edges).collect();
        let found = closed.ledger([]).audit(day(1));
        let named = found.iter().map(|finding| match finding {
            StackFinding::IncompatibleLicense {
                dependent,
                dependency,
                ..
            } => (dependent.clone(), dependency.clone()),
            other => panic!("{other}"),
        });
        assert_eq!(named.collect::<Vec<_>>(), expected);

        // An exception for each edge clears the ledger on its day, and not on the next.
        let window = DateWindow::new(day(1), day(1)).unwrap();
        let excuses = expected.into_iter().map(|(dependent, dependency)| {
            let subject = ExceptionSubject::License {
                dependent,
                dependency,
            };
            ExceptionEntry::new(subject, window, principal("will"))
        });
        let excused = closed.ledger(excuses);
        assert!(passes(&excused, day(1)));
        assert_eq!(excused.audit(day(2)), found);

        // Every crate that reaches this one closes a cycle when this one builds on it.
        for above in (0..CRATES).filter(|&above| workspace.reach(above).contains(&index)) {
            let mut cyclic = workspace.clone();
            cyclic.0[index].1.insert(above);
            let mut ring = cyclic.reach(index);
            ring.retain(|&other| cyclic.reach(other).contains(&index));
            let ledger = cyclic.ledger([]);
            let found = ledger.audit(day(1));
            let mut cycles = found.iter().filter_map(|finding| match finding {
                StackFinding::DependencyCycle { least, members, .. } => Some((least, *members)),
                _ => None,
            });
            let least = Workspace::name(*ring.first().unwrap());
            assert_eq!(cycles.next(), Some((&least, ring.len())));
            assert_eq!(cycles.next(), None);
            assert!(!passes(&ledger, day(1)));
            assert!(render_brief(&ledger, day(1)).len() <= MAX_BRIEF_BYTES);
        }
    }
}

/// Checks that a list of `most` elements is read between `before` and `after`, and that a longer one
/// is refused at its limit, before the syntax error behind it.
fn stops_after<T: DeserializeOwned>(
    most: usize,
    before: &str,
    element: impl Fn(usize) -> String,
    after: &str,
) {
    let list = |count| (0..count).map(&element).collect::<Vec<_>>().join(",");
    let full = format!("{before}{}{after}", list(most));
    if let Err(error) = serde_json::from_str::<T>(&full) {
        panic!("{before} {error}");
    }
    let endless = format!("{before}{},!", list(most + 1));
    let error = serde_json::from_str::<T>(&endless).err().unwrap();
    assert!(error.is_data(), "{before} {error}");
}

#[test]
fn every_list_stops_at_its_limit() {
    let name = |index| format!(r#""n{index}""#);
    let same = |json: &str| {
        let json = json.to_owned();
        move |_| json.clone()
    };

    let finding = same(r#"{"rule":"r","severity":"low","location":null}"#);
    let assessment = r#"{"completion":"complete","findings":["#;
    stops_after::<Assessment>(MAX_FINDINGS, assessment, finding, "]}");
    let signed = r#""window":{"first":"2026-06-01","last":"2026-06-30"},"approver":"will""#;
    let waiver = format!(r#"{{"rule":"r","scope":"/","max_severity":"high",{signed}}}"#);
    let gate = r#"{"tolerated":null,"waivable":"high","waivers":["#;
    stops_after::<GatePolicy>(MAX_WAIVERS, gate, same(&waiver), "]}");

    let package =
        |index| format!(r#"{{"name":"n{index}","license":"permissive","dependencies":[]}}"#);
    let packages = r#"{"ownership":[],"exceptions":[],"packages":["#;
    stops_after::<StackLedger>(MAX_PACKAGES, packages, package, "]}");
    let owner = |index| format!(r#"{{"domain":"d{index}","owner":"n"}}"#);
    let owners = r#"{"packages":[],"exceptions":[],"ownership":["#;
    stops_after::<StackLedger>(MAX_OWNERS, owners, owner, "]}");
    let edge = r#"{"license":{"dependent":"a","dependency":"b"}}"#;
    let exception = format!(r#"{{"subject":{edge},{signed}}}"#);
    let exceptions = r#"{"packages":[],"ownership":[],"exceptions":["#;
    stops_after::<StackLedger>(MAX_EXCEPTIONS, exceptions, same(&exception), "]}");

    // The packages of a ledger share one limit on what they depend on.
    let crowded = |index| {
        let below: Vec<_> = (0..MAX_DEPENDENCIES / 32).map(name).collect();
        let below = below.join(",");
        format!(r#"{{"name":"n{index}","license":"permissive","dependencies":[{below}]}}"#)
    };
    stops_after::<StackLedger>(32, packages, crowded, "]}");
}
