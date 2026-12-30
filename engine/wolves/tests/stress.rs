//! Fifty agents under hostile input, and every table at its limit.

#![cfg(feature = "serde")]

use serde::de::DeserializeOwned;
use wolves::{
    lineage::{
        Clearance, Integrity, Lineage, MAX_LINEAGE_SOURCES, MAX_REGISTRY_SOURCES, Reach,
        SourceName, Sources, Trail,
    },
    policy::{Capability, CapabilitySet, DataClassification, PolicyGrant, PrincipalId},
    relay::{Bounds, MAX_BOUNDS_SOURCES, MAX_RELAY_BYTES, Relay, RelayClaim},
    scope::{
        LeaseError, LeaseTable, MAX_LEASE_SCOPES, MAX_LEASES, MAX_SCOPE_PATH_BYTES,
        MAX_SCOPE_SEGMENT_BYTES, PathScope, ScopePath, ScopeSet, WriteLease,
    },
};

const CRATES: usize = 50;

fn principal(name: impl AsRef<str>) -> PrincipalId {
    PrincipalId::new(name).unwrap()
}

fn scopes(raw: impl IntoIterator<Item = String>) -> ScopeSet {
    ScopeSet::new(raw.into_iter().map(|raw| PathScope::parse(raw).unwrap())).unwrap()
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

#[test]
fn fifty_agents_never_hold_the_same_place() {
    let mut numbers = Numbers(2);
    let agent = |index: usize| principal(format!("agent-{index:02}"));
    // Two crates share the start of their name, and case and depth vary.
    let place = |numbers: &mut Numbers| {
        let name = format!("crates/c{}", numbers.below(CRATES + CRATES / 2));
        match numbers.below(6) {
            0 => name.to_uppercase(),
            1 => format!("{name}/src"),
            2 => format!("{name}/SRC/lib.rs"),
            3 => format!("{name}/src/lib.rs"),
            4 => format!("{name}-tests"),
            _ => name,
        }
    };
    let mut table = LeaseTable::new();
    let (mut granted, mut refused) = (0, 0);
    for step in 0..5_000 {
        let who = agent(numbers.below(CRATES));
        if numbers.below(4) == 0 {
            table.release(&who);
        } else {
            let count = 1 + numbers.below(3);
            let wanted = scopes((0..count).map(|_| place(&mut numbers)));
            let free = table
                .iter()
                .all(|(holder, held)| *holder == who || !held.overlaps(&wanted));
            let outcome = table.grant(WriteLease::new(who, wanted));
            assert_eq!(outcome.is_ok(), free);
            *(if free { &mut granted } else { &mut refused }) += 1;
        }
        if step % 100 == 0 {
            let path = ScopePath::new(place(&mut numbers)).unwrap();
            let writers = (0..CRATES).filter(|&index| table.permits(&agent(index), &path));
            assert!(writers.count() <= 1);
            let json = serde_json::to_string(&table).unwrap();
            assert_eq!(serde_json::from_str::<LeaseTable>(&json).unwrap(), table);
        }
    }
    assert!(granted > 1_000 && refused > 1_000, "{granted} {refused}");
}

#[test]
fn a_full_table_of_the_longest_paths_still_decides() {
    // No two of these differ before their last bytes. Comparing every pair of them takes minutes.
    let long = "s".repeat(MAX_SCOPE_SEGMENT_BYTES);
    let start = [&long[..], &long, &long, &long].join("/");
    let crowded = |holder: usize| {
        scopes((0..MAX_LEASE_SCOPES).map(|index| {
            let tail = format!("/{holder:0>3}{index:0>3}");
            let path = format!("{}{tail}", &start[..MAX_SCOPE_PATH_BYTES - tail.len()]);
            assert_eq!(path.len(), MAX_SCOPE_PATH_BYTES);
            path
        }))
    };
    let name = |holder: usize| principal(format!("{holder:0>128}"));
    let leases = (0..MAX_LEASES).map(|holder| WriteLease::new(name(holder), crowded(holder)));
    let json = serde_json::to_string(&leases.collect::<Vec<_>>()).unwrap();
    let mut table: LeaseTable = serde_json::from_str(&json).unwrap();
    let last = name(MAX_LEASES - 1);
    let again = table.release(&last).unwrap();
    assert_eq!(table.grant(again), Ok(None));
    let taken = crowded(MAX_LEASES - 1).as_slice()[MAX_LEASE_SCOPES - 1].to_string();
    let refused = table.grant(WriteLease::new(
        principal("late"),
        scopes([taken.to_uppercase()]),
    ));
    let LeaseError::Conflict(conflict) = refused.unwrap_err() else {
        panic!("the table is full, but the conflict comes first");
    };
    assert_eq!(conflict.holder(), &last);
    assert_eq!(conflict.held().to_string(), taken);
}

fn bounds(who: &str, barred: Sources, floor: Lineage) -> Bounds {
    let mut grant = PolicyGrant::deny_all(principal(who));
    grant.capabilities = CapabilitySet::from_atom(Capability::StorageWrite);
    let clearance = Clearance::new(
        DataClassification::Internal,
        Integrity::Untrusted,
        barred,
        Reach::External,
    );
    Bounds::new(grant, scopes(["crates".to_owned()]), clearance, floor).unwrap()
}

/// Passes a relay through fifty hosts, of which each reads from `inboxes` that no other host has heard of. Returns
/// what the last one holds, and what all of them have read.
fn through_fifty_hosts(inboxes: usize) -> (Bounds, Lineage) {
    let mail = |host: usize| {
        let name = |index| SourceName::new(format!("inbox-{host:02}-{index}")).unwrap();
        let sources = Sources::new((0..inboxes).map(name)).unwrap();
        Lineage::new(DataClassification::Internal, Integrity::Untrusted, sources)
    };
    let barred = mail(1).sources().clone();
    let mut held = Relay::root(bounds("host-00", barred, Lineage::PRISTINE));
    let mut read = Lineage::PRISTINE;
    for host in 0..CRATES {
        let mut trail = held.start_trail();
        trail.raise(&mail(host));
        read = read.join(&mail(host));

        let next = format!("host-{:02}", host + 1);
        let request = bounds(&next, Sources::EMPTY, Lineage::PRISTINE);
        let relay = held.delegate(&trail, &request).unwrap();
        let sent = serde_json::to_string(&relay.claim()).unwrap();
        assert!(sent.len() <= MAX_RELAY_BYTES);
        let claim: RelayClaim = serde_json::from_str(&sent).unwrap();
        // The next host holds the same parent, and has not seen the trail.
        held = claim.admit(&held, &held.start_trail()).unwrap();
        assert_eq!(held, relay, "{host}");
        assert!(read.flows_to(held.bounds().floor()), "{host}");
        let is_exact = (host + 1) * inboxes <= MAX_BOUNDS_SOURCES;
        assert_eq!(&read == held.bounds().floor(), is_exact, "{host}");
    }
    (held.bounds().clone(), read)
}

#[test]
fn a_relay_through_fifty_hosts_forgets_no_source() {
    let barred = |inboxes: usize| {
        let name = |index| SourceName::new(format!("inbox-01-{index}")).unwrap();
        Sources::new((0..inboxes).map(name)).unwrap()
    };
    let (held, read) = through_fifty_hosts(2);
    assert_eq!(held.floor(), &read);
    assert_eq!(read.sources().names().unwrap().len(), 2 * CRATES);
    assert_eq!(held.clearance().barred_sources(), &barred(2));

    // More than bounds can name become every source, and what is barred stays as it was said.
    let (held, _) = through_fifty_hosts(3);
    assert_eq!(held.floor().sources(), &Sources::ALL);
    assert_eq!(held.clearance().barred_sources(), &barred(3));
}

#[test]
fn a_trail_that_reads_from_fifty_registries_rises_and_stays_bounded() {
    let sources = |registry: usize, count: usize| {
        let name = |index| SourceName::new(format!("r{registry}.s{index}")).unwrap();
        Sources::new((0..count).map(name)).unwrap()
    };
    // Bars one name of a registry that the trail reaches late, and one that it never reads.
    let sink = |registry| {
        let (level, trust) = (DataClassification::Internal, Integrity::Untrusted);
        Clearance::new(level, trust, sources(registry, 1), Reach::External)
    };
    let mut trail = Trail::new(Lineage::PRISTINE);
    for registry in 0..CRATES {
        let more = sources(registry, MAX_REGISTRY_SOURCES);
        let more = Lineage::new(DataClassification::Internal, Integrity::Untrusted, more);
        let before = trail.raise(&more);
        assert!(more.flows_to(trail.current()));

        let read = (registry + 1) * MAX_REGISTRY_SOURCES;
        let fits = read <= MAX_LINEAGE_SOURCES;
        // It rises to every source once, and then no more.
        let was_top = read - MAX_REGISTRY_SOURCES > MAX_LINEAGE_SOURCES;
        assert_eq!(before.is_none(), was_top);
        let names = trail.current().sources().names();
        assert_eq!(names.map(<[_]>::len), fits.then_some(read));
        // As long as the names are known, a sink that bars others is open.
        assert_eq!(sink(CRATES).admit(trail.current()).is_ok(), fits);
        let reached = registry >= 2;
        assert_eq!(sink(2).admit(trail.current()).is_err(), reached || !fits);
    }
    let every = r#"{"confidentiality":"internal","integrity":"untrusted","sources":null}"#;
    assert_eq!(serde_json::to_string(trail.current()).unwrap(), every);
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

    stops_after::<ScopeSet>(MAX_LEASE_SCOPES, "[", name, "]");
    let lease = |index| format!(r#"{{"holder":"h{index}","scopes":["s{index}"]}}"#);
    stops_after::<LeaseTable>(MAX_LEASES, "[", lease, "]");
    let lineage = r#"{"confidentiality":"public","integrity":"trusted","sources":["#;
    stops_after::<Lineage>(MAX_LINEAGE_SOURCES, lineage, name, "]}");
    stops_after::<Sources>(MAX_LINEAGE_SOURCES, "[", name, "]");
    let clearance = r#"{"max_confidentiality":"public","min_integrity":"trusted","reach":"local","barred_sources":["#;
    stops_after::<Clearance>(MAX_LINEAGE_SOURCES, clearance, name, "]}");
}
