extern crate alloc;

use crate::kairos::{Clock, KAIROS_WIRE_LEN, Kairos, VirtualTimeSource};
use crate::metis::{Event, Producer, VersionVector};
use alloc::vec::Vec;

const PROBE_TAG: u16 = 3;
const PREFIX_TAG: u16 = 5;
const DISTINGUISHED_TAG: u16 = 7;

struct CommonPrefix {
    stations: Vec<u32>,
    probes: Vec<Vec<Event<()>>>,
    prefix_start: u64,
}

fn common_prefix(
    authors: usize,
    probes_per_author: usize,
    distinguished_station: u32,
) -> CommonPrefix {
    let mut next_reading = 1u64;
    let stations: Vec<_> = (1..=authors)
        .map(|station| u32::try_from(station).expect("bounded test roster fits u32"))
        .filter(|&station| station != distinguished_station)
        .collect();
    let probes = stations
        .iter()
        .copied()
        .map(|station| {
            let source = VirtualTimeSource::new(next_reading);
            let mut producer = Producer::new(
                Clock::with_default_config(source.clone(), station)
                    .expect("test stations are nonzero"),
            );
            (0..probes_per_author)
                .map(|_| {
                    source.set(next_reading);
                    next_reading += 1;
                    producer.produce(PROBE_TAG, ())
                })
                .collect()
        })
        .collect();

    CommonPrefix {
        stations,
        probes,
        prefix_start: next_reading,
    }
}

fn frontiers(dimensions: usize, maximum: usize) -> Vec<Vec<usize>> {
    let radix = maximum + 1;
    let count = radix.pow(u32::try_from(dimensions).expect("bounded dimensions fit u32"));
    (0..count)
        .map(|mut rank| {
            (0..dimensions)
                .map(|_| {
                    let coordinate = rank % radix;
                    rank /= radix;
                    coordinate
                })
                .collect()
        })
        .collect()
}

fn assert_unique_stamps(stamps: impl IntoIterator<Item = Kairos>) {
    let mut stamps: Vec<_> = stamps.into_iter().collect();
    let original_len = stamps.len();
    stamps.sort_unstable();
    stamps.dedup();
    assert_eq!(stamps.len(), original_len);
}

fn verify_family(
    authors: usize,
    probes_per_author: usize,
    sequence: usize,
    distinguished_station: u32,
) -> usize {
    let common = common_prefix(authors, probes_per_author, distinguished_station);
    let dimensions = authors - 1;
    let branch_start =
        common.prefix_start + u64::try_from(sequence - 1).expect("bounded sequence fits u64");
    let branch_slots = dimensions * probes_per_author;
    let final_reading =
        branch_start + u64::try_from(branch_slots).expect("bounded branch slots fit u64");
    let mut expected_prefix: Option<Vec<Event<()>>> = None;
    let mut expected_identity: Option<[u8; KAIROS_WIRE_LEN]> = None;
    let mut realized_vectors: Vec<VersionVector> = Vec::new();

    for frontier in frontiers(dimensions, probes_per_author) {
        let source = VirtualTimeSource::new(0);
        let mut producer = Producer::new(
            Clock::with_default_config(source.clone(), distinguished_station)
                .expect("the distinguished station is nonzero"),
        );
        let mut local_prefix = Vec::with_capacity(sequence - 1);

        for offset in 0..sequence - 1 {
            source.set(
                common.prefix_start
                    + u64::try_from(offset).expect("bounded prefix offset fits u64"),
            );
            local_prefix.push(producer.produce(PREFIX_TAG, ()));
        }

        match &expected_prefix {
            Some(expected) => assert_eq!(&local_prefix, expected),
            None => expected_prefix = Some(local_prefix.clone()),
        }

        for (author_offset, &selected) in frontier.iter().enumerate() {
            for (probe_offset, probe) in common.probes[author_offset].iter().enumerate() {
                let slot = author_offset * probes_per_author + probe_offset;
                source
                    .set(branch_start + u64::try_from(slot).expect("bounded branch slot fits u64"));
                if probe_offset < selected {
                    producer.observe(probe);
                }
            }
        }

        source.set(final_reading);
        let distinguished = producer.produce(DISTINGUISHED_TAG, ());

        assert_eq!(distinguished.stamp.physical(), final_reading);
        assert_eq!(distinguished.stamp.logical(), 0);
        assert_eq!(distinguished.stamp.station_id(), distinguished_station);
        assert_eq!(distinguished.stamp.kairotic(), DISTINGUISHED_TAG);
        assert_eq!(
            distinguished.deps.get(distinguished_station),
            u64::try_from(sequence).expect("bounded sequence fits u64")
        );

        for (offset, probes) in common.probes.iter().enumerate() {
            let station = common.stations[offset];
            assert_eq!(
                distinguished.deps.get(station),
                u64::try_from(frontier[offset]).expect("bounded frontier fits u64")
            );
            for (index, probe) in probes.iter().enumerate() {
                assert_eq!(probe.deps <= distinguished.deps, index < frontier[offset]);
            }
        }

        let raw_identity = distinguished.stamp.to_bytes();
        match expected_identity {
            Some(expected) => assert_eq!(raw_identity, expected),
            None => expected_identity = Some(raw_identity),
        }

        assert!(
            common
                .probes
                .iter()
                .flatten()
                .chain(local_prefix.iter())
                .all(|event| event.stamp < distinguished.stamp)
        );
        assert_unique_stamps(
            common
                .probes
                .iter()
                .flatten()
                .chain(local_prefix.iter())
                .map(|event| event.stamp)
                .chain(core::iter::once(distinguished.stamp)),
        );

        assert!(!realized_vectors.contains(&distinguished.deps));
        realized_vectors.push(distinguished.deps);
    }

    assert_eq!(
        realized_vectors.len(),
        (probes_per_author + 1).pow(u32::try_from(dimensions).expect("bounded dimensions fit u32"))
    );
    realized_vectors.len()
}

#[test]
fn test_every_bounded_frontier_mints_one_fixed_raw_identity() {
    let mut contexts = 0usize;
    let mut branches = 0usize;

    for authors in 2..=5 {
        for probes_per_author in 1..=4 {
            for sequence in 1..=4 {
                for distinguished_station in 1..=authors {
                    contexts += 1;
                    branches += verify_family(
                        authors,
                        probes_per_author,
                        sequence,
                        u32::try_from(distinguished_station)
                            .expect("bounded distinguished station fits u32"),
                    );
                }
            }
        }
    }

    assert_eq!(contexts, 224);
    assert_eq!(branches, 23_904);
}
