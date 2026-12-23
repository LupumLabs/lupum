//! Rank and anchor compatibility across the full logical tick range.

use minerva::kairos::Kairos;
use minerva::metis::{Anchor, Dot, Locus};
use rhapsode::{DocumentId, Limits, Rhapsode, Writer};

#[test]
fn a_paste_across_logical_rollover_matches_individual_inserts() {
    let limits = Limits::at_most(65_537);
    let mut seed = Rhapsode::new(DocumentId(7), Writer::assume_exclusive(0), limits);
    seed.insert(0, &"x".repeat(65_533)).unwrap();

    // The fresh station starts at counter one but inherits the peer's rank.
    let station = u32::MAX;
    let fork = || {
        Rhapsode::restore(
            Writer::assume_exclusive(station),
            seed.snapshot().clone(),
            limits,
        )
        .unwrap()
    };
    let mut paste = fork();
    paste.insert(1, "a💡b\u{301}").unwrap();
    let mut typed = fork();
    let mut anchor = Anchor::Before(Dot::from_parts(0, 2).unwrap().into());
    for (i, (glyph, physical, logical)) in [
        ("a", 0, 65_534),
        ("💡", 0, u16::MAX),
        ("b", 1, 0),
        ("\u{301}", 1, 1),
    ]
    .into_iter()
    .enumerate()
    {
        typed.insert(i + 1, glyph).unwrap();
        let dot = Dot::from_parts(station, i as u64 + 1).unwrap();
        let rank = Kairos::new(physical, logical, station, 0u16);
        assert_eq!(
            paste.snapshot().sequence().locus(dot),
            Some(Locus { anchor, rank })
        );
        anchor = Anchor::After(dot.into());
    }
    assert_eq!(
        paste.snapshot().to_bytes().unwrap(),
        typed.snapshot().to_bytes().unwrap()
    );
}

#[test]
fn large_paste_avoids_per_scalar_temporary_allocations_across_rollovers() {
    let text = "x".repeat(131_072);
    let mut owner = Rhapsode::new(
        DocumentId(8),
        Writer::assume_exclusive(1),
        Limits::default(),
    );
    let usage = allocation_counter::measure(|| {
        owner.insert(0, &text).unwrap();
    });
    assert_eq!(owner.text(), text);
    // Leave room for tree nodes and split runs while detecting a return to
    // one placement walk with temporary vectors per scalar.
    assert!(usage.count_total < text.len() as u64, "{usage:?}");
}

#[test]
fn interior_removals_step_over_each_retained_character_once() {
    let text = "x".repeat(20_000);
    let costs = |offsets: &mut dyn Iterator<Item = usize>| -> Vec<u64> {
        let writer = Writer::assume_exclusive(1);
        let mut owner = Rhapsode::new(DocumentId(9), writer, Limits::default());
        owner.insert(0, &text).unwrap();
        let mut delete = |at| {
            allocation_counter::measure(|| {
                owner.delete(at..at + 1).unwrap();
            })
            .bytes_total
        };
        offsets.map(|step| delete(step * 1_000)).collect()
    };
    let (forward, backward) = (costs(&mut (1..20)), costs(&mut (1..20).rev()));
    for costs in [&forward, &backward] {
        assert!(
            costs.iter().sum::<u64>() < 64 * text.len() as u64,
            "{costs:?}"
        );
    }
    // Going forward, the first removal steps over everything behind it.
    assert!(
        forward[1..].iter().all(|&cost| cost < 32 * 1024),
        "{forward:?}"
    );
}
