//! Deterministic rank-step economics report (kairos avenue 1, riding the
//! run-grade ingest slice): whether the substructure program's coalescing
//! numbers, all measured under `TickCounter`'s one-tick steps, survive the
//! step distributions real time sources mint.
//!
//! Every arm types the same document per keystroke off a `VirtualTimeSource`
//! advanced by a fixed gap per mint, so the whole sweep is deterministic and
//! exactly reproducible. The two structural thresholds it charts against:
//! the identity plane's inline step payload (31 bits: a rank step past
//! ~2.1 s of nanoseconds falls back to an explicit column entry, memory
//! economics only), and the wire chain law's `MAX_RANK_STEP` (48 bits: a
//! step past ~78 h of nanoseconds breaks the snapshot run itself). The run
//! mint's members step logical, never physical, so the paste arm is immune
//! to the source's gap by construction; it is printed beside the typed arms
//! as the contrast line.

use core::num::NonZeroU32;

use minerva::kairos::{Clock, VirtualTimeSource};
use minerva::metis::{Anchor, Dot, Locus, Rhapsody};

const CHARS: u64 = 8_192;

/// Types `CHARS` single characters as one forward chain, the clock reading a
/// virtual source advanced by `gap` nanoseconds before every mint (the
/// deterministic emulation of an inter-keystroke gap).
fn typed_with_gap(gap: u64) -> Rhapsody {
    let source = VirtualTimeSource::new(0);
    let driver = source.clone();
    let clock = Clock::with_default_config(source, 1).unwrap();
    let mut rhapsody = Rhapsody::new();
    let mut now = 0u64;
    let mut prev: Option<Dot> = None;
    for index in 1..=CHARS {
        now += gap;
        driver.set(now);
        let locus = Locus {
            anchor: prev.map_or(Anchor::Origin, |prev| Anchor::After(prev.into())),
            rank: clock.now(0u16),
        };
        let dot = Dot::from_parts(1, index).expect("indexes are one-based");
        assert!(rhapsody.weave(dot, locus));
        prev = Some(dot);
    }
    rhapsody
}

/// The same document pasted as one run reservation off the same source: the
/// contrast arm (logical steps, gap-independent by construction).
fn pasted_run(gap: u64) -> Rhapsody {
    let source = VirtualTimeSource::new(gap);
    let clock = Clock::with_default_config(source, 1).unwrap();
    let run = clock.now_run(
        NonZeroU32::new(u32::try_from(CHARS).unwrap()).unwrap(),
        0u16,
    );
    let mut rhapsody = Rhapsody::new();
    assert!(rhapsody.weave_run(
        Dot::from_parts(1, 1).expect("one is a dot"),
        Anchor::Origin,
        run
    ));
    rhapsody
}

fn report(name: &str, store: &Rhapsody) {
    let profile = store.profile();
    let snapshot = store
        .to_snapshot_bytes()
        .expect("bounded rhapsody snapshot encodes");
    let runs = u32::from_be_bytes(snapshot[1..5].try_into().expect("fixed header"));
    println!(
        "| {name} | {} | {} | {:.4}% | {runs} | {} | {:.3}",
        profile.explicit_loci,
        profile.skeleton_dots - profile.explicit_loci,
        100.0 * profile.explicit_loci as f64 / profile.skeleton_dots as f64,
        snapshot.len(),
        snapshot.len() as f64 / CHARS as f64,
    );
}

fn main() {
    println!("= Rank-step economics: coalescing across time-source gaps");
    println!(
        "// {CHARS} chars; explicit share under TickCounter-like gaps is the page floor (1/64)."
    );
    println!(
        "| Arm | Explicit loci | Inline steps | Explicit share | Snapshot runs | Snapshot bytes | Bytes/char"
    );
    // Gaps in nanoseconds per keystroke: the tick shape, fast typing at
    // millisecond scale, a human 200 ms cadence, a 2.5 s pause cadence
    // (past the 31-bit inline payload), and 17-minute gaps (still under
    // the 48-bit wire bound).
    for (name, gap) in [
        ("typed, 1 ns", 1u64),
        ("typed, 1 us", 1_000),
        ("typed, 1 ms", 1_000_000),
        ("typed, 200 ms", 200_000_000),
        ("typed, 2.5 s", 2_500_000_000),
        ("typed, ~17 min", 1_000_000_000_000),
    ] {
        report(name, &typed_with_gap(gap));
    }
    report("pasted run, any gap", &pasted_run(200_000_000));
}
