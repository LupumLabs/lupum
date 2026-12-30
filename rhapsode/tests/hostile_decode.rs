//! Hostile-input memory-amplification regression tests for wire decoders.
//! Verifies that structurally malformed, trailing-byte, over-limit, or
//! noncanonical wire inputs (including insertion/removal overlaps) up to the
//! 28 MB claim ceiling and multi-MB edit frames are rejected before reserving
//! output buffers (0 heap allocations for Claims, all structural/budget/overlap
//! errors regardless of station count, and per-station/anchor errors up to 128
//! stations; beyond 128 stations, a single compact sorted-`Vec` pass rejects
//! per-station/anchor violations before allocating text or removal trees), with
//! unchanged error-code precedence. Semantic snapshot history errors (such as
//! `InvalidRank` or `HistoryGap`) are validated after structural preflight.

use rhapsode::FrameError;
use rhapsode::Writer;
use rhapsode::collections::{CollectionLimits, Frame, FrameLimits, ObservedMap, ObservedSet};
use rhapsode::domain::{Domain, DomainLimits, Frames, Scope};
use rhapsode::durable::{CommitStatus, DurableText, Manifest, Store};
use rhapsode::text::{Change, Claim, Snapshot, TextError, TextLimits};

fn seal(mut payload: Vec<u8>) -> Vec<u8> {
    let crc = payload.iter().fold(u32::MAX, |crc, &byte| {
        let step = |crc, _| (crc >> 1) ^ (0xedb8_8320 * (crc & 1));
        (0..8).fold(crc ^ u32::from(byte), step)
    });
    payload.extend_from_slice(&(!crc).to_be_bytes());
    payload
}

/// Builds a Claim payload (unsealed) with `held_count` valid stations `(1..=held_count, 1)`
/// and `removed_count` valid removed runs `(1..=removed_count, 1, len=1)`.
fn claim_payload(held_count: u32, removed_count: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(
        7 + 16 + 4 + held_count as usize * 12 + 4 + removed_count as usize * 16 + 16,
    );
    out.extend_from_slice(b"RHAP\x01\x04\x02");
    out.extend_from_slice(&1u128.to_be_bytes());
    out.extend_from_slice(&held_count.to_be_bytes());
    for station in 1..=held_count {
        out.extend_from_slice(&station.to_be_bytes());
        out.extend_from_slice(&1u64.to_be_bytes());
    }
    out.extend_from_slice(&removed_count.to_be_bytes());
    for station in 1..=removed_count {
        out.extend_from_slice(&station.to_be_bytes());
        out.extend_from_slice(&1u64.to_be_bytes());
        out.extend_from_slice(&1u32.to_be_bytes());
    }
    out
}

/// Builds a Change or Snapshot payload (unsealed) with `runs` valid single-char
/// Origin runs `(1..=runs, 1)` at tick 1, leaving the trailing `removed` count
/// and extra mutations to the caller.
fn edits_prefix(kind: u8, run_count: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(7 + 16 + 4 + run_count as usize * 27 + 64);
    out.extend_from_slice(&[b'R', b'H', b'A', b'P', 1, 4, kind]);
    out.extend_from_slice(&1u128.to_be_bytes());
    out.extend_from_slice(&run_count.to_be_bytes());
    for station in 1..=run_count {
        out.extend_from_slice(&station.to_be_bytes());
        out.extend_from_slice(&1u64.to_be_bytes());
        out.extend_from_slice(&1u64.to_be_bytes()); // tick 1
        out.push(0); // Origin
        out.push(1); // Text
        out.extend_from_slice(&1u32.to_be_bytes());
        out.push(b'a');
    }
    out
}

#[test]
fn hostile_28mb_claims_reject_with_zero_allocations() {
    let limits = TextLimits::MAX;
    // Near the 28_000_035-byte ceiling: 999_999 held + 999_999 removed = 28_000_007 bytes (+4 CRC = 28_000_011).
    let base = claim_payload(999_999, 999_999);
    assert!(base.len() + 4 <= limits.max_claim_bytes());

    // 1. Trailing garbage byte at the very end of a ~28 MB claim.
    let mut trailing = base.clone();
    trailing.push(0x99);
    let trailing = seal(trailing);
    assert!(trailing.len() <= limits.max_claim_bytes());
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Claim::from_bytes(&trailing, limits),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "trailing 28 MB claim allocated");

    // 2. Uncovered removed run at the very end (station 1_000_000 not in held).
    let mut uncovered = base.clone();
    let last_removed_station = uncovered.len() - 16;
    uncovered[last_removed_station..last_removed_station + 4]
        .copy_from_slice(&1_000_000u32.to_be_bytes());
    let uncovered = seal(uncovered);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Claim::from_bytes(&uncovered, limits),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "uncovered 28 MB claim allocated");

    // 3. Over-budget held counter at the very last held entry (999_998 + 2 = 1_000_000, +1 = LimitExceeded).
    let mut over_budget = base.clone();
    let last_held_counter = 7 + 16 + 4 + 999_998 * 12 + 4;
    over_budget[last_held_counter..last_held_counter + 8].copy_from_slice(&2u64.to_be_bytes());
    // Wait: 999_998*1 + 2 = 1_000_000 (fits), so use 3 -> 1_000_001 (exceeds MAX).
    over_budget[last_held_counter..last_held_counter + 8].copy_from_slice(&3u64.to_be_bytes());
    let over_budget = seal(over_budget);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Claim::from_bytes(&over_budget, limits),
            Err(FrameError::Invalid(TextError::LimitExceeded {
                limit: limits.max_retained(),
                required: limits.max_retained() + 1,
            }))
        );
    });
    assert_eq!(used.count_total, 0, "over-budget 28 MB claim allocated");

    // 4. Out-of-order station at the very last held entry.
    let mut unordered = base;
    let last_held_station = 7 + 16 + 4 + 999_998 * 12;
    unordered[last_held_station..last_held_station + 4].copy_from_slice(&1u32.to_be_bytes());
    let unordered = seal(unordered);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Claim::from_bytes(&unordered, limits),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "unordered 28 MB claim allocated");
}

#[test]
fn hostile_changes_and_snapshots_reject_with_zero_allocations_and_preserve_precedence() {
    let limits = TextLimits::default(); // 100_000 retained
    let runs = 50_000u32;

    // 1. Trailing byte at the end of a 50k-run Change (~1.35 MB) and Snapshot.
    // Use 2 stations (<= 128) for strict zero-allocation structural checks.
    let two_station_prefix = |kind: u8, count: u32| {
        let mut out = Vec::with_capacity(count as usize * 40 + 64);
        out.extend_from_slice(&[b'R', b'H', b'A', b'P', 1, 4, kind]);
        out.extend_from_slice(&1u128.to_be_bytes());
        out.extend_from_slice(&count.to_be_bytes());
        push_run(&mut out, 1, 1, 1, None, Some("a"));
        let mut s1 = 1u64;
        let mut s2 = 0u64;
        for i in 1..count {
            let tick = u64::from(i) + 1;
            if i % 2 == 1 {
                s2 += 1;
                push_run(&mut out, 2, s2, tick, Some((1, 1, s1)), Some("b"));
            } else {
                s1 += 1;
                push_run(&mut out, 1, s1, tick, Some((1, 2, s2)), Some("a"));
            }
        }
        out
    };
    for kind in [1u8, 3u8] {
        let mut frame = two_station_prefix(kind, runs);
        frame.extend_from_slice(&0u32.to_be_bytes()); // 0 removed
        frame.push(0xff); // trailing garbage
        let frame = seal(frame);
        let used = allocation_counter::measure(|| {
            if kind == 1 {
                assert_eq!(
                    Change::from_bytes(&frame, limits),
                    Err(FrameError::InvalidFormat)
                );
            } else {
                assert_eq!(
                    Snapshot::from_bytes(&frame, limits),
                    Err(FrameError::InvalidFormat)
                );
            }
        });
        assert_eq!(
            used.count_total, 0,
            "trailing edits kind={kind} allocated {} bytes",
            used.bytes_total
        );
    }

    // 2. Invalid UTF-8 in the very last run of a 50k-run Change and Snapshot.
    for kind in [1u8, 3u8] {
        let mut frame = two_station_prefix(kind, runs);
        let last_char = frame.len() - 1;
        frame[last_char] = 0xff; // invalid UTF-8
        frame.extend_from_slice(&0u32.to_be_bytes());
        let frame = seal(frame);
        let used = allocation_counter::measure(|| {
            if kind == 1 {
                assert_eq!(
                    Change::from_bytes(&frame, limits),
                    Err(FrameError::InvalidFormat)
                );
            } else {
                assert_eq!(
                    Snapshot::from_bytes(&frame, limits),
                    Err(FrameError::InvalidFormat)
                );
            }
        });
        assert_eq!(used.count_total, 0, "invalid UTF-8 kind={kind} allocated");
    }

    // 3. Out-of-order `(first_tick, station)` at the last run rejects with 0 allocations.
    let mut unordered = two_station_prefix(1, runs);
    let last_tick_at = unordered.len() - 39 + 12;
    unordered[last_tick_at..last_tick_at + 8].copy_from_slice(&1u64.to_be_bytes());
    unordered.extend_from_slice(&0u32.to_be_bytes());
    let unordered = seal(unordered);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Change::from_bytes(&unordered, limits),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "unordered 50k Change allocated");

    // 4. Non-assignable run (Origin with tick 2) at the last run of a Change rejects with 0 allocs.
    let mut bad_origin = two_station_prefix(1, runs - 1);
    push_run(&mut bad_origin, 3, 1, u64::from(runs) + 1, None, Some("z"));
    // Fix run count to `runs` (already written as `runs - 1`).
    bad_origin[23..27].copy_from_slice(&runs.to_be_bytes());
    bad_origin.extend_from_slice(&0u32.to_be_bytes());
    let bad_origin = seal(bad_origin);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Change::from_bytes(&bad_origin, limits),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "non-assignable 50k Change allocated");

    // 5. Overlapping inserted and removed dots in a 50k-run Change and Snapshot reject with 0 allocs.
    for kind in [1u8, 3u8] {
        let mut overlap = two_station_prefix(kind, runs);
        overlap.extend_from_slice(&1u32.to_be_bytes()); // 1 removed run
        overlap.extend_from_slice(&1u32.to_be_bytes()); // overlaps station 1 dot 1
        overlap.extend_from_slice(&1u64.to_be_bytes());
        overlap.extend_from_slice(&1u32.to_be_bytes());
        let overlap = seal(overlap);
        let used = allocation_counter::measure(|| {
            if kind == 1 {
                assert_eq!(
                    Change::from_bytes(&overlap, limits),
                    Err(FrameError::InvalidFormat)
                );
            } else {
                assert_eq!(
                    Snapshot::from_bytes(&overlap, limits),
                    Err(FrameError::InvalidFormat)
                );
            }
        });
        assert_eq!(used.count_total, 0, "overlapping kind={kind} allocated");
    }

    // 6. Error precedence: an earlier in-budget ordering violation (run 2 duplicates run 1)
    // followed by a LimitExceeded counter on run 3 STILL reports LimitExceeded with 0 allocs.
    let mut prec = edits_prefix(1, 3);
    let run2_at = prec.len() - 2 * 27;
    prec[run2_at..run2_at + 4].copy_from_slice(&1u32.to_be_bytes()); // duplicates station 1 at tick 1
    let run3_at = prec.len() - 27;
    prec[run3_at + 4..run3_at + 12]
        .copy_from_slice(&(limits.max_retained() as u64 + 1).to_be_bytes());
    prec.extend_from_slice(&0u32.to_be_bytes());
    let prec = seal(prec);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Change::from_bytes(&prec, limits),
            Err(FrameError::Invalid(TextError::LimitExceeded {
                limit: limits.max_retained(),
                required: limits.max_retained() + 1,
            }))
        );
    });
    assert_eq!(used.count_total, 0, "precedence check allocated");

    // 7. Snapshot with Origin tick 2 still reports InvalidRank (not InvalidFormat).
    let mut snap_rank = edits_prefix(3, 1);
    let tick_at = snap_rank.len() - 27 + 12;
    snap_rank[tick_at..tick_at + 8].copy_from_slice(&2u64.to_be_bytes());
    snap_rank.extend_from_slice(&0u32.to_be_bytes());
    let snap_rank = seal(snap_rank);
    assert!(matches!(
        Snapshot::from_bytes(&snap_rank, limits),
        Err(FrameError::Invalid(TextError::InvalidRank { .. }))
    ));
}

/// Appends one canonical insertion run to an unsealed Change/Snapshot buffer.
fn push_run(
    out: &mut Vec<u8>,
    station: u32,
    counter: u64,
    tick: u64,
    anchor: Option<(u8, u32, u64)>,
    text: Option<&str>,
) {
    out.extend_from_slice(&station.to_be_bytes());
    out.extend_from_slice(&counter.to_be_bytes());
    out.extend_from_slice(&tick.to_be_bytes());
    match anchor {
        None => out.push(0),
        Some((tag, a_station, a_counter)) => {
            out.push(tag);
            out.extend_from_slice(&a_station.to_be_bytes());
            out.extend_from_slice(&a_counter.to_be_bytes());
        }
    }
    match text {
        None => {
            out.push(0);
            out.extend_from_slice(&1u32.to_be_bytes());
        }
        Some(s) => {
            out.push(1);
            out.extend_from_slice(&(s.len() as u32).to_be_bytes());
            out.extend_from_slice(s.as_bytes());
        }
    }
}

#[test]
fn hostile_noncanonical_successors_and_impossible_anchors_reject_with_zero_allocations() {
    let limits = TextLimits::default();
    let prefix_runs = 20_000u32;

    // Build a valid interleaved 2-station prefix ending in a 2-char station-1 run, then append
    // a successor that preserves global (first_tick, station) order but violates exactly one
    // per-station rule (split visible run, counter gap, or tick <= prev.last_tick).
    for kind in [1u8, 3u8] {
        for flaw in ["split", "gap", "falling_tick"] {
            let mut out = Vec::with_capacity(prefix_runs as usize * 40 + 128);
            out.extend_from_slice(&[b'R', b'H', b'A', b'P', 1, 4, kind]);
            out.extend_from_slice(&1u128.to_be_bytes());
            out.extend_from_slice(&(prefix_runs + 2).to_be_bytes());
            // Run 0: station 1 counter 1 tick 1 at Origin.
            push_run(&mut out, 1, 1, 1, None, Some("a"));
            let mut s1 = 1u64;
            let mut s2 = 0u64;
            let mut tick = 1u64;
            for i in 1..prefix_runs {
                tick += 1;
                if i % 2 == 1 {
                    s2 += 1;
                    push_run(&mut out, 2, s2, tick, Some((1, 1, s1)), Some("b"));
                } else {
                    s1 += 1;
                    push_run(&mut out, 1, s1, tick, Some((1, 2, s2)), Some("a"));
                }
            }
            // Final valid prefix run: 2-char run on station 1 occupying ticks [tick+1, tick+2].
            let tail_tick = tick + 1;
            let tail_first = s1 + 1;
            push_run(
                &mut out,
                1,
                tail_first,
                tail_tick,
                Some((1, 2, s2)),
                Some("aa"),
            );
            let tail_last = tail_first + 1;
            let tail_last_tick = tail_tick + 1;
            match flaw {
                "split" => push_run(
                    &mut out,
                    1,
                    tail_last + 1,
                    tail_last_tick + 1,
                    Some((1, 1, tail_last)),
                    Some("c"),
                ),
                "gap" => push_run(
                    &mut out,
                    1,
                    tail_last + 2,
                    tail_last_tick + 2,
                    Some((1, 1, tail_last)),
                    Some("c"),
                ),
                "falling_tick" => {
                    // Global first_tick rises (tail_tick -> tail_last_tick), yet fails
                    // per-station `first_tick > prev.last_tick()`.
                    push_run(
                        &mut out,
                        1,
                        tail_last + 1,
                        tail_last_tick,
                        Some((1, 2, s2)),
                        Some("c"),
                    );
                }
                _ => unreachable!(),
            }
            out.extend_from_slice(&0u32.to_be_bytes());
            let frame = seal(out);
            let used = allocation_counter::measure(|| {
                if kind == 1 {
                    assert_eq!(
                        Change::from_bytes(&frame, limits),
                        Err(FrameError::InvalidFormat),
                        "flaw={flaw}"
                    );
                } else {
                    assert_eq!(
                        Snapshot::from_bytes(&frame, limits),
                        Err(FrameError::InvalidFormat),
                        "flaw={flaw}"
                    );
                }
            });
            assert_eq!(
                used.count_total, 0,
                "noncanonical {flaw} kind={kind} allocated {} bytes",
                used.bytes_total
            );
        }
    }

    // Frame-relative impossible anchor cases (including all 3 cases from tests/sync.rs plus
    // a future-run violation after an earlier anchor past a station's then-latest counter).
    type AnchorSpec = (u8, u32, u64);
    type RunSpec = (u32, u64, u64, Option<AnchorSpec>);
    let impossible_cases: &[&[RunSpec]] = &[
        // (1,1) t=2 after (3,1), (3,1) t=2 after (0,1)
        &[
            (0, 1, 1, None),
            (1, 1, 2, Some((1, 3, 1))),
            (3, 1, 2, Some((1, 0, 1))),
        ],
        // (1,1) t=2 after (3,1), (3,1) t=3 after (0,1)
        &[
            (0, 1, 1, None),
            (1, 1, 2, Some((1, 3, 1))),
            (3, 1, 3, Some((1, 0, 1))),
        ],
        // (3,1) t=2 after (0,1), (1,1) t=3 after (3,2)
        &[
            (0, 1, 1, None),
            (3, 1, 2, Some((1, 0, 1))),
            (1, 1, 3, Some((1, 3, 2))),
        ],
        // (3,1) t=2, (1,1) t=4 after (3,2), then (3,2) t=5 arrives after (1,1)
        &[
            (0, 1, 1, None),
            (3, 1, 2, Some((1, 0, 1))),
            (1, 1, 4, Some((1, 3, 2))),
            (3, 2, 5, Some((1, 0, 1))),
        ],
    ];
    for (idx, runs) in impossible_cases.iter().enumerate() {
        let mut out = Vec::new();
        out.extend_from_slice(b"RHAP\x01\x04\x01");
        out.extend_from_slice(&1u128.to_be_bytes());
        out.extend_from_slice(&(runs.len() as u32).to_be_bytes());
        for &(station, counter, tick, anchor) in *runs {
            push_run(&mut out, station, counter, tick, anchor, Some("x"));
        }
        out.extend_from_slice(&0u32.to_be_bytes());
        let frame = seal(out);
        let used = allocation_counter::measure(|| {
            assert_eq!(
                Change::from_bytes(&frame, limits),
                Err(FrameError::InvalidFormat),
                "impossible anchor case {idx}"
            );
        });
        assert_eq!(
            used.count_total, 0,
            "impossible anchor case {idx} allocated {} bytes",
            used.bytes_total
        );
    }

    // 128/129-station boundary: at 128 stations, per-station split and impossible anchor
    // reject with 0 heap allocations; beyond 128 stations, Pass 1B reserves a single compact
    // `Vec<(InsertionRun, bool)>` (1 entry per inserted run) without allocating `text` or
    // `removed` buffers.
    for station_count in [128u32, 129u32] {
        let rounds = 150u32; // 129 * 150 = 19_350 runs (~750 KB frame)
        for kind in [1u8, 3u8] {
            let total_runs = station_count * rounds + 1;
            let mut out = Vec::with_capacity(total_runs as usize * 40 + 64);
            out.extend_from_slice(&[b'R', b'H', b'A', b'P', 1, 4, kind]);
            out.extend_from_slice(&1u128.to_be_bytes());
            out.extend_from_slice(&total_runs.to_be_bytes());
            let mut tick = 0u64;
            for round in 1..=rounds {
                for s in 1..=station_count {
                    tick += 1;
                    let anchor = if tick == 1 {
                        None
                    } else if s == 1 {
                        Some((1, station_count, u64::from(round - 1)))
                    } else {
                        Some((1, s - 1, u64::from(round)))
                    };
                    push_run(&mut out, s, u64::from(round), tick, anchor, Some("a"));
                }
            }
            // Append a noncanonical split directly continuing the last station (`station_count`).
            push_run(
                &mut out,
                station_count,
                u64::from(rounds) + 1,
                tick + 1,
                Some((1, station_count, u64::from(rounds))),
                Some("b"),
            );
            out.extend_from_slice(&0u32.to_be_bytes());
            let frame = seal(out);
            let used = allocation_counter::measure(|| {
                if kind == 1 {
                    assert_eq!(
                        Change::from_bytes(&frame, limits),
                        Err(FrameError::InvalidFormat)
                    );
                } else {
                    assert_eq!(
                        Snapshot::from_bytes(&frame, limits),
                        Err(FrameError::InvalidFormat)
                    );
                }
            });
            if station_count <= 128 {
                assert_eq!(
                    used.count_total, 0,
                    "128-station split kind={kind} allocated {} bytes",
                    used.bytes_total
                );
            } else {
                assert_eq!(
                    used.count_total, 1,
                    "129-station split kind={kind} allocated {} times",
                    used.count_total
                );
                assert!(
                    used.bytes_total <= u64::from(total_runs) * 64,
                    "129-station split kind={kind} allocated {} bytes",
                    used.bytes_total
                );
            }
        }

        // Impossible Change anchor at the 128/129-station boundary.
        let total_runs = station_count * 100 + 2;
        let mut out = Vec::with_capacity(total_runs as usize * 40 + 64);
        out.extend_from_slice(b"RHAP\x01\x04\x01");
        out.extend_from_slice(&1u128.to_be_bytes());
        out.extend_from_slice(&total_runs.to_be_bytes());
        let mut tick = 0u64;
        for round in 1..=100u32 {
            for s in 1..=station_count {
                tick += 1;
                let anchor = if tick == 1 {
                    None
                } else if s == 1 {
                    Some((1, station_count, u64::from(round - 1)))
                } else {
                    Some((1, s - 1, u64::from(round)))
                };
                push_run(&mut out, s, u64::from(round), tick, anchor, Some("a"));
            }
        }
        // Station 1 anchors on `(station_count, 101)` at tick+1, while station_count's last
        // run is at `(station_count, 100)` with tick `tick`, so least_tick((station_count, 101))
        // is `tick + 1 >= tick + 1` (impossible anchor).
        push_run(
            &mut out,
            1,
            101,
            tick + 1,
            Some((1, station_count, 101)),
            Some("x"),
        );
        push_run(&mut out, 2, 101, tick + 2, Some((1, 1, 101)), Some("y"));
        out.extend_from_slice(&0u32.to_be_bytes());
        let frame = seal(out);
        let used = allocation_counter::measure(|| {
            assert_eq!(
                Change::from_bytes(&frame, limits),
                Err(FrameError::InvalidFormat)
            );
        });
        if station_count <= 128 {
            assert_eq!(
                used.count_total, 0,
                "128-station impossible anchor allocated {} bytes",
                used.bytes_total
            );
        } else {
            assert_eq!(
                used.count_total, 1,
                "129-station impossible anchor allocated {} times",
                used.count_total
            );
            assert!(
                used.bytes_total <= u64::from(total_runs) * 64,
                "129-station impossible anchor allocated {} bytes",
                used.bytes_total
            );
        }
    }

    // Many distinct insertion stations AND distinct external anchor stations (100k distinct
    // station IDs total) followed by a trailing byte or late LimitExceeded must allocate 0 bytes.
    let many = 50_000u32;
    let mut wide = Vec::with_capacity(many as usize * 40 + 64);
    wide.extend_from_slice(b"RHAP\x01\x04\x01");
    wide.extend_from_slice(&1u128.to_be_bytes());
    wide.extend_from_slice(&many.to_be_bytes());
    for i in 1..=many {
        // Insertion station `i` at tick 2 anchored on external station `1_000_000 + i` counter 1.
        push_run(&mut wide, i, 1, 2, Some((1, 1_000_000 + i, 1)), Some("a"));
    }
    let mut wide_trailing = wide.clone();
    wide_trailing.extend_from_slice(&0u32.to_be_bytes());
    wide_trailing.push(0xaa);
    let wide_trailing = seal(wide_trailing);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Change::from_bytes(&wide_trailing, limits),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(
        used.count_total, 0,
        "100k-station trailing byte allocated {} bytes",
        used.bytes_total
    );

    let mut wide_budget = wide;
    let last_counter = wide_budget.len() - 39 + 4;
    wide_budget[last_counter..last_counter + 8]
        .copy_from_slice(&(limits.max_retained() as u64 + 1).to_be_bytes());
    wide_budget.extend_from_slice(&0u32.to_be_bytes());
    let wide_budget = seal(wide_budget);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            Change::from_bytes(&wide_budget, limits),
            Err(FrameError::Invalid(TextError::LimitExceeded {
                limit: limits.max_retained(),
                required: limits.max_retained() + 1,
            }))
        );
    });
    assert_eq!(
        used.count_total, 0,
        "100k-station late LimitExceeded allocated {} bytes",
        used.bytes_total
    );
}

fn push_scope(out: &mut Vec<u8>, scope: Scope) {
    out.extend_from_slice(&scope.object.to_be_bytes());
    out.extend_from_slice(&scope.domain.to_be_bytes());
    out.extend_from_slice(&scope.generation.to_be_bytes());
}

#[test]
fn hostile_domain_changes_and_snapshots_reject_with_zero_allocations() {
    let scope = Scope {
        object: 1,
        domain: 2,
        generation: 3,
    };
    let bounds = FrameLimits::default(); // max_live=16_384, max_item_bytes=4_096, max_bytes=70_336_571
    let frames = Frames::records(bounds.max_bytes());
    let live_count = 16_000u32;
    let item_size = 4_096usize;

    // Build a ~65.8 MB valid-header Snapshot payload with 16_000 x 4096-byte live entries.
    let mut base =
        Vec::with_capacity(7 + 40 + 4 + 20 + 4 + live_count as usize * (17 + item_size) + 64);
    base.extend_from_slice(b"RHAP\x01\x05\x03");
    push_scope(&mut base, scope);
    // 1 span run covering station 1 counters 1..=live_count.
    base.extend_from_slice(&1u32.to_be_bytes());
    base.extend_from_slice(&1u32.to_be_bytes());
    base.extend_from_slice(&1u64.to_be_bytes());
    base.extend_from_slice(&u64::from(live_count).to_be_bytes());
    // `live_count` live items.
    base.extend_from_slice(&live_count.to_be_bytes());
    let payload = vec![b'x'; item_size];
    for c in 1..=live_count {
        base.extend_from_slice(&1u32.to_be_bytes());
        base.extend_from_slice(&u64::from(c).to_be_bytes());
        base.push(1); // LIVE
        base.extend_from_slice(&(item_size as u32).to_be_bytes());
        base.extend_from_slice(&payload);
    }
    assert!(base.len() + 5 <= bounds.max_bytes());

    // 1. Trailing garbage byte at the end of a ~65.8 MB Snapshot rejects with 0 allocations.
    let mut trailing = base.clone();
    trailing.push(0xfe);
    let trailing = seal(trailing);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_snapshot::<Vec<u8>>(&trailing),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "65 MB trailing snapshot allocated");

    // 2. Bad tag (WITHHELD in a Snapshot) on the very last entry rejects with 0 allocations.
    let mut bad_tag = base.clone();
    let last_entry_start = bad_tag.len() - (17 + item_size);
    bad_tag.truncate(last_entry_start);
    bad_tag.extend_from_slice(&1u32.to_be_bytes());
    bad_tag.extend_from_slice(&u64::from(live_count).to_be_bytes());
    bad_tag.push(0); // WITHHELD (illegal in Snapshot)
    bad_tag.extend_from_slice(&0u64.to_be_bytes());
    let bad_tag = seal(bad_tag);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_snapshot::<Vec<u8>>(&bad_tag),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "65 MB bad-tag snapshot allocated");

    // 3. Uncovered told dot on the very last entry rejects with 0 allocations.
    let mut uncovered = base.clone();
    let last_dot_counter = uncovered.len() - (17 + item_size) + 4;
    uncovered[last_dot_counter..last_dot_counter + 8]
        .copy_from_slice(&(u64::from(live_count) + 1).to_be_bytes());
    let uncovered = seal(uncovered);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_snapshot::<Vec<u8>>(&uncovered),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "65 MB uncovered snapshot allocated");

    // 4. Out-of-order told dot on the very last entry rejects with 0 allocations.
    let mut unordered = base;
    let last_dot_counter = unordered.len() - (17 + item_size) + 4;
    unordered[last_dot_counter..last_dot_counter + 8].copy_from_slice(&1u64.to_be_bytes());
    let unordered = seal(unordered);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_snapshot::<Vec<u8>>(&unordered),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "65 MB unordered snapshot allocated");

    // 5. Collection ObservedSet/ObservedMap receive also enforces 0-alloc preflight on tail errors.
    let mut set = ObservedSet::<Vec<u8>>::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    for i in 0..256u32 {
        set.insert(i.to_be_bytes().to_vec()).unwrap();
    }
    let mut set_trailing = set.snapshot().to_bytes(bounds).unwrap();
    let len = set_trailing.len();
    set_trailing.truncate(len - 4);
    set_trailing.push(0x01);
    let set_trailing = seal(set_trailing);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            rhapsode::collections::SetSnapshot::<Vec<u8>>::from_bytes(&set_trailing, bounds),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "trailing SetSnapshot allocated");

    // 6. Excess stations in SetSnapshot spans rejects with 0 allocations.
    let tight = FrameLimits::default().with_max_stations(4);
    let mut five_stations = ObservedSet::<Vec<u8>>::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    five_stations.insert(1u32.to_be_bytes().to_vec()).unwrap();
    for s in 2..=5u32 {
        let mut peer = ObservedSet::<Vec<u8>>::new(
            scope,
            Writer::assume_exclusive(s),
            CollectionLimits::default(),
        );
        peer.insert(s.to_be_bytes().to_vec()).unwrap();
        let claim = five_stations.claim();
        let change = peer.changes_since(&claim).unwrap();
        five_stations.receive(&change).unwrap();
    }
    let wide_snap = five_stations.snapshot().to_bytes(bounds).unwrap();
    let used = allocation_counter::measure(|| {
        assert_eq!(
            rhapsode::collections::SetSnapshot::<Vec<u8>>::from_bytes(&wide_snap, tight),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "excess-station SetSnapshot allocated");
}

#[test]
fn hostile_domain_claims_reject_with_zero_allocations() {
    let scope = Scope {
        object: 7,
        domain: 8,
        generation: 9,
    };
    let frames = Frames::records(16 << 20);
    let mut dom = Domain::<Vec<u8>>::new(DomainLimits::default());
    for s in 1..=1024u32 {
        let w = Writer::assume_exclusive(s);
        dom.write(&w, vec![b'a'], []).unwrap().1.commit().unwrap();
    }
    let exact = frames.encode_claim(scope, &dom.claim()).unwrap();
    let body_prefix = &exact[..exact.len() - 4];

    // 1. Trailing byte on exact Claim rejects with 0 allocations.
    let mut trailing = body_prefix.to_vec();
    trailing.push(0x42);
    let trailing = seal(trailing);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_claim(&trailing),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "trailing domain Claim allocated");

    // 2. Last digest `live` exceeding seen dots (live = 2 when station has 1 dot) rejects with 0 allocs.
    let mut bad_digest = body_prefix.to_vec();
    let last_live_at = bad_digest.len() - 16;
    bad_digest[last_live_at..last_live_at + 8].copy_from_slice(&2u64.to_be_bytes());
    let bad_digest = seal(bad_digest);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_claim(&bad_digest),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "bad-digest domain Claim allocated");

    // 3. Abridged claim whose last run starts at counter 2 (not 1) rejects with 0 allocations.
    let mut abridged = Vec::new();
    abridged.extend_from_slice(b"RHAP\x01\x05\x04");
    push_scope(&mut abridged, scope);
    abridged.extend_from_slice(&0u64.to_be_bytes()); // whole fingerprint
    let runs = 1024u32;
    abridged.extend_from_slice(&runs.to_be_bytes());
    for s in 1..=runs {
        abridged.extend_from_slice(&s.to_be_bytes());
        let first = if s == runs { 2u64 } else { 1u64 };
        abridged.extend_from_slice(&first.to_be_bytes());
        abridged.extend_from_slice(&2u64.to_be_bytes());
    }
    abridged.extend_from_slice(&0u32.to_be_bytes()); // 0 digests
    let abridged = seal(abridged);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            frames.decode_claim(&abridged),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "non-origin abridged Claim allocated");

    // Trailing garbage in a MapClaim rejects with 0 allocations.
    let mut map = ObservedMap::<Vec<u8>, Vec<u8>>::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    map.put(b"k".to_vec(), b"v".to_vec()).unwrap();
    let map_claim = map.claim().to_bytes(FrameLimits::default()).unwrap();
    let mut map_bad = map_claim[..map_claim.len() - 4].to_vec();
    map_bad.push(0x00);
    let map_bad = seal(map_bad);
    let used = allocation_counter::measure(|| {
        assert_eq!(
            rhapsode::collections::MapClaim::from_bytes(&map_bad, FrameLimits::default()),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "trailing MapClaim allocated");

    // Oversized final item in a bounded MapSnapshot rejects with 0 allocations.
    let tight_map = FrameLimits::default().with_max_item_bytes(64);
    let mut big_map = ObservedMap::<Vec<u8>, Vec<u8>>::new(
        scope,
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    for i in 0..255u32 {
        big_map
            .put(i.to_be_bytes().to_vec(), vec![b'a'; 16])
            .unwrap();
    }
    big_map
        .put(255u32.to_be_bytes().to_vec(), vec![b'z'; 65])
        .unwrap();
    let over_item_snap = big_map.snapshot().to_bytes(FrameLimits::default()).unwrap();
    let used = allocation_counter::measure(|| {
        assert_eq!(
            rhapsode::collections::MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(
                &over_item_snap,
                tight_map
            ),
            Err(FrameError::InvalidFormat)
        );
    });
    assert_eq!(used.count_total, 0, "oversized-item MapSnapshot allocated");
}

struct StaticStore(Vec<u8>);

impl Store for StaticStore {
    type Error = core::convert::Infallible;

    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        // Borrow via mem::take in tests or clone once outside measured block?
        // Here `load` returns the pre-built buffer without allocating inside `measure`.
        Ok(Some(core::mem::take(&mut self.0)))
    }

    fn commit(&mut self, _: Option<&[u8]>, _: &[u8]) -> Result<CommitStatus, Self::Error> {
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, _: &[u8], _: &[u8]) -> Result<bool, Self::Error> {
        Ok(false)
    }
}

#[test]
fn hostile_durable_checkpoints_reject_before_reserving_decisions() {
    use std::cell::RefCell;
    use std::rc::Rc;

    struct SharedStore(Rc<RefCell<Vec<u8>>>);
    impl Store for SharedStore {
        type Error = core::convert::Infallible;

        fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
            Ok(None)
        }

        fn commit(&mut self, _: Option<&[u8]>, next: &[u8]) -> Result<CommitStatus, Self::Error> {
            *self.0.borrow_mut() = next.to_vec();
            Ok(CommitStatus::Committed)
        }

        fn append(&mut self, _: &[u8], _: &[u8]) -> Result<bool, Self::Error> {
            Ok(false)
        }
    }

    let doc = rhapsode::text::DocumentId(99);
    let station = 1u32;
    let op_limit = 500_000u32;
    let limits = TextLimits::default();
    let manifest = Manifest::empty(doc, [(station, 16)].into(), limits, op_limit).unwrap();

    // Capture the real initial checkpoint bytes to extract the exact header + manifest prefix.
    let saved = Rc::new(RefCell::new(Vec::new()));
    let _ = DurableText::create(
        manifest.clone(),
        Writer::assume_exclusive(station),
        SharedStore(Rc::clone(&saved)),
    )
    .unwrap();
    let valid_ckpt = saved.borrow().clone();
    // Layout of valid empty checkpoint:
    //   [0..7]   RHAP\x01\x04\x05
    //   [7..23]  document
    //   [23..27] body_len
    //   [27..31] station
    //   [31..end-24] manifest.encoding
    //   [end-24..end-16] revision (0)
    //   [end-16..end-12] decisions count (0)
    //   [end-12..end-8]  snapshot inserted count (0)
    //   [end-8..end-4]   snapshot removed count (0)
    //   [end-4..end]     CRC32
    let prefix = &valid_ckpt[..valid_ckpt.len() - 24];

    // Forge a valid-CRC32 checkpoint declaring 500_000 decisions (each 28 bytes = 14 MB),
    // where the very last decision has invalid UTF-8 (1 byte: 0xff).
    // Without preflight, `decisions.try_reserve_exact(500_000)` reserves ~36 MiB before row 0!
    let count = 500_000u32;
    let mut forged = Vec::with_capacity(prefix.len() + 8 + 4 + count as usize * 28 + 32);
    forged.extend_from_slice(prefix);
    forged.extend_from_slice(&0u64.to_be_bytes()); // revision
    forged.extend_from_slice(&count.to_be_bytes());
    for i in 0..count {
        forged.extend_from_slice(&0u64.to_be_bytes()); // base_revision
        forged.extend_from_slice(&0u32.to_be_bytes()); // start
        forged.extend_from_slice(&0u32.to_be_bytes()); // end
        forged.extend_from_slice(&0u32.to_be_bytes()); // before
        forged.extend_from_slice(&0u32.to_be_bytes()); // after
        if i + 1 == count {
            forged.extend_from_slice(&1u32.to_be_bytes());
            forged.push(0xff); // invalid UTF-8 on final decision
        } else {
            forged.extend_from_slice(&0u32.to_be_bytes()); // empty replacement
        }
    }
    forged.extend_from_slice(&0u32.to_be_bytes()); // snapshot inserted
    forged.extend_from_slice(&0u32.to_be_bytes()); // snapshot removed
    let body_len = u32::try_from(forged.len() - 27).unwrap();
    forged[23..27].copy_from_slice(&body_len.to_be_bytes());
    let forged = seal(forged);

    // Also test a forged 500_000-decision checkpoint whose decisions are valid UTF-8,
    // followed by a malformed trailing snapshot body.
    let mut bad_snap = Vec::with_capacity(prefix.len() + 8 + 4 + count as usize * 28 + 32);
    bad_snap.extend_from_slice(prefix);
    bad_snap.extend_from_slice(&0u64.to_be_bytes());
    bad_snap.extend_from_slice(&count.to_be_bytes());
    for _ in 0..count {
        bad_snap.extend_from_slice(&[0u8; 28]); // valid 0-byte replacement decisions
    }
    bad_snap.extend_from_slice(&0u32.to_be_bytes()); // snapshot inserted
    bad_snap.extend_from_slice(&0u32.to_be_bytes()); // snapshot removed
    bad_snap.push(0x99); // trailing garbage inside snapshot body
    let body_len = u32::try_from(bad_snap.len() - 27).unwrap();
    bad_snap[23..27].copy_from_slice(&body_len.to_be_bytes());
    let bad_snap = seal(bad_snap);

    // Also test a forged 500_000-decision checkpoint whose final decision exceeds the
    // station's 4 * quota text budget (65 ASCII bytes > 4 * 16).
    let mut over_budget = Vec::with_capacity(prefix.len() + 8 + 4 + count as usize * 28 + 96);
    over_budget.extend_from_slice(prefix);
    over_budget.extend_from_slice(&0u64.to_be_bytes());
    over_budget.extend_from_slice(&count.to_be_bytes());
    for i in 0..count {
        if i + 1 == count {
            over_budget.extend_from_slice(&[0u8; 24]);
            over_budget.extend_from_slice(&65u32.to_be_bytes());
            over_budget.extend_from_slice(&[b'a'; 65]);
        } else {
            over_budget.extend_from_slice(&[0u8; 28]);
        }
    }
    over_budget.extend_from_slice(&0u32.to_be_bytes());
    over_budget.extend_from_slice(&0u32.to_be_bytes());
    let body_len = u32::try_from(over_budget.len() - 27).unwrap();
    over_budget[23..27].copy_from_slice(&body_len.to_be_bytes());
    let over_budget = seal(over_budget);

    for (label, bytes) in [
        ("bad_utf8_decision", forged),
        ("over_budget_decision", over_budget),
        ("bad_snapshot_tail", bad_snap),
    ] {
        let store = StaticStore(bytes);
        let m = manifest.clone();
        let used = allocation_counter::measure(|| {
            let err = DurableText::open(m, Writer::assume_exclusive(station), store).unwrap_err();
            assert_eq!(err.cause().code(), "InvalidFormat", "{label}");
        });
        // The sole allocation is boxing `StartError` (~752 B); `codec::decode` itself
        // rejects before reserving `Vec<Decision>` (~36 MiB for 500k rows).
        assert!(
            used.count_total <= 1 && used.bytes_total <= 2048,
            "hostile 500k-decision checkpoint ({label}) allocated {} times ({} bytes)",
            used.count_total,
            used.bytes_total
        );
    }
}
