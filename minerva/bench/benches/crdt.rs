//! The CRDT wall-time bench rig (S130): two groups over minerva's public
//! surface, each bench a byte-identical deterministic workload. Setup and drop
//! stay outside every timing loop; mutating benches clone prebuilt state in
//! `iter_batched`'s setup, never in the routine.

use core::hint::black_box;
use core::time::Duration;

use criterion::{
    BatchSize, BenchmarkGroup, Criterion, SamplingMode, Throughput, criterion_group,
    criterion_main, measurement::WallTime,
};

use minerva::kairos::TickCounter;
use minerva::metis::{Anchor, Composer, Dot, Locus, Metatheses, Metathesis, RawDot, Rhapsody};
use minerva_bench::{
    Typist, absorb_fixture, absorb_run_fixture, bulk_retract_pair, churned_state, condense_fixture,
    contested_bucket, delta_fixture, divergent_replicas, dotset_pair, owed_fixture, paste_fixture,
    prepend_session, punctured_dotset, recension_fixture, shared_caret_session,
    typing_session_rendered, vv_pair, woven_state,
};

/// An identity literal for the deterministic fixtures; every counter a bench
/// mints here is one-based by construction.
fn d(station: u32, counter: u64) -> Dot {
    Dot::from_parts(station, counter).expect("bench fixture counters are one-based")
}

/// The shared noise posture, one `Criterion` every group is configured from.
///
/// The 3% noise threshold ignores deltas below a laptop's floor (the default 1%
/// is the false-positive machine); the tightened significance and confidence
/// levels cut false "changed" verdicts. Warm-up and measurement times are long
/// enough to settle a per-keystroke workload. Sample size stays at the default.
fn config() -> Criterion {
    Criterion::default()
        .warm_up_time(Duration::from_secs(2))
        .measurement_time(Duration::from_secs(8))
        .noise_threshold(0.03)
        .significance_level(0.01)
        .confidence_level(0.99)
}

// Group `rhapsody`: the sequence-CRDT arcs, mirroring the studio's measured
// shapes.

/// Per-keystroke forward-typing pressure (arc-1 / C8): one iteration types 1024
/// chars, each a seam anchor, a rank mint above the bucket, a compose, and an
/// `order()` read. Flat sampling, since one iteration is long.
fn bench_typing_session(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    group.throughput(Throughput::Elements(1024));
    group.bench_function("typing_session/1024", |b| {
        b.iter_with_large_drop(|| {
            // One order() per keystroke lives inside the builder (the studio's
            // write-plus-render shape); the typist is returned so its teardown
            // lands outside the measured interval.
            typing_session_rendered(black_box(1), black_box(1024))
        });
    });
}

/// Prepend pressure (S127 Before-chain descent): one iteration inserts 512 chars
/// at the document start, each through `anchor_for_visual_insert(None)`. Flat.
fn bench_prepend_session(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    group.throughput(Throughput::Elements(512));
    group.bench_function("prepend_session/512", |b| {
        b.iter_with_large_drop(|| {
            let typist = prepend_session(black_box(1), black_box(512));
            let order = black_box(typist.order());
            (typist, order)
        });
    });
}

/// Shared-caret pressure: one iteration alternates two exchanging writers at one
/// caret for `rounds` rounds. Linear growth across the sweep is the claim, since
/// a seam read that follows the `Before` chain quadruples per doubling. Flat.
fn bench_shared_caret_session(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for rounds in [1_250usize, 2_500, 5_000] {
        group.throughput(Throughput::Elements(2 * rounds as u64));
        group.bench_function(format!("shared_caret_session/{rounds}"), |b| {
            b.iter_with_large_drop(|| shared_caret_session(black_box(rounds)));
        });
    }
}

/// Local paste cost through the shipped composer flow. Setup adopts either an
/// empty document or the 64k churned fixture outside the timed routine; the
/// routine performs exactly `len` current singleton writes at one tail seam.
fn bench_paste_local(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    let churned = churned_state(65_536);
    for (arm, base) in [("fresh", None), ("churned", Some(&churned))] {
        for len in [1_000usize, 10_000, 100_000] {
            group.throughput(Throughput::Elements(len as u64));
            group.bench_function(format!("paste_local/{arm}/{len}"), |b| {
                b.iter_batched(
                    || {
                        base.map_or_else(
                            || Typist::new(2),
                            |state| Typist::adopt_state(2, state.clone()),
                        )
                    },
                    |mut typist| {
                        let _ = typist.paste_at_tail(black_box(len));
                        typist
                    },
                    BatchSize::LargeInput,
                );
            });
        }
    }
}

/// Local paste cost through the run door (R-19): the same seam and the same
/// backgrounds as `bench_paste_local`, the routine one reservation, one
/// `weave_run`, one composed delta.
fn bench_paste_local_run(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    let churned = churned_state(65_536);
    for (arm, base) in [("fresh", None), ("churned", Some(&churned))] {
        for len in [1_000usize, 10_000, 100_000] {
            group.throughput(Throughput::Elements(len as u64));
            group.bench_function(format!("paste_local_run/{arm}/{len}"), |b| {
                b.iter_batched(
                    || {
                        base.map_or_else(
                            || Typist::new(2),
                            |state| Typist::adopt_state(2, state.clone()),
                        )
                    },
                    |mut typist| {
                        let _ = typist.paste_at_tail_run(black_box(len));
                        typist
                    },
                    BatchSize::LargeInput,
                );
            });
        }
    }
}

/// Receive-side paste cost: one foreign station's witnessed batch folded into
/// a fresh or 64k churned fixture. The zero-length rows price the pair
/// contract's fixed context cost, including every prior removal; batch
/// construction stays outside timing. The fixture stays the per-key composed
/// batch (its skeleton is the same maximal chain run a run-composed delta
/// carries), so this arm prices the receiving fold's run arm against an
/// unchanged input across sessions.
fn bench_paste_absorb(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    let fresh = minerva::metis::Dotted::new();
    let churned = churned_state(65_536);
    for (arm, base) in [("fresh", &fresh), ("churned", &churned)] {
        for len in [0usize, 1_000, 10_000, 100_000] {
            let (_, delta) = paste_fixture(base, 2, len);
            group.throughput(Throughput::Elements(len.max(1) as u64));
            group.bench_function(format!("paste_absorb/{arm}/{len}"), |b| {
                b.iter_batched(
                    || base.clone(),
                    |mut local| {
                        local.merge_from(black_box(&delta));
                        local
                    },
                    BatchSize::LargeInput,
                );
            });
        }
    }
}

/// Cold document-order read: a prebuilt rhapsody, `order()` per iteration (the
/// maintained-index walk, arc-1 read side), swept across document sizes so the
/// per-element rate exposes the walk's growth law at editor scale (S181).
fn bench_order_cold(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(n as u64));
        let state = woven_state(1, n);
        let store = state.store().clone();
        group.bench_function(format!("order_cold/{n}"), |b| {
            b.iter_with_large_drop(|| black_box(black_box(&store).order()));
        });
    }
}

/// The windowed order read AT document size (S183, arc 9): resume the lazy
/// walk immediately after the mid-document element and take a 100-element
/// viewport. The pair with `order_cold`: the whole-order read is linear in
/// the document, the windowed read pays the `O(log n)` resume plus the
/// window, so the swept rate should stay flat where `order_cold` grows.
fn bench_order_window(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(100));
        let state = woven_state(1, n);
        let store = state.store().clone();
        let mid = d(1, (n / 2) as u64);
        group.bench_function(format!("order_window/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(&store)
                    .order_walk_after(black_box(mid))
                    .expect("the mid-document element is placed")
                    .take(100)
                    .collect::<Vec<_>>()
            });
        });
    }
}

/// The windowed read's recorded residual (S183): draining PAST the document
/// end climbs the resume point's whole ancestor chain (each level a few map
/// lookups, nothing yielded), so a terminal window on a chain-shaped document
/// pays a depth-proportional walk, measured at roughly twice an `order_cold`
/// pass. A caller that knows its visible length avoids the drain by not
/// polling past it; this point keeps the residual's number on the record.
fn bench_order_window_tail_drain(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(100));
        let state = woven_state(1, n);
        let store = state.store().clone();
        let tail = d(1, (n - 100) as u64);
        group.bench_function(format!("order_window_tail_drain/{n}"), |b| {
            b.iter(|| {
                black_box(&store)
                    .order_walk_after(black_box(tail))
                    .expect("the tail element is placed")
                    .count()
            });
        });
    }
}

/// The positional reads AT document size (S200, arc 11 phase three): the
/// element at a mid-document offset, its offset back, and a 100-element
/// scroll-up window off the document end, each an `O(log)` descent of the
/// order thread's aggregates. The before number is `order_cold`: before
/// the thread, every one of these cost a whole `order()` pass plus a scan,
/// so the pair with that point is the read the arc bought. Flat across
/// sizes is the claim.
fn bench_positional_reads(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        let state = woven_state(1, n);
        let store = state.store().clone();
        let mid = d(1, (n / 2) as u64);
        group.throughput(Throughput::Elements(1));
        group.bench_function(format!("order_at/{n}"), |b| {
            b.iter(|| black_box(&store).order_at(black_box(n / 2)));
        });
        group.bench_function(format!("offset_of/{n}"), |b| {
            b.iter(|| black_box(&store).offset_of(black_box(mid)));
        });
        group.throughput(Throughput::Elements(100));
        group.bench_function(format!("reverse_window/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(&store)
                    .order_walk_rev()
                    .take(100)
                    .collect::<Vec<_>>()
            });
        });
    }
}

/// The deep-seam merges (S200): 64 low-rank siblings under one early
/// anchor, folded once and as 64 one-dot deltas. Every insertion resolves
/// a document-deep region boundary through the maintained endpoint forest,
/// never an anchor-spine walk or whole-document rebuild.
fn bench_deep_seam_merge(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(64));
        let state = woven_state(1, n);
        let mut seam = Rhapsody::new();
        for i in 1..=64u64 {
            let rank = minerva::kairos::Kairos::new(0, u16::try_from(i).unwrap(), 9, 0u16);
            assert!(seam.weave(
                d(9, i),
                Locus {
                    anchor: Anchor::After(RawDot::new(1, 1)),
                    rank,
                }
            ));
        }
        let split: Vec<minerva::metis::Dotted<Rhapsody>> = (1..=64u64)
            .map(|i| {
                let mut one = Rhapsody::new();
                let rank = minerva::kairos::Kairos::new(0, u16::try_from(i).unwrap(), 9, 0u16);
                assert!(one.weave(
                    d(9, i),
                    Locus {
                        anchor: Anchor::After(RawDot::new(1, 1)),
                        rank,
                    }
                ));
                minerva::metis::Dotted::from_store(one)
            })
            .collect();
        let delta = minerva::metis::Dotted::from_store(seam);
        group.bench_function(format!("deep_seam_merge/{n}"), |b| {
            b.iter_batched(
                || state.clone(),
                |mut local| {
                    local.merge_from(&delta);
                    local
                },
                BatchSize::LargeInput,
            );
        });
        group.bench_function(format!("deep_seam_merge_split/{n}"), |b| {
            b.iter_batched(
                || state.clone(),
                |mut local| {
                    for one in &split {
                        local.merge_from(one);
                    }
                    local
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// Builds independent deep sibling gaps and one split delta per gap. Each
/// insertion needs a different document-deep predecessor endpoint, the
/// shape that defeated the seam-local fallback in the fifth gate review.
fn scattered_deep_seams(
    n: usize,
    seams: usize,
) -> (
    minerva::metis::Dotted<Rhapsody>,
    Vec<minerva::metis::Dotted<Rhapsody>>,
) {
    let depth = (n / seams).saturating_sub(3).max(2);
    let mut state = Rhapsody::new();
    let mut deltas = Vec::with_capacity(seams);
    let mut next = 1u64;
    for seam in 0..seams {
        let anchor = d(1, next);
        next += 1;
        assert!(state.weave(
            anchor,
            Locus {
                anchor: Anchor::Origin,
                rank: minerva::kairos::Kairos::new(seam as u64, 0, 1, 0u16),
            }
        ));
        let predecessor = d(1, next);
        next += 1;
        assert!(state.weave(
            predecessor,
            Locus {
                anchor: Anchor::After(anchor.into()),
                rank: minerva::kairos::Kairos::new(300, 0, 1, 0u16),
            }
        ));
        let mut tail = predecessor;
        for _ in 1..depth {
            let dot = d(1, next);
            next += 1;
            assert!(state.weave(
                dot,
                Locus {
                    anchor: Anchor::After(tail.into()),
                    rank: minerva::kairos::Kairos::new(next, 0, 1, 0u16),
                }
            ));
            tail = dot;
        }
        let successor = d(1, next);
        next += 1;
        assert!(state.weave(
            successor,
            Locus {
                anchor: Anchor::After(anchor.into()),
                rank: minerva::kairos::Kairos::new(100, 0, 1, 0u16),
            }
        ));

        let mut one = Rhapsody::new();
        assert!(one.weave(
            d(9, seam as u64 + 1),
            Locus {
                anchor: Anchor::After(anchor.into()),
                rank: minerva::kairos::Kairos::new(200, 0, 9, 0u16),
            }
        ));
        deltas.push(minerva::metis::Dotted::from_store(one));
    }
    (minerva::metis::Dotted::from_store(state), deltas)
}

fn bench_scattered_deep_seam_merge(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    const SEAMS: usize = 32;
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(SEAMS as u64));
        let (state, deltas) = scattered_deep_seams(n, SEAMS);
        group.bench_function(format!("deep_seam_merge_scattered/{n}"), |b| {
            b.iter_batched(
                || state.clone(),
                |mut local| {
                    for delta in &deltas {
                        local.merge_from(delta);
                    }
                    local
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// The repair-storm merge (S200, the gate review's fourth-round point): 64
/// chain-continuation elements delivered as one-dot deltas with every
/// adjacent pair swapped (child before anchor), so half the deltas park
/// dangling and the other half repair them, the maximally repair-heavy
/// honest arrival order. Repaired regions thread incrementally in walk
/// order (one repaired slot costs `O(log document)`, never a rebuild), so
/// this prices delta-shaped work per element; the per-repair rebuild it
/// replaces cost one `order_cold`-class walk per swapped pair.
fn bench_repair_merge(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(64));
        let state = woven_state(1, n);
        let deltas: Vec<minerva::metis::Dotted<Rhapsody>> = (0..32u64)
            .flat_map(|pair| {
                let first = n as u64 + 2 * pair + 1;
                let second = first + 1;
                // The swapped pair: the child (anchored at `first`) ships
                // before its anchor.
                [second, first].into_iter().map(move |index| {
                    let anchor = if index == first {
                        RawDot::new(1, index - 1)
                    } else {
                        RawDot::new(1, first)
                    };
                    let rank = minerva::kairos::Kairos::new(1_000_000 + index, 0, 1, 0u16);
                    let mut one = Rhapsody::new();
                    assert!(one.weave(
                        d(1, index),
                        Locus {
                            anchor: Anchor::After(anchor),
                            rank,
                        }
                    ));
                    minerva::metis::Dotted::from_store(one)
                })
            })
            .collect();
        group.bench_function(format!("repair_merge/{n}"), |b| {
            b.iter_batched(
                || state.clone(),
                |mut local| {
                    for one in &deltas {
                        local.merge_from(one);
                    }
                    local
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// Per-keystroke write cost AT document size (S181): a typist adopts a prebuilt
/// `n`-element document and types 64 chars at the tail through the facade
/// (seam anchor, rank mint, compose). The composed write path merges the delta
/// into the held state, so its per-keystroke cost is a function of `n`; the
/// swept rate is the scale probe's headline number.
fn bench_typing_at_size(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(64));
        let state = woven_state(1, n);
        // The caret starts at the prebuilt document's tail: station 1 typed the
        // contiguous chain 1..=n, so the tail dot is (1, n) by construction (no
        // O(n) order() read needed to find it).
        let tail = Some(d(1, n as u64));
        group.bench_function(format!("typing_at_size/{n}+64"), |b| {
            b.iter_batched_ref(
                || Typist::adopt_state(2, state.clone()),
                |typist| {
                    let mut caret = tail;
                    for _ in 0..64 {
                        caret = Some(typist.insert_visual(black_box(caret)));
                    }
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// Per-remote-keystroke receive cost AT document size (S181): a peer's
/// one-keystroke delta merged into a prebuilt `n`-element state through the
/// PURE fold. Kept beside the in-place variant as the arc-8 before/after
/// pair; `Composer::absorb` ran this shape until S182.
fn bench_absorb_delta(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let (state, delta) = absorb_fixture(n);
        group.bench_function(format!("absorb_delta/{n}"), |b| {
            b.iter_with_large_drop(|| black_box(black_box(&state).merge(black_box(&delta))));
        });
    }
}

/// The same receive fold in place (S182, arc 8): `merge_from` of the same
/// one-keystroke delta into the same prebuilt state, the shape
/// `Composer::absorb` and `compose` run since S182. The clone happens in
/// `iter_batched_ref`'s setup, outside the timing loop, so the measured
/// routine is the fold alone.
fn bench_absorb_delta_in_place(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let (state, delta) = absorb_fixture(n);
        group.bench_function(format!("absorb_delta_in_place/{n}"), |b| {
            b.iter_batched_ref(
                || state.clone(),
                |local| local.merge_from(black_box(&delta)),
                BatchSize::LargeInput,
            );
        });
    }
}

/// The page-boundary absorb run (S205, the gate review's demanded
/// instrument): 192 consecutive singleton remote deltas folded in place,
/// crossing three occupancy page births. The plane's tail-birth push
/// keeps each boundary O(1); the whole-fiber rebuild it replaced made
/// this shape cumulatively quadratic in the fiber.
fn bench_absorb_page_boundary_run(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(192));
        let (state, deltas) = absorb_run_fixture(n);
        group.bench_function(format!("absorb_page_boundary_run/{n}+192"), |b| {
            b.iter_batched_ref(
                || state.clone(),
                |local| {
                    for delta in &deltas {
                        local.merge_from(black_box(delta));
                    }
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// The contested-bucket insert (arc 11's shaped bench): weave 64 more
/// siblings into a bucket already holding `k`, every rank ascending so each
/// insert lands at the bucket's front and pays the whole `Vec` shift, the
/// maintained index's worst case. The pair with `typing_at_size` (the
/// chain shape, `O(log n)` per insert) is the point: sibling contention at
/// ONE anchor is where the flat bucket's `O(b)` bites, and the run-tree
/// cure enters on this number if it ever grows teeth at editor scale.
fn bench_siblings_at_one_anchor(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for k in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(64));
        let bucket = contested_bucket(1, k);
        group.bench_function(format!("siblings_at_one_anchor/{k}+64"), |b| {
            b.iter_batched_ref(
                || {
                    let clock =
                        minerva::kairos::Clock::with_default_config(TickCounter::new(), 2).unwrap();
                    // Start the fresh station's ranks ABOVE the bucket's
                    // ceiling so every timed weave lands at the front (the
                    // worst case this point exists to time).
                    for _ in 0..k {
                        let _ = clock.now(0u16);
                    }
                    (bucket.clone(), clock)
                },
                |(rhapsody, clock)| {
                    for index in 1..=64u64 {
                        let rank = clock.now(0u16);
                        assert!(rhapsody.weave(
                            d(2, index),
                            Locus {
                                anchor: Anchor::Origin,
                                rank,
                            },
                        ));
                    }
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// The owed-delta read AT document size (arc 10): `delta_for` against a peer
/// one keystroke behind and against a fully caught-up peer, swept across
/// document sizes. The read rebuilds the store-support set, walks the context
/// difference, and (post-S190, soundly) ships the ordering skeleton whole, so
/// both cases are expected linear in the document per probe; the caught-up
/// case is the steady-state floor an idle anti-entropy round pays per peer.
fn bench_owed_at_size(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let (state, one_behind, caught_up) = owed_fixture(n);
        group.bench_function(format!("owed_one_behind/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(black_box(&state).delta_for(black_box(&one_behind)))
            });
        });
        group.bench_function(format!("owed_caught_up/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(black_box(&state).delta_for(black_box(&caught_up)))
            });
        });
        // The witnessed pair (the arc-10 cure): the same two peers, each also
        // stating its recording possession. The single-author fixture has no
        // deletions, so a peer's woven set IS its context, and the honest
        // witness is the same set. The pair with the bare points above is the
        // before/after, the absorb_delta / absorb_delta_in_place shape.
        group.bench_function(format!("owed_one_behind_witnessed/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(
                    black_box(&state)
                        .delta_for_witnessed(black_box(&one_behind), black_box(&one_behind)),
                )
            });
        });
        group.bench_function(format!("owed_caught_up_witnessed/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(
                    black_box(&state)
                        .delta_for_witnessed(black_box(&caught_up), black_box(&caught_up)),
                )
            });
        });
    }
}

/// The recension replay AT document size (PRD 0022, the stage-C cost
/// model): resolving an `n`-char document under a movement record of
/// `n / 64` testimonies (the honest reorganization shape). One eager
/// replay: testimony sort, cycle walks, and the `from_parts` rebuild of
/// the derived coordinates; expected `O(n log n)`-ish in the document per
/// call, the number the incremental-recension arc (PRD 0022 R7) watches.
fn bench_recension_at_size(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let (state, moves) = recension_fixture(n);
        group.bench_function(format!("recension/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(black_box(state.store()).recension(black_box(&moves)))
            });
        });
    }
}

/// The maintained recension across typing (PRD 0022 R7 fired, S203): 64
/// keystrokes woven into a prebuilt `n`-element state under the same
/// `n / 64`-testimony record, each followed by one `Recension::collate`.
/// The per-keystroke cost the eager `recension/{n}` point prices at
/// document scale; expected flat-ish (a birth folds through the performed
/// store's own incremental insertion, and the record scan is constant in
/// the document).
fn bench_collate_typing(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(64));
        let (state, moves) = recension_fixture(n);
        let text = state.store().clone();
        let view = text.recension(&moves);
        let clock = minerva::kairos::Clock::with_default_config(TickCounter::new(), 2).unwrap();
        group.bench_function(format!("collate_typing/{n}+64"), |b| {
            b.iter_batched_ref(
                || (text.clone(), view.clone()),
                |(text, view)| {
                    let mut caret = d(1, n as u64);
                    for i in 1..=64u64 {
                        let dot = d(2, i);
                        assert!(text.weave(
                            dot,
                            Locus {
                                anchor: Anchor::After(black_box(caret).into()),
                                rank: clock.now(0u16),
                            }
                        ));
                        caret = dot;
                        view.collate(black_box(text), black_box(&moves));
                    }
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// The maintained recension across one move event (the editor's `:move`):
/// a fresh top-rank testimony targeting the document's three-quarter
/// point, collated once. Under the fixture's record the chain is already
/// broken every 64 elements, so the re-placed reading region is
/// block-shaped (the honest line-move shape): this prices the common
/// move event. The virgin-chain worst case is `collate_move_suffix`.
fn bench_collate_move(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let (state, moves) = recension_fixture(n);
        let text = state.store().clone();
        let view = text.recension(&moves);
        let clock = minerva::kairos::Clock::with_default_config(TickCounter::new(), 9).unwrap();
        // The fixture's testimonies minted from the same station; observe a
        // fixture rank so the fresh move outranks the whole record (the
        // honest live mint, no unwind).
        for testimony in moves.testimonies() {
            clock.observe(testimony.to.rank);
        }
        let target = RawDot::new(1, (3 * n / 4) as u64);
        let destination = RawDot::new(1, (n / 4) as u64);
        group.bench_function(format!("collate_move/{n}"), |b| {
            b.iter_batched_ref(
                || (moves.clone(), view.clone()),
                |(record, view)| {
                    assert!(record.insert(
                        black_box(d(9, 999_983)),
                        Metathesis {
                            target: black_box(target),
                            to: Locus {
                                anchor: Anchor::After(black_box(destination)),
                                rank: clock.now(0u16),
                            },
                        }
                    ));
                    view.collate(black_box(&text), black_box(record));
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// The first move into a virgin chain: an empty record, so the target's
/// reading region is the document's whole trailing quarter (every
/// follower anchors through it), the collation's honest worst case. The
/// region re-places at slot granularity, `O(region log document)`, still
/// bounded under one eager replay by the parity cap; a fragment-level
/// region splice in the order thread is the named next cure if a
/// consumer's number ever bites here.
fn bench_collate_move_suffix(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let state = woven_state(1, n);
        let text = state.store().clone();
        let empty = minerva::metis::Metatheses::new();
        let view = text.recension(&empty);
        let clock = minerva::kairos::Clock::with_default_config(TickCounter::new(), 9).unwrap();
        let target = RawDot::new(1, (3 * n / 4) as u64);
        group.bench_function(format!("collate_move_suffix/{n}"), |b| {
            b.iter_batched_ref(
                || (empty.clone(), view.clone()),
                |(record, view)| {
                    assert!(record.insert(
                        black_box(d(9, 999_983)),
                        Metathesis {
                            target: black_box(target),
                            to: Locus {
                                anchor: Anchor::Origin,
                                rank: clock.now(0u16),
                            },
                        }
                    ));
                    view.collate(black_box(&text), black_box(record));
                },
                BatchSize::LargeInput,
            );
        });
    }
}

/// One chain-block relocation expressed as the consumer's two replay phases:
/// move the block root, then move the first boundary straggler back to close
/// the extraction seam. The sequential arm materializes both intermediate
/// regions; the batch arm preserves the intermediate placement reads in its
/// topology view and materializes the final recension once.
fn bench_collate_move_recipe(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    let n = 2048usize;
    let text = woven_state(1, n).store().clone();
    let empty = Metatheses::new();
    let reading = text.recension(&empty);
    let target = RawDot::new(1, 3 * n as u64 / 4);
    let straggler = RawDot::new(1, target.counter + 32);
    let destination = RawDot::new(1, n as u64 / 4);
    let closing_tail = RawDot::new(1, target.counter - 1);
    group.throughput(Throughput::Elements(2));

    group.bench_function("collate_move_recipe/sequential/2048", |b| {
        b.iter_batched_ref(
            || {
                (
                    Composer::new(9),
                    reading.clone(),
                    minerva::kairos::Clock::with_default_config(TickCounter::new(), 9).unwrap(),
                )
            },
            |(moves, reading, clock)| {
                for (moving, anchor) in [
                    (target, reading.anchor_for_visual_insert(Some(destination))),
                    (straggler, Anchor::After(closing_tail)),
                ] {
                    if let Some(child) = reading.children_of(anchor).next()
                        && let Some(locus) = reading.locus(child)
                    {
                        clock.observe(locus.rank);
                    }
                    let to = Locus {
                        anchor,
                        rank: clock.now(0u16),
                    };
                    let _ = moves.compose_super(
                        |dot| Metatheses::singleton(dot, Metathesis { target: moving, to }),
                        |held| held.moves_of(moving),
                    );
                    reading.collate(black_box(&text), moves.state().store());
                }
            },
            BatchSize::LargeInput,
        );
    });

    group.bench_function("collate_move_recipe/batched/2048", |b| {
        b.iter_batched_ref(
            || {
                (
                    Composer::new(9),
                    reading.clone(),
                    minerva::kairos::Clock::with_default_config(TickCounter::new(), 9).unwrap(),
                )
            },
            |(moves, reading, clock)| {
                reading
                    .with_movement_batch(black_box(&text), moves, |batch| {
                        let first_anchor = batch.anchor_for_visual_insert(Some(destination));
                        for (moving, anchor) in [
                            (target, first_anchor),
                            (straggler, Anchor::After(closing_tail)),
                        ] {
                            if let Some(child) = batch.children_of(anchor).next()
                                && let Some(locus) = batch.locus(child)
                            {
                                clock.observe(locus.rank);
                            }
                            let _ = batch
                                .move_to(
                                    moving,
                                    Locus {
                                        anchor,
                                        rank: clock.now(0u16),
                                    },
                                )
                                .expect("the normalized recipe is strictly forward and acyclic");
                        }
                    })
                    .expect("the fixture is fully placed");
            },
            BatchSize::LargeInput,
        );
    });
}

/// The churned-document keystroke (the alma COLLAB-9 shape, S205): the
/// visible plane is nearly all have-set exceptions above a punched floor,
/// so the collation's possession scans pay a membership probe per
/// exception on EVERY call, however small the change. The record is
/// empty, isolating the scan term from the move machinery; the `compact`
/// arm types into an undeleted document of the same woven size, so the
/// arms' difference is the visible plane's scan share (the per-diff
/// attribution R-30 named as this residual's first measurement).
fn bench_collate_churn(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(64));
        let empty = minerva::metis::Metatheses::new();
        let clock = minerva::kairos::Clock::with_default_config(TickCounter::new(), 2).unwrap();
        for (arm, text) in [
            ("churned", churned_state(n).store().clone()),
            ("compact", woven_state(1, n).store().clone()),
            // The typist's station (2) sorts BELOW the document's (9),
            // so every 64th keystroke births an occupancy page ahead of
            // the document's fibers: the cross-station shape whose row
            // shifts the gate review priced quadratic on the flat
            // vector (station partitioning makes it structurally
            // identical to the compact arm).
            ("foreign", woven_state(9, n).store().clone()),
        ] {
            let view = text.recension(&empty);
            let caret_start = text.order().last().copied().expect("a live tail");
            group.bench_function(format!("collate_churn/{arm}/{n}+64"), |b| {
                b.iter_batched_ref(
                    || (text.clone(), view.clone()),
                    |(text, view)| {
                        let mut caret = caret_start;
                        for i in 1..=64u64 {
                            let dot = d(2, i);
                            assert!(text.weave(
                                dot,
                                Locus {
                                    anchor: Anchor::After(black_box(caret).into()),
                                    rank: clock.now(0u16),
                                }
                            ));
                            caret = dot;
                            view.collate(black_box(text), black_box(&empty));
                        }
                    },
                    BatchSize::LargeInput,
                );
            });
        }
    }
}

/// The bulk retirement (the gate review's demanded instrument): one
/// retract supersedes the document's middle half, so whole occupancy
/// pages die in a single collation. The batched settle makes this one
/// linear merge per plane; the per-row removal it replaced was
/// quadratic in the retired pages.
fn bench_collate_bulk_retract(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let empty = minerva::metis::Metatheses::new();
        let (full, retracted) = bulk_retract_pair(n);
        let view = full.recension(&empty);
        group.bench_function(format!("collate_bulk_retract/{n}"), |b| {
            b.iter_batched_ref(
                || view.clone(),
                |view| view.collate(black_box(&retracted), black_box(&empty)),
                BatchSize::LargeInput,
            );
        });
    }
}

/// The caught-up collation: nothing changed since the last call, the
/// steady-state floor a per-event consumer pays when no move traffic is
/// in flight. Expected nanoseconds, flat (three possession-mark diffs
/// plus one record scan).
fn bench_collate_idle(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [4096usize, 16384, 65536] {
        group.throughput(Throughput::Elements(1));
        let (state, moves) = recension_fixture(n);
        let text = state.store().clone();
        let mut view = text.recension(&moves);
        group.bench_function(format!("collate_idle/{n}"), |b| {
            b.iter(|| view.collate(black_box(&text), black_box(&moves)));
        });
    }
}

/// Divergent-merge pressure: two prebuilt replicas that each composed 1024
/// elements concurrently off a shared prefix, folded by `merge`. Flat, large
/// input; the routine clones the prebuilt pair in setup, never in the fold.
fn bench_merge_divergent(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    group.throughput(Throughput::Elements(2 * 1024));
    let (left, right) = divergent_replicas(1024);
    group.bench_function("merge_divergent/2x1024", |b| {
        // `iter_batched_ref`: the cloned pair is BORROWED by the routine and
        // dropped by criterion after measurement, and the merged output is
        // collected and dropped outside too, so neither teardown is timed.
        b.iter_batched_ref(
            || (left.clone(), right.clone()),
            |(l, r)| black_box(black_box(&*l).merge(black_box(&*r))),
            BatchSize::LargeInput,
        );
    });
}

/// Wire encode: `to_bytes` of a prebuilt store, as a byte rate, swept to the
/// editor-scale snapshot (S181: a 65536-element document is the late-joiner
/// frame, ~2.7 MB at the v2 42-bytes-per-locus shape).
fn bench_wire_encode(group: &mut BenchmarkGroup<'_, WallTime>) {
    // Sampling mode is group-scoped and persists from the previous
    // registration; reset it, since Flat is only for the session benches.
    group.sampling_mode(SamplingMode::Auto);
    for n in [2048usize, 65536] {
        let state = woven_state(1, n);
        let store = state.store().clone();
        let len = store
            .to_bytes()
            .expect("bounded benchmark state encodes")
            .len();
        group.throughput(Throughput::Bytes(len as u64));
        group.bench_function(format!("wire_encode/{n}"), |b| {
            b.iter_with_large_drop(|| black_box(black_box(&store).to_bytes()));
        });
    }
}

/// Wire decode: `from_bytes` of a prebuilt frame, as a byte rate, swept to the
/// editor-scale snapshot (the late-joiner's parse cost).
fn bench_wire_decode(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [2048usize, 65536] {
        let frame = woven_state(1, n)
            .store()
            .to_bytes()
            .expect("bounded benchmark state encodes");
        group.throughput(Throughput::Bytes(frame.len() as u64));
        group.bench_function(format!("wire_decode/{n}"), |b| {
            b.iter_with_large_drop(|| black_box(Rhapsody::from_bytes(black_box(&frame))).unwrap());
        });
    }
}

/// Snapshot encode (PRD 0023): the run-compressed sibling frame over the
/// same documents as `wire_encode`, as a byte rate of the frame it emits.
/// A single-author forward-typed document is one maximal chain, the
/// codec's best case; the honest two-author coalescing shape is pinned
/// deterministically in the scale probe.
fn bench_snapshot_encode(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [2048usize, 65536] {
        let state = woven_state(1, n);
        let store = state.store().clone();
        let len = store
            .to_snapshot_bytes()
            .expect("bounded benchmark state encodes")
            .len();
        group.throughput(Throughput::Bytes(len as u64));
        group.bench_function(format!("snapshot_encode/{n}"), |b| {
            b.iter_with_large_drop(|| black_box(black_box(&store).to_snapshot_bytes()));
        });
    }
}

/// Snapshot decode: `from_snapshot_bytes` of a prebuilt frame, as a byte
/// rate (the late-joiner's parse cost through the proven core, the rank
/// column re-expanded through the clock successor rule).
fn bench_snapshot_decode(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Auto);
    for n in [2048usize, 65536] {
        let frame = woven_state(1, n)
            .store()
            .to_snapshot_bytes()
            .expect("bounded benchmark state encodes");
        group.throughput(Throughput::Bytes(frame.len() as u64));
        group.bench_function(format!("snapshot_decode/{n}"), |b| {
            b.iter_with_large_drop(|| {
                black_box(Rhapsody::from_snapshot_bytes(black_box(&frame))).unwrap()
            });
        });
    }
}

/// Condense pressure: a prebuilt store with a 1024-element fully deleted
/// unbranched chain hanging off a live prefix, and the `Retired` witness built once
/// outside. The routine clones the prebuilt state in setup and condenses.
fn bench_condense(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.sampling_mode(SamplingMode::Flat);
    group.throughput(Throughput::Elements(1024));
    let (state, retired) = condense_fixture(1024);
    group.bench_function("condense/1024-dead", |b| {
        // `iter_batched_ref`: the cloned store is borrowed mutably and dropped
        // by criterion after measurement, outside the timed routine.
        b.iter_batched_ref(
            || state.store().clone(),
            |rhapsody| black_box(rhapsody.condense(black_box(&retired))),
            BatchSize::LargeInput,
        );
    });
}

// Group `lattice`: the fold surface.

/// Have-set merge: two prebuilt interleaved dot sets over 32 stations x 64 dots
/// (exceptions present), joined.
fn bench_dotset_merge(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.throughput(Throughput::Elements(32 * 64));
    let (a, b_set) = dotset_pair(32, 64);
    group.bench_function("dotset_merge/32x64", |b| {
        b.iter_with_large_drop(|| black_box(black_box(&a).merge(black_box(&b_set))));
    });
}

/// Have-set intersect: the same inputs, met.
fn bench_dotset_intersect(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.throughput(Throughput::Elements(32 * 64));
    let (a, b_set) = dotset_pair(32, 64);
    group.bench_function("dotset_intersect/32x64", |b| {
        b.iter_with_large_drop(|| black_box(black_box(&a).intersect(black_box(&b_set))));
    });
}

/// Two copies of a 100,000-dot document, each with its own deletion near the
/// start: almost every dot is an exception, in one run.
fn bench_dotset_punctured(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.throughput(Throughput::Elements(1));
    let (a, b_set) = (punctured_dotset(100_000, 2), punctured_dotset(100_000, 3));
    let union = a.merge(&b_set);
    group.bench_function("dotset_merge/1-hole-100000", |b| {
        b.iter_with_large_drop(|| black_box(black_box(&a).merge(black_box(&b_set))));
    });
    group.bench_function("dotset_covers/1-hole-100000", |b| {
        b.iter(|| black_box(&union).covers(black_box(&b_set)));
    });
}

/// Version-vector difference: two prebuilt 64-station vectors, the co-Heyting
/// residual.
fn bench_vv_difference(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.throughput(Throughput::Elements(64));
    let (a, b_vv) = vv_pair(64);
    group.bench_function("vv_difference/64", |b| {
        b.iter_with_large_drop(|| black_box(black_box(&a).difference(black_box(&b_vv))));
    });
}

/// The arc-2 comparison: `delta_for` against a peer's exact context versus
/// `delta_for_since` against its witnessed cut, over one prebuilt 1024-element
/// state. The pair is the point.
fn bench_delta_pair(group: &mut BenchmarkGroup<'_, WallTime>) {
    group.throughput(Throughput::Elements(1024));
    let (state, peer_context, peer_cut) = delta_fixture(1024);
    group.bench_function("delta_for/1024", |b| {
        b.iter_with_large_drop(|| black_box(black_box(&state).delta_for(black_box(&peer_context))));
    });
    group.bench_function("delta_for_since/1024", |b| {
        b.iter_with_large_drop(|| {
            black_box(black_box(&state).delta_for_since(black_box(&peer_cut)))
        });
    });
}

/// The `rhapsody` group: the sequence-CRDT arcs.
fn rhapsody(c: &mut Criterion) {
    let mut group = c.benchmark_group("rhapsody");
    bench_typing_session(&mut group);
    bench_prepend_session(&mut group);
    bench_shared_caret_session(&mut group);
    bench_paste_local(&mut group);
    bench_paste_local_run(&mut group);
    bench_paste_absorb(&mut group);
    bench_typing_at_size(&mut group);
    bench_absorb_delta(&mut group);
    bench_absorb_delta_in_place(&mut group);
    bench_absorb_page_boundary_run(&mut group);
    bench_owed_at_size(&mut group);
    bench_recension_at_size(&mut group);
    bench_collate_typing(&mut group);
    bench_collate_move(&mut group);
    bench_collate_move_suffix(&mut group);
    bench_collate_move_recipe(&mut group);
    bench_collate_churn(&mut group);
    bench_collate_bulk_retract(&mut group);
    bench_collate_idle(&mut group);
    bench_siblings_at_one_anchor(&mut group);
    bench_order_cold(&mut group);
    bench_order_window(&mut group);
    bench_order_window_tail_drain(&mut group);
    bench_positional_reads(&mut group);
    bench_deep_seam_merge(&mut group);
    bench_scattered_deep_seam_merge(&mut group);
    bench_repair_merge(&mut group);
    bench_merge_divergent(&mut group);
    bench_wire_encode(&mut group);
    bench_wire_decode(&mut group);
    bench_snapshot_encode(&mut group);
    bench_snapshot_decode(&mut group);
    bench_condense(&mut group);
    group.finish();
}

/// The `lattice` group: the fold surface.
fn lattice(c: &mut Criterion) {
    let mut group = c.benchmark_group("lattice");
    bench_dotset_merge(&mut group);
    bench_dotset_intersect(&mut group);
    bench_dotset_punctured(&mut group);
    bench_vv_difference(&mut group);
    bench_delta_pair(&mut group);
    group.finish();
}

criterion_group! {
    name = benches;
    config = config();
    targets = rhapsody, lattice
}
criterion_main!(benches);
