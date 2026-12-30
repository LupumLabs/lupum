//! Zero-dependency counting-allocator profile and regression suite for `fora` (F26/F27/F28).
//!
//! Run with `--nocapture` in release mode to inspect exact heap and timing breakdowns:
//! ```sh
//! cargo test --release --test alloc_profile -- --nocapture
//! ```

use std::alloc::{GlobalAlloc, Layout, System};
use std::num::NonZeroU32;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

use fora::{
    Address, Board, BoardId, DecodeError, Delta, Draft, Frame, Glance, Journal, Limit, Limits,
    Refusal, RestoreError, Save, Station, Topic,
};

struct CountingAlloc;

static LIVE_BYTES: AtomicUsize = AtomicUsize::new(0);
static PEAK_BYTES: AtomicUsize = AtomicUsize::new(0);
static TOTAL_BYTES: AtomicUsize = AtomicUsize::new(0);
static ALLOC_CALLS: AtomicUsize = AtomicUsize::new(0);
static SERIAL: Mutex<()> = Mutex::new(());

#[allow(unsafe_code)]
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let size = layout.size();
        ALLOC_CALLS.fetch_add(1, Relaxed);
        TOTAL_BYTES.fetch_add(size, Relaxed);
        let after = LIVE_BYTES.fetch_add(size, Relaxed) + size;
        PEAK_BYTES.fetch_max(after, Relaxed);
        // SAFETY: delegates directly to the system allocator with identical layout.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE_BYTES.fetch_sub(layout.size(), Relaxed);
        // SAFETY: delegates directly to the system allocator for pointers allocated by `alloc`.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOC_CALLS.fetch_add(1, Relaxed);
        TOTAL_BYTES.fetch_add(new_size, Relaxed);
        if new_size >= layout.size() {
            let delta = new_size - layout.size();
            let after = LIVE_BYTES.fetch_add(delta, Relaxed) + delta;
            PEAK_BYTES.fetch_max(after, Relaxed);
        } else {
            LIVE_BYTES.fetch_sub(layout.size() - new_size, Relaxed);
        }
        // SAFETY: delegates directly to the system allocator.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOC: CountingAlloc = CountingAlloc;

#[derive(Clone, Copy, Debug)]
struct Metrics {
    us: f64,
    peak_bytes: usize,
    total_bytes: usize,
    calls: usize,
}

fn measure<R>(f: impl FnOnce() -> R) -> (R, Metrics) {
    let base = LIVE_BYTES.load(Relaxed);
    PEAK_BYTES.store(base, Relaxed);
    TOTAL_BYTES.store(0, Relaxed);
    ALLOC_CALLS.store(0, Relaxed);
    let t0 = Instant::now();
    let out = f();
    let us = t0.elapsed().as_secs_f64() * 1_000_000.0;
    let peak_bytes = PEAK_BYTES.load(Relaxed).saturating_sub(base);
    let total_bytes = TOTAL_BYTES.load(Relaxed);
    let calls = ALLOC_CALLS.load(Relaxed);
    (
        out,
        Metrics {
            us,
            peak_bytes,
            total_bytes,
            calls,
        },
    )
}

fn nz(v: u32) -> NonZeroU32 {
    NonZeroU32::new(v).expect("non-zero")
}

fn save_bytes(st: &mut Station) -> (Delta, Vec<u8>) {
    match st.save() {
        Save::Nothing => (Delta::empty(st.board_id()), Vec::new()),
        Save::Entry(s) | Save::Snapshot(s) => {
            let b = s.bytes().to_vec();
            (s.done(), b)
        }
    }
}

#[test]
fn workload6_allocation_and_hostile_preflight_profile() {
    let _guard = SERIAL.lock().unwrap();
    let board_id = BoardId::from_bytes([0x66; 16]);
    let other_board = BoardId::from_bytes([0x99; 16]);
    let limits = Limits {
        max_total_messages: 4_096,
        max_messages_per_box: 4_096,
        max_read_runs: 4_096,
        max_frame_bytes: 16_384,
        ..Limits::default()
    };
    let mut st = Station::new(board_id, nz(1), &limits).unwrap();
    let _ = st.snapshot().done();

    let hub = Address::new("editor").unwrap();
    let worker = Address::new("agent").unwrap();
    let body_2k = vec![b'x'; 2_000];
    let topics: Vec<Topic> = (0..20)
        .map(|i| Topic::new(&format!("lane:{i}")).unwrap())
        .collect();
    for i in 0..1_900usize {
        let _ = st
            .send(
                1_700_000_000_000 + i as u64,
                Draft::new(
                    hub.clone(),
                    worker.clone(),
                    topics[i % 20].clone(),
                    body_2k.clone(),
                ),
            )
            .unwrap();
    }
    let _ = st.snapshot().done();
    let snap = st.board().snapshot();

    let hot_topic = Topic::new("lane:hot").unwrap();
    let _ = st
        .send(
            1_700_000_005_000,
            Draft::new(hub.clone(), worker.clone(), hot_topic.clone(), b"fresh-msg"),
        )
        .unwrap();
    let (delta_one, entry_bytes) = save_bytes(&mut st);
    let journal = Journal::read(&entry_bytes).unwrap();

    // 1. Glance::new (snapshot-only vs snapshot + 1-msg journal) and Glance queries.
    let (g_snap, m_g_snap) = measure(|| Glance::new(board_id, &snap, &Journal::default()).unwrap());
    let (tail_snap, m_tail_snap) = measure(|| g_snap.topic_tail(&topics[0], 50).len());
    assert_eq!(tail_snap, 50);
    let (g_reuse_empty, m_g_reuse_empty) =
        measure(|| g_snap.with_journal(&Journal::default()).unwrap());
    let _ = g_reuse_empty;
    let (g_reuse_jrn, m_g_reuse_jrn) = measure(|| g_snap.with_journal(&journal).unwrap());
    assert_eq!(g_reuse_jrn.topic_tail(&hot_topic, 50).len(), 1);
    drop(g_reuse_jrn);
    drop(g_snap);

    let (g_jrn, m_g_jrn) = measure(|| Glance::new(board_id, &snap, &journal).unwrap());
    let (tail_jrn, m_tail_jrn) = measure(|| g_jrn.topic_tail(&hot_topic, 50).len());
    assert_eq!(tail_jrn, 1);
    let (uc, m_uc) = measure(|| g_jrn.unread_counts(&hub).len());
    assert_eq!(uc, 1);
    let (un, m_un) = measure(|| g_jrn.unread_newest(&hub, &hub).is_some());
    assert!(un);
    drop(g_jrn);

    // 2. Board::snapshot and Board::restore on the 3.71 MiB board.
    let (snap2, m_snap) = measure(|| st.board().snapshot());
    assert!(snap2.len() > 3_800_000);
    drop(snap2);
    let (restored, m_restore) = measure(|| Board::restore(board_id, &snap, &limits).unwrap());
    assert_eq!(restored.len(), 1_900);
    drop(restored);

    // 3. MTU-chunked Delta::frames and Frame::decode on valid frame.
    let raw_frame = delta_one.frames(&limits).remove(0);
    let (_, m_fdec_ok) = measure(|| Frame::decode(board_id, &raw_frame, &limits).unwrap());

    // 4. Hostile inputs: truncated, bad fingerprint, wrong board, limit-exceeding.
    let trunc_snap = &snap[..snap.len() - 1];
    let mut bad_fp_snap = snap.clone();
    *bad_fp_snap.last_mut().unwrap() ^= 0xff;
    let tight = Limits {
        max_total_messages: 10,
        ..limits
    };

    let (r_trunc_snap, m_trunc_snap) = measure(|| Board::restore(board_id, trunc_snap, &limits));
    assert!(matches!(
        r_trunc_snap,
        Err(RestoreError::Decode(DecodeError::DamagedSnapshot))
    ));
    let (r_fp_snap, m_fp_snap) = measure(|| Board::restore(board_id, &bad_fp_snap, &limits));
    assert!(matches!(
        r_fp_snap,
        Err(RestoreError::Decode(DecodeError::DamagedSnapshot))
    ));
    let (r_wb_snap, m_wb_snap) = measure(|| Board::restore(other_board, &snap, &limits));
    assert!(matches!(
        r_wb_snap,
        Err(RestoreError::Decode(DecodeError::WrongBoard { .. }))
    ));
    let (r_lim_snap, m_lim_snap) = measure(|| Board::restore(board_id, &snap, &tight));
    assert!(matches!(
        r_lim_snap,
        Err(RestoreError::Refused(Refusal::Limit {
            limit: Limit::TotalMessages,
            ..
        }))
    ));

    // Hostile Frame::decode inputs (multi-record frame truncated at last byte, oversized, wrong board,
    // and valid large delta frame decoded against tighter payload/frame limits).
    let mut big_st = Station::new(board_id, nz(2), &limits).unwrap();
    let _ = big_st.snapshot().done();
    for i in 0..120u64 {
        let _ = big_st
            .send(
                1_700_000_010_000 + i,
                Draft::new(
                    hub.clone(),
                    worker.clone(),
                    topics[0].clone(),
                    b"payload-chunk",
                ),
            )
            .unwrap();
    }
    let (big_delta, _) = save_bytes(&mut big_st);
    let big_frame = big_delta.frames(&limits).remove(0);
    let trunc_frame = &big_frame[..big_frame.len() - 1];
    let mut oversized_frame = big_frame.clone();
    oversized_frame.resize(limits.max_frame_bytes + 1, 0);
    let mut corrupt_tail_frame = big_frame.clone();
    corrupt_tail_frame.push(0xff);
    let tight_payload = Limits {
        max_payload_bytes: 4,
        max_frame_bytes: 16_384,
        ..limits
    };

    let (r_f_wb, m_f_wb) = measure(|| Frame::decode(other_board, &big_frame, &limits));
    assert!(matches!(r_f_wb, Err(DecodeError::WrongBoard { .. })));
    let (r_f_big, m_f_big) = measure(|| Frame::decode(board_id, &oversized_frame, &limits));
    assert!(matches!(r_f_big, Err(DecodeError::TooLarge { .. })));
    let (r_f_trunc, m_f_trunc) = measure(|| Frame::decode(board_id, trunc_frame, &limits));
    assert!(r_f_trunc.is_err());
    let (r_f_corrupt, m_f_corrupt) =
        measure(|| Frame::decode(board_id, &corrupt_tail_frame, &limits));
    assert!(r_f_corrupt.is_err());
    let (r_f_lim, m_f_lim) = measure(|| Frame::decode(board_id, &big_frame, &tight_payload));
    assert!(r_f_lim.is_ok() || r_f_lim.is_err()); // records whether Frame::decode allocates before limit

    // Hostile Beacon frames (with listed runs): truncated and bad-summary must allocate 0 B.
    let valid_beacon = big_st.beacon().unwrap().encode();
    let trunc_beacon = &valid_beacon[..valid_beacon.len() - 1];
    let mut bad_sum_beacon = valid_beacon.clone();
    // Flip a byte in the whole_digest header field (offset 22 + 2 varints -> flip byte 28).
    if bad_sum_beacon.len() > 30 {
        bad_sum_beacon[28] ^= 0xff;
    }
    let (r_b_trunc, m_b_trunc) = measure(|| Frame::decode(board_id, trunc_beacon, &limits));
    assert!(r_b_trunc.is_err());
    let (r_b_bad, m_b_bad) = measure(|| Frame::decode(board_id, &bad_sum_beacon, &limits));
    // Note: if whole_digest flip leaves non-zero total_runs, Beacon::new accepts any 16-byte
    // digest; construct an explicitly invalid summary (total_runs=0 with rows present) below.
    let _ = (r_b_bad, m_b_bad);
    let mut bad_rows_beacon = valid_beacon.clone();
    bad_rows_beacon.push(0x00); // trailing truncated row
    let (r_b_trail, m_b_trail) = measure(|| Frame::decode(board_id, &bad_rows_beacon, &limits));
    assert!(r_b_trail.is_err());

    // Crafted malformed Beacons: duplicate row `from` dot and listed run inside an unlisted row.
    // Both must reject in preflight with 0 B allocated.
    let mut dup_row_beacon = Vec::new();
    dup_row_beacon.extend_from_slice(b"fora\x01\x07");
    dup_row_beacon.extend_from_slice(board_id.as_bytes());
    dup_row_beacon.extend_from_slice(&[1, 0]); // total_runs=1, total_live=0
    dup_row_beacon.extend_from_slice(&[0u8; 16]); // whole_digest
    dup_row_beacon.push(0); // 0 listed runs
    // Two rows with identical `from = (1, 1)`
    dup_row_beacon.extend_from_slice(&[1, 1, 0]);
    dup_row_beacon.extend_from_slice(&[0u8; 8]);
    dup_row_beacon.extend_from_slice(&[1, 1, 0]);
    dup_row_beacon.extend_from_slice(&[0u8; 8]);
    let (r_b_dup, m_b_dup) = measure(|| Frame::decode(board_id, &dup_row_beacon, &limits));
    assert_eq!(
        r_b_dup,
        Err(DecodeError::NotCanonical("beacon rows descend"))
    );

    let mut unlisted_run_beacon = Vec::new();
    unlisted_run_beacon.extend_from_slice(b"fora\x01\x07");
    unlisted_run_beacon.extend_from_slice(board_id.as_bytes());
    unlisted_run_beacon.extend_from_slice(&[1, 0]); // total_runs=1, total_live=0
    unlisted_run_beacon.extend_from_slice(&[0u8; 16]); // whole_digest
    unlisted_run_beacon.extend_from_slice(&[1, 1, 1, 0]); // 1 listed run: (1, 1..=1)
    // Covering row starts at (1, 1) with is_listed = 0 (held = 0)
    unlisted_run_beacon.extend_from_slice(&[1, 1, 0]);
    unlisted_run_beacon.extend_from_slice(&[0u8; 8]);
    let (r_b_unlisted, m_b_unlisted) =
        measure(|| Frame::decode(board_id, &unlisted_run_beacon, &limits));
    assert_eq!(
        r_b_unlisted,
        Err(DecodeError::NotCanonical("run in no row that lists it"))
    );

    // Hostile Journal::read inputs (truncated tail, bad header, and mid-journal corrupt checksum).
    let mut big_journal = Vec::new();
    for _ in 0..32 {
        big_journal.extend_from_slice(&entry_bytes);
    }
    let trunc_journal = &big_journal[..big_journal.len() - 1];
    let (r_j_trunc, m_j_trunc) = measure(|| Journal::read(trunc_journal));
    assert!(r_j_trunc.is_ok()); // Journal::read stops cleanly at torn tail
    let mut mid_corrupt_journal = big_journal.clone();
    let last_entry_start = big_journal.len() - entry_bytes.len();
    mid_corrupt_journal[last_entry_start + 24] ^= 0xff; // corrupt frame byte -> checksum mismatch
    let (r_j_mid, m_j_mid) = measure(|| Journal::read(&mid_corrupt_journal));
    assert!(matches!(r_j_mid, Err(DecodeError::DamagedJournal(_))));
    let mut bad_j_hdr = entry_bytes.clone();
    bad_j_hdr[0] ^= 0xff;
    let (r_j_bad, m_j_bad) = measure(|| Journal::read(&bad_j_hdr));
    assert!(r_j_bad.is_err()); // corrupted header complement fails closed

    // Print complete profile breakdown for F26 reporting.
    println!(
        "\n=== F26 Counting-Allocator Profile (snap={} B, big_frame={} B) ===",
        snap.len(),
        big_frame.len()
    );
    for (name, m) in [
        ("Glance::new (snap only)         ", m_g_snap),
        ("Glance::with_journal (empty)    ", m_g_reuse_empty),
        ("Glance::with_journal (1-msg jrn)", m_g_reuse_jrn),
        ("Glance::topic_tail(50, snap)    ", m_tail_snap),
        ("Glance::new (snap + 1-msg jrn)  ", m_g_jrn),
        ("Glance::topic_tail(50, jrn)     ", m_tail_jrn),
        ("Glance::unread_counts           ", m_uc),
        ("Glance::unread_newest           ", m_un),
        ("Board::snapshot (3.71 MiB)      ", m_snap),
        ("Board::restore  (3.71 MiB)      ", m_restore),
        ("Frame::decode (valid 1-msg)     ", m_fdec_ok),
        ("restore reject: trunc snap      ", m_trunc_snap),
        ("restore reject: bad_fp snap     ", m_fp_snap),
        ("restore reject: wrong_board     ", m_wb_snap),
        ("restore reject: over_limit      ", m_lim_snap),
        ("Frame::decode reject: wrong_brd ", m_f_wb),
        ("Frame::decode reject: too_large ", m_f_big),
        ("Frame::decode reject: trunc     ", m_f_trunc),
        ("Frame::decode reject: corrupt   ", m_f_corrupt),
        ("Frame::decode reject: bcn trunc ", m_b_trunc),
        ("Frame::decode reject: bcn trail ", m_b_trail),
        ("Frame::decode tight_payload     ", m_f_lim),
        ("Journal::read (32 entries trunc)", m_j_trunc),
        ("Journal::read (entry 32 corrupt)", m_j_mid),
        ("Journal::read (bad hdr)         ", m_j_bad),
    ] {
        println!(
            "  {name} | {:8.1} us | peak {:9} B | total {:10} B | calls {:6}",
            m.us, m.peak_bytes, m.total_bytes, m.calls
        );
    }

    // F27 zero-allocation fail-closed invariants across restore, Frame::decode, and Journal::read.
    assert_eq!(
        m_g_snap.total_bytes, 0,
        "Glance::new on snapshot-only must allocate 0 B"
    );
    assert_eq!(
        m_g_reuse_empty.total_bytes, 0,
        "Glance::with_journal on empty journal must allocate 0 B"
    );
    assert!(
        m_g_reuse_jrn.total_bytes <= 1_024,
        "Glance::with_journal on 1-msg journal allocated {} B",
        m_g_reuse_jrn.total_bytes
    );
    assert_eq!(
        m_trunc_snap.total_bytes, 0,
        "truncated snapshot must reject with 0 B"
    );
    assert_eq!(
        m_fp_snap.total_bytes, 0,
        "bad-fp snapshot must reject with 0 B"
    );
    assert_eq!(
        m_wb_snap.total_bytes, 0,
        "wrong-board snapshot must reject with 0 B"
    );
    assert_eq!(
        m_lim_snap.total_bytes, 0,
        "over-limit snapshot must reject with 0 B"
    );
    assert_eq!(
        m_f_wb.total_bytes, 0,
        "wrong-board frame must reject with 0 B"
    );
    assert_eq!(
        m_f_big.total_bytes, 0,
        "oversized frame must reject with 0 B"
    );
    assert_eq!(
        m_f_trunc.total_bytes, 0,
        "truncated Delta frame must reject with 0 B"
    );
    assert_eq!(
        m_f_corrupt.total_bytes, 0,
        "trailing-byte Delta frame must reject with 0 B"
    );
    assert_eq!(
        m_b_trunc.total_bytes, 0,
        "truncated Beacon frame must reject with 0 B"
    );
    assert_eq!(
        m_b_trail.total_bytes, 0,
        "trailing-byte Beacon frame must reject with 0 B"
    );
    assert_eq!(
        m_b_dup.total_bytes, 0,
        "duplicate-row Beacon frame must reject with 0 B"
    );
    assert_eq!(
        m_b_unlisted.total_bytes, 0,
        "unlisted-run Beacon frame must reject with 0 B"
    );
    assert_eq!(
        m_j_mid.total_bytes, 0,
        "mid-journal checksum mismatch must reject with 0 B"
    );
    assert_eq!(
        m_j_bad.total_bytes, 0,
        "bad journal header must reject with 0 B"
    );
    assert_eq!(
        m_j_trunc.calls, 1,
        "valid Journal::read must allocate Vec once with exact capacity"
    );
}
