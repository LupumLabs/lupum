//! Pure-core three-workload benchmark harness for `fora` (zero external benchmark dependencies,
//! `#![forbid(unsafe_code)]`).
//!
//! Run in release mode:
//! ```sh
//! cargo run --release --example workload_bench
//! ```

use std::num::{NonZeroU32, NonZeroUsize};
use std::time::{Duration, Instant};

use fora::{
    Address, Board, BoardId, DecodeError, Delta, Draft, Frame, Glance, Journal, Label, Limits,
    MessageId, Query, Refusal, Save, Station, Subject, Topic,
};

const NOW: u64 = 1_700_000_000_000_000_000;

fn nz(v: u32) -> NonZeroU32 {
    NonZeroU32::new(v).expect("non-zero station")
}

fn addr(s: &str) -> Address {
    Address::new(s).expect("valid address")
}

fn topic(s: &str) -> Topic {
    Topic::new(s).expect("valid topic")
}

fn label(s: &str) -> Label {
    Label::new(s).expect("valid label")
}

fn save_delta(station: &mut Station) -> (Delta, Vec<u8>) {
    match station.save() {
        Save::Nothing => (Delta::empty(station.board_id()), Vec::new()),
        Save::Entry(saving) => {
            let bytes = saving.bytes().to_vec();
            (saving.done(), bytes)
        }
        Save::Snapshot(saving) => {
            let bytes = saving.bytes().to_vec();
            (saving.done(), bytes)
        }
    }
}

fn fmt_us(d: Duration, iters: usize) -> f64 {
    (d.as_secs_f64() * 1_000_000.0) / (iters.max(1) as f64)
}

fn bench_editor_workload() {
    println!("=== Workload 1: 120fps Editor (marcellus) ===");
    let board_id = BoardId::from_bytes([1u8; 16]);
    let limits = Limits {
        max_total_messages: 4_096,
        max_messages_per_box: 4_096,
        max_read_runs: 4_096,
        ..Limits::default()
    };
    let mut writer = Station::new(board_id, nz(1), &limits).unwrap();
    let mut reader = Station::new(board_id, nz(2), &limits).unwrap();
    let _ = writer.snapshot().done();
    let _ = reader.snapshot().done();

    let hub = addr("editor");
    let worker = addr("agent-1");
    let body_2k = vec![b'a'; 2_000];
    let topics: Vec<Topic> = (0..20).map(|i| topic(&format!("lane:{i}"))).collect();
    for i in 0..1_900usize {
        let _ = writer
            .send(
                NOW + i as u64,
                Draft::new(
                    hub.clone(),
                    worker.clone(),
                    topics[i % topics.len()].clone(),
                    body_2k.clone(),
                ),
            )
            .unwrap();
    }
    let _ = writer.snapshot().done();
    let snap = writer.board().snapshot();
    println!(
        "  base snapshot: {} messages, {} bytes ({:.2} MiB)",
        writer.board().len(),
        snap.len(),
        snap.len() as f64 / (1024.0 * 1024.0)
    );

    // Append 1 message to journal over the ~4 MiB snapshot, then measure two-layer RawOverlay
    // Glance::new + topic_tail(50) vs full Board::restore.
    let hot_topic = topic("lane:hot");
    let _ = writer
        .send(
            NOW + 10_000,
            Draft::new(
                hub.clone(),
                worker.clone(),
                hot_topic.clone(),
                b"fresh-ui-event",
            ),
        )
        .unwrap();
    let (_, entry_bytes) = save_delta(&mut writer);
    let journal = Journal::read(&entry_bytes).unwrap();

    let glance_iters = 50;
    let t0 = Instant::now();
    let mut tail_len = 0usize;
    for _ in 0..glance_iters {
        let g = Glance::new(board_id, &snap, &journal).unwrap();
        tail_len = g.topic_tail(&hot_topic, 50).len();
    }
    let glance_dt = t0.elapsed();
    assert_eq!(tail_len, 1);

    let base_glance = Glance::new(board_id, &snap, &Journal::default()).unwrap();
    let t0 = Instant::now();
    for _ in 0..glance_iters {
        let g = base_glance.with_journal(&journal).unwrap();
        tail_len = g.topic_tail(&hot_topic, 50).len();
    }
    let glance_reuse_dt = t0.elapsed();
    assert_eq!(tail_len, 1);

    let restore_iters = 10;
    let t0 = Instant::now();
    for _ in 0..restore_iters {
        let b = Board::restore(board_id, &snap, &limits).unwrap();
        assert_eq!(b.len(), 1_900);
    }
    let restore_dt = t0.elapsed();
    println!(
        "  4 MiB snapshot + 1-msg journal Glance::new + topic_tail(50): {:.1} us/op",
        fmt_us(glance_dt, glance_iters)
    );
    println!(
        "  4 MiB snapshot + 1-msg Glance::with_journal + topic_tail:    {:.1} us/op",
        fmt_us(glance_reuse_dt, glance_iters)
    );
    println!(
        "  4 MiB snapshot Board::restore:                               {:.1} us/op",
        fmt_us(restore_dt, restore_iters)
    );

    // Sync base state to reader, then run 1,000 rapid single-slot supersede heartbeats + absorb.
    let init_owed = writer
        .saved()
        .unwrap()
        .owed(reader.beacon().unwrap())
        .unwrap();
    let _ = reader.absorb(NOW + 10_000, &init_owed).unwrap();
    let _ = reader.snapshot().done();

    let hb_topic = topic("status:hb");
    let mut slot = writer
        .send(
            NOW + 20_000,
            Draft::new(hub.clone(), worker.clone(), hb_topic.clone(), b"hb-0").with_kind(2),
        )
        .unwrap()
        .id;
    let (init_hb, _) = save_delta(&mut writer);
    let _ = reader.absorb(NOW + 20_000, &init_hb).unwrap();
    let _ = save_delta(&mut reader);

    let hb_iters = 1_000usize;
    let t0 = Instant::now();
    for i in 1..=hb_iters {
        slot = writer
            .supersede(
                NOW + 20_000 + i as u64,
                slot,
                Draft::new(
                    hub.clone(),
                    worker.clone(),
                    hb_topic.clone(),
                    format!("hb-{i}").into_bytes(),
                )
                .with_kind(2),
            )
            .unwrap()
            .id;
        let (delta, _) = save_delta(&mut writer);
        let absorbed = reader.absorb(NOW + 20_000 + i as u64, &delta).unwrap();
        debug_assert_eq!(absorbed.arrived.len(), 1);
        debug_assert_eq!(absorbed.retired.len(), 1);
    }
    let hb_dt = t0.elapsed();
    assert_eq!(writer.board().topic_len(&hb_topic), 1);
    assert_eq!(reader.board().topic_len(&hb_topic), 1);
    println!(
        "  supersede + save + absorb round-trip (1,000 ticks):          {:.1} us/tick (live slots={})",
        fmt_us(hb_dt, hb_iters),
        reader.board().topic_len(&hb_topic)
    );
}

fn bench_hub_workload() {
    println!("=== Workload 2: 10-Peer / 10k-Message Hub (polis) ===");
    let board_id = BoardId::from_bytes([2u8; 16]);
    let limits = Limits {
        max_total_messages: 12_000,
        max_messages_per_box: 2_000,
        max_read_runs: 2_000,
        max_total_labels: 4_096,
        max_read_marks: 1_024,
        ..Limits::default()
    };
    let mut hub = Station::new(board_id, nz(1), &limits).unwrap();
    let _ = hub.snapshot().done();

    let mailboxes: Vec<Address> = (0..20).map(|i| addr(&format!("box-{i}"))).collect();
    let topics: Vec<Topic> = (0..80).map(|i| topic(&format!("topic:{i}"))).collect();
    let pin = label("pin");
    let owner = addr("hub");

    // 10 peers each author 1,000 messages -> 10,000 live messages on hub.
    let mut peers: Vec<Station> = (2..=10u32)
        .map(|id| {
            let mut s = Station::new(board_id, nz(id), &limits).unwrap();
            let _ = s.snapshot().done();
            s
        })
        .collect();

    let t_build = Instant::now();
    for i in 0..1_000usize {
        let sent = hub
            .send(
                NOW + i as u64,
                Draft::new(
                    mailboxes[i % mailboxes.len()].clone(),
                    owner.clone(),
                    topics[i % topics.len()].clone(),
                    b"hub-msg-payload-body",
                ),
            )
            .unwrap();
        if i % 25 == 0 {
            hub.label(&owner, &Subject::Message(sent.id), &pin).unwrap();
        }
    }
    let _ = hub.snapshot().done();

    for (p_idx, peer) in peers.iter_mut().enumerate() {
        let sender = addr(&format!("peer-{}", p_idx + 2));
        for i in 0..1_000usize {
            let _ = peer
                .send(
                    NOW + ((p_idx + 1) * 10_000 + i) as u64,
                    Draft::new(
                        mailboxes[(p_idx + i) % mailboxes.len()].clone(),
                        sender.clone(),
                        topics[(p_idx * 7 + i) % topics.len()].clone(),
                        b"peer-msg-payload-body",
                    ),
                )
                .unwrap();
        }
        let (delta, _) = save_delta(peer);
        let _ = hub.absorb(NOW + 200_000, &delta).unwrap();
    }
    for m in &mailboxes[..10] {
        hub.mark_all_read(&owner, m).unwrap();
    }
    let _ = hub.snapshot().done();
    let build_dt = t_build.elapsed();
    assert_eq!(hub.board().len(), 10_000);
    println!(
        "  built 10-peer 10,000-msg hub (80 topics, 20 boxes):          {:.1} ms",
        build_dt.as_secs_f64() * 1_000.0
    );

    // Cold beacon vs O(1) cached Station::beacon() across 1,000 quiet fan-out calls.
    let t0 = Instant::now();
    let cold_beacon = hub.beacon().unwrap().clone();
    let cold_dt = t0.elapsed();

    let fanout_iters = 10_000usize;
    let t0 = Instant::now();
    let mut digest_acc = 0usize;
    for _ in 0..fanout_iters {
        digest_acc ^= usize::from(hub.beacon().unwrap().board_id().as_bytes()[0]);
    }
    let cached_dt = t0.elapsed();
    assert_eq!(digest_acc, 0);

    // O(1) quiet Saved::owed() and Board::is_behind() on converged beacons.
    let owed_iters = 10_000usize;
    let t0 = Instant::now();
    for _ in 0..owed_iters {
        let owed = hub.saved().unwrap().owed(&cold_beacon).unwrap();
        debug_assert!(owed.is_empty());
        debug_assert!(!hub.board().is_behind(&cold_beacon).unwrap());
    }
    let owed_dt = t0.elapsed();

    // Direct-origin Saved::owed_authored() partition heal (edge -> hub first!).
    let mut edge = Station::recover(
        board_id,
        nz(11),
        &hub.board().snapshot(),
        &Journal::default(),
        &limits,
    )
    .unwrap();
    let _ = edge.snapshot().done();
    // Hub retires one message + adds a label while edge writes one message.
    let first_id = hub.board().query(Query::all()).next().unwrap().id;
    hub.retire([first_id]).unwrap();
    hub.label(&owner, &Subject::Topic(topics[0].clone()), &pin)
        .unwrap();
    let _ = save_delta(&mut hub);
    let _ = edge
        .send(
            NOW + 300_000,
            Draft::new(
                mailboxes[0].clone(),
                addr("edge"),
                topics[0].clone(),
                b"edge-partition-msg",
            ),
        )
        .unwrap();
    let _ = save_delta(&mut edge);

    let t0 = Instant::now();
    let hub_beacon = hub.beacon().unwrap().clone();
    let edge_authored = edge.saved().unwrap().owed_authored(&hub_beacon).unwrap();
    let _ = hub.absorb(NOW + 300_001, &edge_authored).unwrap();
    let _ = save_delta(&mut hub);
    let edge_beacon = edge.beacon().unwrap().clone();
    let hub_reply = hub.saved().unwrap().owed(&edge_beacon).unwrap();
    let _ = edge.absorb(NOW + 300_001, &hub_reply).unwrap();
    let _ = save_delta(&mut edge);
    let heal_dt = t0.elapsed();
    assert_eq!(hub.board().len(), edge.board().len());

    // Index read microbenchmarks (labels, unread_count, page).
    let sample_id = hub.board().query(Query::all()).next().unwrap().id;
    let sample_subject = Subject::Message(sample_id);
    let query_iters = 5_000usize;
    let t0 = Instant::now();
    let mut label_hits = 0usize;
    for _ in 0..query_iters {
        label_hits += hub.board().labels(&owner, &sample_subject).count();
    }
    let labels_dt = t0.elapsed();
    let _ = label_hits;

    let t0 = Instant::now();
    let page_iters = 1_000usize;
    let mut page_count = 0usize;
    for _ in 0..page_iters {
        let p = hub.board().page(
            Query::all().topic(&topics[0]).newest_first(),
            NonZeroUsize::new(25).unwrap(),
        );
        page_count += p.entries.len();
    }
    let page_dt = t0.elapsed();
    assert!(page_count > 0);

    println!(
        "  cold Beacon (10k msgs):                                      {:.1} us",
        cold_dt.as_secs_f64() * 1_000_000.0
    );
    println!(
        "  cached Station::beacon() (10k quiet fan-out calls):          {:.3} us/call",
        fmt_us(cached_dt, fanout_iters)
    );
    println!(
        "  quiet Saved::owed + is_behind (10k calls):                   {:.3} us/call",
        fmt_us(owed_dt, owed_iters)
    );
    println!(
        "  10k-msg edge->hub owed_authored + hub->edge heal:            {:.1} us",
        heal_dt.as_secs_f64() * 1_000_000.0
    );
    println!(
        "  Board::labels lookup (zero-alloc two-level map):             {:.3} us/call",
        fmt_us(labels_dt, query_iters)
    );
    println!(
        "  Board::page(topic, 25, newest_first):                        {:.2} us/call",
        fmt_us(page_dt, page_iters)
    );
}

fn bench_churn_and_reseed_workload() {
    println!("=== Workload 3: High-Churn supersede + sweep + Board::reseed ===");
    let old_board = BoardId::from_bytes([3u8; 16]);
    let new_board = BoardId::from_bytes([4u8; 16]);
    let limits = Limits::default();

    let mut hub = Station::new(old_board, nz(1), &limits).unwrap();
    let _ = hub.snapshot().done();

    let inbox = addr("hub");
    let worker = addr("worker");
    let hb_topic = topic("hb");

    // 1. 3,000 interleaved supersede heartbeats + 200 ephemeral departed stations + 500 dead labels.
    let mut slot = hub
        .send(
            NOW,
            Draft::new(inbox.clone(), worker.clone(), hb_topic.clone(), b"hb-0").with_kind(2),
        )
        .unwrap()
        .id;
    for i in 1..=3_000u64 {
        slot = hub
            .supersede(
                NOW + i,
                slot,
                Draft::new(
                    inbox.clone(),
                    worker.clone(),
                    hb_topic.clone(),
                    format!("hb-{i}").into_bytes(),
                )
                .with_kind(2),
            )
            .unwrap()
            .id;
    }
    let _ = hub.snapshot().done();

    for st_id in 100..300u32 {
        let mut eph = Station::new(old_board, nz(st_id), &limits).unwrap();
        let _ = eph.snapshot().done();
        let m = eph
            .send(
                NOW + 10_000 + u64::from(st_id),
                Draft::new(inbox.clone(), addr("eph"), topic("ephemeral"), b"bye"),
            )
            .unwrap()
            .id;
        eph.retire([m]).unwrap();
        let (delta, _) = save_delta(&mut eph);
        let _ = hub.absorb(NOW + 20_000, &delta).unwrap();
    }
    // Keep 50 live messages + 500 topic labels (450 of which sweep will clear).
    for i in 0..50u64 {
        let _ = hub
            .send(
                NOW + 30_000 + i,
                Draft::new(
                    inbox.clone(),
                    worker.clone(),
                    topic("keep"),
                    b"surviving-record",
                ),
            )
            .unwrap();
    }
    let stale_lbl = label("stale");
    let keep_lbl = label("keep");
    for i in 0..450usize {
        hub.label(
            &inbox,
            &Subject::Topic(topic(&format!("dead:{i}"))),
            &stale_lbl,
        )
        .unwrap();
    }
    for i in 0..50usize {
        hub.label(
            &inbox,
            &Subject::Topic(topic(&format!("live:{i}"))),
            &keep_lbl,
        )
        .unwrap();
    }
    hub.mark_all_read(&inbox, &inbox).unwrap();
    let _ = hub.snapshot().done();

    let snap_before_sweep = hub.board().snapshot();
    let t0 = Instant::now();
    let swept = hub
        .sweep(|_, _, _, lbl| lbl == &stale_lbl, |_, _, _| false)
        .unwrap();
    let sweep_dt = t0.elapsed();
    assert_eq!(swept, 450);
    let _ = hub.snapshot().done();
    let snap_before_reseed = hub.board().snapshot();

    let t0 = Instant::now();
    let mut rolled = hub.board().reseed(new_board, nz(1), &limits).unwrap();
    let _ = rolled.snapshot().done();
    let reseed_dt = t0.elapsed();
    let snap_after_reseed = rolled.board().snapshot();

    assert_eq!(rolled.board().len(), hub.board().len());
    assert_eq!(rolled.board().seen().station_count(), 1);
    assert_eq!(rolled.board().seen().run_count(), 1);

    let t0 = Instant::now();
    let restored = Board::restore(new_board, &snap_after_reseed, &limits).unwrap();
    let restore_dt = t0.elapsed();
    assert_eq!(&restored, rolled.board());

    println!(
        "  sweep 450 stale labels:                                      {:.1} us",
        sweep_dt.as_secs_f64() * 1_000_000.0
    );
    println!(
        "  before reseed: stations={}, runs={}, snapshot={} B (pre-sweep={} B)",
        hub.board().seen().station_count(),
        hub.board().seen().run_count(),
        snap_before_reseed.len(),
        snap_before_sweep.len()
    );
    println!(
        "  after  reseed: stations={}, runs={}, snapshot={} B ({:.1} us, restore {:.1} us)",
        rolled.board().seen().station_count(),
        rolled.board().seen().run_count(),
        snap_after_reseed.len(),
        reseed_dt.as_secs_f64() * 1_000_000.0,
        restore_dt.as_secs_f64() * 1_000_000.0
    );
}

fn main() {
    bench_editor_workload();
    bench_hub_workload();
    bench_churn_and_reseed_workload();
    bench_polis_25_agent_hub();
    bench_marcellus_anagraph_wolves_e2e();
    bench_hostile_wire_and_restore_breakdown();
}

fn bench_polis_25_agent_hub() {
    println!("=== Workload 4: polis 25-Agent Conductor Hub ===");
    let board_id = BoardId::from_bytes([5u8; 16]);
    let limits = Limits {
        max_total_messages: 4_096,
        max_messages_per_box: 1_024,
        max_read_runs: 1_024,
        max_total_labels: 4_096,
        max_read_marks: 1_024,
        max_frame_bytes: 16_384,
        ..Limits::default()
    };
    let mut conductor = Station::new(board_id, nz(1), &limits).unwrap();
    let _ = conductor.snapshot().done();

    let agents: Vec<Address> = (0..25).map(|i| addr(&format!("agent-{i:02}"))).collect();
    let topics: Vec<Topic> = (0..60).map(|i| topic(&format!("thread-{i:02}"))).collect();
    let urgent = label("urgent");
    let settled = label("settled");

    // 60 threads (depth up to 25), 2,000 messages total across 25 mailboxes, plus labels.
    let mut thread_tips: Vec<Option<MessageId>> = vec![None; 60];
    let mut thread_roots: Vec<Option<MessageId>> = vec![None; 60];
    for i in 0..2_000usize {
        let t_idx = i % 60;
        let to = agents[i % 25].clone();
        let from = agents[(i * 7 + 3) % 25].clone();
        let mut draft = Draft::new(to, from, topics[t_idx].clone(), b"polis-agent-update")
            .with_kind((i % 4) as u16);
        if let Some(tip) = thread_tips[t_idx] {
            let reply = conductor.board().reply_to(tip).unwrap();
            draft = draft.with_reply(reply);
        }
        let sent = conductor.send(NOW + i as u64, draft).unwrap();
        if thread_roots[t_idx].is_none() {
            thread_roots[t_idx] = Some(sent.id);
            if t_idx % 3 == 0 {
                conductor
                    .label(
                        &agents[0],
                        &Subject::Thread(fora::ThreadId::new(sent.id)),
                        &urgent,
                    )
                    .unwrap();
            }
        }
        // Cap chain depth at 25 by resetting tip after 25 replies on a thread.
        let depth_in_thread = (i / 60) % 25;
        if depth_in_thread == 24 {
            thread_tips[t_idx] = thread_roots[t_idx];
        } else {
            thread_tips[t_idx] = Some(sent.id);
        }
        if i % 40 == 0 {
            conductor
                .label(&agents[i % 25], &Subject::Message(sent.id), &settled)
                .unwrap();
        }
    }
    // All 25 readers mark half of their mailbox read.
    for (r_idx, reader) in agents.iter().enumerate() {
        let half: Vec<MessageId> = conductor
            .board()
            .query(Query::mailbox(reader))
            .enumerate()
            .filter_map(|(k, e)| (k % 2 == 0).then_some(e.id))
            .collect();
        conductor.mark_read(reader, reader, half).unwrap();
        if r_idx % 5 == 0 {
            conductor
                .label(reader, &Subject::Topic(topics[r_idx].clone()), &urgent)
                .unwrap();
        }
    }
    let _ = conductor.snapshot().done();
    let snap = conductor.board().snapshot();
    assert_eq!(conductor.board().len(), 2_000);

    // 1. Query::mailbox().unread_by() across all 25 agents.
    let q_iters = 200usize;
    let t0 = Instant::now();
    let mut unread_total = 0usize;
    for _ in 0..q_iters {
        for a in &agents {
            unread_total += conductor
                .board()
                .query(Query::mailbox(a).unread_by(a))
                .count();
        }
    }
    let unread_q_dt = t0.elapsed();
    assert!(unread_total > 0);

    // 2. Query::all().thread() across all 60 threads.
    let t0 = Instant::now();
    let mut thread_msgs = 0usize;
    for _ in 0..q_iters {
        for root in thread_roots.iter().flatten() {
            thread_msgs += conductor
                .board()
                .query(Query::all().thread(fora::ThreadId::new(*root)))
                .count();
        }
    }
    let thread_q_dt = t0.elapsed();
    assert_eq!(thread_msgs, 2_000 * q_iters);

    // 3. Board::page(Query::mailbox().newest_first(), 25).
    let t0 = Instant::now();
    let mut paged = 0usize;
    for _ in 0..q_iters {
        for a in &agents {
            paged += conductor
                .board()
                .page(
                    Query::mailbox(a).newest_first(),
                    NonZeroUsize::new(25).unwrap(),
                )
                .entries
                .len();
        }
    }
    let page_dt = t0.elapsed();
    assert!(paged > 0);

    // 4. Glance::unread_counts and Glance::unread_newest over the compacted snapshot.
    let g_iters = 50usize;
    let t0 = Instant::now();
    let mut glance_counts_hits = 0usize;
    for _ in 0..g_iters {
        let g = Glance::new(board_id, &snap, &Journal::default()).unwrap();
        glance_counts_hits += g.unread_counts(&agents[0]).len();
    }
    let glance_counts_dt = t0.elapsed();
    assert_eq!(glance_counts_hits, 25 * g_iters);

    let t0 = Instant::now();
    let mut glance_newest_hits = 0usize;
    for _ in 0..g_iters {
        let g = Glance::new(board_id, &snap, &Journal::default()).unwrap();
        glance_newest_hits += usize::from(g.unread_newest(&agents[0], &agents[0]).is_some());
    }
    let glance_newest_dt = t0.elapsed();
    assert_eq!(glance_newest_hits, g_iters);

    // 5. MTU-chunked Delta::frames(16_384) + Frame::decode round-trip for a fresh joining peer.
    let mut fresh_peer = Station::new(board_id, nz(26), &limits).unwrap();
    let _ = fresh_peer.snapshot().done();
    let fresh_beacon = fresh_peer.beacon().unwrap().clone();
    let owed = conductor.saved().unwrap().owed(&fresh_beacon).unwrap();

    let t0 = Instant::now();
    let frames = owed.frames(&limits);
    let encode_dt = t0.elapsed();
    let wire_bytes: usize = frames.iter().map(Vec::len).sum();
    assert!(frames.iter().all(|f| f.len() <= limits.max_frame_bytes));

    let t0 = Instant::now();
    for raw in &frames {
        match Frame::decode(board_id, raw, &limits).unwrap() {
            Frame::Delta(d) => {
                let _ = fresh_peer.absorb(NOW + 10_000, &d).unwrap();
            }
            _ => unreachable!(),
        }
    }
    let decode_absorb_dt = t0.elapsed();
    assert_eq!(fresh_peer.board().len(), 2_000);

    println!(
        "  25-box Query::mailbox().unread_by() (25 boxes):              {:.1} us/sweep",
        fmt_us(unread_q_dt, q_iters)
    );
    println!(
        "  60-thread Query::all().thread() (2,000 msgs):                {:.1} us/sweep",
        fmt_us(thread_q_dt, q_iters)
    );
    println!(
        "  25-box Board::page(25, newest_first):                        {:.1} us/sweep",
        fmt_us(page_dt, q_iters)
    );
    println!(
        "  Glance::new + unread_counts ({} B snap):                 {:.1} us/op",
        snap.len(),
        fmt_us(glance_counts_dt, g_iters)
    );
    println!(
        "  Glance::new + unread_newest ({} B snap):                 {:.1} us/op",
        snap.len(),
        fmt_us(glance_newest_dt, g_iters)
    );
    println!(
        "  Delta::frames(16 KiB): {} frames, {} B in {:.1} us; decode+absorb {:.1} us",
        frames.len(),
        wire_bytes,
        encode_dt.as_secs_f64() * 1_000_000.0,
        decode_absorb_dt.as_secs_f64() * 1_000_000.0
    );
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AnagraphFault {
    None,
    NotRecorded,
    Indeterminate,
}

/// In-memory simulation of a `plethos::Anagraph` durable commit sink for `fora` snapshots/entries.
struct SimAnagraph {
    snapshot: Vec<u8>,
    journal: Vec<u8>,
    next_fault: AnagraphFault,
}

impl SimAnagraph {
    fn new() -> Self {
        Self {
            snapshot: Vec::new(),
            journal: Vec::new(),
            next_fault: AnagraphFault::None,
        }
    }

    fn record(&mut self, is_snapshot: bool, bytes: &[u8]) -> Result<(), AnagraphFault> {
        let fault = std::mem::replace(&mut self.next_fault, AnagraphFault::None);
        match fault {
            AnagraphFault::NotRecorded => return Err(AnagraphFault::NotRecorded),
            AnagraphFault::Indeterminate => {
                // Bytes actually reached disk before the indeterminate error surfaced.
                if is_snapshot {
                    self.snapshot = bytes.to_vec();
                    self.journal.clear();
                } else {
                    self.journal.extend_from_slice(bytes);
                }
                return Err(AnagraphFault::Indeterminate);
            }
            AnagraphFault::None => {}
        }
        if is_snapshot {
            self.snapshot = bytes.to_vec();
            self.journal.clear();
        } else {
            self.journal.extend_from_slice(bytes);
        }
        Ok(())
    }

    fn persist(&mut self, station: &mut Station) -> Result<Delta, AnagraphFault> {
        let (is_snapshot, saving) = match station.save() {
            Save::Nothing => return Ok(Delta::empty(station.board_id())),
            Save::Entry(e) if self.journal.len() + e.bytes().len() <= 65_536 => (false, e),
            Save::Entry(e) => (true, e.into_snapshot()),
            Save::Snapshot(s) => (true, s),
        };
        self.record(is_snapshot, saving.bytes())?;
        Ok(saving.done())
    }
}

/// Pure zero-copy `wolves`-style clearance check over `Delta` before calling `Station::absorb`.
fn check_wolves_policy(
    delta: &Delta,
    peer_station: NonZeroU32,
    allowed_actor: &Address,
    allowed_prefix: &str,
    allowed_kinds: &[u16],
) -> Result<(), &'static str> {
    for (id, msg) in delta.messages() {
        if id.station() != peer_station {
            return Err("unauthorized_relay_message");
        }
        if &msg.from != allowed_actor {
            return Err("unauthorized_sender");
        }
        if !msg.topic.as_str().starts_with(allowed_prefix) {
            return Err("clearance_topic_denied");
        }
        if !allowed_kinds.contains(&msg.kind) {
            return Err("kind_denied");
        }
    }
    for (dot, owner, subject, _) in delta.labels() {
        if dot.station() != peer_station.get() {
            return Err("unauthorized_relay_label");
        }
        if owner != allowed_actor {
            return Err("unauthorized_label_owner");
        }
        if let Subject::Topic(t) = subject
            && !t.as_str().starts_with(allowed_prefix)
        {
            return Err("clearance_topic_label_denied");
        }
    }
    for (dot, reader, _) in delta.read_marks() {
        if dot.station() != peer_station.get() || reader != allowed_actor {
            return Err("unauthorized_read_mark");
        }
    }
    for dot in delta.withheld_dots() {
        if dot.station() != peer_station.get() {
            return Err("unauthorized_withheld_probe");
        }
    }
    for run in delta.retired_runs() {
        if run.station() != peer_station.get() {
            return Err("unauthorized_cross_station_retire");
        }
    }
    Ok(())
}

fn bench_marcellus_anagraph_wolves_e2e() {
    println!("=== Workload 5: marcellus + plethos::Anagraph + wolves E2E ===");
    let epoch1 = BoardId::from_bytes([6u8; 16]);
    let epoch2 = BoardId::from_bytes([7u8; 16]);
    let limits = Limits::default();

    let mut editor_disk = SimAnagraph::new();
    let mut editor = Station::new(epoch1, nz(1), &limits).unwrap();
    let _ = editor_disk.persist(&mut editor).unwrap();

    let mut guest_disk = SimAnagraph::new();
    let mut guest = Station::new(epoch1, nz(2), &limits).unwrap();
    let _ = guest_disk.persist(&mut guest).unwrap();

    let editor_addr = addr("editor");
    let guest_addr = addr("guest");

    // 1. Anagraph NotRecorded fault: Saving drops, station stays unsaved, retry forces snapshot.
    let m1 = editor
        .send(
            NOW,
            Draft::new(
                editor_addr.clone(),
                editor_addr.clone(),
                topic("local:notes"),
                b"must-survive-not-recorded",
            ),
        )
        .unwrap()
        .id;
    editor_disk.next_fault = AnagraphFault::NotRecorded;
    assert_eq!(
        editor_disk.persist(&mut editor),
        Err(AnagraphFault::NotRecorded)
    );
    assert!(editor.saved().is_none());
    let _ = editor_disk.persist(&mut editor).unwrap();
    assert!(editor.saved().is_some());
    assert!(editor.board().message(m1).is_some());

    // 2. Anagraph Indeterminate fault: bytes reached disk before error; stop writing & recover!
    let m2 = editor
        .send(
            NOW + 1,
            Draft::new(
                editor_addr.clone(),
                editor_addr.clone(),
                topic("local:notes"),
                b"must-survive-indeterminate",
            ),
        )
        .unwrap()
        .id;
    editor_disk.next_fault = AnagraphFault::Indeterminate;
    assert_eq!(
        editor_disk.persist(&mut editor),
        Err(AnagraphFault::Indeterminate)
    );
    assert!(editor.saved().is_none());
    let recovered_journal = Journal::read(&editor_disk.journal).unwrap();
    editor = Station::recover(
        epoch1,
        nz(1),
        &editor_disk.snapshot,
        &recovered_journal,
        &limits,
    )
    .unwrap();
    let _ = editor_disk.persist(&mut editor).unwrap();
    assert!(editor.board().message(m1).is_some());
    assert!(editor.board().message(m2).is_some());

    // 3. Fail-closed wolves policy gating before absorb (bad topic, bad kind, spoofed sender).
    let mut rogue = Station::new(epoch1, nz(2), &limits).unwrap();
    let _ = rogue.snapshot().done();
    let _ = rogue
        .send(
            NOW + 10,
            Draft::new(
                editor_addr.clone(),
                guest_addr.clone(),
                topic("local:secret"),
                b"leak",
            ),
        )
        .unwrap();
    let bad_topic_delta = save_delta(&mut rogue).0;
    assert_eq!(
        check_wolves_policy(&bad_topic_delta, nz(2), &guest_addr, "collab:", &[0, 2]),
        Err("clearance_topic_denied")
    );
    let _ = rogue
        .send(
            NOW + 11,
            Draft::new(
                editor_addr.clone(),
                guest_addr.clone(),
                topic("collab:chat"),
                b"ctrl",
            )
            .with_kind(99),
        )
        .unwrap();
    let bad_kind_delta = save_delta(&mut rogue).0;
    assert_eq!(
        check_wolves_policy(&bad_kind_delta, nz(2), &guest_addr, "collab:", &[0, 2]),
        Err("kind_denied")
    );
    let _ = rogue
        .send(
            NOW + 12,
            Draft::new(
                editor_addr.clone(),
                editor_addr.clone(),
                topic("collab:chat"),
                b"spoof",
            ),
        )
        .unwrap();
    let spoof_delta = save_delta(&mut rogue).0;
    assert_eq!(
        check_wolves_policy(&spoof_delta, nz(2), &guest_addr, "collab:", &[0, 2]),
        Err("unauthorized_sender")
    );

    // 4. 240 concurrent 120fps supersede heartbeats + Anagraph persist + wolves inspect + absorb.
    let hb_topic = topic("collab:presence");
    let mut slot = guest
        .send(
            NOW + 100,
            Draft::new(
                editor_addr.clone(),
                guest_addr.clone(),
                hb_topic.clone(),
                b"pos:0",
            )
            .with_kind(2),
        )
        .unwrap()
        .id;
    let first_delta = guest_disk.persist(&mut guest).unwrap();
    check_wolves_policy(&first_delta, nz(2), &guest_addr, "collab:", &[0, 2]).unwrap();
    let _ = editor.absorb(NOW + 100, &first_delta).unwrap();
    let _ = editor_disk.persist(&mut editor).unwrap();

    let mut samples_ns = Vec::with_capacity(240);
    let mut stale_epoch1_frame = Vec::new();
    for tick in 1..=240u64 {
        let t0 = Instant::now();
        slot = guest
            .supersede(
                NOW + 100 + tick,
                slot,
                Draft::new(
                    editor_addr.clone(),
                    guest_addr.clone(),
                    hb_topic.clone(),
                    format!("pos:{tick}").into_bytes(),
                )
                .with_kind(2),
            )
            .unwrap()
            .id;
        let delta = guest_disk.persist(&mut guest).unwrap();
        if tick == 120 {
            stale_epoch1_frame = delta.frames(&limits).remove(0);
        }
        check_wolves_policy(&delta, nz(2), &guest_addr, "collab:", &[0, 2]).unwrap();
        let abs = editor.absorb(NOW + 100 + tick, &delta).unwrap();
        debug_assert_eq!(abs.arrived.len(), 1);
        debug_assert_eq!(abs.retired.len(), 1);
        let _ = editor_disk.persist(&mut editor).unwrap();
        samples_ns.push(t0.elapsed().as_nanos() as u64);
    }
    samples_ns.sort_unstable();
    let p50_us = samples_ns[samples_ns.len() / 2] as f64 / 1_000.0;
    let p99_us = samples_ns[(samples_ns.len() * 99) / 100] as f64 / 1_000.0;
    assert_eq!(editor.board().topic_len(&hb_topic), 1);

    // 5. Board::reseed epoch rollover + anti-resurrection of stale epoch-1 frame.
    let pre_live = editor.board().len();
    let mut epoch2_editor = editor.board().reseed(epoch2, nz(1), &limits).unwrap();
    let _ = epoch2_editor.snapshot().done();
    assert_eq!(epoch2_editor.board().len(), pre_live);
    assert_eq!(epoch2_editor.board().seen().run_count(), 1);
    assert_eq!(
        Frame::decode(epoch2, &stale_epoch1_frame, &limits),
        Err(DecodeError::WrongBoard {
            expected: epoch2,
            actual: epoch1,
        })
    );
    let old_delta = match Frame::decode(epoch1, &stale_epoch1_frame, &limits).unwrap() {
        Frame::Delta(d) => d,
        _ => unreachable!(),
    };
    assert_eq!(
        epoch2_editor.absorb(NOW + 1_000, &old_delta),
        Err(Refusal::WrongBoard {
            expected: epoch2,
            actual: epoch1,
        })
    );

    println!(
        "  240x (supersede + Anagraph + wolves + absorb):               p50={p50_us:.1} us, p99={p99_us:.1} us"
    );
    println!(
        "  NotRecorded/Indeterminate recovery + epoch rollover:         0 lost, 0 resurrections (live={pre_live})"
    );
}

fn bench_hostile_wire_and_restore_breakdown() {
    println!("=== Workload 6: 3.71 MiB Snapshot / Glance / Hostile Wire Breakdown ===");
    let board_id = BoardId::from_bytes([8u8; 16]);
    let other_board = BoardId::from_bytes([9u8; 16]);
    let limits = Limits {
        max_total_messages: 4_096,
        max_messages_per_box: 4_096,
        max_read_runs: 4_096,
        ..Limits::default()
    };
    let mut st = Station::new(board_id, nz(1), &limits).unwrap();
    let _ = st.snapshot().done();
    let hub = addr("editor");
    let worker = addr("agent");
    let body_2k = vec![b'z'; 2_000];
    let topics: Vec<Topic> = (0..20).map(|i| topic(&format!("lane:{i}"))).collect();
    for i in 0..1_900usize {
        let _ = st
            .send(
                NOW + i as u64,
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
    let hot = topic("lane:hot");
    let _ = st
        .send(
            NOW + 5_000,
            Draft::new(hub.clone(), worker.clone(), hot.clone(), b"one-entry"),
        )
        .unwrap();
    let (_, entry_bytes) = save_delta(&mut st);
    let journal = Journal::read(&entry_bytes).unwrap();

    let iters = 50usize;
    let t0 = Instant::now();
    for _ in 0..iters {
        let _ = Glance::new(board_id, &snap, &Journal::default()).unwrap();
    }
    let g_new_snap_dt = t0.elapsed();

    let t0 = Instant::now();
    for _ in 0..iters {
        let _ = Glance::new(board_id, &snap, &journal).unwrap();
    }
    let g_new_jrn_dt = t0.elapsed();

    let base_g = Glance::new(board_id, &snap, &Journal::default()).unwrap();
    let t0 = Instant::now();
    for _ in 0..iters {
        let _ = base_g.with_journal(&journal).unwrap();
    }
    let g_with_jrn_dt = t0.elapsed();

    let g = base_g.with_journal(&journal).unwrap();
    let t0 = Instant::now();
    for _ in 0..iters {
        let tail = g.topic_tail(&hot, 50);
        assert_eq!(tail.len(), 1);
    }
    let g_tail_dt = t0.elapsed();

    let t0 = Instant::now();
    for _ in 0..10 {
        let _ = st.board().snapshot();
    }
    let snap_encode_dt = t0.elapsed();

    let t0 = Instant::now();
    for _ in 0..10 {
        let _ = Board::restore(board_id, &snap, &limits).unwrap();
    }
    let restore_dt = t0.elapsed();

    // Hostile rejection timings (truncated, bad fingerprint, wrong board, tight limit).
    let trunc_snap = &snap[..snap.len() - 1];
    let mut bad_fp = snap.clone();
    *bad_fp.last_mut().unwrap() ^= 0xff;
    let tight = Limits {
        max_total_messages: 10,
        ..limits
    };

    let t0 = Instant::now();
    for _ in 0..iters {
        assert!(Board::restore(board_id, trunc_snap, &limits).is_err());
    }
    let rej_trunc_dt = t0.elapsed();

    let t0 = Instant::now();
    for _ in 0..iters {
        assert!(Board::restore(board_id, &bad_fp, &limits).is_err());
    }
    let rej_fp_dt = t0.elapsed();

    let t0 = Instant::now();
    for _ in 0..iters {
        assert!(Board::restore(other_board, &snap, &limits).is_err());
    }
    let rej_board_dt = t0.elapsed();

    let t0 = Instant::now();
    for _ in 0..iters {
        assert!(Board::restore(board_id, &snap, &tight).is_err());
    }
    let rej_limit_dt = t0.elapsed();

    println!(
        "  Glance::new (3.71 MiB snap only):                            {:.1} us/op",
        fmt_us(g_new_snap_dt, iters)
    );
    println!(
        "  Glance::new (3.71 MiB snap + 1-msg journal):                 {:.1} us/op",
        fmt_us(g_new_jrn_dt, iters)
    );
    println!(
        "  Glance::with_journal (reuse 3.71 MiB snap + 1-msg journal):  {:.1} us/op",
        fmt_us(g_with_jrn_dt, iters)
    );
    println!(
        "  Glance::topic_tail(50) (on constructed Glance):              {:.1} us/op",
        fmt_us(g_tail_dt, iters)
    );
    println!(
        "  Board::snapshot (3.71 MiB):                                  {:.1} us/op",
        fmt_us(snap_encode_dt, 10)
    );
    println!(
        "  Board::restore  (3.71 MiB):                                  {:.1} us/op",
        fmt_us(restore_dt, 10)
    );
    println!(
        "  restore reject: trunc={:.1} us, bad_fp={:.1} us, wrong_board={:.1} us, over_limit={:.1} us",
        fmt_us(rej_trunc_dt, iters),
        fmt_us(rej_fp_dt, iters),
        fmt_us(rej_board_dt, iters),
        fmt_us(rej_limit_dt, iters)
    );
}
