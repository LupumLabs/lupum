//! Hot-path timings and allocation counts for `peek`, `Text::receive`, text frames,
//! large `Text` claims, and collection/domain frames.
//! Run alone with `cargo test --release --test hot_path_cost -- --ignored --nocapture`.

use std::time::Instant;

use rhapsode::collections::{
    CollectionLimits, Frame, FrameLimits, MapEdit, MultiValueRegister, ObservedMap, ObservedSet,
    RegisterEdit, SetEdit,
};
use rhapsode::domain::{Domain, DomainLimits, Frames, Scope};
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, TextLimits};
use rhapsode::{Text, Writer, peek};

fn measure<T, R>(
    name: &str,
    rounds: usize,
    prepare: impl Fn() -> T,
    mut work: impl FnMut(&mut T) -> R,
) {
    let mut taken = Vec::with_capacity(rounds);
    for _ in 0..rounds {
        let mut state = prepare();
        let start = Instant::now();
        std::hint::black_box(work(&mut state));
        taken.push(start.elapsed().as_secs_f64() * 1e3);
    }
    taken.sort_by(f64::total_cmp);
    let mut state = prepare();
    let used = allocation_counter::measure(|| {
        std::hint::black_box(work(&mut state));
    });
    let (min, median) = (taken[0], taken[taken.len() / 2]);
    println!(
        "| {name} | {min:.2} | {median:.2} | {} | {} |",
        used.count_total, used.bytes_total
    );
}

/// Builds a text with `stations` distinct stations, each inserting 1 visible + 1 removed char,
/// yielding a large `Claim` with `stations` held entries and `stations` removed runs.
fn large_claim_text(stations: u32) -> Text {
    let limits = TextLimits::MAX;
    let doc = DocumentId(42);
    let mut runs = Vec::with_capacity(stations as usize * 35);
    let count = stations * 2;
    for s in 1..=stations {
        // Insert visible 'a' at (s, 1) tick 1, then removed run at (s, 2) tick 2 anchored after (s, 1).
        runs.extend_from_slice(&s.to_be_bytes());
        runs.extend_from_slice(&1u64.to_be_bytes());
        runs.extend_from_slice(&1u64.to_be_bytes());
        runs.push(0); // Origin
        runs.push(1); // Text
        runs.extend_from_slice(&1u32.to_be_bytes());
        runs.push(b'a');
    }
    for s in 1..=stations {
        runs.extend_from_slice(&s.to_be_bytes());
        runs.extend_from_slice(&2u64.to_be_bytes());
        runs.extend_from_slice(&2u64.to_be_bytes());
        runs.push(1); // After
        runs.extend_from_slice(&s.to_be_bytes());
        runs.extend_from_slice(&1u64.to_be_bytes());
        runs.push(0); // Removed
        runs.extend_from_slice(&1u32.to_be_bytes());
    }
    let mut frame = Vec::with_capacity(7 + 16 + 4 + runs.len() + 8);
    frame.extend_from_slice(b"RHAP\x01\x04\x03");
    frame.extend_from_slice(&doc.0.to_be_bytes());
    frame.extend_from_slice(&count.to_be_bytes());
    frame.extend_from_slice(&runs);
    frame.extend_from_slice(&0u32.to_be_bytes());
    let crc = frame.iter().fold(u32::MAX, |crc, &byte| {
        let step = |crc, _| (crc >> 1) ^ (0xedb8_8320 * (crc & 1));
        (0..8).fold(crc ^ u32::from(byte), step)
    });
    frame.extend_from_slice(&(!crc).to_be_bytes());
    let snap = Snapshot::from_bytes(&frame, limits).unwrap();
    Text::restore(snap, Writer::assume_exclusive(u32::MAX), limits).unwrap()
}

#[test]
#[ignore = "a benchmark"]
fn hot_paths() {
    println!("| benchmark | min ms | median ms | allocs | bytes allocated |");
    println!("|---|---|---|---|---|");

    // 1. peek across 100k mixed frames.
    let mut t = Text::new(DocumentId(7), Writer::assume_exclusive(1), TextLimits::MAX);
    let t_change = t.insert(0, "hello").unwrap().to_bytes().unwrap();
    let t_snap = t.snapshot().to_bytes().unwrap();
    let t_claim = t.claim().to_bytes().unwrap();
    let mut m = ObservedMap::<Vec<u8>, Vec<u8>>::new(
        Scope {
            object: 7,
            domain: 1,
            generation: 0,
        },
        Writer::assume_exclusive(1),
        CollectionLimits::default(),
    );
    let m_change = m
        .put(b"k".to_vec(), b"v".to_vec())
        .unwrap()
        .change()
        .to_bytes(FrameLimits::default())
        .unwrap();
    let m_snap = m.snapshot().to_bytes(FrameLimits::default()).unwrap();
    let mixed = [t_change, t_snap, t_claim, m_change, m_snap];
    measure(
        "peek (100k frames)",
        7,
        || (),
        |_| {
            let mut sum = 0usize;
            for i in 0..100_000 {
                let h = peek(&mixed[i % mixed.len()]).unwrap();
                sum ^= h.scope.object as usize;
            }
            sum
        },
    );

    // 2. Text::receive on 10k single-edit peer messages.
    let make_peer_edits = || {
        let mut author = Text::new(DocumentId(9), Writer::assume_exclusive(1), TextLimits::MAX);
        let edits: Vec<_> = (0..10_000)
            .map(|i| author.insert(i, "x").unwrap())
            .collect();
        let reader = Text::new(DocumentId(9), Writer::assume_exclusive(2), TextLimits::MAX);
        (edits, reader)
    };
    measure(
        "Text::receive (10k single edits)",
        5,
        make_peer_edits,
        |(edits, reader)| {
            for edit in edits.iter() {
                reader.receive(edit).unwrap();
            }
            reader.len()
        },
    );

    // 3. Large Text Claim encode/decode (100k stations + 100k removed runs -> ~2.8 MB;
    //    and 400k stations + 400k removed runs -> ~11.2 MB).
    for stations in [100_000u32, 400_000u32] {
        let doc = large_claim_text(stations);
        let claim = doc.claim();
        let bytes = claim.to_bytes().unwrap();
        let label_enc = format!(
            "Claim::to_bytes ({stations} stns, {:.1} MB)",
            bytes.len() as f64 / 1e6
        );
        let label_dec = format!(
            "Claim::from_bytes ({stations} stns, {:.1} MB)",
            bytes.len() as f64 / 1e6
        );
        measure(&label_enc, 5, || (), |_| claim.to_bytes().unwrap().len());
        measure(
            &label_dec,
            5,
            || (),
            |_| {
                Claim::from_bytes(&bytes, TextLimits::MAX)
                    .unwrap()
                    .document()
            },
        );
    }

    // 4. Snapshot and Change encode/decode (100k stations -> ~7.1 MB frame).
    let large_doc = large_claim_text(100_000);
    let snap = large_doc.snapshot().clone();
    let snap_bytes = snap.to_bytes().unwrap();
    let empty_claim =
        Text::new(DocumentId(42), Writer::assume_exclusive(0), TextLimits::MAX).claim();
    let change = snap.changes_since(&empty_claim).unwrap();
    let change_bytes = change.to_bytes().unwrap();
    measure(
        &format!(
            "Change::to_bytes (200k runs, {:.1} MB)",
            change_bytes.len() as f64 / 1e6
        ),
        5,
        || (),
        |_| change.to_bytes().unwrap().len(),
    );
    measure(
        &format!(
            "Change::from_bytes (200k runs, {:.1} MB)",
            change_bytes.len() as f64 / 1e6
        ),
        5,
        || (),
        |_| {
            Change::from_bytes(&change_bytes, TextLimits::MAX)
                .unwrap()
                .document()
        },
    );
    measure(
        &format!(
            "Snapshot::to_bytes (200k runs, {:.1} MB)",
            snap_bytes.len() as f64 / 1e6
        ),
        5,
        || (),
        |_| snap.to_bytes().unwrap().len(),
    );
    measure(
        &format!(
            "Snapshot::from_bytes (200k runs, {:.1} MB)",
            snap_bytes.len() as f64 / 1e6
        ),
        5,
        || (),
        |_| {
            Snapshot::from_bytes(&snap_bytes, TextLimits::MAX)
                .unwrap()
                .document()
        },
    );

    // 5. Domain Frames encode/decode (4096 live entries across 256 stations).
    let scope = Scope {
        object: 1,
        domain: 2,
        generation: 3,
    };
    let frames = Frames::records(16 << 20);
    let mut dom = Domain::<Vec<u8>>::new(DomainLimits::default());
    for i in 0..4_096u32 {
        let w = Writer::assume_exclusive((i % 256) + 1);
        dom.write(&w, vec![b'x'; 256], [])
            .unwrap()
            .1
            .commit()
            .unwrap();
    }
    let dom_claim = dom.claim();
    let dom_claim_bytes = frames.encode_claim(scope, &dom_claim).unwrap();
    let dom_snap = dom.snapshot();
    let dom_snap_bytes = frames.encode_snapshot(scope, &dom_snap).unwrap();
    measure(
        &format!("Frames::encode_claim ({} B)", dom_claim_bytes.len()),
        7,
        || (),
        |_| frames.encode_claim(scope, &dom_claim).unwrap().len(),
    );
    measure(
        &format!("Frames::decode_claim ({} B)", dom_claim_bytes.len()),
        7,
        || (),
        |_| frames.decode_claim(&dom_claim_bytes).unwrap().0,
    );
    measure(
        &format!(
            "Frames::encode_snapshot ({:.1} MB)",
            dom_snap_bytes.len() as f64 / 1e6
        ),
        7,
        || (),
        |_| frames.encode_snapshot(scope, &dom_snap).unwrap().len(),
    );
    measure(
        &format!(
            "Frames::decode_snapshot ({:.1} MB)",
            dom_snap_bytes.len() as f64 / 1e6
        ),
        7,
        || (),
        |_| {
            frames
                .decode_snapshot::<Vec<u8>>(&dom_snap_bytes)
                .unwrap()
                .0
        },
    );

    // 6. Text::text(), Text::claim(), and Text::changes_since() on dense (100k chars) and
    //    heavy-tombstone (95k deleted / 5k visible) documents.
    let mut dense = Text::new(DocumentId(50), Writer::assume_exclusive(1), TextLimits::MAX);
    let chunk = "abcdefghij".repeat(100); // 1k ASCII chars
    for i in 0..100usize {
        dense.insert(i * 1_000, &chunk).unwrap();
    }
    let mut peer_partial = Text::new(DocumentId(50), Writer::assume_exclusive(2), TextLimits::MAX);
    peer_partial
        .receive(&dense.changes_since(&peer_partial.claim()).unwrap())
        .unwrap();
    dense.insert(dense.len(), &"z".repeat(2_000)).unwrap();
    let partial_claim = peer_partial.claim();
    let empty_doc_claim =
        Text::new(DocumentId(50), Writer::assume_exclusive(3), TextLimits::MAX).claim();

    measure(
        "Text::text (102k visible ASCII)",
        7,
        || (),
        |_| dense.text().len(),
    );
    measure(
        "Text::claim (102k visible, 1 stn)",
        7,
        || (),
        |_| dense.claim().document(),
    );
    measure(
        "Text::changes_since (102k full)",
        5,
        || (),
        |_| dense.changes_since(&empty_doc_claim).unwrap().document(),
    );
    measure(
        "Text::changes_since (2k delta of 102k)",
        7,
        || (),
        |_| dense.changes_since(&partial_claim).unwrap().document(),
    );

    let mut sparse = Text::new(DocumentId(51), Writer::assume_exclusive(1), TextLimits::MAX);
    sparse.insert(0, &"a".repeat(100_000)).unwrap();
    // Delete 95% of the document in 950 separated 100-char chunks, leaving visible
    // characters between every gap so `DotRuns` holds 950 distinct removed runs.
    for i in 0..950usize {
        let start = i * 2 + 1;
        sparse.delete(start..start + 100).unwrap();
    }
    let sparse_claim_bytes = sparse.claim().to_bytes().unwrap();
    assert!(
        sparse_claim_bytes.len() >= 950 * 16,
        "expected 950 fragmented removed runs, got {} B claim",
        sparse_claim_bytes.len()
    );
    let sparse_empty_claim =
        Text::new(DocumentId(51), Writer::assume_exclusive(2), TextLimits::MAX).claim();
    measure(
        "Text::text (5k vis / 95k tombstones)",
        7,
        || (),
        |_| sparse.text().len(),
    );
    measure(
        "Text::claim (950 removed runs)",
        7,
        || (),
        |_| sparse.claim().document(),
    );
    measure(
        "Text::changes_since (5k vis / 95k tomb)",
        5,
        || (),
        |_| {
            sparse
                .changes_since(&sparse_empty_claim)
                .unwrap()
                .document()
        },
    );

    // 7. Collection batch prepare/commit (ObservedMap, ObservedSet, MultiValueRegister).
    let map_batch: Vec<MapEdit<Vec<u8>, Vec<u8>>> = (0..500u32)
        .map(|i| MapEdit::Put(i.to_be_bytes().to_vec(), vec![b'v'; 32]))
        .collect();
    measure(
        "ObservedMap::prepare+commit (500 puts)",
        7,
        || {
            ObservedMap::<Vec<u8>, Vec<u8>>::new(
                scope,
                Writer::assume_exclusive(1),
                CollectionLimits::default(),
            )
        },
        |map| {
            let prep = map.prepare(map_batch.clone()).unwrap();
            let applied = prep.commit();
            applied
                .change()
                .to_bytes(FrameLimits::default())
                .unwrap()
                .len()
        },
    );
    let set_batch: Vec<SetEdit<Vec<u8>>> = (0..500u32)
        .map(|i| SetEdit::Insert(i.to_be_bytes().to_vec()))
        .collect();
    measure(
        "ObservedSet::prepare+commit (500 ins)",
        7,
        || {
            ObservedSet::<Vec<u8>>::new(
                scope,
                Writer::assume_exclusive(1),
                CollectionLimits::default(),
            )
        },
        |set| {
            let prep = set.prepare(set_batch.clone()).unwrap();
            let applied = prep.commit();
            applied
                .change()
                .to_bytes(FrameLimits::default())
                .unwrap()
                .len()
        },
    );
    let reg_batch: Vec<RegisterEdit<Vec<u8>>> = (0..200u32)
        .map(|i| RegisterEdit::Assign(i.to_be_bytes().to_vec()))
        .collect();
    measure(
        "MultiValueRegister::prepare+commit (200)",
        7,
        || {
            MultiValueRegister::<Vec<u8>>::new(
                scope,
                Writer::assume_exclusive(1),
                CollectionLimits::default(),
            )
        },
        |reg| {
            let prep = reg.prepare(reg_batch.clone()).unwrap();
            let applied = prep.commit();
            applied
                .change()
                .to_bytes(FrameLimits::default())
                .unwrap()
                .len()
        },
    );

    // 8. DurableText over FileStore (open, WAL append, compact, reload).
    #[cfg(all(unix, feature = "std"))]
    {
        use core::num::NonZeroU32;
        use rhapsode::durable::{DurableText, FileStore, Manifest, OperationId};

        let doc_id = DocumentId(88);
        let station = 1u32;
        let d_limits = TextLimits::default();
        let mut base_text = Text::new(doc_id, Writer::assume_exclusive(station), d_limits);
        base_text.insert(0, &"b".repeat(8_000)).unwrap();
        let manifest = Manifest::new(
            base_text.into_snapshot(),
            [(station, 20_000)].into(),
            d_limits,
            2_000,
        )
        .unwrap();

        // 8a. 16 WAL appends on an already-created FileStore handle.
        let append_dir = TempDir::new("bench-append");
        let mut append_writer = DurableText::create(
            manifest.clone(),
            Writer::assume_exclusive(station),
            FileStore::open(&append_dir.0, 4 << 20).unwrap(),
        )
        .unwrap();
        let mut next_op = 1u32;
        measure(
            "DurableText::append (16 WAL ops)",
            5,
            || (),
            |_| {
                for _ in 0..16 {
                    let op = OperationId::new(NonZeroU32::new(next_op).unwrap());
                    next_op += 1;
                    let view = append_writer.view_version();
                    let len = append_writer.len();
                    append_writer.insert(op, view, len, "abcdefgh").unwrap();
                }
                append_writer.len()
            },
        );

        // 8b. DurableText::open + reload on a checkpoint with 100 WAL records.
        let open_dir = TempDir::new("bench-open");
        {
            let mut w = DurableText::create(
                manifest.clone(),
                Writer::assume_exclusive(station),
                FileStore::open(&open_dir.0, 4 << 20).unwrap(),
            )
            .unwrap();
            for i in 1..=100u32 {
                let op = OperationId::new(NonZeroU32::new(i).unwrap());
                let view = w.view_version();
                let len = w.len();
                w.insert(op, view, len, "0123456789").unwrap();
            }
        }
        measure(
            "DurableText::open (8k base + 100 WAL)",
            5,
            || (),
            |_| {
                let opened = DurableText::open(
                    manifest.clone(),
                    Writer::assume_exclusive(station),
                    FileStore::open(&open_dir.0, 4 << 20).unwrap(),
                )
                .unwrap();
                opened.len()
            },
        );
        let mut reload_writer = DurableText::open(
            manifest.clone(),
            Writer::assume_exclusive(station),
            FileStore::open(&open_dir.0, 4 << 20).unwrap(),
        )
        .unwrap();
        measure(
            "DurableText::reload (8k base + 100 WAL)",
            5,
            || (),
            |_| {
                reload_writer.reload().unwrap();
                reload_writer.len()
            },
        );
        // 8c. DurableText first commit after open (folds WAL into full checkpoint).
        // `TempDir` drops outside the measured closure so cleanup is excluded from timings/allocs.
        measure(
            "DurableText::compact (fold 100 WAL)",
            5,
            || {
                let d = TempDir::new("bench-compact");
                std::fs::copy(open_dir.0.join("checkpoint"), d.0.join("checkpoint")).unwrap();
                let w = DurableText::open(
                    manifest.clone(),
                    Writer::assume_exclusive(station),
                    FileStore::open(&d.0, 4 << 20).unwrap(),
                )
                .unwrap();
                (d, w)
            },
            |(_d, w)| {
                let op = OperationId::new(NonZeroU32::new(101).unwrap());
                let view = w.view_version();
                let len = w.len();
                w.insert(op, view, len, "x").unwrap();
                w.len()
            },
        );
    }
}

#[cfg(all(unix, feature = "std"))]
struct TempDir(std::path::PathBuf);

#[cfg(all(unix, feature = "std"))]
impl TempDir {
    fn new(tag: &str) -> Self {
        use std::os::unix::fs::DirBuilderExt;
        use std::sync::atomic::{AtomicUsize, Ordering};

        static SEQ: AtomicUsize = AtomicUsize::new(0);
        let parent = std::env::temp_dir();
        loop {
            let path = parent.join(format!(
                "rhapsode-{tag}-{}-{}",
                std::process::id(),
                SEQ.fetch_add(1, Ordering::Relaxed)
            ));
            match std::fs::DirBuilder::new().mode(0o700).create(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("cannot create {}: {error}", path.display()),
            }
        }
    }
}

#[cfg(all(unix, feature = "std"))]
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn frame_encoders_use_exact_single_allocation_and_peek_allocates_nothing() {
    // 256 stations + local writer (257 total) exercises the >128-station spill path.
    let mut doc = large_claim_text(256);
    let edit = doc.insert(0, "hello world").unwrap();
    let claim = doc.claim();
    let snap = doc.snapshot().clone();

    let mut claim_bytes = Vec::new();
    let claim_allocs = allocation_counter::measure(|| {
        claim_bytes = claim.to_bytes().unwrap();
    });
    assert_eq!(claim_allocs.count_total, 1);
    assert_eq!(claim_bytes.capacity(), claim_bytes.len());

    let mut change_bytes = Vec::new();
    let change_allocs = allocation_counter::measure(|| {
        change_bytes = edit.to_bytes().unwrap();
    });
    assert_eq!(change_allocs.count_total, 1);
    assert_eq!(change_bytes.capacity(), change_bytes.len());

    let mut snap_bytes = Vec::new();
    let snap_allocs = allocation_counter::measure(|| {
        snap_bytes = snap.to_bytes().unwrap();
    });
    assert_eq!(snap_bytes.capacity(), snap_bytes.len());
    // Flat text arena eliminates per-run String allocations across all 256 visible runs.
    assert!(
        snap_allocs.count_total <= 8,
        "Snapshot::to_bytes allocated {} times",
        snap_allocs.count_total
    );

    // Verify both <=128-station (stack preflight) and 257-station (1-alloc Vec fallback) decodes.
    for stations in [127u32, 256u32] {
        let sample = large_claim_text(stations);
        let full_change_bytes = sample
            .changes_since(
                &Text::new(DocumentId(42), Writer::assume_exclusive(0), TextLimits::MAX).claim(),
            )
            .unwrap()
            .to_bytes()
            .unwrap();
        let change_decode_allocs = allocation_counter::measure(|| {
            let decoded = Change::from_bytes(&full_change_bytes, TextLimits::MAX).unwrap();
            assert_eq!(decoded.document(), DocumentId(42));
        });
        assert!(
            change_decode_allocs.count_total <= 8,
            "Change::from_bytes ({stations} stations) allocated {} times",
            change_decode_allocs.count_total
        );
    }

    let scope = Scope {
        object: 1,
        domain: 2,
        generation: 3,
    };
    let frames = Frames::records(1 << 20);
    let mut dom = Domain::<Vec<u8>>::new(DomainLimits::default());
    for s in 1..=64u32 {
        let w = Writer::assume_exclusive(s);
        dom.write(&w, vec![b'v'; 32], [])
            .unwrap()
            .1
            .commit()
            .unwrap();
    }
    let dom_claim = dom.claim();
    let mut dom_claim_bytes = Vec::new();
    let dom_claim_allocs = allocation_counter::measure(|| {
        dom_claim_bytes = frames.encode_claim(scope, &dom_claim).unwrap();
    });
    assert_eq!(dom_claim_allocs.count_total, 1);
    assert_eq!(dom_claim_bytes.capacity(), dom_claim_bytes.len());

    // Oversized claim and oversized snapshot are refused before allocating any output buffer.
    let tiny = Frames::records(dom_claim_bytes.len() - 1);
    let refused_claim = allocation_counter::measure(|| {
        assert!(tiny.encode_claim(scope, &dom_claim).is_err());
    });
    assert_eq!(refused_claim.count_total, 0);

    let dom_snap = dom.snapshot();
    let tiny_snap = Frames::records(128);
    let refused_snap = allocation_counter::measure(|| {
        assert!(tiny_snap.encode_snapshot(scope, &dom_snap).is_err());
    });
    assert_eq!(refused_snap.count_total, 0);

    // Replaying an already-held fragmented change and early limit refusals avoid allocating placement vecs.
    let empty_claim =
        Text::new(DocumentId(42), Writer::assume_exclusive(0), TextLimits::MAX).claim();
    let full_change = doc.changes_since(&empty_claim).unwrap();
    let dup_allocs = allocation_counter::measure(|| {
        assert!(!doc.receive(&full_change).unwrap());
    });
    assert_eq!(dup_allocs.count_total, 0);

    let mut tiny_text = Text::new(
        DocumentId(42),
        Writer::assume_exclusive(u32::MAX - 1),
        TextLimits::default().with_max_retained(0),
    );
    let limit_allocs = allocation_counter::measure(|| {
        assert!(tiny_text.receive(&full_change).is_err());
    });
    // Only the first run's Novel tracking nodes are allocated before limits refuse; no placement vec.
    assert!(limit_allocs.count_total <= 2);
    assert!(limit_allocs.bytes_total < 4096);

    let peek_allocs = allocation_counter::measure(|| {
        for frame in [&claim_bytes, &change_bytes, &snap_bytes, &dom_claim_bytes] {
            let _ = std::hint::black_box(peek(frame).unwrap());
        }
    });
    assert_eq!(peek_allocs.count_total, 0);

    // Single-run peer `Text::receive` avoids `Admission` Vec/BTreeMap overhead across 1k edits.
    let mut author = Text::new(DocumentId(9), Writer::assume_exclusive(1), TextLimits::MAX);
    let edits: Vec<_> = (0..1_000).map(|i| author.insert(i, "x").unwrap()).collect();
    let mut reader = Text::new(DocumentId(9), Writer::assume_exclusive(2), TextLimits::MAX);
    let receive_allocs = allocation_counter::measure(|| {
        for edit in &edits {
            assert!(reader.receive(edit).unwrap());
        }
    });
    assert_eq!(reader.len(), 1_000);
    assert!(
        receive_allocs.count_total <= 4_000,
        "1k single-run Text::receive allocated {} times (expected <= 4/edit)",
        receive_allocs.count_total
    );
    assert!(
        receive_allocs.bytes_total <= 256_000,
        "1k single-run Text::receive allocated {} bytes (expected <= 256 B/edit)",
        receive_allocs.bytes_total
    );

    // Dense, repeated-prepend (`Before` chain), and heavy-tombstone `Text::text()` all
    // allocate only the output `String` (zero auxiliary traversal stack).
    let mut dense = Text::new(DocumentId(60), Writer::assume_exclusive(1), TextLimits::MAX);
    dense.insert(0, &"a".repeat(10_000)).unwrap();
    let dense_allocs = allocation_counter::measure(|| {
        let s = dense.text();
        assert_eq!(s.len(), 10_000);
        assert!(s.bytes().all(|b| b == b'a'));
    });
    assert_eq!(dense_allocs.count_total, 1);
    assert_eq!(dense_allocs.bytes_total, 10_000);

    let mut prepended = Text::new(DocumentId(61), Writer::assume_exclusive(1), TextLimits::MAX);
    for i in 0..2_000usize {
        let ch = [b'a' + (i % 26) as u8];
        prepended
            .insert(0, core::str::from_utf8(&ch).unwrap())
            .unwrap();
    }
    let expected_prepended: String = (0..2_000usize)
        .rev()
        .map(|i| (b'a' + (i % 26) as u8) as char)
        .collect();
    let prepend_allocs = allocation_counter::measure(|| {
        assert_eq!(prepended.text(), expected_prepended);
    });
    assert_eq!(prepend_allocs.count_total, 1);
    assert_eq!(prepend_allocs.bytes_total, 2_000);

    dense.delete(250..9_750).unwrap(); // 500 visible / 9_500 tombstones
    let sparse_allocs = allocation_counter::measure(|| {
        let s = dense.text();
        assert_eq!(s.len(), 500);
        assert!(s.bytes().all(|b| b == b'a'));
    });
    assert_eq!(sparse_allocs.count_total, 1);
    assert_eq!(sparse_allocs.bytes_total, 500);

    // FileStore::read_checkpoint reserves exact size and FileStore::append reuses its compare buffer.
    #[cfg(all(unix, feature = "std"))]
    {
        use rhapsode::durable::{FileStore, Store};

        let dir = TempDir::new("filestore-alloc");
        let mut store = FileStore::open(&dir.0, 1 << 20).unwrap();
        let payload = vec![b'k'; 32 * 1024];
        store.commit(None, &payload).unwrap();

        let load_allocs = allocation_counter::measure(|| {
            let loaded = store.load().unwrap().unwrap();
            assert_eq!(loaded.len(), payload.len());
            assert_eq!(loaded.capacity(), payload.len());
        });
        assert!(
            load_allocs.bytes_total <= (payload.len() as u64) + 2048,
            "FileStore::load allocated {} bytes for {} B checkpoint",
            load_allocs.bytes_total,
            payload.len()
        );

        // First append warms the reusable compare buffer; second append must not reallocate it.
        assert!(store.append(&payload, b"1234").unwrap());
        let mut extended = payload;
        extended.extend_from_slice(b"1234");
        let second_append_allocs = allocation_counter::measure(|| {
            assert!(store.append(&extended, b"5678").unwrap());
        });
        assert!(
            second_append_allocs.bytes_total <= 2048,
            "second FileStore::append reallocated compare buffer ({} bytes)",
            second_append_allocs.bytes_total
        );
    }
}
