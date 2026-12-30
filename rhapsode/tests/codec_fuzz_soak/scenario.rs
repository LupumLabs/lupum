// Pure `no_std` + `alloc` deterministic multi-station scenario.
//
// Executed natively by `tests/codec_fuzz_soak/main.rs` against a pinned golden
// length and SHA-256 that was differentially verified byte-for-byte identical
// across `aarch64-apple-darwin`, `x86_64-unknown-linux-gnu`, and freestanding
// `wasm32-unknown-unknown` (`--no-default-features`) under Node.js WebAssembly.

use alloc::vec;
use alloc::vec::Vec;

use rhapsode::Writer;
use rhapsode::collections::{
    CollectionLimits, Frame, FrameLimits, MapChange, MapClaim, MapSnapshot, MultiValueRegister,
    ObservedMap, ObservedSet, RegisterChange, RegisterClaim, RegisterSnapshot, SetChange, SetClaim,
    SetSnapshot,
};
use rhapsode::domain::{Domain, DomainLimits, Frames, Scope};
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, Text, TextLimits};

struct Rng(u64);

impl Rng {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn range(&mut self, upper: usize) -> usize {
        if upper == 0 {
            0
        } else {
            (self.next_u64() % (upper as u64)) as usize
        }
    }
}

fn push_blob(out: &mut Vec<u8>, tag: u8, bytes: &[u8]) {
    out.push(tag);
    out.extend_from_slice(&(bytes.len() as u32).to_be_bytes());
    out.extend_from_slice(bytes);
}

/// Runs randomized multi-station Text, Register, Set, Map, and Domain histories
/// and returns a deterministic transcript of every wire frame and final view.
pub(super) fn run_determinism_transcript() -> Vec<u8> {
    let mut rng = Rng::new(0x5248_4150_534f_4445);
    let mut out = Vec::with_capacity(64 * 1024);

    run_text_scenario(&mut rng, &mut out);
    run_register_scenario(&mut rng, &mut out);
    run_set_scenario(&mut rng, &mut out);
    run_map_scenario(&mut rng, &mut out);
    run_domain_scenario(&mut rng, &mut out);

    out
}

fn run_text_scenario(rng: &mut Rng, out: &mut Vec<u8>) {
    const PIECES: [&str; 8] = ["a", "bc", "é", "中", "🦀", "λx", "01", "±"];
    let doc = DocumentId(0x0123_4567_89ab_cdef_fedc_ba98_7654_3210);
    let limits = TextLimits::default();
    let mut peers: Vec<Text> = (1..=5u32)
        .map(|s| Text::new(doc, Writer::assume_exclusive(s), limits))
        .collect();

    for step in 0..120usize {
        let who = rng.range(peers.len());
        let chars = peers[who].len();
        let op = rng.range(4);
        if op == 0 || chars == 0 {
            let at = rng.range(chars + 1);
            let piece = PIECES[rng.range(PIECES.len())];
            peers[who].insert(at, piece).expect("text insert");
        } else if op == 1 {
            let a = rng.range(chars);
            let b = (a + 1 + rng.range(3)).min(chars);
            peers[who].delete(a..b).expect("text delete");
        } else {
            let a = rng.range(chars);
            let b = (a + rng.range(3)).min(chars);
            let piece = PIECES[rng.range(PIECES.len())];
            peers[who].replace(a..b, piece).expect("text replace");
        }

        if step % 6 == 5 {
            let src = rng.range(peers.len());
            let dst = (src + 1 + rng.range(peers.len() - 1)) % peers.len();
            let claim_bytes = peers[dst].claim().to_bytes().expect("text claim encode");
            push_blob(out, 0x10, &claim_bytes);
            let claim = Claim::from_bytes(&claim_bytes, limits).expect("text claim decode");
            assert_eq!(claim.to_bytes().expect("claim roundtrip"), claim_bytes);
            let change = peers[src]
                .changes_since(&claim)
                .expect("text changes_since");
            let change_bytes = change.to_bytes().expect("text change encode");
            push_blob(out, 0x11, &change_bytes);
            let decoded = Change::from_bytes(&change_bytes, limits).expect("text change decode");
            assert_eq!(decoded.to_bytes().expect("change roundtrip"), change_bytes);
            peers[dst].receive(&decoded).expect("text receive");
        }

        if step % 30 == 29 {
            let src = rng.range(peers.len());
            let snap_bytes = peers[src]
                .snapshot()
                .to_bytes()
                .expect("text snapshot encode");
            push_blob(out, 0x12, &snap_bytes);
            let snap = Snapshot::from_bytes(&snap_bytes, limits).expect("text snapshot decode");
            assert_eq!(snap.to_bytes().expect("snap roundtrip"), snap_bytes);
            let restored =
                Text::restore(snap, Writer::assume_exclusive(99), limits).expect("text restore");
            assert_eq!(restored.text(), peers[src].text());
        }
    }

    // Full convergence across all 5 peers.
    for i in 0..peers.len() {
        for j in 0..peers.len() {
            if i == j {
                continue;
            }
            let claim = peers[j].claim();
            let delta = peers[i].changes_since(&claim).expect("sync delta");
            peers[j].receive(&delta).expect("sync receive");
        }
    }
    let final_snap = peers[0].snapshot().to_bytes().expect("final text snap");
    push_blob(out, 0x1f, &final_snap);
    push_blob(out, 0x1e, peers[0].text().as_bytes());
    for peer in &peers[1..] {
        assert_eq!(peer.text(), peers[0].text());
        assert_eq!(peer.snapshot().to_bytes().expect("peer snap"), final_snap);
    }
}

fn run_register_scenario(rng: &mut Rng, out: &mut Vec<u8>) {
    let scope = Scope {
        object: 101,
        domain: 202,
        generation: 3,
    };
    let bounds = FrameLimits::default();
    let limits = CollectionLimits::default();
    let mut peers: Vec<MultiValueRegister<Vec<u8>>> = (1..=4u32)
        .map(|s| MultiValueRegister::new(scope, Writer::assume_exclusive(s), limits))
        .collect();

    for step in 0..60usize {
        let who = rng.range(peers.len());
        if rng.range(4) == 0 {
            peers[who].clear().expect("register clear");
        } else {
            let val = vec![
                (step as u8).wrapping_mul(17),
                who as u8,
                (rng.next_u64() & 0xff) as u8,
            ];
            peers[who].assign(val).expect("register assign");
        }
        if step % 5 == 4 {
            let src = rng.range(peers.len());
            let dst = (src + 1 + rng.range(peers.len() - 1)) % peers.len();
            let claim_bytes = peers[dst].claim().to_bytes(bounds).expect("reg claim enc");
            push_blob(out, 0x20, &claim_bytes);
            let claim = RegisterClaim::from_bytes(&claim_bytes, bounds).expect("reg claim dec");
            assert_eq!(claim.to_bytes(bounds).expect("reg claim rt"), claim_bytes);
            let change = peers[src].changes_since(&claim).expect("reg changes_since");
            let change_bytes = change.to_bytes(bounds).expect("reg change enc");
            push_blob(out, 0x21, &change_bytes);
            let decoded =
                RegisterChange::<Vec<u8>>::from_bytes(&change_bytes, bounds).expect("reg chg dec");
            assert_eq!(decoded.to_bytes(bounds).expect("reg chg rt"), change_bytes);
            peers[dst].receive(&decoded).expect("reg receive");
        }
    }

    for i in 0..peers.len() {
        for j in 0..peers.len() {
            if i != j {
                let claim = peers[j].claim();
                let delta = peers[i].changes_since(&claim).expect("reg sync");
                peers[j].receive(&delta).expect("reg recv");
            }
        }
    }
    let final_snap = peers[0]
        .snapshot()
        .to_bytes(bounds)
        .expect("reg final snap");
    let decoded =
        RegisterSnapshot::<Vec<u8>>::from_bytes(&final_snap, bounds).expect("reg snap dec");
    assert_eq!(decoded.to_bytes(bounds).expect("reg snap rt"), final_snap);
    push_blob(out, 0x2f, &final_snap);
    for peer in &peers[1..] {
        assert_eq!(
            peer.snapshot().to_bytes(bounds).expect("peer reg snap"),
            final_snap
        );
    }
}

fn run_set_scenario(rng: &mut Rng, out: &mut Vec<u8>) {
    let scope = Scope {
        object: 301,
        domain: 402,
        generation: 5,
    };
    let bounds = FrameLimits::default();
    let limits = CollectionLimits::default();
    let mut peers: Vec<ObservedSet<Vec<u8>>> = (1..=4u32)
        .map(|s| ObservedSet::new(scope, Writer::assume_exclusive(s), limits))
        .collect();

    for step in 0..80usize {
        let who = rng.range(peers.len());
        let key = vec![b'k', (rng.range(12) as u8) + b'a'];
        if rng.range(3) == 0 {
            peers[who].remove(&key).expect("set remove");
        } else {
            peers[who].insert(key).expect("set insert");
        }
        if step % 6 == 5 {
            let src = rng.range(peers.len());
            let dst = (src + 1 + rng.range(peers.len() - 1)) % peers.len();
            let claim_bytes = peers[dst].claim().to_bytes(bounds).expect("set claim enc");
            push_blob(out, 0x30, &claim_bytes);
            let claim = SetClaim::from_bytes(&claim_bytes, bounds).expect("set claim dec");
            assert_eq!(claim.to_bytes(bounds).expect("set claim rt"), claim_bytes);
            let change = peers[src].changes_since(&claim).expect("set changes_since");
            let change_bytes = change.to_bytes(bounds).expect("set change enc");
            push_blob(out, 0x31, &change_bytes);
            let decoded = SetChange::<Vec<u8>>::from_bytes(&change_bytes, bounds).expect("set dec");
            assert_eq!(decoded.to_bytes(bounds).expect("set rt"), change_bytes);
            peers[dst].receive(&decoded).expect("set receive");
        }
    }

    for i in 0..peers.len() {
        for j in 0..peers.len() {
            if i != j {
                let claim = peers[j].claim();
                let delta = peers[i].changes_since(&claim).expect("set sync");
                peers[j].receive(&delta).expect("set recv");
            }
        }
    }
    let final_snap = peers[0]
        .snapshot()
        .to_bytes(bounds)
        .expect("set final snap");
    let decoded = SetSnapshot::<Vec<u8>>::from_bytes(&final_snap, bounds).expect("set snap dec");
    assert_eq!(decoded.to_bytes(bounds).expect("set snap rt"), final_snap);
    push_blob(out, 0x3f, &final_snap);
    for peer in &peers[1..] {
        assert_eq!(
            peer.snapshot().to_bytes(bounds).expect("peer set snap"),
            final_snap
        );
    }
}

fn run_map_scenario(rng: &mut Rng, out: &mut Vec<u8>) {
    let scope = Scope {
        object: 501,
        domain: 602,
        generation: 7,
    };
    let bounds = FrameLimits::default();
    let limits = CollectionLimits::default();
    let mut peers: Vec<ObservedMap<Vec<u8>, Vec<u8>>> = (1..=4u32)
        .map(|s| ObservedMap::new(scope, Writer::assume_exclusive(s), limits))
        .collect();

    for step in 0..80usize {
        let who = rng.range(peers.len());
        let key = vec![b'm', (rng.range(10) as u8) + b'0'];
        if rng.range(3) == 0 {
            peers[who].remove(&key).expect("map remove");
        } else {
            let val = vec![b'v', (step as u8), (who as u8)];
            peers[who].put(key, val).expect("map put");
        }
        if step % 6 == 5 {
            let src = rng.range(peers.len());
            let dst = (src + 1 + rng.range(peers.len() - 1)) % peers.len();
            let claim_bytes = peers[dst].claim().to_bytes(bounds).expect("map claim enc");
            push_blob(out, 0x40, &claim_bytes);
            let claim = MapClaim::from_bytes(&claim_bytes, bounds).expect("map claim dec");
            assert_eq!(claim.to_bytes(bounds).expect("map claim rt"), claim_bytes);
            let change = peers[src].changes_since(&claim).expect("map changes_since");
            let change_bytes = change.to_bytes(bounds).expect("map change enc");
            push_blob(out, 0x41, &change_bytes);
            let decoded =
                MapChange::<Vec<u8>, Vec<u8>>::from_bytes(&change_bytes, bounds).expect("map dec");
            assert_eq!(decoded.to_bytes(bounds).expect("map rt"), change_bytes);
            peers[dst].receive(&decoded).expect("map receive");
        }
    }

    for i in 0..peers.len() {
        for j in 0..peers.len() {
            if i != j {
                let claim = peers[j].claim();
                let delta = peers[i].changes_since(&claim).expect("map sync");
                peers[j].receive(&delta).expect("map recv");
            }
        }
    }
    let final_snap = peers[0]
        .snapshot()
        .to_bytes(bounds)
        .expect("map final snap");
    let decoded =
        MapSnapshot::<Vec<u8>, Vec<u8>>::from_bytes(&final_snap, bounds).expect("map snap dec");
    assert_eq!(decoded.to_bytes(bounds).expect("map snap rt"), final_snap);
    push_blob(out, 0x4f, &final_snap);
    for peer in &peers[1..] {
        assert_eq!(
            peer.snapshot().to_bytes(bounds).expect("peer map snap"),
            final_snap
        );
    }
}

fn run_domain_scenario(rng: &mut Rng, out: &mut Vec<u8>) {
    let scope = Scope {
        object: 701,
        domain: 802,
        generation: 9,
    };
    let frames = Frames::records(1 << 20);
    let limits = DomainLimits::default();
    let writers: Vec<Writer> = (1..=5u32).map(Writer::assume_exclusive).collect();
    let mut domains: Vec<Domain<Vec<u8>>> =
        (0..writers.len()).map(|_| Domain::new(limits)).collect();

    for step in 0..80usize {
        let who = rng.range(domains.len());
        let live_dots: Vec<_> = domains[who].live().map(|(dot, _)| dot).collect();
        let retire: Vec<_> = if !live_dots.is_empty() && rng.range(3) == 0 {
            vec![live_dots[rng.range(live_dots.len())]]
        } else {
            Vec::new()
        };
        let payload = vec![
            b'd',
            (step as u8),
            (who as u8),
            (rng.next_u64() & 0xff) as u8,
        ];
        let (_, ready) = domains[who]
            .write(&writers[who], payload, retire)
            .expect("domain write");
        ready.commit().expect("domain commit");

        if step % 6 == 5 {
            let src = rng.range(domains.len());
            let dst = (src + 1 + rng.range(domains.len() - 1)) % domains.len();
            let claim = if step % 12 == 11 {
                domains[dst].abridged_claim()
            } else {
                domains[dst].claim()
            };
            let claim_bytes = frames.encode_claim(scope, &claim).expect("dom claim enc");
            push_blob(out, 0x50, &claim_bytes);
            let (got_scope, decoded_claim) =
                frames.decode_claim(&claim_bytes).expect("dom claim dec");
            assert_eq!(got_scope, scope);
            assert_eq!(
                frames
                    .encode_claim(scope, &decoded_claim)
                    .expect("dom claim rt"),
                claim_bytes
            );
            let change = domains[src].changes_since(&decoded_claim);
            let change_bytes = frames.encode_change(scope, &change).expect("dom chg enc");
            push_blob(out, 0x51, &change_bytes);
            let (got_scope, decoded_change) = frames
                .decode_change::<Vec<u8>>(&change_bytes)
                .expect("dom chg dec");
            assert_eq!(got_scope, scope);
            assert_eq!(
                frames
                    .encode_change(scope, &decoded_change)
                    .expect("dom chg rt"),
                change_bytes
            );
            domains[dst]
                .preview(&decoded_change)
                .expect("dom preview")
                .commit()
                .expect("dom commit");
        }
    }

    for i in 0..domains.len() {
        for j in 0..domains.len() {
            if i != j {
                let claim = domains[j].claim();
                let delta = domains[i].changes_since(&claim);
                domains[j]
                    .preview(&delta)
                    .expect("dom sync preview")
                    .commit()
                    .expect("dom sync commit");
            }
        }
    }
    let final_snap = frames
        .encode_snapshot(scope, &domains[0].snapshot())
        .expect("dom final snap");
    let (got_scope, decoded) = frames
        .decode_snapshot::<Vec<u8>>(&final_snap)
        .expect("dom snap dec");
    assert_eq!(got_scope, scope);
    assert_eq!(
        frames
            .encode_snapshot(scope, &decoded)
            .expect("dom snap rt"),
        final_snap
    );
    let final_claim = frames
        .encode_claim(scope, &domains[0].abridged_claim())
        .expect("dom final abridged claim");
    push_blob(out, 0x5f, &final_snap);
    push_blob(out, 0x5e, &final_claim);
    for dom in &domains[1..] {
        assert_eq!(dom, &domains[0]);
        assert_eq!(
            frames
                .encode_snapshot(scope, &dom.snapshot())
                .expect("peer dom snap"),
            final_snap
        );
    }
}

/// FIPS 180-4 SHA-256 for cross-target transcript verification without external crates.
pub(super) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = Vec::with_capacity((data.len() + 9).div_ceil(64) * 64);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for block in msg.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (slot, chunk) in w[..16].iter_mut().zip(block.as_chunks::<4>().0) {
            *slot = u32::from_be_bytes(*chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }

    let mut digest = [0u8; 32];
    for (chunk, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(h) {
        *chunk = word.to_be_bytes();
    }
    digest
}
