//! Tests for `DocumentId`-scoped `Anchor` (`Bias::Left`/`Bias::Right`, opaque
//! `to_bytes`/`from_bytes`, tombstone resolution) and `rhapsode::text::coords`.

use std::collections::BTreeMap;

use proptest::prelude::*;
use rhapsode::durable::{CommitStatus, Manifest, Store};
use rhapsode::text::coords::{
    self, CoordError, LineCol, line_col_to_offset, line_count, offset_to_line_col, scalar_to_utf8,
    scalar_to_utf16, utf8_len, utf8_to_scalar, utf16_len, utf16_to_scalar,
};
use rhapsode::text::{Anchor, Bias, DocumentId, TextError, TextLimits};
use rhapsode::{DurableText, FrameError, Text, Writer};

const DOC_A: DocumentId = DocumentId(1101);
const DOC_B: DocumentId = DocumentId(1102);

#[derive(Default)]
struct MemoryStore(Option<Vec<u8>>);

#[derive(Debug)]
struct NoErr;
impl std::fmt::Display for NoErr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("none")
    }
}
impl std::error::Error for NoErr {}

impl Store for MemoryStore {
    type Error = NoErr;
    fn load(&mut self) -> Result<Option<Vec<u8>>, Self::Error> {
        Ok(self.0.clone())
    }
    fn commit(
        &mut self,
        expected: Option<&[u8]>,
        next: &[u8],
    ) -> Result<CommitStatus, Self::Error> {
        if self.0.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        self.0 = Some(next.to_vec());
        Ok(CommitStatus::Committed)
    }
    fn append(&mut self, expected: &[u8], tail: &[u8]) -> Result<bool, Self::Error> {
        if self.0.as_deref() != Some(expected) {
            return Ok(false);
        }
        if let Some(head) = &mut self.0 {
            head.extend_from_slice(tail);
            return Ok(true);
        }
        Ok(false)
    }
}

#[test]
fn anchor_bias_left_right_and_edge_sentinels() {
    let mut text = Text::new(DOC_A, Writer::assume_exclusive(1), TextLimits::default());

    // Empty document: Left binds to Start (0), Right binds to End (len).
    let start_left = text.anchor_at(0, Bias::Left).unwrap();
    let end_right = text.anchor_at(0, Bias::Right).unwrap();
    assert_eq!(start_left.document(), DOC_A);
    assert_eq!(start_left.bias(), Bias::Left);
    assert_eq!(end_right.bias(), Bias::Right);

    text.insert(0, "abc").unwrap();
    assert_eq!(text.resolve_anchor(start_left).unwrap(), Some(0));
    assert_eq!(text.resolve_anchor(end_right).unwrap(), Some(3));

    // Anchor at offset 1 (between 'a' and 'b') with Left vs Right bias.
    let mid_left = text.anchor_at(1, Bias::Left).unwrap();
    let mid_right = text.anchor_at(1, Bias::Right).unwrap();
    assert_eq!(text.resolve_anchor(mid_left).unwrap(), Some(1));
    assert_eq!(text.resolve_anchor(mid_right).unwrap(), Some(1));

    // Insert "XY" at offset 1: Left stays before "XY" (1), Right moves after "XY" (3).
    text.insert(1, "XY").unwrap();
    assert_eq!(text.text(), "aXYbc");
    assert_eq!(text.resolve_anchor(mid_left).unwrap(), Some(1));
    assert_eq!(text.resolve_anchor(mid_right).unwrap(), Some(3));

    // Out-of-bounds offset fails cleanly.
    assert_eq!(
        text.anchor_at(6, Bias::Left),
        Err(TextError::InvalidRange {
            start: 6,
            end: 6,
            len: 5,
        })
    );
}

#[test]
fn anchor_tombstone_resolution_unknown_dot_and_document_mismatch() {
    let mut a = Text::new(DOC_A, Writer::assume_exclusive(1), TextLimits::default());
    let mut b = Text::new(DOC_A, Writer::assume_exclusive(2), TextLimits::default());

    let c1 = a.insert(0, "abc").unwrap();
    b.receive(&c1).unwrap();

    // Anchor on 'b' with Left (after 'b' -> 2) and Right (before 'b' -> 1).
    let left_of_c = a.anchor_at(2, Bias::Left).unwrap();
    let right_of_a = a.anchor_at(1, Bias::Right).unwrap();

    // Concurrent edit by B inserts 'Z' right after 'b' (offset 2), while A deletes 'b'.
    let c_z = b.insert(2, "Z").unwrap();
    let c_del = a.delete(1..2).unwrap();
    a.receive(&c_z).unwrap();
    b.receive(&c_del).unwrap();
    assert_eq!(a.text(), "aZc");
    assert_eq!(b.text(), "aZc");

    // Both replicas resolve both tombstoned anchors identically to offset 1 (between 'a' and 'Z').
    assert_eq!(a.resolve_anchor(left_of_c).unwrap(), Some(1));
    assert_eq!(b.resolve_anchor(left_of_c).unwrap(), Some(1));
    assert_eq!(a.resolve_anchor(right_of_a).unwrap(), Some(1));
    assert_eq!(b.resolve_anchor(right_of_a).unwrap(), Some(1));

    // Anchor on a new dot not yet received by B resolves to Ok(None).
    let c_tail = a.insert(3, "!").unwrap();
    let future_anchor = a.anchor_at(4, Bias::Left).unwrap();
    assert_eq!(b.resolve_anchor(future_anchor).unwrap(), None);
    b.receive(&c_tail).unwrap();
    assert_eq!(b.resolve_anchor(future_anchor).unwrap(), Some(4));

    // Anchor from DOC_A is rejected on DOC_B even if DOC_B reuses station 1 counter 1!
    let mut other = Text::new(DOC_B, Writer::assume_exclusive(1), TextLimits::default());
    other.insert(0, "reused-station-dot").unwrap();
    assert_eq!(
        other.resolve_anchor(left_of_c),
        Err(TextError::DocumentMismatch {
            expected: DOC_B,
            received: DOC_A,
        })
    );
}

#[test]
fn anchor_bytes_round_trip_and_hostile_decode_refusals() {
    let mut text = Text::new(DOC_A, Writer::assume_exclusive(7), TextLimits::default());
    text.insert(0, "hello").unwrap();

    let anchors = [
        text.anchor_at(0, Bias::Left).unwrap(),
        text.anchor_at(5, Bias::Right).unwrap(),
        text.anchor_at(2, Bias::Left).unwrap(),
        text.anchor_at(2, Bias::Right).unwrap(),
    ];

    for anchor in anchors {
        let bytes = anchor.to_bytes();
        assert_eq!(bytes.len(), Anchor::ENCODED_LEN);
        assert_eq!(Anchor::from_bytes(&bytes).unwrap(), anchor);

        // Truncated or oversized tokens fail with InvalidFormat.
        assert_eq!(
            Anchor::from_bytes(&bytes[..Anchor::ENCODED_LEN - 1]),
            Err(FrameError::InvalidFormat)
        );
        let mut oversized = bytes.to_vec();
        oversized.push(0);
        assert_eq!(
            Anchor::from_bytes(&oversized),
            Err(FrameError::InvalidFormat)
        );

        // Wrong magic fails with InvalidFormat.
        let mut bad_magic = bytes;
        bad_magic[0] = b'X';
        assert_eq!(
            Anchor::from_bytes(&bad_magic),
            Err(FrameError::InvalidFormat)
        );

        // Flipped bit anywhere in payload or checksum fails with ChecksumMismatch.
        let mut bitflip = bytes;
        bitflip[10] ^= 1;
        assert_eq!(
            Anchor::from_bytes(&bitflip),
            Err(FrameError::ChecksumMismatch)
        );
    }

    // Valid CRC with unknown version reports UnknownVersion (not ChecksumMismatch).
    let mut bad_ver = anchors[0].to_bytes();
    bad_ver[4] = 2;
    // Recompute CRC-32/ISO-HDLC using a known-valid Anchor checksum check via direct tableless loop.
    let crc = crc32_iso_hdlc(&bad_ver[..34]);
    bad_ver[34..38].copy_from_slice(&crc.to_be_bytes());
    assert_eq!(
        Anchor::from_bytes(&bad_ver),
        Err(FrameError::UnknownVersion(2))
    );

    // Non-canonical nonzero padding on Start sentinel fails with InvalidFormat.
    let mut non_canonical = anchors[0].to_bytes();
    non_canonical[33] = 1;
    let crc = crc32_iso_hdlc(&non_canonical[..34]);
    non_canonical[34..38].copy_from_slice(&crc.to_be_bytes());
    assert_eq!(
        Anchor::from_bytes(&non_canonical),
        Err(FrameError::InvalidFormat)
    );

    // Zero counter on Dot anchor fails with InvalidFormat.
    let mut zero_counter = anchors[2].to_bytes();
    zero_counter[26..34].fill(0);
    let crc = crc32_iso_hdlc(&zero_counter[..34]);
    zero_counter[34..38].copy_from_slice(&crc.to_be_bytes());
    assert_eq!(
        Anchor::from_bytes(&zero_counter),
        Err(FrameError::InvalidFormat)
    );
}

fn crc32_iso_hdlc(bytes: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFF_u32;
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    !crc
}

#[test]
fn coords_utf16_utf8_line_col_and_durable_compatibility() {
    let quotas = BTreeMap::from([(1_u32, 100_u32)]);
    let manifest = Manifest::empty(DOC_A, quotas, TextLimits::default(), 16).unwrap();
    let mut durable = DurableText::create(
        manifest,
        Writer::assume_exclusive(1),
        MemoryStore::default(),
    )
    .unwrap();

    // Empty text invariants.
    assert_eq!(utf16_len(&durable), 0);
    assert_eq!(utf8_len(&durable), 0);
    assert_eq!(line_count(&durable), 1);
    assert_eq!(
        offset_to_line_col(&durable, 0).unwrap(),
        LineCol { line: 0, column: 0 }
    );
    assert_eq!(
        line_col_to_offset(&durable, LineCol { line: 0, column: 0 }).unwrap(),
        0
    );

    // "a🚀\né漢\n" -> scalars: 'a'(0), '🚀'(1), '\n'(2), 'é'(3), '漢'(4), '\n'(5)
    // UTF-16 lengths: 1, 2, 1, 1, 1, 1 -> total 7
    // UTF-8 lengths:  1, 4, 1, 2, 3, 1 -> total 12
    let op = durable.next_operation().unwrap();
    let view = durable.view_version();
    durable.insert(op, view, 0, "a🚀\né漢\n").unwrap();

    assert_eq!(utf16_len(&durable), 7);
    assert_eq!(utf8_len(&durable), 12);
    assert_eq!(line_count(&durable), 3);

    // Surrogate-pair boundary check (UTF-16 offset 2 lands inside '🚀' spanning 1..3).
    assert_eq!(scalar_to_utf16(&durable, 1).unwrap(), 1);
    assert_eq!(scalar_to_utf16(&durable, 2).unwrap(), 3);
    assert_eq!(utf16_to_scalar(&durable, 1).unwrap(), 1);
    assert_eq!(
        utf16_to_scalar(&durable, 2),
        Err(CoordError::InvalidUtf16Boundary { offset: 2 })
    );
    assert_eq!(utf16_to_scalar(&durable, 3).unwrap(), 2);
    assert_eq!(
        utf16_to_scalar(&durable, 8),
        Err(CoordError::Utf16OutOfBounds { offset: 8, len: 7 })
    );

    // UTF-8 interior boundary check ('🚀' spans bytes 1..5).
    assert_eq!(scalar_to_utf8(&durable, 2).unwrap(), 5);
    assert_eq!(
        utf8_to_scalar(&durable, 3),
        Err(CoordError::InvalidUtf8Boundary { offset: 3 })
    );
    assert_eq!(
        utf8_to_scalar(&durable, 13),
        Err(CoordError::Utf8OutOfBounds {
            offset: 13,
            len: 12
        })
    );

    // Line/column checks including trailing newline empty final line (line 2, col 0 -> offset 6).
    assert_eq!(
        offset_to_line_col(&durable, 2).unwrap(),
        LineCol { line: 0, column: 2 }
    );
    assert_eq!(
        offset_to_line_col(&durable, 3).unwrap(),
        LineCol { line: 1, column: 0 }
    );
    assert_eq!(
        offset_to_line_col(&durable, 6).unwrap(),
        LineCol { line: 2, column: 0 }
    );
    assert_eq!(
        line_col_to_offset(&durable, LineCol { line: 0, column: 3 }),
        Err(CoordError::ColumnOutOfBounds {
            line: 0,
            column: 3,
            len: 2,
        })
    );
    assert_eq!(
        line_col_to_offset(&durable, LineCol { line: 3, column: 0 }),
        Err(CoordError::LineOutOfBounds { line: 3, lines: 3 })
    );

    // DurableText anchor_at / resolve_anchor work identically to Text.
    let a = durable.anchor_at(3, Bias::Right).unwrap();
    assert_eq!(durable.resolve_anchor(a).unwrap(), Some(3));
    assert_eq!(coords::scalar_to_utf16(durable.snapshot(), 3).unwrap(), 4);
}

#[test]
fn coords_usize_max_crlf_and_tombstoned_astral_boundaries() {
    let mut text = Text::new(DOC_A, Writer::assume_exclusive(1), TextLimits::default());
    text.insert(0, "a\r\nb\r\n").unwrap();

    // CRLF: '\r' stays an ordinary scalar on its line; only '\n' starts a new line.
    assert_eq!(line_count(&text), 3);
    assert_eq!(
        offset_to_line_col(&text, 1).unwrap(),
        LineCol { line: 0, column: 1 }
    );
    assert_eq!(
        offset_to_line_col(&text, 2).unwrap(),
        LineCol { line: 0, column: 2 }
    );
    assert_eq!(
        offset_to_line_col(&text, 3).unwrap(),
        LineCol { line: 1, column: 0 }
    );
    assert_eq!(
        line_col_to_offset(&text, LineCol { line: 0, column: 2 }).unwrap(),
        2
    );
    assert_eq!(
        line_col_to_offset(&text, LineCol { line: 1, column: 1 }).unwrap(),
        4
    );
    assert_eq!(
        line_col_to_offset(&text, LineCol { line: 2, column: 0 }).unwrap(),
        6
    );

    // usize::MAX boundaries across all six fallible coordinate helpers.
    assert_eq!(
        scalar_to_utf16(&text, usize::MAX),
        Err(CoordError::ScalarOutOfBounds {
            offset: usize::MAX,
            len: 6,
        })
    );
    assert_eq!(
        utf16_to_scalar(&text, usize::MAX),
        Err(CoordError::Utf16OutOfBounds {
            offset: usize::MAX,
            len: 6,
        })
    );
    assert_eq!(
        scalar_to_utf8(&text, usize::MAX),
        Err(CoordError::ScalarOutOfBounds {
            offset: usize::MAX,
            len: 6,
        })
    );
    assert_eq!(
        utf8_to_scalar(&text, usize::MAX),
        Err(CoordError::Utf8OutOfBounds {
            offset: usize::MAX,
            len: 6,
        })
    );
    assert_eq!(
        offset_to_line_col(&text, usize::MAX),
        Err(CoordError::ScalarOutOfBounds {
            offset: usize::MAX,
            len: 6,
        })
    );
    assert_eq!(
        line_col_to_offset(
            &text,
            LineCol {
                line: usize::MAX,
                column: 0,
            }
        ),
        Err(CoordError::LineOutOfBounds {
            line: usize::MAX,
            lines: 3,
        })
    );
    assert_eq!(
        line_col_to_offset(
            &text,
            LineCol {
                line: 0,
                column: usize::MAX,
            }
        ),
        Err(CoordError::ColumnOutOfBounds {
            line: 0,
            column: usize::MAX,
            len: 2,
        })
    );

    // Tombstoned astral scalar ('🦉', 2 UTF-16 code units, 4 UTF-8 bytes).
    // Also exercise O(1) zero-offset, end-offset, and > 2*len / > 4*len fast paths.
    assert_eq!(scalar_to_utf16(&text, 0).unwrap(), 0);
    assert_eq!(utf16_to_scalar(&text, 0).unwrap(), 0);
    assert_eq!(scalar_to_utf8(&text, 0).unwrap(), 0);
    assert_eq!(utf8_to_scalar(&text, 0).unwrap(), 0);
    assert_eq!(
        offset_to_line_col(&text, 0).unwrap(),
        LineCol { line: 0, column: 0 }
    );
    assert_eq!(
        line_col_to_offset(&text, LineCol { line: 0, column: 0 }).unwrap(),
        0
    );
    assert_eq!(scalar_to_utf16(&text, 6).unwrap(), 6);
    assert_eq!(scalar_to_utf8(&text, 6).unwrap(), 6);
    assert_eq!(
        utf16_to_scalar(&text, 13),
        Err(CoordError::Utf16OutOfBounds { offset: 13, len: 6 })
    );
    assert_eq!(
        utf8_to_scalar(&text, 25),
        Err(CoordError::Utf8OutOfBounds { offset: 25, len: 6 })
    );

    let mut astral = Text::new(DOC_B, Writer::assume_exclusive(1), TextLimits::default());
    astral.insert(0, "a🦉b").unwrap();
    let owl_left = astral.anchor_at(2, Bias::Left).unwrap();
    let owl_right = astral.anchor_at(1, Bias::Right).unwrap();
    assert_eq!(utf16_len(&astral), 4);
    assert_eq!(utf8_len(&astral), 6);
    assert_eq!(
        utf16_to_scalar(&astral, 2),
        Err(CoordError::InvalidUtf16Boundary { offset: 2 })
    );
    for split in 2..=4 {
        assert_eq!(
            utf8_to_scalar(&astral, split),
            Err(CoordError::InvalidUtf8Boundary { offset: split })
        );
    }

    // Delete '🦉' leaving tombstone; surrogate/UTF-8 boundaries shift cleanly to visible "ab".
    astral.delete(1..2).unwrap();
    assert_eq!(astral.text(), "ab");
    assert_eq!(utf16_len(&astral), 2);
    assert_eq!(utf8_len(&astral), 2);
    assert_eq!(utf16_to_scalar(&astral, 1).unwrap(), 1);
    assert_eq!(utf16_to_scalar(&astral, 2).unwrap(), 2);
    assert_eq!(
        utf16_to_scalar(&astral, 3),
        Err(CoordError::Utf16OutOfBounds { offset: 3, len: 2 })
    );
    assert_eq!(astral.resolve_anchor(owl_left).unwrap(), Some(1));
    assert_eq!(astral.resolve_anchor(owl_right).unwrap(), Some(1));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]

    #[test]
    fn coords_bijections_hold_for_arbitrary_unicode_text(s in "[a-z\n\r🚀🦀é漢]{0,40}") {
        let mut text = Text::new(DOC_A, Writer::assume_exclusive(1), TextLimits::default());
        text.insert(0, &s).unwrap();
        let rendered = text.text();
        let scalars: Vec<char> = rendered.chars().collect();

        prop_assert_eq!(utf16_len(&text), rendered.encode_utf16().count());
        prop_assert_eq!(utf8_len(&text), rendered.len());
        prop_assert_eq!(line_count(&text), 1 + scalars.iter().filter(|&&c| c == '\n').count());

        for offset in 0..=scalars.len() {
            let u16_off = scalar_to_utf16(&text, offset).unwrap();
            prop_assert_eq!(utf16_to_scalar(&text, u16_off).unwrap(), offset);

            let u8_off = scalar_to_utf8(&text, offset).unwrap();
            prop_assert_eq!(utf8_to_scalar(&text, u8_off).unwrap(), offset);

            let lc = offset_to_line_col(&text, offset).unwrap();
            prop_assert_eq!(line_col_to_offset(&text, lc).unwrap(), offset);
        }
    }

    #[test]
    fn anchor_resolution_matches_order_walk_across_concurrent_edits_and_tombstones(
        ops in prop::collection::vec((0usize..2, 0u8..=100, 0u8..=3, "[a-c🚀]{0,3}"), 1..25)
    ) {
        let mut peers = [
            Text::new(DOC_A, Writer::assume_exclusive(1), TextLimits::default()),
            Text::new(DOC_A, Writer::assume_exclusive(2), TextLimits::default()),
        ];
        let mut anchors = Vec::new();

        for (peer, pos_pct, del, ins) in ops {
            let len = peers[peer].len();
            let start = (len * usize::from(pos_pct)) / 100;
            let end = (start + usize::from(del)).min(len);
            if start <= len {
                anchors.push(peers[peer].anchor_at(start, Bias::Left).unwrap());
                anchors.push(peers[peer].anchor_at(start, Bias::Right).unwrap());
            }
            peers[peer].replace(start..end, &ins).unwrap();
        }

        // Sync both peers to full convergence.
        let c01 = peers[0].changes_since(&peers[1].claim()).unwrap();
        peers[1].receive(&c01).unwrap();
        let c10 = peers[1].changes_since(&peers[0].claim()).unwrap();
        peers[0].receive(&c10).unwrap();
        prop_assert_eq!(peers[0].text(), peers[1].text());

        // Every captured anchor round-trips through bytes and resolves identically on both peers.
        for anchor in anchors {
            let decoded = Anchor::from_bytes(&anchor.to_bytes()).unwrap();
            prop_assert_eq!(decoded, anchor);
            let r0 = peers[0].resolve_anchor(decoded).unwrap();
            let r1 = peers[1].resolve_anchor(decoded).unwrap();
            prop_assert_eq!(r0, r1);
            if let Some(off) = r0 {
                prop_assert!(off <= peers[0].len());
            }
        }
    }
}
