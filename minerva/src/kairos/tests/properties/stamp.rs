use crate::kairos::{DecodeError, Kairos, KairosPrefix};
use proptest::prelude::*;

proptest! {
    /// Round-trip: every field survives packing and unpacking unchanged.
    #[test]
    fn prop_kairos_fields_round_trip(
        physical in any::<u64>(),
        logical in any::<u16>(),
        kairotic in any::<u16>(),
        station_id in any::<u32>(),
    ) {
        let k = Kairos::new(physical, logical, station_id, kairotic);
        prop_assert_eq!(k.physical(), physical);
        prop_assert_eq!(k.logical(), logical);
        prop_assert_eq!(k.kairotic(), kairotic);
        prop_assert_eq!(k.station_id(), station_id);
    }

    /// Order: derived `Ord` is exactly `(physical, logical, kairotic, station_id)`.
    #[test]
    fn prop_kairos_order_matches_field_priority(
        a in any::<(u64, u16, u16, u32)>(),
        b in any::<(u64, u16, u16, u32)>(),
    ) {
        let ka = Kairos::new(a.0, a.1, a.3, a.2);
        let kb = Kairos::new(b.0, b.1, b.3, b.2);
        prop_assert_eq!(ka.cmp(&kb), a.cmp(&b));
    }

    /// Byte round-trip: `from_bytes(to_bytes(k)) == k`.
    #[test]
    fn prop_bytes_round_trip(
        physical in any::<u64>(),
        logical in any::<u16>(),
        kairotic in any::<u16>(),
        station_id in any::<u32>(),
    ) {
        let k = Kairos::new(physical, logical, station_id, kairotic);
        prop_assert_eq!(Kairos::from_bytes(&k.to_bytes()), Ok(k));
    }

    /// Byte order preservation: same-version frame order equals stamp order.
    #[test]
    fn prop_bytes_preserve_order(
        a in any::<(u64, u16, u16, u32)>(),
        b in any::<(u64, u16, u16, u32)>(),
    ) {
        let ka = Kairos::new(a.0, a.1, a.3, a.2);
        let kb = Kairos::new(b.0, b.1, b.3, b.2);
        prop_assert_eq!(ka.to_bytes().cmp(&kb.to_bytes()), ka.cmp(&kb));
    }

    /// Arbitrary bytes decode to `Ok` or `Err`, never panic; accepted frames are canonical.
    #[test]
    fn prop_from_bytes_never_panics(bytes in prop::collection::vec(any::<u8>(), 0..64)) {
        if let Ok(k) = Kairos::from_bytes(&bytes) {
            let encoded = k.to_bytes();
            prop_assert_eq!(encoded.as_slice(), bytes.as_slice());
        }
    }

    /// A complete prefix is stable under arbitrary tail bytes.
    #[test]
    fn prop_prefix_decode_preserves_tail(
        fields in any::<(u64, u16, u16, u32)>(),
        tail in prop::collection::vec(any::<u8>(), 0..64),
    ) {
        let stamp = Kairos::new(fields.0, fields.1, fields.3, fields.2);
        let mut bytes = stamp.to_bytes().to_vec();
        bytes.extend_from_slice(&tail);
        prop_assert_eq!(
            Kairos::from_prefix(&bytes),
            Ok(KairosPrefix::Complete {
                stamp,
                tail: tail.as_slice(),
            }),
        );
    }

    /// An unsupported leading version cannot be repaired by extension.
    #[test]
    fn prop_invalid_prefix_is_extension_monotone(
        version in any::<u8>().prop_filter("unsupported version", |version| *version != 0x01),
        tail in prop::collection::vec(any::<u8>(), 0..64),
    ) {
        let mut bytes = tail;
        bytes.insert(0, version);
        prop_assert_eq!(
            Kairos::from_prefix(&bytes),
            Err(DecodeError::UnknownVersion(version)),
        );
    }
}
