use super::*;

fn entry_bytes(indices: &[u64]) -> Vec<u8> {
    indices
        .iter()
        .flat_map(|index| index.to_be_bytes())
        .collect()
}

#[test]
fn duplicate_refusal_retains_prior_entries_and_replacement() {
    let bytes = entry_bytes(&[5, 6, 5, 7]);
    let mut compacted = BTreeMap::new();
    assert_eq!(
        decode_entries(&bytes, &bytes, 1, 7, 4, &mut compacted),
        Err(RefoundMapDecodeError::DuplicateIndex {
            station: 1,
            index: 5
        })
    );
    let dot = |counter| Dot::new(1, NonZeroU64::new(counter).unwrap());
    assert_eq!(
        compacted,
        BTreeMap::from([(dot(5), dot(3)), (dot(6), dot(2))])
    );
}

#[test]
fn entry_refusal_stops_at_first_invalid_index() {
    let bytes = entry_bytes(&[5, 0, 6]);
    let mut compacted = BTreeMap::new();
    assert_eq!(
        decode_entries(&bytes, &bytes, 1, 6, 3, &mut compacted),
        Err(RefoundMapDecodeError::IndexOutOfRange {
            station: 1,
            index: 0,
            ceiling: 6
        })
    );
    assert_eq!(compacted.len(), 1);
    assert_eq!(compacted.values().next().unwrap().counter(), 1);
}

#[test]
fn row_budget_precedes_backing_and_charges_the_declared_run() {
    let bytes = [
        1u32.to_be_bytes().as_slice(),
        &8u64.to_be_bytes(),
        &3u64.to_be_bytes(),
    ]
    .concat();
    let mut charged = 2;
    let mut compacted = BTreeMap::new();
    assert_eq!(
        decode_row(
            &bytes,
            &bytes,
            None,
            Some(RefoundMapDecodeBudget::new(1, 4)),
            &mut charged,
            &mut compacted
        ),
        Err(RefoundMapDecodeError::TooManyEntries {
            count: 5,
            budget: 4
        })
    );
    assert_eq!(charged, 5);
    assert!(compacted.is_empty());
}

#[test]
fn row_shape_refusal_precedes_charging() {
    let bytes = [
        1u32.to_be_bytes().as_slice(),
        &2u64.to_be_bytes(),
        &3u64.to_be_bytes(),
    ]
    .concat();
    let mut charged = 2;
    let mut compacted = BTreeMap::new();
    assert_eq!(
        decode_row(
            &bytes,
            &bytes,
            None,
            Some(RefoundMapDecodeBudget::new(1, 0)),
            &mut charged,
            &mut compacted
        ),
        Err(RefoundMapDecodeError::LiveExceedsCeiling {
            station: 1,
            live: 3,
            ceiling: 2
        })
    );
    assert_eq!(charged, 2);
    assert!(compacted.is_empty());
}

#[test]
fn unbacked_direct_entry_run_refuses_at_the_first_short_read() {
    let mut bytes = entry_bytes(&[5]);
    bytes.extend_from_slice(&[0, 0]);
    let mut compacted = BTreeMap::new();
    assert_eq!(
        decode_entries(&bytes, &bytes, 1, 6, 3, &mut compacted),
        Err(RefoundMapDecodeError::UnexpectedLength {
            expected: 16,
            found: 10
        })
    );
    assert_eq!(compacted.len(), 1);
}
