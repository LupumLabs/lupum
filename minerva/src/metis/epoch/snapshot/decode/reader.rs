//! Bounded scalar and collection reads for epoch snapshots.

use core::num::NonZeroU64;

use crate::metis::dot::Dot;

use super::super::{EpochLedgerCollection, EpochLedgerDecodeError};

/// Affine byte position within one snapshot frame.
///
/// `remaining` is always a suffix of the frame supplied to `new`. Successful
/// reads return the only successor cursor; refusals return no parse state.
#[derive(Debug)]
pub(super) struct Cursor<'a> {
    remaining: &'a [u8],
    frame_len: usize,
}

pub(super) type CursorResult<'a, T> = Result<(T, Cursor<'a>), EpochLedgerDecodeError>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CountPreflightError {
    TooMany,
    InsufficientBytes { needed: u64 },
}

const fn preflight_count(
    count: u64,
    max: usize,
    min_row: usize,
    remaining: usize,
) -> Result<(), CountPreflightError> {
    if count > max as u64 {
        return Err(CountPreflightError::TooMany);
    }
    let needed = count.saturating_mul(min_row as u64);
    if needed > remaining as u64 {
        return Err(CountPreflightError::InsufficientBytes { needed });
    }
    Ok(())
}

#[allow(clippy::cast_possible_truncation)]
const fn usize_saturating_from_u64(value: u64) -> usize {
    if value > usize::MAX as u64 {
        usize::MAX
    } else {
        // The branch condition proves the cast is exact.
        value as usize
    }
}

impl<'a> Cursor<'a> {
    pub(super) const fn new(frame: &'a [u8]) -> Self {
        Self {
            remaining: frame,
            frame_len: frame.len(),
        }
    }

    pub(super) const fn offset(&self) -> usize {
        self.frame_len - self.remaining.len()
    }

    pub(super) const fn remaining(&self) -> &'a [u8] {
        self.remaining
    }

    pub(super) const fn remaining_len(&self) -> usize {
        self.remaining.len()
    }

    /// Retains a suffix length reported by a self-delimiting nested decoder.
    ///
    /// The successor is rebuilt from this cursor's own frame suffix, so an
    /// external remainder cannot violate cursor provenance.
    pub(super) const fn retain_suffix(
        self,
        suffix_len: usize,
    ) -> Result<Self, EpochLedgerDecodeError> {
        let Some(consumed) = self.remaining.len().checked_sub(suffix_len) else {
            return Err(EpochLedgerDecodeError::UnexpectedLength {
                offset: self.offset(),
                needed: suffix_len,
                remaining: self.remaining.len(),
            });
        };
        let Some((_, remaining)) = self.remaining.split_at_checked(consumed) else {
            return Err(EpochLedgerDecodeError::UnexpectedLength {
                offset: self.offset(),
                needed: consumed,
                remaining: self.remaining.len(),
            });
        };
        Ok(Self {
            remaining,
            frame_len: self.frame_len,
        })
    }

    pub(super) const fn finish(self) -> Result<(), EpochLedgerDecodeError> {
        if self.remaining.is_empty() {
            Ok(())
        } else {
            Err(EpochLedgerDecodeError::UnexpectedLength {
                offset: self.offset(),
                needed: 0,
                remaining: self.remaining.len(),
            })
        }
    }

    const fn take_array<const N: usize>(self) -> CursorResult<'a, [u8; N]> {
        let offset = self.offset();
        let Some((taken, remaining)) = self.remaining.split_first_chunk::<N>() else {
            return Err(EpochLedgerDecodeError::UnexpectedLength {
                offset,
                needed: N,
                remaining: self.remaining.len(),
            });
        };
        Ok((
            *taken,
            Self {
                remaining,
                frame_len: self.frame_len,
            },
        ))
    }
}

/// Reads and preflights a collection count before its decode loop.
pub(super) fn read_count(
    cursor: Cursor<'_>,
    collection: EpochLedgerCollection,
    max: usize,
    min_row: usize,
) -> CursorResult<'_, u64> {
    let (count, cursor) = read_u64(cursor)?;
    match preflight_count(count, max, min_row, cursor.remaining_len()) {
        Err(CountPreflightError::TooMany) => Err(EpochLedgerDecodeError::TooMany {
            collection,
            count,
            budget: max as u64,
        }),
        Err(CountPreflightError::InsufficientBytes { needed }) => {
            Err(EpochLedgerDecodeError::UnexpectedLength {
                offset: cursor.offset(),
                needed: usize_saturating_from_u64(needed),
                remaining: cursor.remaining_len(),
            })
        }
        Ok(()) => Ok((count, cursor)),
    }
}

pub(super) fn read_dot(
    cursor: Cursor<'_>,
    collection: EpochLedgerCollection,
) -> CursorResult<'_, Dot> {
    let (station, cursor) = read_u32(cursor)?;
    let (counter, cursor) = read_u64(cursor)?;
    let dot =
        Dot::from_parts(station, counter).map_err(|_zero| EpochLedgerDecodeError::ZeroDot {
            collection,
            station,
        })?;
    Ok((dot, cursor))
}

pub(super) fn read_generation(cursor: Cursor<'_>) -> CursorResult<'_, NonZeroU64> {
    let (generation, cursor) = read_u64(cursor)?;
    let generation = NonZeroU64::new(generation).ok_or(EpochLedgerDecodeError::ZeroGeneration)?;
    Ok((generation, cursor))
}

pub(super) fn read_u8(cursor: Cursor<'_>) -> CursorResult<'_, u8> {
    let ([value], cursor) = cursor.take_array()?;
    Ok((value, cursor))
}

pub(super) fn read_u32(cursor: Cursor<'_>) -> CursorResult<'_, u32> {
    let (bytes, cursor) = cursor.take_array()?;
    Ok((u32::from_be_bytes(bytes), cursor))
}

pub(super) fn read_u64(cursor: Cursor<'_>) -> CursorResult<'_, u64> {
    let (bytes, cursor) = cursor.take_array()?;
    Ok((u64::from_be_bytes(bytes), cursor))
}

pub(super) fn read_array<const N: usize>(cursor: Cursor<'_>) -> CursorResult<'_, [u8; N]> {
    cursor.take_array()
}

type ReaderObservation = (
    u8,
    u32,
    u64,
    [u8; 32],
    usize,
    usize,
    Result<(), EpochLedgerDecodeError>,
);

/// Selects the production cursor transitions for extraction.
#[allow(dead_code)]
pub(in crate::metis::epoch) fn snapshot_reader_extraction_root(
    frame: &[u8],
    nested_suffix_len: usize,
) -> Result<ReaderObservation, EpochLedgerDecodeError> {
    let cursor = Cursor::new(frame);
    let (tag, cursor) = read_u8(cursor)?;
    let (station, cursor) = read_u32(cursor)?;
    let (count, cursor) = read_u64(cursor)?;
    let (payload, cursor) = read_array(cursor)?;
    let cursor = cursor.retain_suffix(nested_suffix_len)?;
    let offset = cursor.offset();
    let remaining = cursor.remaining_len();
    let finished = cursor.finish();
    Ok((tag, station, count, payload, offset, remaining, finished))
}

/// Selects the production remaining-slice observation for extraction.
#[allow(dead_code)]
pub(in crate::metis::epoch) const fn snapshot_reader_remaining_extraction_root(
    frame: &[u8],
) -> &[u8] {
    Cursor::new(frame).remaining()
}

#[cfg(test)]
mod tests {
    use super::{
        CountPreflightError, Cursor, preflight_count, read_array, read_count, read_u32, read_u64,
        usize_saturating_from_u64,
    };
    use crate::metis::{EpochLedgerCollection, EpochLedgerDecodeError};
    use proptest::prelude::*;

    #[test]
    fn successful_reads_conserve_frame_position() {
        let cursor = Cursor::new(&[0, 0, 0, 7, 8, 9]);
        let (value, cursor) = read_u32(cursor).expect("four bytes are available");
        assert_eq!(value, 7);
        assert_eq!(cursor.offset(), 4);
        assert_eq!(cursor.remaining(), &[8, 9]);

        let (tail, cursor) = read_array::<2>(cursor).expect("the tail is available");
        assert_eq!(tail, [8, 9]);
        assert_eq!(cursor.offset() + cursor.remaining_len(), 6);
        cursor.finish().expect("the frame is exhausted");
    }

    #[test]
    fn refused_read_has_the_original_position() {
        let error = read_u32(Cursor::new(&[1, 2, 3])).expect_err("one byte is missing");
        assert_eq!(
            error,
            EpochLedgerDecodeError::UnexpectedLength {
                offset: 0,
                needed: 4,
                remaining: 3,
            }
        );
    }

    #[test]
    fn nested_remainder_is_rebuilt_from_the_frame_suffix() {
        let cursor = Cursor::new(&[1, 2, 3, 4]);
        let cursor = cursor.retain_suffix(2).expect("the suffix fits");
        assert_eq!(cursor.offset(), 2);
        assert_eq!(cursor.remaining(), &[3, 4]);
    }

    #[test]
    fn count_preflight_preserves_error_precedence_and_cursor() {
        let count = 2u64.to_be_bytes();
        let error = read_count(Cursor::new(&count), EpochLedgerCollection::Roster, 1, 1)
            .expect_err("the item ceiling precedes the byte lower bound");
        assert_eq!(
            error,
            EpochLedgerDecodeError::TooMany {
                collection: EpochLedgerCollection::Roster,
                count: 2,
                budget: 1,
            }
        );

        let error = read_count(Cursor::new(&count), EpochLedgerCollection::Roster, 2, 1)
            .expect_err("two rows require two backing bytes");
        assert_eq!(
            error,
            EpochLedgerDecodeError::UnexpectedLength {
                offset: 8,
                needed: 2,
                remaining: 0,
            }
        );

        let mut backed = count.to_vec();
        backed.extend_from_slice(&[7, 8]);
        let (decoded, cursor) =
            read_count(Cursor::new(&backed), EpochLedgerCollection::Roster, 2, 1)
                .expect("the declared rows have their minimum backing bytes");
        assert_eq!(decoded, 2);
        assert_eq!(cursor.offset(), 8);
        assert_eq!(cursor.remaining(), &[7, 8]);
    }

    proptest! {
        #[test]
        fn fixed_read_returns_the_exact_prefix_and_suffix(
            frame in prop::collection::vec(any::<u8>(), 0..128),
        ) {
            match read_u64(Cursor::new(&frame)) {
                Ok((value, cursor)) => {
                    prop_assert!(frame.len() >= 8);
                    let expected = u64::from_be_bytes(frame[..8].try_into().unwrap());
                    prop_assert_eq!(value, expected);
                    prop_assert_eq!(cursor.offset(), 8);
                    prop_assert_eq!(cursor.remaining(), &frame[8..]);
                }
                Err(error) => {
                    prop_assert!(frame.len() < 8);
                    prop_assert_eq!(
                        error,
                        EpochLedgerDecodeError::UnexpectedLength {
                            offset: 0,
                            needed: 8,
                            remaining: frame.len(),
                        }
                    );
                }
            }
        }

        #[test]
        fn retained_suffix_is_always_derived_from_the_original_frame(
            frame in prop::collection::vec(any::<u8>(), 0..128),
            suffix_len in 0usize..160,
        ) {
            match Cursor::new(&frame).retain_suffix(suffix_len) {
                Ok(cursor) => {
                    prop_assert!(suffix_len <= frame.len());
                    prop_assert_eq!(cursor.offset(), frame.len() - suffix_len);
                    prop_assert_eq!(cursor.remaining(), &frame[frame.len() - suffix_len..]);
                }
                Err(error) => {
                    prop_assert!(suffix_len > frame.len());
                    prop_assert_eq!(
                        error,
                        EpochLedgerDecodeError::UnexpectedLength {
                            offset: 0,
                            needed: suffix_len,
                            remaining: frame.len(),
                        }
                    );
                }
            }
        }

        #[test]
        fn count_preflight_matches_the_u64_reference(
            count in any::<u64>(),
            max in any::<usize>(),
            min_row in any::<usize>(),
            remaining in any::<usize>(),
        ) {
            let needed = count.saturating_mul(min_row as u64);
            let expected = if count > max as u64 {
                Err(CountPreflightError::TooMany)
            } else if needed > remaining as u64 {
                Err(CountPreflightError::InsufficientBytes { needed })
            } else {
                Ok(())
            };
            prop_assert_eq!(preflight_count(count, max, min_row, remaining), expected);
            prop_assert_eq!(
                usize_saturating_from_u64(needed),
                usize::try_from(needed).unwrap_or(usize::MAX),
            );
        }
    }
}
