//! Exact sample coordinates for independently produced recordings.

use super::SceneError;
use crate::kernel::clock_grid;

/// Which sample represents one block.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum SampleOrigin {
    /// The first tick of the block.
    #[default]
    Start,
    /// The middle tick, rounding toward the later tick for even strides.
    Center,
    /// The last tick of the block.
    End,
}

/// Absolute ticks on a shared time axis. Every interval is half-open.
/// The rational tick length is in seconds and need not be reduced.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeBase {
    /// Positive tick numerator.
    pub tick_num: u64,
    /// Positive tick denominator.
    pub tick_den: u64,
    /// Absolute first tick of block zero, including any clipped prefix.
    pub first_sample: i64,
    /// Positive number of ticks per block.
    pub block_stride: u32,
    /// Representative sample within each block.
    pub origin: SampleOrigin,
    /// Declared absolute valid extent. Absent means no comparison grant.
    pub valid_interval: Option<[i64; 2]>,
    /// Provisional ticks at the end of the valid extent.
    pub held_tail: u32,
}

impl TimeBase {
    /// Logical descriptor size, including the optional extent.
    pub(super) fn bytes(self) -> u64 {
        8 + 8 + 8 + 4 + 1 + 1 + 4 + 16 * u64::from(self.valid_interval.is_some())
    }

    /// Exact period equality even when the cross-products exceed 64 bits.
    pub fn same_tick_period(self, other: Self) -> bool {
        clock_grid::same_period(
            (self.tick_num, self.tick_den),
            (other.tick_num, other.tick_den),
        )
    }

    fn start(self, block: u32) -> Option<i64> {
        let delta = u64::from(block) * u64::from(self.block_stride);
        self.first_sample.checked_add_unsigned(delta)
    }

    /// Representative absolute tick. The caller supplies a valid block index.
    pub fn sample_at(self, block: u32) -> Option<i64> {
        if self.block_stride == 0 || !self.same_tick_period(self) {
            return None;
        }
        let offset = match self.origin {
            SampleOrigin::Start => 0,
            SampleOrigin::Center => self.block_stride / 2,
            SampleOrigin::End => self.block_stride - 1,
        };
        self.start(block)?.checked_add(i64::from(offset))
    }

    /// Return only finalized ticks. An unknown or empty extent cannot be compared.
    pub fn finalized_interval(self) -> Option<[i64; 2]> {
        let [start, end] = self.valid_interval?;
        if start < self.first_sample || self.block_stride == 0 || !self.same_tick_period(self) {
            return None;
        }
        let (start, stop) = clock_grid::finalized(start, end, self.held_tail)?;
        Some([start, stop])
    }

    /// The same representative tick at every block index. Call after
    /// validating the extents of both recordings.
    pub fn same_grid(self, other: Self) -> bool {
        self.same_tick_period(other)
            && self.block_stride == other.block_stride
            && self
                .sample_at(0)
                .is_some_and(|t| other.sample_at(0) == Some(t))
    }

    /// Intersection on the absolute tick axis. Origins and strides determine
    /// sample positions, never the inclusion of provisional tail ticks.
    pub fn common_finalized_interval(self, other: Self) -> Option<[i64; 2]> {
        if !self.same_tick_period(other) {
            return None;
        }
        let [a, b] = self.finalized_interval()?;
        let [c, d] = other.finalized_interval()?;
        let (start, end) = clock_grid::common((a, b), (c, d))?;
        Some([start, end])
    }

    /// Check that every block and the declared valid interval fit the recording.
    pub fn validate(self, blocks: u32) -> Result<(), SceneError> {
        if blocks == 0 || self.sample_at(0).is_none() {
            return Err(SceneError::Time);
        }
        let stop = self.start(blocks).ok_or(SceneError::Time)?;
        match self.valid_interval {
            None if self.held_tail == 0 => Ok(()),
            Some([_, end]) if end <= stop && self.finalized_interval().is_some() => Ok(()),
            _ => Err(SceneError::Time),
        }
    }
}
