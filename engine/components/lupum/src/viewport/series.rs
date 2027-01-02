//! Calibrated one-dimensional overlays, independent of mesh sample sites.

use super::{SceneError, TimeBase, fields::label};
use alloc::boxed::Box;
use core::fmt;

/// One datum per position on the horizontal axis.
#[derive(Clone, PartialEq)]
#[non_exhaustive]
pub enum SeriesData {
    /// Heights in stored units.
    Samples(Box<[f32]>),
    /// Inclusive minimum and maximum per bin.
    Envelope(Box<[[f32; 2]]>),
}

/// Drawing convention for a series.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum SeriesStyle {
    /// Join consecutive samples.
    Line,
    /// Draw one bar per sample.
    Bars,
    /// Draw one min/max interval per bin.
    Envelope,
}

/// A single calibrated track. Payloads move into the frame without a copy.
#[derive(Clone, PartialEq)]
pub struct Series1D {
    /// Short track name.
    pub name: Box<str>,
    /// Drawing convention matching the data.
    pub style: SeriesStyle,
    /// Sample or min/max data.
    pub data: SeriesData,
    /// Horizontal coordinate of the first point.
    pub x_origin: f64,
    /// Positive horizontal spacing.
    pub x_stride: f64,
    /// SI unit of the horizontal coordinate, or `1`.
    pub x_unit: Box<str>,
    /// SI unit of the vertical coordinate, or `1`.
    pub y_unit: Box<str>,
    /// Positive multiplier converting stored heights to SI.
    pub scale_to_si: f64,
    /// Offset added after scaling.
    pub y_offset_si: f64,
    /// Inclusive vertical display bounds in stored units.
    pub range: [f32; 2],
    /// Require exact zero preservation through the SI calibration.
    pub exact_zero: bool,
    /// Optional independent integer clock, one block per sample or bin.
    pub time_base: Option<TimeBase>,
}

impl fmt::Debug for Series1D {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Series1D")
            .field("style", &self.style)
            .finish_non_exhaustive()
    }
}

impl Series1D {
    /// Number of displayed points or min/max bins.
    pub fn points(&self) -> usize {
        match &self.data {
            SeriesData::Samples(values) => values.len(),
            SeriesData::Envelope(values) => values.len(),
        }
    }

    pub(super) fn labels(&self) -> [&str; 3] {
        [&self.name, &self.x_unit, &self.y_unit]
    }

    pub(super) fn charge(
        &self,
        add: &mut impl FnMut(usize, u64) -> Result<(), SceneError>,
    ) -> Result<(), SceneError> {
        // Four binary64 axes, two bounds, style, encoding, flags and label lengths.
        add(1, 4 * 8 + 2 * 4 + 4 + 3)?;
        for text in self.labels() {
            add(text.len(), 1)?;
        }
        if let Some(clock) = self.time_base {
            add(1, clock.bytes())?;
        }
        let width = if matches!(self.data, SeriesData::Samples(_)) {
            4
        } else {
            8
        };
        add(self.points(), width)
    }

    pub(super) fn validate(&self) -> Result<(), SceneError> {
        label(&self.name, 48)?;
        label(&self.x_unit, 24)?;
        label(&self.y_unit, 24)?;
        let count = u32::try_from(self.points()).map_err(|_| SceneError::Bytes)?;
        if let Some(clock) = self.time_base {
            clock.validate(count)?;
        }
        let [lo, hi] = self.range;
        let si = |y| f64::from(y) * self.scale_to_si + self.y_offset_si;
        let preserves_zero = |y| !self.exact_zero || (y == 0.0) == (si(y) == 0.0);
        if count == 0
            || !self.x_origin.is_finite()
            || !self.x_stride.is_finite()
            || self.x_stride <= 0.0
            || self.scale_to_si <= 0.0
            || lo > hi
            || !(hi - lo).is_finite()
            || !(si(hi) - si(lo)).is_finite()
            || lo < hi && si(lo) >= si(hi)
            || !preserves_zero(lo)
            || !preserves_zero(hi)
            || self.exact_zero && (self.y_offset_si != 0.0 || !(lo..=hi).contains(&0.0))
        {
            return Err(SceneError::Domain);
        }
        let valid = |y: f32| (lo..=hi).contains(&y) && preserves_zero(y);
        let mut previous = f64::NEG_INFINITY;
        let mut coordinate = |index: usize| {
            let x = self.x_origin + self.x_stride * index as f64;
            let ok = x.is_finite() && x > previous;
            previous = x;
            ok
        };
        let ok = match (&self.data, self.style) {
            (SeriesData::Samples(points), SeriesStyle::Line | SeriesStyle::Bars) => points
                .iter()
                .enumerate()
                .all(|(i, &y)| coordinate(i) && valid(y)),
            (SeriesData::Envelope(points), SeriesStyle::Envelope) => points
                .iter()
                .enumerate()
                .all(|(i, &[a, b])| coordinate(i) && a <= b && valid(a) && valid(b)),
            _ => return Err(SceneError::Layer),
        };
        if !ok || !(previous - self.x_origin).is_finite() {
            return Err(SceneError::Domain);
        }
        Ok(())
    }
}
