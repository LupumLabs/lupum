//! A selection changes only the ordinal in a retained result set.

use alloc::boxed::Box;
use lupum::viewport::{RenderLayer, Series1D, SeriesData, SeriesStyle};

/// A new result set, initially focused on its first entry, or a checked
/// ordinal within the current set. Selections never copy the entire set.
pub enum SelectionUpdate<T> {
    /// Replace the committed results.
    Replace(T),
    /// Focus a member of the committed results.
    Select(u32),
}

impl<T> SelectionUpdate<T> {
    pub(crate) fn preview<'a>(&'a self, current: &'a Option<T>) -> Option<(&'a T, u32)> {
        match self {
            Self::Replace(next) => Some((next, 0)),
            Self::Select(index) => Some((current.as_ref()?, *index)),
        }
    }
}

pub(crate) fn bars(name: &str, values: Box<[f32]>) -> RenderLayer {
    let max = values.iter().copied().fold(1.0_f32, f32::max);
    RenderLayer::Series1D(Series1D {
        name: name.into(),
        style: SeriesStyle::Bars,
        data: SeriesData::Samples(values),
        x_origin: 0.0,
        x_stride: 1.0,
        x_unit: "1".into(),
        y_unit: "1".into(),
        scale_to_si: 1.0,
        y_offset_si: 0.0,
        range: [0.0, max],
        exact_zero: true,
        time_base: None,
    })
}
