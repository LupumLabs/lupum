//! Bounded presentation data. Only the host selects a renderer.

use alloc::vec::Vec;
use core::fmt;

/// Maximum number of layers in one scene.
pub const MAX_LAYERS: usize = 16;
/// Maximum number of selectors in one scene.
pub const MAX_CONTROLS: usize = 16;
/// Maximum cardinality of a selector. Renderers can page the ordinal space.
pub const MAX_OPTIONS: u32 = 1 << 20;
/// Shared sample budget for all plots in a scene.
pub const MAX_SAMPLES: usize = 4096;

/// How to draw a series in sample order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Plot {
    /// One bar per sample.
    Bars,
    /// Connected samples.
    Line,
}

/// A renderer-independent, finite presentation primitive.
#[derive(Clone, Debug, PartialEq)]
pub enum Layer {
    /// A scalar with a fixed caption.
    Metric(&'static str, f64),
    /// A captioned series.
    Plot(&'static str, Plot, Vec<f64>),
}

/// A selector with a fixed caption and a closed set of ordinal choices.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Control {
    /// Caption supplied by the author.
    pub label: &'static str,
    /// Number of choices starting at zero.
    pub options: u32,
    /// Active choice.
    pub selected: u32,
}

/// A complete validated presentation. Ordinary captions are static.
#[derive(Debug, Default, PartialEq)]
pub struct Scene {
    layers: Vec<Layer>,
    controls: Vec<Control>,
    #[cfg(feature = "viewport")]
    pub(crate) viewport: Option<alloc::boxed::Box<crate::viewport::ViewportScene>>,
}

impl Scene {
    /// Collect a single update. The first refused write takes precedence over
    /// a later error or an apparent success returned by the author.
    pub fn build(
        draw: impl FnOnce(&mut Frame<'_>) -> Result<(), ViewError>,
    ) -> Result<Self, ViewError> {
        let mut scene = Self::default();
        let mut frame = Frame {
            scene: &mut scene,
            samples_left: MAX_SAMPLES,
            refusal: None,
        };
        let result = draw(&mut frame);
        if let Some(error) = frame.refusal {
            return Err(error);
        }
        result?;
        Ok(scene)
    }

    /// Layers in draw order.
    pub fn layers(&self) -> &[Layer] {
        &self.layers
    }

    /// Selectors in event index order.
    pub fn controls(&self) -> &[Control] {
        &self.controls
    }

    /// Admitted scientific view sharing this update's settlement point.
    #[cfg(feature = "viewport")]
    pub fn viewport(&self) -> Option<&crate::viewport::ViewportScene> {
        self.viewport.as_deref()
    }

    /// An empty update leaves the last displayed scene intact.
    pub fn is_empty(&self) -> bool {
        #[cfg(feature = "viewport")]
        if self.viewport.is_some() {
            return false;
        }
        self.layers.is_empty() && self.controls.is_empty()
    }
}

/// Write-only access to one proposed scene.
pub struct Frame<'a> {
    scene: &'a mut Scene,
    samples_left: usize,
    refusal: Option<ViewError>,
}

impl Frame<'_> {
    /// Add a finite scalar. Captions use 1 to 48 printable ASCII bytes.
    pub fn metric(&mut self, label: &'static str, value: f64) -> Result<(), ViewError> {
        self.layer(label)?;
        self.check(value.is_finite(), ViewError::NonFinite)?;
        self.scene.layers.push(Layer::Metric(label, value));
        Ok(())
    }

    /// Add a nonempty finite series. Check the total before scanning or copying.
    pub fn plot(
        &mut self,
        label: &'static str,
        plot: Plot,
        values: &[f64],
    ) -> Result<(), ViewError> {
        self.layer(label)?;
        self.check(
            !values.is_empty() && values.len() <= self.samples_left,
            ViewError::Samples,
        )?;
        self.check(values.iter().all(|v| v.is_finite()), ViewError::NonFinite)?;
        self.samples_left -= values.len();
        self.scene
            .layers
            .push(Layer::Plot(label, plot, values.to_vec()));
        Ok(())
    }

    /// Declare the next zero-based selector.
    pub fn control(
        &mut self,
        label: &'static str,
        options: u32,
        selected: u32,
    ) -> Result<(), ViewError> {
        self.caption(label)?;
        self.check(
            self.scene.controls.len() < MAX_CONTROLS,
            ViewError::Controls,
        )?;
        self.check(
            options <= MAX_OPTIONS && selected < options,
            ViewError::Selection,
        )?;
        self.scene.controls.push(Control {
            label,
            options,
            selected,
        });
        Ok(())
    }

    fn layer(&mut self, label: &str) -> Result<(), ViewError> {
        self.caption(label)?;
        self.check(self.scene.layers.len() < MAX_LAYERS, ViewError::Layers)
    }

    fn caption(&mut self, label: &str) -> Result<(), ViewError> {
        self.check(
            (1..=48).contains(&label.len())
                && label.bytes().all(|b| b == b' ' || b.is_ascii_graphic())
                && !label.trim().is_empty(),
            ViewError::Caption,
        )
    }

    fn check(&mut self, valid: bool, error: ViewError) -> Result<(), ViewError> {
        if !valid {
            self.refusal.get_or_insert(error);
        }
        self.refusal.map_or(Ok(()), Err)
    }
}

/// A refused scene update. Errors contain no user data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ViewError {
    /// Invalid static label.
    Caption,
    /// Too many layers.
    Layers,
    /// Too many selectors.
    Controls,
    /// Invalid ordinal or empty choices.
    Selection,
    /// Empty series or aggregate sample overflow.
    Samples,
    /// A scalar or sample is infinite or NaN.
    NonFinite,
}

impl fmt::Display for ViewError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Caption => "invalid view caption",
            Self::Layers => "too many view layers",
            Self::Controls => "too many view controls",
            Self::Selection => "invalid view selection",
            Self::Samples => "invalid plot sample count",
            Self::NonFinite => "non-finite view value",
        })
    }
}

impl core::error::Error for ViewError {}
