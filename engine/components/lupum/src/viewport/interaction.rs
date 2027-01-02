//! Closed interactions for controls declared in an admitted frame.

use super::{CompareMode, FieldSlice, RenderLayer, SceneError, SceneFrame, ViewportScene, fields};
use alloc::boxed::Box;
use core::f32::consts::{FRAC_PI_2, PI};

/// Maximum number of saved timestamps per timeline.
pub const MAX_SAVED_TIMES: usize = 4096;

/// A control in the displayed scene. Layer references are zero-based.
#[derive(PartialEq)]
#[non_exhaustive]
pub enum ViewportControl {
    /// Bounded orbital camera and reset.
    Camera,
    /// Move a slice on this layer's existing axis.
    Slice(u8),
    /// Set an isoline or shell level.
    Threshold {
        /// An isoline family or a shell.
        layer: u8,
        /// Ordinal within the family. A shell has only level zero.
        level: u8,
    },
    /// Toggle the frame's visible layers.
    Layers,
    /// Switch an existing comparison between split and signed difference.
    Comparison(u8),
    /// Indexed playback and saved time selection, in seconds.
    Timeline {
        /// Number of steps in the recording. Each temporal mask must match.
        frames: u32,
        /// Optional recording clock, one block per frame.
        time_base: Option<super::TimeBase>,
        /// Finite, strictly increasing, nonnegative saved times.
        saved_times: Box<[f64]>,
    },
    /// A discrete selection with stable zero-based ordinals.
    Choice {
        /// Unique ASCII control name.
        name: Box<str>,
        /// Number of choices, between one and [`super::MAX_OPTIONS`].
        options: u32,
        /// Current ordinal.
        selected: u32,
    },
    /// One finite scalar in the stated units.
    Parameter {
        /// Unique ASCII parameter name.
        name: Box<str>,
        /// Unit label.
        unit: Box<str>,
        /// Inclusive bounds.
        range: [f64; 2],
        /// Current value.
        value: f64,
    },
}

/// A request from a renderer. The host validates the action against the current scene.
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(feature = "host", derive(serde::Serialize))]
#[non_exhaustive]
pub enum Action {
    /// Absolute yaw and pitch in radians.
    Orbit {
        /// Angle in [-pi, pi].
        yaw: f32,
        /// Angle in [-pi/2, pi/2].
        pitch: f32,
    },
    /// Reset to the scene's camera pose.
    Reset,
    /// Select a plane by index.
    Slice(u32),
    /// Set a scalar contour level.
    Threshold(f32),
    /// One visibility bit per layer, least significant first.
    LayerMask(u16),
    /// Choose the comparison operation.
    Compare(CompareMode),
    /// Start playback.
    Play,
    /// Pause playback.
    Pause,
    /// Request one step.
    Step,
    /// Jump to a playback frame.
    Seek(u32),
    /// Select a saved timestamp by ordinal.
    SavedFrame(u32),
    /// Select an exact saved timestamp in seconds.
    SavedTime(f64),
    /// Set a parameter in its declared units.
    Parameter(f64),
    /// Select a zero-based option.
    Choice(u32),
}

/// A validated renderer event. Use [`ViewportScene::bind`] for solver actions.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Interaction {
    control: u8,
    action: Action,
}

impl Interaction {
    /// Index of the declared control.
    pub fn control(self) -> u8 {
        self.control
    }

    /// Admitted value.
    pub fn action(self) -> Action {
        self.action
    }
}

fn plane(layer: &RenderLayer) -> Option<FieldSlice> {
    match *layer {
        RenderLayer::DivergingSlice(slice)
        | RenderLayer::Isolines { slice, .. }
        | RenderLayer::WhitneyLic { slice, .. } => Some(slice),
        _ => None,
    }
}

fn scalar(layer: &RenderLayer, level: u8) -> Option<u8> {
    match *layer {
        RenderLayer::Isolines { slice, ref levels } if usize::from(level) < levels.len() => {
            Some(slice.channel)
        }
        RenderLayer::MarchingTetrahedra { channel, .. } if level == 0 => Some(channel),
        _ => None,
    }
}

impl ViewportControl {
    pub(super) fn labels(&self) -> impl Iterator<Item = &str> {
        let unit = match self {
            Self::Parameter { unit, .. } => Some(unit.as_ref()),
            _ => None,
        };
        self.name().into_iter().chain(unit)
    }

    fn name(&self) -> Option<&str> {
        match self {
            Self::Parameter { name, .. } | Self::Choice { name, .. } => Some(name),
            _ => None,
        }
    }
}

pub(super) fn validate(frame: &SceneFrame) -> Result<(), SceneError> {
    use ViewportControl::*;
    let layer = |id: u8| frame.layers.get(usize::from(id)).ok_or(SceneError::Control);
    for (index, control) in frame.controls.iter().enumerate() {
        if let Some(name) = control.name() {
            fields::label(name, 48)?;
            if frame.controls[..index]
                .iter()
                .any(|other| other.name() == Some(name))
            {
                return Err(SceneError::Control);
            }
        }
        let valid = match control {
            Camera | Layers => true,
            Slice(id) => plane(layer(*id)?).is_some(),
            Threshold { layer: id, level } => scalar(layer(*id)?, *level).is_some(),
            Comparison(id) => matches!(layer(*id)?, RenderLayer::DualCompare { .. }),
            Timeline {
                frames,
                time_base,
                saved_times,
            } => {
                if let Some(clock) = time_base {
                    clock.validate(*frames)?;
                }
                let mut grid = *time_base;
                for layer in &frame.layers {
                    if let RenderLayer::ShaderMask(mask) = layer {
                        if mask.dimensions()[2] != *frames {
                            return Err(SceneError::Control);
                        }
                        if let Some(clock) = mask.time_base()
                            && !grid.get_or_insert(clock).same_grid(clock)
                        {
                            return Err(SceneError::Time);
                        }
                    }
                }
                (1..=super::MAX_OPTIONS).contains(frames)
                    && saved_times.len() <= MAX_SAVED_TIMES.min(*frames as usize)
                    && saved_times.iter().all(|t| t.is_finite() && *t >= 0.0)
                    && saved_times.windows(2).all(|w| w[0] < w[1])
            }
            Choice {
                options, selected, ..
            } => *options <= super::MAX_OPTIONS && selected < options,
            Parameter {
                unit,
                range: [lo, hi],
                value,
                ..
            } => {
                fields::label(unit, 24)?;
                lo < hi && (hi - lo).is_finite() && (*lo..=*hi).contains(value)
            }
        };
        if !valid {
            return Err(SceneError::Control);
        }
    }
    Ok(())
}

impl ViewportScene {
    /// Check a renderer request against the declared controls. Standalone
    /// hosts must additionally verify owner, revision and invocation policy.
    pub fn interaction(&self, control: u8, action: Action) -> Result<Interaction, SceneError> {
        use ViewportControl::*;
        let frame = self.frame();
        let descriptor = frame
            .controls
            .get(usize::from(control))
            .ok_or(SceneError::Control)?;
        let layer = |id: u8| &frame.layers[usize::from(id)];
        let valid = match (descriptor, action) {
            (Choice { options, .. }, Action::Choice(value)) => value < *options,
            (Camera, Action::Reset) => true,
            (Camera, Action::Orbit { yaw, pitch }) => yaw.abs() <= PI && pitch.abs() <= FRAC_PI_2,
            (Slice(id), Action::Slice(index)) => {
                let slice = plane(layer(*id)).ok_or(SceneError::Control)?;
                let site = frame.channels[usize::from(slice.channel)].site;
                fields::plane_size(&frame.mesh, FieldSlice { index, ..slice }, site).is_ok()
            }
            (Threshold { layer: id, level }, Action::Threshold(value)) => {
                let channel = scalar(layer(*id), *level).ok_or(SceneError::Control)?;
                frame.channels[usize::from(channel)].level(value)
            }
            (Layers, Action::LayerMask(mask)) => u32::from(mask) >> frame.layers.len() == 0,
            (Comparison(id), Action::Compare(mode)) => {
                let RenderLayer::DualCompare { left, right, .. } = *layer(*id) else {
                    return Err(SceneError::Control);
                };
                fields::compare(
                    &frame.channels[usize::from(left)],
                    &frame.channels[usize::from(right)],
                    mode,
                )
                .is_ok()
            }
            (Timeline { .. }, Action::Play | Action::Pause | Action::Step) => true,
            (Timeline { frames, .. }, Action::Seek(index)) => index < *frames,
            (Timeline { saved_times, .. }, Action::SavedFrame(index)) => {
                (index as usize) < saved_times.len()
            }
            (Timeline { saved_times, .. }, Action::SavedTime(time)) => saved_times.contains(&time),
            (
                Parameter {
                    range: [lo, hi], ..
                },
                Action::Parameter(value),
            ) => (*lo..=*hi).contains(&value),
            _ => false,
        };
        valid
            .then_some(Interaction { control, action })
            .ok_or(SceneError::Control)
    }
}
