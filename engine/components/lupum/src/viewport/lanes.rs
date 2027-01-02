//! Compose independently authored layers without exposing partition arithmetic.

use super::{
    CompareMode, FieldChannel, MAX_CHANNELS, MAX_LAYERS, MAX_TELEMETRY, MeshSource, RenderLayer,
    SceneError, SceneFrame, Telemetry, fields,
};
use crate::kernel::scene_budget;
use alloc::boxed::Box;
use core::ops::Range;

/// One input lane. Channel references are local to this lane. Field and
/// measurement names must remain distinct across the entire frame.
pub struct ViewLane {
    /// Display title, unique in the group.
    pub title: Box<str>,
    /// Channels in local reference order.
    pub channels: Box<[FieldChannel]>,
    /// Measurements with no lane assigned. Packing sets their lane.
    pub telemetry: Box<[Telemetry]>,
    /// Stack in local draw order. May be empty for a telemetry-only lane.
    pub layers: Box<[RenderLayer]>,
}

/// Aligned reference and counterfactual stacks on one shared geometry.
pub struct PairedView {
    /// Left lane.
    pub left: ViewLane,
    /// Right lane.
    pub right: ViewLane,
}

impl PairedView {
    /// Move both stacks into a single frame, rebasing local channel references.
    pub fn into_frame(self, mesh: MeshSource) -> Result<SceneFrame, SceneError> {
        let mut views = super::storage(2)?;
        views.extend([self.left, self.right]);
        SceneFrame::grouped(mesh, views.into())
    }
}

/// A channel in its author's local coordinate system.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LaneField {
    /// Zero-based lane number.
    pub lane: u8,
    /// Zero-based channel number inside that lane.
    pub channel: u8,
}

/// A contiguous stack inside a compiled frame. Admitted layers always
/// reference the full frame's channel table.
#[derive(PartialEq)]
pub struct Lane {
    title: Box<str>,
    channels: Range<usize>,
    layers: Range<usize>,
}

impl Lane {
    /// Display name as admitted by the host.
    pub fn title(&self) -> &str {
        &self.title
    }

    /// Range in the frame's channel array.
    pub fn channels(&self) -> Range<usize> {
        self.channels.clone()
    }

    /// Range in the frame's layer array.
    pub fn layers(&self) -> Range<usize> {
        self.layers.clone()
    }

    /// Resolve a local index for use in frame-wide controls.
    pub fn layer(&self, local: u8) -> Option<u8> {
        scene_budget::rebase(self.layers.start as u8, self.layers.end as u8, local)
    }

    /// Resolve a local index for use in host evidence checks.
    pub fn channel(&self, local: u8) -> Option<u8> {
        scene_budget::rebase(self.channels.start as u8, self.channels.end as u8, local)
    }
}

/// Ordered nonempty lanes followed by shared comparisons and overlays.
#[derive(PartialEq)]
pub struct LaneGroup {
    lanes: Box<[Lane]>,
}

/// All stacks use the same mesh, orientation and camera.
#[derive(Default, PartialEq)]
#[non_exhaustive]
pub enum Layout {
    /// One stack of layers.
    #[default]
    Overlay,
    /// Two or more aligned stacks constructed by [`SceneFrame::grouped`].
    Lanes(LaneGroup),
}

impl Layout {
    /// Lanes in draw order. A single overlay has no partition.
    pub fn lanes(&self) -> &[Lane] {
        match self {
            Self::Overlay => &[],
            Self::Lanes(group) => &group.lanes,
        }
    }

    /// A publisher can edit a frame after construction. Recheck its bounds.
    pub(super) fn validate(&self, frame: &SceneFrame) -> Result<(), SceneError> {
        if let Some(last) = self.lanes().last() {
            if frame.telemetry.len() > MAX_TELEMETRY {
                return Err(SceneError::Telemetry);
            }
            for (index, lane) in self.lanes().iter().enumerate() {
                if lane.layers.is_empty()
                    && !frame
                        .telemetry
                        .iter()
                        .any(|entry| entry.lane == Some(index as u8))
                {
                    return Err(SceneError::Layers);
                }
            }
            if last.channels.end != frame.channels.len() {
                return Err(SceneError::Channels);
            }
            if last.layers.end > frame.layers.len() {
                return Err(SceneError::Layers);
            }
        }
        Ok(())
    }

    pub(super) fn comparison(
        &self,
        channels: &[FieldChannel],
        left: LaneField,
        right: LaneField,
        mode: CompareMode,
    ) -> Result<RenderLayer, SceneError> {
        if left.lane == right.lane {
            return Err(SceneError::Layer);
        }
        let resolve = |field: LaneField| {
            self.lanes()
                .get(usize::from(field.lane))
                .and_then(|lane| lane.channel(field.channel))
                .ok_or(SceneError::Layer)
        };
        let (left, right) = (resolve(left)?, resolve(right)?);
        fields::compare(
            channels
                .get(usize::from(left))
                .ok_or(SceneError::Channels)?,
            channels
                .get(usize::from(right))
                .ok_or(SceneError::Channels)?,
            mode,
        )?;
        Ok(RenderLayer::DualCompare { left, right, mode })
    }

    pub(super) fn scope(
        &self,
        index: usize,
        layer: &RenderLayer,
    ) -> Result<Range<usize>, SceneError> {
        let Self::Lanes(group) = self else {
            return Ok(0..MAX_CHANNELS);
        };
        if let Some(lane) = group.lanes.iter().find(|l| l.layers.contains(&index)) {
            return Ok(lane.channels());
        }
        if matches!(layer, RenderLayer::Series1D(_) | RenderLayer::ShaderMask(_)) {
            return Ok(0..0);
        }
        let RenderLayer::DualCompare { left, right, .. } = *layer else {
            return Err(SceneError::Layer);
        };
        let owner = |channel| {
            group
                .lanes
                .iter()
                .position(|l| l.channels.contains(&usize::from(channel)))
        };
        if owner(left) == owner(right) {
            return Err(SceneError::Layer);
        }
        Ok(0..MAX_CHANNELS)
    }
}

impl super::ViewportScene {
    /// Layers drawn outside the individual lane stacks. For an overlay
    /// this is the entire frame, for a group its shared comparisons and overlays.
    pub fn shared_layers(&self) -> &[RenderLayer] {
        let first = self
            .frame
            .layout
            .lanes()
            .last()
            .map_or(0, |lane| lane.layers.end);
        &self.frame.layers[first..]
    }
}

impl SceneFrame {
    /// Pack two or more lane-local stacks into one bounded frame. Channel
    /// payloads move intact. Controls can use [`Lane::layer`] after packing.
    pub fn grouped(mesh: MeshSource, views: Box<[ViewLane]>) -> Result<Self, SceneError> {
        if !(2..=MAX_LAYERS).contains(&views.len()) {
            return Err(SceneError::Layers);
        }
        let (mut channel_count, mut layer_count, mut telemetry_count) = (0, 0, 0);
        for view in &views {
            if (view.layers.is_empty() && view.telemetry.is_empty())
                || view.layers.len() > MAX_LAYERS - layer_count
            {
                return Err(SceneError::Layers);
            }
            if view.channels.len() > MAX_CHANNELS - channel_count {
                return Err(SceneError::Channels);
            }
            if view.telemetry.len() > MAX_TELEMETRY - telemetry_count
                || view.telemetry.iter().any(|t| t.lane.is_some())
            {
                return Err(SceneError::Telemetry);
            }
            telemetry_count += view.telemetry.len();
            channel_count += view.channels.len();
            layer_count += view.layers.len();
        }
        let mut lanes = super::storage(views.len())?;
        let mut channels = super::storage(channel_count)?;
        let mut layers = super::storage(layer_count)?;
        let mut telemetry = super::storage(telemetry_count)?;
        for view in views.into_vec() {
            fields::label(&view.title, 48)?;
            if lanes.iter().any(|l: &Lane| l.title == view.title) {
                return Err(SceneError::Labels);
            }
            let lane = Lane {
                title: view.title,
                channels: channels.len()..channels.len() + view.channels.len(),
                layers: layers.len()..layers.len() + view.layers.len(),
            };
            for mut layer in view.layers.into_vec() {
                layer.rebase(&lane)?;
                layers.push(layer);
            }
            for mut entry in view.telemetry.into_vec() {
                entry.lane = Some(lanes.len() as u8);
                telemetry.push(entry);
            }
            channels.extend(view.channels.into_vec());
            lanes.push(lane);
        }
        let mut frame = Self::new(mesh, channels.into(), layers.into());
        frame.telemetry = telemetry.into();
        frame.layout = Layout::Lanes(LaneGroup {
            lanes: lanes.into(),
        });
        Ok(frame)
    }

    /// Append a comparison outside the lane stacks. Return the exact layer
    /// reference for [`super::ViewportControl::Comparison`].
    pub fn compare_lanes(
        &mut self,
        left: LaneField,
        right: LaneField,
        mode: CompareMode,
    ) -> Result<u8, SceneError> {
        self.layout.validate(self)?;
        if self.layers.len() >= MAX_LAYERS {
            return Err(SceneError::Layers);
        }
        let layer = self.layout.comparison(&self.channels, left, right, mode)?;
        self.append(layer)
    }

    /// Append a screen overlay independent of all lane-local channels.
    pub fn overlay(&mut self, layer: RenderLayer) -> Result<u8, SceneError> {
        self.layout.validate(self)?;
        if !matches!(layer, RenderLayer::Series1D(_) | RenderLayer::ShaderMask(_)) {
            return Err(SceneError::Layer);
        }
        if self.layers.len() >= MAX_LAYERS {
            return Err(SceneError::Layers);
        }
        self.append(layer)
    }

    fn append(&mut self, layer: RenderLayer) -> Result<u8, SceneError> {
        let index = self.layers.len() as u8;
        let mut layers = super::storage(self.layers.len() + 1)?;
        layers.extend(core::mem::take(&mut self.layers).into_vec());
        layers.push(layer);
        self.layers = layers.into();
        Ok(index)
    }
}

impl RenderLayer {
    fn rebase(&mut self, lane: &Lane) -> Result<(), SceneError> {
        let resolve = |id: &mut u8| {
            *id = lane.channel(*id).ok_or(SceneError::Layer)?;
            Ok(())
        };
        match self {
            Self::Mesh | Self::Series1D(_) | Self::ShaderMask(_) => Ok(()),
            Self::DivergingSlice(slice)
            | Self::Isolines { slice, .. }
            | Self::WhitneyLic { slice, .. } => resolve(&mut slice.channel),
            Self::FieldlineRibbons { channel, .. } => resolve(channel),
            Self::MarchingTetrahedra { channel, color, .. }
            | Self::Volume {
                density: channel,
                tint: color,
                ..
            } => {
                resolve(channel)?;
                if let Some(id) = color {
                    resolve(id)?;
                }
                Ok(())
            }
            Self::DualCompare { left, right, .. } => {
                resolve(left)?;
                resolve(right)
            }
        }
    }
}
