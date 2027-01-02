//! Assemble an untrusted proposal. Only decoding grants display authority.

use super::{
    CompareMode, FieldChannel, LaneField, Layout, MAX_CHANNELS, MAX_CONTROLS, MAX_LAYERS,
    MAX_TELEMETRY, MeshSource, RenderLayer, SceneError, SceneFrame, Spatial, Telemetry,
    ViewportControl,
};
use alloc::{boxed::Box, vec::Vec};

/// Incremental construction of one frame on a single geometry. A failed
/// insertion leaves the table and all previously assigned indices unchanged.
pub struct SceneBuilder {
    mesh: MeshSource,
    spatial: Spatial,
    layout: Layout,
    channels: Vec<FieldChannel>,
    layers: Vec<RenderLayer>,
    telemetry: Vec<Telemetry>,
    controls: Vec<ViewportControl>,
}

impl SceneBuilder {
    /// Start an overlay with the host's default camera.
    pub fn new(mesh: MeshSource) -> Self {
        Self {
            mesh,
            spatial: Spatial::default(),
            layout: Layout::Overlay,
            channels: Vec::new(),
            layers: Vec::new(),
            telemetry: Vec::new(),
            controls: Vec::new(),
        }
    }

    /// Reuse the tables of an existing proposal, including a grouped view.
    /// Lane boundaries and previously assigned indices remain fixed.
    pub fn from_frame(frame: SceneFrame) -> Result<Self, SceneError> {
        if frame.channels.len() > MAX_CHANNELS {
            return Err(SceneError::Channels);
        }
        if frame.layers.len() > MAX_LAYERS {
            return Err(SceneError::Layers);
        }
        if frame.telemetry.len() > MAX_TELEMETRY {
            return Err(SceneError::Telemetry);
        }
        if frame.controls.len() > MAX_CONTROLS {
            return Err(SceneError::Control);
        }
        frame.layout.validate(&frame)?;
        Ok(Self {
            mesh: frame.mesh,
            spatial: frame.spatial,
            layout: frame.layout,
            channels: frame.channels.into_vec(),
            layers: frame.layers.into_vec(),
            telemetry: frame.telemetry.into_vec(),
            controls: frame.controls.into_vec(),
        })
    }

    /// Set the shared camera, pose and visibility.
    pub fn set_spatial(&mut self, spatial: Spatial) {
        self.spatial = spatial;
    }

    /// Add a field to an unpartitioned overlay.
    pub fn add_channel(&mut self, field: FieldChannel) -> Result<u8, SceneError> {
        if !matches!(self.layout, Layout::Overlay) {
            return Err(SceneError::Channels);
        }
        append(
            &mut self.channels,
            field,
            MAX_CHANNELS,
            SceneError::Channels,
        )
    }

    /// Append a layer. Grouped views accept shared masks and tracks here.
    /// Use [`Self::compare_lanes`] for a cross-lane comparison.
    pub fn add_layer(&mut self, layer: RenderLayer) -> Result<u8, SceneError> {
        if !matches!(self.layout, Layout::Overlay)
            && !matches!(layer, RenderLayer::Series1D(_) | RenderLayer::ShaderMask(_))
        {
            return Err(SceneError::Layer);
        }
        append(&mut self.layers, layer, MAX_LAYERS, SceneError::Layers)
    }

    /// Compare two lane-local fields without changing either partition.
    pub fn compare_lanes(
        &mut self,
        left: LaneField,
        right: LaneField,
        mode: CompareMode,
    ) -> Result<u8, SceneError> {
        let layer = self.layout.comparison(&self.channels, left, right, mode)?;
        append(&mut self.layers, layer, MAX_LAYERS, SceneError::Layers)
    }

    /// Append a measurement, optionally attributed to an existing lane.
    pub fn add_telemetry(&mut self, entry: Telemetry) -> Result<u8, SceneError> {
        if entry
            .lane
            .is_some_and(|lane| usize::from(lane) >= self.layout.lanes().len())
        {
            return Err(SceneError::Telemetry);
        }
        append(
            &mut self.telemetry,
            entry,
            MAX_TELEMETRY,
            SceneError::Telemetry,
        )
    }

    /// Append a control and return its event index.
    pub fn add_control(&mut self, control: ViewportControl) -> Result<u8, SceneError> {
        append(
            &mut self.controls,
            control,
            MAX_CONTROLS,
            SceneError::Control,
        )
    }

    /// Pack the proposal. [`super::ViewportScene::decode`] still checks
    /// all references, samples, resource grants and host evidence.
    pub fn build(self) -> Result<SceneFrame, SceneError> {
        Ok(SceneFrame {
            mesh: self.mesh,
            spatial: self.spatial,
            layout: self.layout,
            channels: pack(self.channels)?,
            layers: pack(self.layers)?,
            telemetry: pack(self.telemetry)?,
            controls: pack(self.controls)?,
        })
    }
}

fn append<T>(
    table: &mut Vec<T>,
    value: T,
    limit: usize,
    full: SceneError,
) -> Result<u8, SceneError> {
    if table.len() >= limit {
        return Err(full);
    }
    table.try_reserve(1).map_err(|_| SceneError::Storage)?;
    let index = table.len() as u8;
    table.push(value);
    Ok(index)
}

fn pack<T>(table: Vec<T>) -> Result<Box<[T]>, SceneError> {
    if table.len() == table.capacity() {
        return Ok(table.into_boxed_slice());
    }
    // Avoid an infallible shrink on a table with spare capacity.
    let mut exact = super::storage(table.len())?;
    exact.extend(table);
    Ok(exact.into_boxed_slice())
}
