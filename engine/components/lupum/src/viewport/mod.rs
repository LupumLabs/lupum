//! Validated data for scientific views. Renderers, physical verification and
//! graphics resources stay with the host. Native and Wasm use the same checks.
//!
//! Adapted from the MIT OR Apache-2.0 marceline viewport, Will / LupumLabs,
//! revision `584c89449`. The charge models a packed frame. It is independent
//! of Rust layout and does not specify a transport encoding.
//!
//! Topology checks enforce local oriented incidence. They cannot certify a
//! global embedding, physical units or the truth of a published simulation.

mod binding;
mod builder;
mod fields;
mod geometry;
mod interaction;
mod lanes;
mod layout;
mod mesh;
mod overlay;
mod series;
mod spatial;
mod time;

pub use crate::environment::{MAX_VIEWS, Presentation, ViewExtractor, ViewId, ViewRequest};
use crate::kernel::scene_budget;
pub use crate::telemetry::TelemetryValue;
use alloc::{boxed::Box, vec::Vec};
pub use binding::{ControlBinding, ControlBindings, Playback};
pub use builder::SceneBuilder;
use core::{fmt, num::NonZeroU32};
pub use geometry::{Indices, Mesh, PrimitiveTopology};
pub use interaction::{Action, Interaction, MAX_SAVED_TIMES, ViewportControl};
pub use lanes::{Lane, LaneField, LaneGroup, Layout, PairedView, ViewLane};
pub use layout::{FieldBlock, FieldBlocks, FieldLayout};
pub use overlay::{ChannelEncoding, MaskChannel, MaskCrop, MaskFormat, ShaderMask, Telemetry};
pub use series::{Series1D, SeriesData, SeriesStyle};
pub use spatial::{
    Color, LinearRgba, OrthoScaling, OrthographicProjection, PerspectiveProjection, Projection,
    Quat, Spatial, Srgba, Transform, Vec2, Vec3, ViewportCamera, Visibility,
};
pub use time::{SampleOrigin, TimeBase};

pub use fields::{
    CompareMode, FieldChannel, FieldKind, FieldSite, FieldSlice, RenderLayer, SliceAxis,
};

/// Display authority and named extractors for a metered reset. Supplying
/// just the table keeps the reset state and remaining credits private.
#[cfg(feature = "host")]
pub struct SeedViewport<'a, E: crate::Operation> {
    /// One through 16 distinct views. Registration copies the function pointers.
    pub views: &'a [(ViewId, ViewExtractor<E>)],
    /// Independent frame budgets and evidence checks.
    pub policy: ViewportPolicy,
    /// Actions available to controls on subsequently committed frames.
    pub bindings: ControlBindings<E::Action>,
}

impl ViewRequest {
    /// Static extractors must reject framing choices they cannot honor.
    /// The schedule has already resolved the view identifier.
    pub fn require_default_framing(&self) -> Result<(), SceneError> {
        if *self == Self::new(self.view) {
            Ok(())
        } else {
            Err(SceneError::Unsupported)
        }
    }
}

/// Maximum number of explicitly stored vertices.
pub const MAX_VERTICES: usize = 524_288;
/// Maximum number of cells in a structured lattice, including masked cells.
pub const MAX_LATTICE_CELLS: usize = 128 * 128 * 128;
/// Maximum number of elements requiring explicit incidence scratch.
pub const MAX_EXPLICIT_SIMPLICES: usize = 65_536;
/// Maximum number of fields in one update.
pub const MAX_CHANNELS: usize = 16;
/// Maximum independent measurements, shared across all lanes.
pub const MAX_TELEMETRY: usize = 64;
/// Maximum number of scientific layers in one update.
pub const MAX_LAYERS: usize = 16;
/// Maximum controls in one frame.
pub const MAX_CONTROLS: usize = 16;
/// Maximum number of frames addressable by one timeline.
pub const MAX_OPTIONS: u32 = 1 << 20;
/// Maximum levels per isoline family.
pub const MAX_LEVELS: usize = 32;
/// Maximum ray-march iterations per pixel of one volume layer.
pub const MAX_VOLUME_STEPS: u16 = 2048;

/// Renderer sampling at one lattice boundary. Storage always includes
/// explicit far seams so staggered fields remain co-located.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub enum BoundaryMode {
    /// Stop traces at the boundary.
    #[default]
    Bounded,
    /// Wrap sampling and trajectories across this axis.
    Periodic,
}

/// A structured grid. Each channel declares its own [`FieldLayout`].
#[derive(PartialEq)]
pub struct CubicalLattice<const D: usize = 3> {
    /// Positive cell counts along each axis.
    pub extents: [u32; D],
    /// Positive physical cell dimensions in metres.
    pub spacing: [f32; D],
    /// One sampling rule per axis in coordinate order.
    pub boundary: [BoundaryMode; D],
    /// Optional X-fastest binary occupancy at every cell.
    pub mask: Option<Box<[u8]>>,
}

/// Oriented, zero-based indices into a vertex array.
#[derive(PartialEq)]
#[non_exhaustive]
pub enum Simplices {
    /// Surface elements with opposite winding along shared edges.
    Triangles(Box<[[u32; 3]]>),
    /// Positive volumes with opposite winding at shared faces.
    Tetrahedra(Box<[[u32; 4]]>),
}

/// Explicit mesh. Edge and face samples use lexicographic order of sorted
/// vertex tuples, except surface faces which follow triangle order.
#[derive(PartialEq)]
pub struct SimplicialMesh {
    /// Unique, finite positions.
    pub vertices: Box<[Vec3]>,
    /// A nonempty set of oriented elements.
    pub elements: Simplices,
}

/// Exactly one geometry supplies sample sites for the entire frame.
#[derive(PartialEq)]
#[non_exhaustive]
pub enum MeshSource {
    /// Screen-space overlays with no geometric sample sites.
    Screen,
    /// Ordinary display geometry with typed vertex attributes.
    Mesh(Mesh),
    /// Regular grid.
    Cubical(CubicalLattice),
    /// XY lattice with one vertex plane. Periodic seams are explicit.
    Sheet(CubicalLattice<2>),
    /// Oriented triangles or tetrahedra.
    Simplicial(SimplicialMesh),
}

/// A proposed frame. Only [`ViewportScene`] is ready to display.
#[derive(PartialEq)]
pub struct SceneFrame {
    /// Shared pose, camera and visibility.
    pub spatial: Spatial,
    /// Aligned lane partition.
    pub layout: Layout,
    /// Shared geometry.
    pub mesh: MeshSource,
    /// Dense channels in reference order.
    pub channels: Box<[FieldChannel]>,
    /// Proposed measurements, independent of layer visibility. Admission
    /// requires the host to verify each value and its lane attribution.
    pub telemetry: Box<[Telemetry]>,
    /// Closed rendering presets in draw order.
    pub layers: Box<[RenderLayer]>,
    /// Interactions offered by the publisher, in event index order.
    pub controls: Box<[ViewportControl]>,
}

impl SceneFrame {
    /// Propose one stack of layers with the host's default camera and no controls.
    pub fn new(
        mesh: MeshSource,
        channels: Box<[FieldChannel]>,
        layers: Box<[RenderLayer]>,
    ) -> Self {
        Self {
            spatial: Spatial::default(),
            layout: Layout::Overlay,
            mesh,
            channels,
            telemetry: Box::new([]),
            layers,
            controls: Box::new([]),
        }
    }

    /// Draw one ordinary mesh with the host's default camera.
    pub fn from_mesh(mesh: Mesh) -> Self {
        Self::new(
            MeshSource::Mesh(mesh),
            Box::new([]),
            Box::new([RenderLayer::Mesh]),
        )
    }
}

/// Optional capabilities granted independently by the renderer. All start off.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Extensions {
    /// Contours of a scalar lattice slice.
    pub isolines: bool,
    /// Sheet edge increments reconstructed as rotated in-plane flux.
    pub planar_flux: bool,
    /// Marching tetrahedra on a dual grid of cell centers.
    pub cell_shells: bool,
    /// A second co-located scalar channel supplies shell color.
    pub shell_color: bool,
}

type MaskVerifier = dyn Fn(&SceneFrame, u8, &ShaderMask) -> bool + Send + Sync;
type TelemetryVerifier = dyn Fn(&SceneFrame, &Telemetry) -> bool + Send + Sync;
type FluxVerifier = dyn Fn(&SceneFrame, u8) -> FluxProvenance + Send + Sync;

/// Renderer evidence for a signed flux channel and ribbons derived from it.
/// The bound is on the physical flux, not the positional error of a streamline.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
#[non_exhaustive]
pub enum FluxProvenance {
    /// Reconstructed samples without a verified physical error bound.
    #[default]
    Reconstructed,
    /// The host verified the pins for this exact mesh and sample array.
    PinConstrained {
        /// Finite, nonnegative absolute error in the channel's SI units.
        max_error_si: f64,
    },
}

/// Host-owned resource and presentation policy.
pub struct ViewportPolicy {
    max_bytes: u32,
    max_items: u64,
    max_cells: usize,
    extensions: Extensions,
    telemetry: Option<Box<TelemetryVerifier>>,
    volume_pixels: Option<NonZeroU32>,
    mask_pixels: Option<NonZeroU32>,
    mask: Option<Box<MaskVerifier>>,
    require_verified_mask: bool,
    flux: Option<Box<FluxVerifier>>,
    require_pinned_flux: bool,
    controls: bool,
    #[cfg(feature = "host")]
    pub(crate) captures: u16,
}

impl ViewportPolicy {
    /// Set the per-frame logical byte and display-work ceilings. A zero
    /// ceiling disables admission. Renderers must independently cap GPU work.
    pub fn new(max_bytes: u32, max_items: u64) -> Self {
        Self {
            max_bytes,
            max_items,
            max_cells: MAX_LATTICE_CELLS,
            extensions: Extensions::default(),
            telemetry: None,
            volume_pixels: None,
            mask_pixels: None,
            mask: None,
            require_verified_mask: false,
            flux: None,
            require_pinned_flux: false,
            controls: false,
            #[cfg(feature = "host")]
            captures: 0,
        }
    }

    /// Set the structured cell ceiling, capped at [`MAX_LATTICE_CELLS`].
    /// Zero rejects every lattice. Explicit meshes have independent limits.
    #[must_use]
    pub fn max_cells(mut self, cells: usize) -> Self {
        self.max_cells = cells.min(MAX_LATTICE_CELLS);
        self
    }

    /// Authorize validated renderer interactions. Opt-in per binding.
    #[must_use]
    pub fn allow_controls(mut self) -> Self {
        self.controls = true;
        self
    }

    /// Permit a bounded number of local frame captures. Export still requires
    /// independent egress policy.
    #[cfg(feature = "host")]
    #[must_use]
    pub fn allow_capture(mut self, frames: u16) -> Self {
        self.captures = frames;
        self
    }

    /// Negotiate additional presets before binding the component.
    #[must_use]
    pub fn extensions(mut self, extensions: Extensions) -> Self {
        self.extensions = extensions;
        self
    }

    /// Grant at most this many rays per volume layer. Zero disables volumes.
    /// Each layer charges the full pixel count times its steps to `max_items`.
    /// Count all views and samples, including supersampling.
    #[must_use]
    pub fn allow_volume(mut self, pixels: u32) -> Self {
        self.volume_pixels = NonZeroU32::new(pixels);
        self
    }

    /// Grant a framebuffer area per mask layer. Zero disables masks.
    /// Charge one item per uploaded temporal texel plus the full pixel grant.
    ///
    /// Mask verification is opt-in via [`Self::verify_mask`] and
    /// [`Self::require_verified_mask`]; hosts admitting untrusted frames should
    /// enable both so unverified masks fail closed.
    #[must_use]
    pub fn allow_shader_mask(mut self, pixels: u32) -> Self {
        self.mask_pixels = NonZeroU32::new(pixels);
        self
    }

    /// Consult independent host evidence for each normal or planar flux.
    /// Match the mesh, channel and samples against the trusted run. Return
    /// [`FluxProvenance::Reconstructed`] when evidence is absent.
    #[must_use]
    pub fn verify_flux(
        mut self,
        check: impl Fn(&SceneFrame, u8) -> FluxProvenance + Send + Sync + 'static,
    ) -> Self {
        self.flux = Some(Box::new(check));
        self
    }

    /// Require independent pins for every normal and planar flux channel,
    /// including channels that no current layer draws.
    #[must_use]
    pub fn require_pinned_flux(mut self, required: bool) -> Self {
        self.require_pinned_flux = required;
        self
    }

    /// Verify each mask against trusted evidence. The index addresses the
    /// complete layer table. A negative answer always refuses the frame.
    #[must_use]
    pub fn verify_mask(
        mut self,
        check: impl Fn(&SceneFrame, u8, &ShaderMask) -> bool + Send + Sync + 'static,
    ) -> Self {
        self.mask = Some(Box::new(check));
        self
    }

    /// Require at least one mask and positive evidence for every mask,
    /// including hidden layers and shared overlays. Defaults to `false` to keep
    /// trusted self-contained callers non-breaking; untrusted hosts should set
    /// this to `true` alongside [`Self::verify_mask`].
    #[must_use]
    pub fn require_verified_mask(mut self, required: bool) -> Self {
        self.require_verified_mask = required;
        self
    }

    /// Check each exact measurement against independent evidence for this
    /// frame. Values and labels supplied by the publisher are untrusted.
    #[must_use]
    pub fn verify_telemetry(
        mut self,
        check: impl Fn(&SceneFrame, &Telemetry) -> bool + Send + Sync + 'static,
    ) -> Self {
        self.telemetry = Some(Box::new(check));
        self
    }
}

/// One immutable frame. Debug output contains only resource totals.
#[derive(PartialEq)]
pub struct ViewportScene {
    frame: SceneFrame,
    bytes: u64,
    items: u64,
    volume_pixels: Option<NonZeroU32>,
    mask_pixels: Option<NonZeroU32>,
    pins: [FluxProvenance; MAX_CHANNELS],
}

impl fmt::Debug for ViewportScene {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ViewportScene")
            .field("bytes", &self.bytes)
            .field("items", &self.items)
            .finish_non_exhaustive()
    }
}

impl ViewportScene {
    /// Check descriptor counts and bytes before touching sample arrays or
    /// allocating topology scratch. No partially validated frame escapes.
    pub fn decode(frame: SceneFrame, policy: &ViewportPolicy) -> Result<Self, SceneError> {
        let no_fields = matches!(frame.mesh, MeshSource::Screen | MeshSource::Mesh(_));
        if frame.channels.is_empty() != no_fields || frame.channels.len() > MAX_CHANNELS {
            return Err(SceneError::Channels);
        }
        if frame.telemetry.len() > MAX_TELEMETRY {
            return Err(SceneError::Telemetry);
        }
        if frame.layers.len() > MAX_LAYERS
            || (frame.layers.is_empty() && frame.telemetry.is_empty())
        {
            return Err(SceneError::Layers);
        }
        if !policy.controls && !frame.controls.is_empty() {
            return Err(SceneError::Unsupported);
        }
        if frame.controls.len() > MAX_CONTROLS {
            return Err(SceneError::Control);
        }
        let bytes = charge(&frame, policy.max_bytes)?;
        frame.spatial.validate()?;
        frame.layout.validate(&frame)?;
        preflight_work(&frame, policy)?;
        let shape = mesh::validate(&frame.mesh, policy.max_cells)?;
        fields::validate(&frame, &shape, policy.extensions)?;
        let mut items = scene_budget::charge(0, frame.telemetry.len() as u64, 1, policy.max_items)
            .ok_or(SceneError::Work)?;
        let mut volume_pixels = None;
        let mut mask_pixels = None;
        for (index, layer) in frame.layers.iter().enumerate() {
            let scope = frame.layout.scope(index, layer)?;
            let cost = fields::cost(&frame, &shape, layer, scope, policy)?;
            if matches!(layer, RenderLayer::Volume { .. }) {
                volume_pixels = policy.volume_pixels;
            }
            if matches!(layer, RenderLayer::ShaderMask(_)) {
                mask_pixels = policy.mask_pixels;
            }
            items =
                scene_budget::charge(items, cost, 1, policy.max_items).ok_or(SceneError::Work)?;
        }
        // Check the aggregate point allowance before traversing any series.
        for layer in &frame.layers {
            if let RenderLayer::Series1D(series) = layer {
                series.validate()?;
            }
        }
        interaction::validate(&frame)?;
        if policy.require_verified_mask && (mask_pixels.is_none() || policy.mask.is_none()) {
            return Err(SceneError::Provenance);
        }
        if let Some(verify) = &policy.mask {
            for (index, layer) in frame.layers.iter().enumerate() {
                if let RenderLayer::ShaderMask(mask) = layer
                    && !verify(&frame, index as u8, mask)
                {
                    return Err(SceneError::Provenance);
                }
            }
        }
        for entry in &frame.telemetry {
            let verify = policy.telemetry.as_ref().ok_or(SceneError::Provenance)?;
            if !verify(&frame, entry) {
                return Err(SceneError::Provenance);
            }
        }
        let mut pins = [FluxProvenance::Reconstructed; MAX_CHANNELS];
        for (index, channel) in frame.channels.iter().enumerate() {
            if !channel.flux() {
                continue;
            }
            let evidence = policy
                .flux
                .as_ref()
                .map_or(FluxProvenance::Reconstructed, |verify| {
                    verify(&frame, index as u8)
                });
            match evidence {
                FluxProvenance::Reconstructed if !policy.require_pinned_flux => {}
                FluxProvenance::PinConstrained { max_error_si }
                    if channel.admits_error(max_error_si) =>
                {
                    pins[index] = evidence;
                }
                _ => return Err(SceneError::Provenance),
            }
        }
        Ok(Self {
            frame,
            bytes,
            items,
            volume_pixels,
            mask_pixels,
            pins,
        })
    }

    /// The admitted geometry, fields and layers in publisher order.
    pub fn frame(&self) -> &SceneFrame {
        &self.frame
    }

    /// Admitted ray count per layer, or `None` without volume layers.
    /// Larger targets require fresh admission before rendering.
    pub fn volume_pixels(&self) -> Option<u32> {
        self.volume_pixels.map(NonZeroU32::get)
    }

    /// Maximum framebuffer area per mask. A larger target needs new admission.
    pub fn shader_mask_pixels(&self) -> Option<u32> {
        self.mask_pixels.map(NonZeroU32::get)
    }

    /// Evidence for a ribbon's source channel, or `None` for non-flux fields
    /// and invalid indices. This is captured once at admission.
    pub fn flux_provenance(&self, channel: u8) -> Option<FluxProvenance> {
        let index = usize::from(channel);
        self.frame
            .channels
            .get(index)?
            .flux()
            .then_some(self.pins[index])
    }

    /// All display strings for a host's separate content inspection.
    pub fn labels(&self) -> impl Iterator<Item = &str> {
        self.frame
            .layout
            .lanes()
            .iter()
            .map(Lane::title)
            .chain(
                self.frame
                    .channels
                    .iter()
                    .flat_map(|c| [c.name.as_ref(), c.unit.as_ref()]),
            )
            .chain(
                self.frame
                    .telemetry
                    .iter()
                    .flat_map(|t| [t.name.as_ref(), t.unit.as_ref()]),
            )
            .chain(
                self.frame
                    .layers
                    .iter()
                    .filter_map(|layer| match layer {
                        RenderLayer::Series1D(series) => Some(series.labels()),
                        _ => None,
                    })
                    .flatten(),
            )
            .chain(self.frame.controls.iter().flat_map(ViewportControl::labels))
    }

    /// Logical payload charge, including descriptors, array contents, and
    /// bounded incidence scratch for explicit simplicial meshes.
    pub fn payload_bytes(&self) -> u64 {
        self.bytes
    }

    /// Layer work bounds plus one item per measurement, including frames
    /// whose only content is telemetry.
    pub fn display_items(&self) -> u64 {
        self.items
    }
}

fn preflight_work(frame: &SceneFrame, policy: &ViewportPolicy) -> Result<(), SceneError> {
    let cells = match &frame.mesh {
        MeshSource::Screen => 0,
        MeshSource::Cubical(g) => lattice_cells(&g.extents, &g.spacing, policy.max_cells)?,
        MeshSource::Sheet(g) => lattice_cells(&g.extents, &g.spacing, policy.max_cells)?,
        MeshSource::Mesh(mesh) => {
            let v = mesh.positions.len();
            let count = match &mesh.indices {
                Some(Indices::U16(ids)) => ids.len(),
                Some(Indices::U32(ids)) => ids.len(),
                None => v,
            };
            let w = match mesh.primitive_topology {
                PrimitiveTopology::PointList => 1,
                PrimitiveTopology::LineList => 2,
                PrimitiveTopology::TriangleList => 3,
            };
            if !(1..=MAX_VERTICES).contains(&v)
                || count == 0
                || count > MAX_EXPLICIT_SIMPLICES * w
                || !count.is_multiple_of(w)
            {
                return Err(SceneError::MeshLimit);
            }
            count / w
        }
        MeshSource::Simplicial(mesh) => {
            let v = mesh.vertices.len();
            let cells = match &mesh.elements {
                Simplices::Triangles(t) => t.len(),
                Simplices::Tetrahedra(t) => t.len(),
            };
            if !(1..=MAX_VERTICES).contains(&v) || !(1..=MAX_EXPLICIT_SIMPLICES).contains(&cells) {
                return Err(SceneError::MeshLimit);
            }
            cells
        }
    };
    let mut items = scene_budget::charge(0, frame.telemetry.len() as u64, 1, policy.max_items)
        .ok_or(SceneError::Work)?;
    for layer in &frame.layers {
        let lower = preflight_layer_work(frame, cells, layer, policy);
        items = scene_budget::charge(items, lower, 1, policy.max_items).ok_or(SceneError::Work)?;
    }
    Ok(())
}

/// Pure descriptor-only work lower bound evaluated before `mesh::validate` allocates
/// simplicial incidence scratch or `fields::validate` traverses dense sample buffers.
/// Shares `fields::{plane_size, dual_intervals, slice_axes}` with `fields::cost`,
/// never compares unvalidated strings, and preserves compatibility error precedence.
fn preflight_layer_work(
    frame: &SceneFrame,
    cells: usize,
    layer: &RenderLayer,
    policy: &ViewportPolicy,
) -> u64 {
    use RenderLayer::*;
    let plane_dims = |slice: FieldSlice| -> Option<[u64; 2]> {
        let site = frame.channels.get(usize::from(slice.channel))?.site;
        fields::plane_size(&frame.mesh, slice, site).ok()
    };
    match *layer {
        Mesh => {
            if matches!(frame.mesh, MeshSource::Mesh(_)) {
                cells as u64
            } else {
                0
            }
        }
        DivergingSlice(slice) => plane_dims(slice).map_or(0, |[u, v]| u.saturating_mul(v)),
        Isolines { slice, ref levels } => {
            if !policy.extensions.isolines {
                return 0;
            }
            let Some(site) = frame
                .channels
                .get(usize::from(slice.channel))
                .map(|c| c.site)
            else {
                return 0;
            };
            let Ok([u, v]) = fields::plane_size(&frame.mesh, slice, site) else {
                return 0;
            };
            let [x, y] = match (&frame.mesh, site) {
                (MeshSource::Sheet(grid), FieldSite::Cell) => fields::dual_intervals(grid),
                (MeshSource::Cubical(grid), FieldSite::Cell) => {
                    fields::slice_axes(slice.axis, fields::dual_intervals(grid)).1
                }
                _ => [u.saturating_sub(1), v.saturating_sub(1)],
            };
            2u64.saturating_mul(x)
                .saturating_mul(y)
                .saturating_mul(levels.len() as u64)
        }
        WhitneyLic { slice, steps } => plane_dims(slice).map_or(0, |[u, v]| {
            u.saturating_mul(v).saturating_mul(u64::from(steps))
        }),
        MarchingTetrahedra { channel, .. } => {
            if let MeshSource::Simplicial(mesh) = &frame.mesh
                && matches!(mesh.elements, Simplices::Tetrahedra(_))
            {
                return 2u64.saturating_mul(cells as u64);
            }
            let site = frame.channels.get(usize::from(channel)).map(|c| c.site);
            let tets = match (&frame.mesh, site) {
                (MeshSource::Cubical(_), Some(FieldSite::Vertex)) => {
                    6u64.saturating_mul(cells as u64)
                }
                (MeshSource::Cubical(grid), Some(FieldSite::Cell))
                    if policy.extensions.cell_shells =>
                {
                    let [x, y, z] = fields::dual_intervals(grid);
                    6u64.saturating_mul(x).saturating_mul(y).saturating_mul(z)
                }
                _ => 0,
            };
            2u64.saturating_mul(tets)
        }
        Volume { steps, .. } => policy.volume_pixels.map_or(0, |pixels| {
            u64::from(pixels.get()).saturating_mul(u64::from(steps))
        }),
        FieldlineRibbons { seeds, steps, .. } => u64::from(seeds).saturating_mul(u64::from(steps)),
        DualCompare { left, .. } => frame
            .channels
            .get(usize::from(left))
            .map_or(0, |ch| 2u64.saturating_mul(ch.samples.len() as u64)),
        Series1D(ref series) => series.points() as u64,
        ShaderMask(ref mask) => policy.mask_pixels.map_or(0, |pixels| {
            mask.texels().saturating_add(u64::from(pixels.get()))
        }),
    }
}

fn lattice_cells<const D: usize>(
    extents: &[u32; D],
    spacing: &[f32; D],
    max_cells: usize,
) -> Result<usize, SceneError> {
    let mut cells = 1usize;
    for (&count, &step) in extents.iter().zip(spacing.iter()) {
        if count == 0 || step <= 0.0 || !(step * count as f32).is_finite() {
            return Err(SceneError::Axis);
        }
        cells = cells
            .checked_mul(count as usize)
            .filter(|&n| n <= max_cells)
            .ok_or(SceneError::MeshLimit)?;
    }
    Ok(cells)
}

fn charge(frame: &SceneFrame, limit: u32) -> Result<u64, SceneError> {
    // Baseline widths plus binary64 SI scales and the optional lane descriptor.
    let mut bytes = 72u64;
    let mut add = |count: usize, width: u64| {
        bytes = scene_budget::charge(bytes, count as u64, width, u64::from(limit))
            .ok_or(SceneError::Bytes)?;
        Ok(())
    };
    // Transform, visibility and option tags, then any camera and clear color.
    add(1, 44)?;
    if let Some(camera) = frame.spatial.camera {
        // Transform, projection tag and the selected lens parameters.
        add(
            1,
            match camera.projection {
                Projection::Perspective(_) => 60,
                Projection::Orthographic(_) => 64,
            },
        )?;
    }
    add(usize::from(frame.spatial.clear_color.is_some()), 20)?;
    add(frame.channels.len(), 16 + 8 + 1)?;
    // Two label lengths, optional lane tag and the exact scalar.
    for entry in &frame.telemetry {
        add(1, 3 + u64::from(entry.lane.is_some()) + entry.value_bytes())?;
        add(entry.name.len(), 1)?;
        add(entry.unit.len(), 1)?;
    }
    add(frame.layers.len(), 12)?;
    for layer in &frame.layers {
        match layer {
            RenderLayer::Series1D(series) => series.charge(&mut add)?,
            RenderLayer::Isolines { levels, .. } => add(levels.len(), 4)?,
            RenderLayer::ShaderMask(mask) => {
                add(1, mask.descriptor_bytes())?;
                add(mask.bytes().len(), 1)?;
            }
            _ => {}
        }
    }
    add(frame.controls.len(), 20)?;
    for control in &frame.controls {
        for text in control.labels() {
            add(text.len(), 1)?;
        }
        if matches!(control, ViewportControl::Parameter { .. }) {
            // Three binary64 quantities replace the baseline binary32 values.
            add(3, 4)?;
        }
        if let ViewportControl::Timeline {
            saved_times,
            time_base,
            ..
        } = control
        {
            add(saved_times.len(), 8)?;
            if let Some(clock) = time_base {
                add(1, clock.bytes())?;
            }
        }
    }
    // Local channel and layer counts plus the title length.
    add(frame.layout.lanes().len(), 4)?;
    for lane in frame.layout.lanes() {
        add(lane.title().len(), 1)?;
    }
    for field in &frame.channels {
        add(field.name.len(), 1)?;
        add(field.unit.len(), 1)?;
        add(field.samples.len(), 4)?;
    }
    match &frame.mesh {
        MeshSource::Screen => {}
        MeshSource::Mesh(mesh) => mesh.charge(&mut add)?,
        MeshSource::Cubical(grid) => {
            add(grid.boundary.len(), 1)?;
            if let Some(mask) = &grid.mask {
                add(mask.len(), 1)?;
            }
        }
        MeshSource::Sheet(grid) => {
            add(grid.boundary.len(), 1)?;
            if let Some(mask) = &grid.mask {
                add(mask.len(), 1)?;
            }
        }
        MeshSource::Simplicial(mesh) => {
            let v = mesh.vertices.len();
            add(v, 12)?;
            let (elems, width, scratch_per_elem) = match &mesh.elements {
                Simplices::Triangles(items) => (items.len(), 12u64, 48u64),
                Simplices::Tetrahedra(items) => (items.len(), 16u64, 112u64),
            };
            add(elems, width)?;
            if !(1..=MAX_VERTICES).contains(&v) || !(1..=MAX_EXPLICIT_SIMPLICES).contains(&elems) {
                return Err(SceneError::MeshLimit);
            }
            // Account for peak transient vertex/incidence scratch allocated by mesh::validate.
            let vertex_scratch = (v as u64).saturating_mul(12);
            let elem_scratch = (elems as u64).saturating_mul(scratch_per_elem);
            add(1, vertex_scratch.max(elem_scratch))?;
        }
    }
    Ok(bytes)
}

fn storage<T>(count: usize) -> Result<Vec<T>, SceneError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| SceneError::Storage)?;
    Ok(values)
}

/// Redacted reason for refusing an entire scientific view.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SceneError {
    /// The bounded topology or scene storage could not be reserved.
    Storage,
    /// Byte ceiling exceeded.
    Bytes,
    /// Display work ceiling exceeded.
    Work,
    /// Invalid recording period, extent or held tail.
    Time,
    /// Invalid pose, lens or color.
    Spatial,
    /// Mesh complexity exceeds the profile.
    MeshLimit,
    /// Empty axis or invalid physical extent.
    Axis,
    /// Invalid occupancy mask.
    Mask,
    /// Invalid temporal mask shape, channel order or byte count.
    Atlas,
    /// Missing, duplicate or non-finite vertices.
    Vertices,
    /// Invalid vertex attribute cardinality or value.
    Attribute,
    /// A control or its requested value is invalid.
    Control,
    /// Invalid vertex index.
    Index,
    /// Repeated, degenerate, indeterminate or inverted element.
    Simplex,
    /// Incompatible winding or too many incident elements.
    Incidence,
    /// Too many measurements or an invalid lane assignment.
    Telemetry,
    /// Invalid channel count.
    Channels,
    /// Invalid or duplicate label.
    Labels,
    /// Unsupported field kind at this sampling site.
    Layout,
    /// Non-finite or out-of-range samples, range or zero marker.
    Domain,
    /// Wrong number of dense samples.
    Samples,
    /// Invalid layer count.
    Layers,
    /// Incompatible channel, geometry or parameters.
    Layer,
    /// Unsupported framing or a missing host grant for an extension.
    Unsupported,
    /// Missing or rejected host evidence.
    Provenance,
}

impl fmt::Display for SceneError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "viewport refused ({self:?})")
    }
}

impl core::error::Error for SceneError {}
