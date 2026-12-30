//! Validated data for scientific views. Renderers, physical verification and
//! graphics resources stay with the host. Native and Wasm use the same checks.
//!
//! Adapted from the MIT OR Apache-2.0 marceline viewport, Will / LupumLabs,
//! revision `584c89449`. The charge models a packed frame. It is independent
//! of Rust layout and does not specify a transport encoding.
//!
//! Topology checks enforce local oriented incidence. They cannot certify a
//! global embedding, physical units or the truth of a published simulation.

mod fields;
mod geometry;
mod interaction;
mod mesh;
mod spatial;

use alloc::boxed::Box;
use core::{fmt, num::NonZeroU32};
pub use geometry::{Indices, Mesh, PrimitiveTopology};
pub use interaction::{Action, Interaction, MAX_SAVED_TIMES, ViewportControl};
pub use spatial::{
    Camera3d, Color, LinearRgba, OrthographicProjection, PerspectiveProjection, Projection, Quat,
    Spatial, Srgba, Transform, Vec2, Vec3, Visibility,
};

pub use fields::{
    CompareMode, FieldChannel, FieldKind, FieldSite, FieldSlice, RenderLayer, SliceAxis,
};

/// Maximum number of distinct points, including implicit lattice corners.
pub const MAX_VERTICES: usize = 524_288;
/// Maximum number of derived simplices, counting six tetrahedra per cube.
pub const MAX_SIMPLICES: usize = 2_097_152;
/// Smaller bound for meshes requiring explicit incidence scratch.
pub const MAX_EXPLICIT_SIMPLICES: usize = 65_536;
/// Maximum number of fields in one update.
pub const MAX_CHANNELS: usize = 16;
/// Maximum number of scientific layers in one update.
pub const MAX_LAYERS: usize = 16;
/// Maximum levels per isoline family.
pub const MAX_LEVELS: usize = 32;
/// Maximum ray-march iterations per pixel of one volume layer.
pub const MAX_VOLUME_STEPS: u16 = 512;

/// Dense data use x-fastest order, including masked cells. Staggered
/// edge and face data concatenate the x, y and z orientation blocks.
#[derive(PartialEq)]
pub struct CubicalLattice<const D: usize = 3> {
    /// Positive cell counts along each axis.
    pub extents: [u32; D],
    /// Positive physical cell dimensions in metres.
    pub spacing: [f32; D],
    /// Optional binary occupancy at every cell.
    pub mask: Option<Box<[u8]>>,
}

/// Oriented, zero-based indices into a vertex array.
#[derive(PartialEq)]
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
pub enum MeshSource {
    /// Ordinary display geometry with typed vertex attributes.
    Mesh(Mesh),
    /// Regular grid.
    Cubical(CubicalLattice),
    /// XY lattice with one vertex plane. Periodic seams are explicit.
    Sheet(CubicalLattice<2>),
    /// Oriented triangles or tetrahedra.
    Simplicial(SimplicialMesh),
}

/// Both lanes share the same geometry, orientation and camera.
#[derive(Default, PartialEq)]
pub enum Layout {
    /// One stack of layers.
    #[default]
    Overlay,
    /// Two aligned stacks in a shared frame.
    SideBySide {
        /// First layer of the right lane. Each lane needs at least one.
        split_at: u8,
        /// Display titles in left, right order.
        titles: [Box<str>; 2],
    },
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

type LedgerVerifier = dyn Fn(&FieldChannel) -> bool + Send + Sync;
type FluxVerifier = dyn Fn(&SceneFrame, u8) -> FluxProvenance + Send + Sync;

/// Renderer evidence for a signed flux channel and ribbons derived from it.
/// The bound is on the physical flux, not the positional error of a streamline.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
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
    max_items: u32,
    extensions: Extensions,
    ledger: Option<Box<LedgerVerifier>>,
    volume_pixels: Option<NonZeroU32>,
    flux: Option<Box<FluxVerifier>>,
    controls: bool,
    #[cfg(feature = "host")]
    pub(crate) captures: u16,
}

impl ViewportPolicy {
    /// Set the per-frame logical byte and display-work ceilings. A zero
    /// ceiling disables admission. Renderers must independently cap GPU work.
    pub fn new(max_bytes: u32, max_items: u32) -> Self {
        Self {
            max_bytes,
            max_items,
            extensions: Extensions::default(),
            ledger: None,
            volume_pixels: None,
            flux: None,
            controls: false,
            #[cfg(feature = "host")]
            captures: 0,
        }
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

    /// Supply a host check against independently verified ledger evidence.
    /// A component's own claim of provenance cannot grant a ledger.
    #[must_use]
    pub fn verify_ledger(
        mut self,
        check: impl Fn(&FieldChannel) -> bool + Send + Sync + 'static,
    ) -> Self {
        self.ledger = Some(Box::new(check));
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
    pins: Option<Box<[FluxProvenance; MAX_CHANNELS]>>,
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
        let ordinary = matches!(frame.mesh, MeshSource::Mesh(_));
        if frame.channels.is_empty() != ordinary || frame.channels.len() > MAX_CHANNELS {
            return Err(SceneError::Channels);
        }
        if !(1..=MAX_LAYERS).contains(&frame.layers.len()) {
            return Err(SceneError::Layers);
        }
        if !policy.controls && !frame.controls.is_empty() {
            return Err(SceneError::Unsupported);
        }
        if frame.controls.len() > crate::view::MAX_CONTROLS {
            return Err(SceneError::Control);
        }
        let bytes = charge(&frame, policy.max_bytes)?;
        frame.spatial.validate()?;
        if let Layout::SideBySide { split_at, titles } = &frame.layout {
            if !(1..frame.layers.len()).contains(&usize::from(*split_at)) {
                return Err(SceneError::Layers);
            }
            for title in titles {
                fields::label(title, 48)?;
            }
        }
        let shape = mesh::validate(&frame.mesh)?;
        fields::validate(&frame, &shape, policy.extensions)?;
        let mut items = 0u64;
        let mut volume_pixels = None;
        for layer in &frame.layers {
            let cost = fields::cost(&frame, &shape, layer, policy)?;
            if matches!(layer, RenderLayer::Volume { .. }) {
                volume_pixels = policy.volume_pixels;
            }
            items = items
                .checked_add(cost)
                .filter(|&n| n <= policy.max_items.into())
                .ok_or(SceneError::Work)?;
        }
        interaction::validate(&frame)?;
        for layer in &frame.layers {
            if let RenderLayer::TelemetryLedger(index) = *layer {
                let verify = policy.ledger.as_ref().ok_or(SceneError::Provenance)?;
                if !verify(&frame.channels[usize::from(index)]) {
                    return Err(SceneError::Provenance);
                }
            }
        }
        let mut pins = None;
        if let Some(verify) = &policy.flux {
            for (index, channel) in frame.channels.iter().enumerate() {
                if !channel.flux() {
                    continue;
                }
                let evidence = verify(&frame, index as u8);
                if let FluxProvenance::PinConstrained { max_error_si } = evidence {
                    if !channel.admits_error(max_error_si) {
                        return Err(SceneError::Provenance);
                    }
                    pins.get_or_insert_with(|| {
                        Box::new([FluxProvenance::Reconstructed; MAX_CHANNELS])
                    })[index] = evidence;
                }
            }
        }
        Ok(Self {
            frame,
            bytes,
            items,
            volume_pixels,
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

    /// Evidence for a ribbon's source channel, or `None` for non-flux fields
    /// and invalid indices. This is captured once at admission.
    pub fn flux_provenance(&self, channel: u8) -> Option<FluxProvenance> {
        let index = usize::from(channel);
        self.frame.channels.get(index)?.flux().then(|| {
            self.pins
                .as_ref()
                .map_or(FluxProvenance::Reconstructed, |pins| pins[index])
        })
    }

    /// All display strings for a host's separate content inspection.
    pub fn labels(&self) -> impl Iterator<Item = &str> {
        let titles = match &self.frame.layout {
            Layout::Overlay => &[][..],
            Layout::SideBySide { titles, .. } => titles.as_slice(),
        };
        titles
            .iter()
            .map(AsRef::as_ref)
            .chain(
                self.frame
                    .channels
                    .iter()
                    .flat_map(|c| [c.name.as_ref(), c.unit.as_ref()]),
            )
            .chain(
                self.frame
                    .controls
                    .iter()
                    .filter_map(ViewportControl::labels)
                    .flatten(),
            )
    }

    /// Logical payload charge, including descriptors and all array contents.
    pub fn payload_bytes(&self) -> u64 {
        self.bytes
    }

    /// Sum of layer work bounds, including integration steps and shell triangles.
    pub fn display_items(&self) -> u64 {
        self.items
    }
}

fn charge(frame: &SceneFrame, limit: u32) -> Result<u64, SceneError> {
    // Baseline widths plus binary64 SI scales and the optional lane descriptor.
    let mut bytes = 72u64;
    let mut add = |count: usize, width: u64| {
        bytes = (count as u64)
            .checked_mul(width)
            .and_then(|n| bytes.checked_add(n))
            .filter(|&n| n <= u64::from(limit))
            .ok_or(SceneError::Bytes)?;
        Ok(())
    };
    // Transform, visibility and option tags, then any camera and clear color.
    add(1, 44)?;
    add(usize::from(frame.spatial.camera.is_some()), 60)?;
    add(usize::from(frame.spatial.clear_color.is_some()), 20)?;
    add(frame.channels.len(), 16 + 8)?;
    add(frame.layers.len(), 12)?;
    for layer in &frame.layers {
        if let RenderLayer::Isolines { levels, .. } = layer {
            add(levels.len(), 4)?;
        }
    }
    add(frame.controls.len(), 20)?;
    for control in &frame.controls {
        if let Some([name, unit]) = control.labels() {
            add(name.len(), 1)?;
            add(unit.len(), 1)?;
        }
        if let ViewportControl::Timeline { saved_times, .. } = control {
            add(saved_times.len(), 8)?;
        }
    }
    if let Layout::SideBySide { titles, .. } = &frame.layout {
        add(1, 4)?;
        for title in titles {
            add(title.len(), 1)?;
        }
    }
    for field in &frame.channels {
        add(field.name.len(), 1)?;
        add(field.unit.len(), 1)?;
        add(field.samples.len(), 4)?;
    }
    match &frame.mesh {
        MeshSource::Mesh(mesh) => mesh.charge(&mut add)?,
        MeshSource::Cubical(grid) => {
            if let Some(mask) = &grid.mask {
                add(mask.len(), 1)?;
            }
        }
        MeshSource::Sheet(grid) => {
            if let Some(mask) = &grid.mask {
                add(mask.len(), 1)?;
            }
        }
        MeshSource::Simplicial(mesh) => {
            add(mesh.vertices.len(), 12)?;
            match &mesh.elements {
                Simplices::Triangles(items) => add(items.len(), 12)?,
                Simplices::Tetrahedra(items) => add(items.len(), 16)?,
            }
        }
    }
    Ok(bytes)
}

/// Redacted reason for refusing an entire scientific view.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum SceneError {
    /// Byte ceiling exceeded.
    Bytes,
    /// Display work ceiling exceeded.
    Work,
    /// Invalid pose, lens or color.
    Spatial,
    /// Mesh complexity exceeds the profile.
    MeshLimit,
    /// Empty axis or invalid physical extent.
    Axis,
    /// Invalid occupancy mask.
    Mask,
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
    /// The host did not grant a requested extension.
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
