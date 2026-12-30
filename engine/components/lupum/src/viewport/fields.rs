// Adapted from the MIT OR Apache-2.0 marceline viewport, Will / LupumLabs, 584c89449.
use super::{
    Extensions, MeshSource, SceneError, SceneFrame, Simplices, ViewportPolicy, mesh::Shape,
};
use alloc::boxed::Box;

/// Where a field is sampled on the shared mesh.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldSite {
    /// One sample per cell, including masked cells.
    Cell,
    /// One sample per vertex, including seam vertices.
    Vertex,
    /// One sample per oriented edge.
    Edge,
    /// One sample per oriented face.
    Face,
    /// One value for the frame.
    Uniform,
}

/// Per-site sample representation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldKind {
    /// One binary32 value.
    Scalar,
    /// Interleaved Cartesian triples at cells or vertices.
    Vector3,
    /// Signed circulation along each positive-axis or increasing-index edge.
    WhitneyOne,
    /// Signed flux along each positive-axis normal or oriented explicit face.
    WhitneyTwo,
    /// Signed x-edge then y-edge increments of Az on an XY sheet with +Z
    /// normal. Reconstruct the in-plane flux as (dAz/dy, -dAz/dx).
    PlanarFlux,
}

/// One dense channel. All channels refer to the same oriented geometry.
#[derive(PartialEq)]
pub struct FieldChannel {
    /// Distinct ASCII label, up to 48 bytes.
    pub name: Box<str>,
    /// SI unit label, up to 24 bytes. Use `1` for dimensionless data.
    pub unit: Box<str>,
    /// Multiply signed samples by this positive finite factor to obtain SI values.
    pub scale_to_si: f64,
    /// Component layout.
    pub kind: FieldKind,
    /// Mesh attachment.
    pub site: FieldSite,
    /// Inclusive range of stored values.
    pub range: [f32; 2],
    /// Request a distinguished zero contour within the range.
    pub exact_zero: bool,
    /// Dense data in geometry order.
    pub samples: Box<[f32]>,
}

/// Normal to an axis-aligned slice.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SliceAxis {
    /// YZ plane.
    X,
    /// XZ plane.
    Y,
    /// XY plane, including a planar sheet.
    Z,
}

/// One lattice plane in the channel's sampling coordinates.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FieldSlice {
    /// Zero-based channel number.
    pub channel: u8,
    /// Plane normal.
    pub axis: SliceAxis,
    /// Zero-based plane number. A sheet has one plane at z = 0.
    pub index: u32,
}

/// Operation on co-located fields with identical units and scales.
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(feature = "host", derive(serde::Serialize))]
pub enum CompareMode {
    /// Aligned left and right channels.
    SideBySide,
    /// Left minus right, retaining sign.
    SignedDifference,
}

/// Closed host rendering presets. Channels are zero-based indices.
#[derive(Clone, Debug, PartialEq)]
pub enum RenderLayer {
    /// Draw ordinary geometry with its vertex attributes.
    Mesh,
    /// Scalar heatmap.
    DivergingSlice(FieldSlice),
    /// Scalar contours on the specified plane.
    Isolines {
        /// Source plane.
        slice: FieldSlice,
        /// One to 32 levels in stored units, in declaration order.
        levels: Box<[f32]>,
    },
    /// Line integral convolution on a staggered channel.
    WhitneyLic {
        /// Source plane.
        slice: FieldSlice,
        /// Maximum integration steps per site.
        steps: u16,
    },
    /// Isosurface with optional scalar coloring on the same sites.
    MarchingTetrahedra {
        /// Scalar samples.
        channel: u8,
        /// Level in stored units.
        threshold: f32,
        /// Co-located color channel.
        color: Option<u8>,
    },
    /// Host-shaded ray march through a three-dimensional cell lattice.
    /// The host owns the optics, transfer curve and framebuffer dimensions.
    Volume {
        /// Nonnegative cell scalar.
        density: u8,
        /// Optional co-located scalar, which may be signed.
        tint: Option<u8>,
        /// Integration steps per pixel, up to [`super::MAX_VOLUME_STEPS`].
        steps: u16,
    },
    /// Bounded integration of a Whitney field.
    FieldlineRibbons {
        /// Staggered field.
        channel: u8,
        /// Maximum number of streamlines.
        seeds: u16,
        /// Maximum integration steps per seed.
        steps: u16,
    },
    /// Compare two compatible fields.
    DualCompare {
        /// First operand.
        left: u8,
        /// Second operand.
        right: u8,
        /// Presentation and subtraction order.
        mode: CompareMode,
    },
    /// A uniform scalar with independent host evidence.
    TelemetryLedger(u8),
}

pub(super) fn label(text: &str, max: usize) -> Result<(), SceneError> {
    if !(1..=max).contains(&text.len())
        || text.trim() != text
        || !text.bytes().all(|b| b.is_ascii_graphic() || b == b' ')
    {
        return Err(SceneError::Labels);
    }
    Ok(())
}

pub(super) fn validate(
    frame: &SceneFrame,
    shape: &Shape,
    extensions: Extensions,
) -> Result<(), SceneError> {
    let channels = &frame.channels;
    for (index, field) in channels.iter().enumerate() {
        label(&field.name, 48)?;
        label(&field.unit, 24)?;
        if channels[..index].iter().any(|c| c.name == field.name) {
            return Err(SceneError::Labels);
        }
        let sites = match field.site {
            FieldSite::Vertex => shape.vertices,
            FieldSite::Cell => shape.cells,
            FieldSite::Edge => shape.edges,
            FieldSite::Face => shape.faces,
            FieldSite::Uniform => 1,
        };
        let count = match (field.kind, field.site) {
            (FieldKind::PlanarFlux, FieldSite::Edge)
                if matches!(frame.mesh, MeshSource::Sheet(_)) =>
            {
                if !extensions.planar_flux {
                    return Err(SceneError::Unsupported);
                }
                sites
            }
            (FieldKind::Scalar, _)
            | (FieldKind::WhitneyOne, FieldSite::Edge)
            | (FieldKind::WhitneyTwo, FieldSite::Face) => sites,
            (FieldKind::Vector3, FieldSite::Cell | FieldSite::Vertex) => 3 * sites,
            _ => return Err(SceneError::Layout),
        };
        if count != field.samples.len() {
            return Err(SceneError::Samples);
        }
        let [low, high] = field.range;
        let domain = low..=high;
        if !finite_range(low, high, field.scale_to_si)
            || (low == high && field.site != FieldSite::Uniform)
            || (field.exact_zero && !domain.contains(&0.0))
            || !field.samples.iter().all(|v| domain.contains(v))
        {
            return Err(SceneError::Domain);
        }
    }
    Ok(())
}

// Check the stored binary32 span and both evaluation orders in SI. Rounding
// a subtraction to binary32 first can hide overflow after unit conversion.
fn finite_range(low: f32, high: f32, scale: f64) -> bool {
    low <= high
        && scale > 0.0
        && (f64::from(high - low) * scale).is_finite()
        && finite_scaled(f64::from(low), f64::from(high), scale)
}

fn finite_span(low: f64, high: f64) -> bool {
    low.is_finite() && high.is_finite() && (high - low).is_finite()
}

fn finite_scaled(low: f64, high: f64, scale: f64) -> bool {
    ((high - low) * scale).is_finite() && finite_span(low * scale, high * scale)
}

fn finite_difference(a: &FieldChannel, b: &FieldChannel) -> bool {
    let scale = a.scale_to_si;
    let [al, ah] = a.range.map(f64::from);
    let [bl, bh] = b.range.map(f64::from);
    finite_range(a.range[0] - b.range[1], a.range[1] - b.range[0], scale)
        && finite_scaled(al - bh, ah - bl, scale)
        && finite_span(al * scale - bh * scale, ah * scale - bl * scale)
}

impl FieldChannel {
    pub(super) fn flux(&self) -> bool {
        matches!(self.kind, FieldKind::WhitneyTwo | FieldKind::PlanarFlux)
    }

    pub(super) fn admits_error(&self, max_error_si: f64) -> bool {
        let [lo, hi] = self.range.map(|x| f64::from(x) * self.scale_to_si);
        max_error_si >= 0.0 && finite_span(lo - max_error_si, hi + max_error_si)
    }

    fn supports_integration(&self, mesh: &MeshSource) -> bool {
        match self.kind {
            FieldKind::WhitneyOne | FieldKind::PlanarFlux => true,
            // Face flux on a surface has no tangential direction.
            FieldKind::WhitneyTwo => {
                matches!(mesh, MeshSource::Cubical(_))
                    || matches!(mesh, MeshSource::Simplicial(m) if matches!(m.elements, Simplices::Tetrahedra(_)))
            }
            _ => false,
        }
    }

    fn scalar(&self) -> bool {
        self.kind == FieldKind::Scalar && matches!(self.site, FieldSite::Cell | FieldSite::Vertex)
    }

    pub(super) fn level(&self, threshold: f32) -> bool {
        self.scalar() && (self.range[0]..=self.range[1]).contains(&threshold)
    }
}

/// Bound the number of display elements before a renderer expands a layer.
pub(super) fn cost(
    frame: &SceneFrame,
    shape: &Shape,
    layer: &RenderLayer,
    policy: &ViewportPolicy,
) -> Result<u64, SceneError> {
    use RenderLayer::*;
    let extensions = policy.extensions;
    let get = |id: u8| frame.channels.get(usize::from(id)).ok_or(SceneError::Layer);
    let plane = |slice: FieldSlice| {
        let field = get(slice.channel)?;
        let dimensions = plane_size(&frame.mesh, slice, field.site)?;
        Ok::<_, SceneError>((field, dimensions))
    };
    match *layer {
        Mesh => {
            require(matches!(frame.mesh, MeshSource::Mesh(_)))?;
            Ok(shape.cells as u64)
        }
        DivergingSlice(slice) => {
            let (field, [u, v]) = plane(slice)?;
            require(field.scalar())?;
            Ok(u * v)
        }
        Isolines { slice, ref levels } => {
            if !extensions.isolines {
                return Err(SceneError::Unsupported);
            }
            let (field, [u, v]) = plane(slice)?;
            require(
                u > 1
                    && v > 1
                    && (1..=super::MAX_LEVELS).contains(&levels.len())
                    && levels.iter().all(|&level| field.level(level)),
            )?;
            Ok(2 * (u - 1) * (v - 1) * levels.len() as u64)
        }
        WhitneyLic { slice, steps } => {
            let (field, [u, v]) = plane(slice)?;
            require(field.supports_integration(&frame.mesh) && steps != 0)?;
            Ok(u * v * u64::from(steps))
        }
        MarchingTetrahedra {
            channel,
            threshold,
            color,
        } => {
            let field = get(channel)?;
            require(field.level(threshold))?;
            if let Some(index) = color {
                if !extensions.shell_color {
                    return Err(SceneError::Unsupported);
                }
                let color = get(index)?;
                require(color.scalar() && field.site == color.site)?;
            }
            let tets = match (&frame.mesh, field.site) {
                (MeshSource::Cubical(_), FieldSite::Vertex) => 6 * shape.cells as u64,
                (MeshSource::Cubical(grid), FieldSite::Cell) => {
                    if !extensions.cell_shells {
                        return Err(SceneError::Unsupported);
                    }
                    // Only interior dual cubes have all eight centers.
                    let [x, y, z] = grid.extents.map(|n| u64::from(n - 1));
                    require(x > 0 && y > 0 && z > 0)?;
                    6 * x * y * z
                }
                (MeshSource::Simplicial(mesh), FieldSite::Vertex)
                    if matches!(mesh.elements, Simplices::Tetrahedra(_)) =>
                {
                    shape.cells as u64
                }
                _ => return Err(SceneError::Layer),
            };
            Ok(2 * tets)
        }
        Volume {
            density,
            tint,
            steps,
        } => {
            let pixels = policy.volume_pixels.ok_or(SceneError::Unsupported)?;
            // Trilinear reconstruction needs a pair of centers on every axis.
            require(matches!(&frame.mesh, MeshSource::Cubical(grid)
                if grid.extents.iter().all(|&n| n >= 2)))?;
            let cell_scalar = |id| {
                let field = get(id)?;
                require(field.kind == FieldKind::Scalar && field.site == FieldSite::Cell)?;
                Ok::<_, SceneError>(field)
            };
            require((1..=super::MAX_VOLUME_STEPS).contains(&steps))?;
            require(cell_scalar(density)?.range[0] >= 0.0)?;
            if let Some(index) = tint {
                cell_scalar(index)?;
            }
            Ok(u64::from(pixels.get()) * u64::from(steps))
        }
        FieldlineRibbons {
            channel,
            seeds,
            steps,
        } => {
            require(get(channel)?.supports_integration(&frame.mesh) && steps > 0 && seeds > 0)?;
            Ok(u64::from(seeds) * u64::from(steps))
        }
        DualCompare { left, right, mode } => {
            let (a, b) = (get(left)?, get(right)?);
            require(left != right)?;
            compare(a, b, mode)?;
            Ok(2 * a.samples.len() as u64)
        }
        TelemetryLedger(index) => {
            require(get(index)?.site == FieldSite::Uniform)?;
            Ok(1)
        }
    }
}

pub(super) fn compare(
    a: &FieldChannel,
    b: &FieldChannel,
    mode: CompareMode,
) -> Result<(), SceneError> {
    require(
        a.unit == b.unit && a.scale_to_si == b.scale_to_si && a.kind == b.kind && a.site == b.site,
    )?;
    if mode == CompareMode::SignedDifference {
        require(finite_difference(a, b))?;
    }
    Ok(())
}

fn require(valid: bool) -> Result<(), SceneError> {
    valid.then_some(()).ok_or(SceneError::Layer)
}

// Staggered channels reconstruct at cell centers. Vertex slices include the far boundary.
pub(super) fn plane_size(
    mesh: &MeshSource,
    slice: FieldSlice,
    site: FieldSite,
) -> Result<[u64; 2], SceneError> {
    let extra = u64::from(site == FieldSite::Vertex);
    let (depth, size) = match mesh {
        MeshSource::Sheet(grid) => {
            require(slice.axis == SliceAxis::Z)?;
            (1, grid.extents.map(|n| u64::from(n) + extra))
        }
        MeshSource::Cubical(grid) => {
            let [x, y, z] = grid.extents.map(|n| u64::from(n) + extra);
            match slice.axis {
                SliceAxis::X => (x, [y, z]),
                SliceAxis::Y => (y, [x, z]),
                SliceAxis::Z => (z, [x, y]),
            }
        }
        MeshSource::Simplicial(_) | MeshSource::Mesh(_) => return Err(SceneError::Layer),
    };
    require(u64::from(slice.index) < depth)?;
    Ok(size)
}
