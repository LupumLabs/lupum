//! Derive tightly packed GPU addressing from an admitted grid and channel.
//! Publishers select the order. They cannot supply offsets that alias data.

use super::{FieldKind, FieldSite, MeshSource, SceneError, SliceAxis, ViewportScene};
use crate::kernel::scene_budget;

/// Memory order within each dense block. Components at a site are interleaved.
/// Edges and faces on a volume use successive X, Y and Z orientation blocks.
/// Sheet edges use X then Y. The mesh mask has its own fixed X-fastest order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum FieldLayout {
    /// Explicit element order or one uniform value. Invalid for lattice fields.
    Linear,
    /// X varies first, then Y, then Z.
    XFastest,
    /// Z varies first, then Y, then X. Y varies first on a sheet.
    ZFastest,
}

impl FieldLayout {
    fn ordered(self, [x, y, z]: [u32; 3]) -> (u32, u32, u32) {
        match self {
            Self::ZFastest => (z, y, x),
            Self::XFastest | Self::Linear => (x, y, z),
        }
    }

    pub(super) fn validate(self, mesh: &MeshSource, site: FieldSite) -> Result<(), SceneError> {
        let linear = site == FieldSite::Uniform || matches!(mesh, MeshSource::Simplicial(_));
        if (self == Self::Linear) != linear {
            return Err(SceneError::Layout);
        }
        Ok(())
    }
}

/// One rectangular block in an admitted field. Offsets and strides are
/// measured in binary32 samples, including the width of interleaved vectors.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FieldBlock {
    offset: u32,
    extents: [u32; 3],
    strides: [u32; 3],
    layout: FieldLayout,
    components: u8,
    axis: Option<SliceAxis>,
}

impl FieldBlock {
    /// Offset of the first sample within the channel.
    pub fn offset(&self) -> u32 {
        self.offset
    }

    /// Logical dimensions in XYZ order, including any seam.
    pub fn extents(&self) -> [u32; 3] {
        self.extents
    }

    /// Steps along X, Y and Z, respectively.
    pub fn strides(&self) -> [u32; 3] {
        self.strides
    }

    /// Number of adjacent components at each site.
    pub fn components(&self) -> u8 {
        self.components
    }

    /// Edge direction or face normal. Cells and vertices have no orientation.
    pub fn axis(&self) -> Option<SliceAxis> {
        self.axis
    }

    /// Resolve a sample without wrapping a coordinate into an adjacent row.
    pub fn index(&self, xyz: [u32; 3], component: u8) -> Option<usize> {
        scene_budget::index(
            self.offset,
            self.layout.ordered(self.extents),
            self.layout.ordered(xyz),
            self.components,
            component,
        )
        .map(|index| index as usize)
    }
}

/// Lattice blocks in sample order, without an allocation or a data transpose.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldBlocks {
    /// Cell values, vertex values or a sheet's normal faces.
    Dense(FieldBlock),
    /// Sheet edges along X and Y.
    PlanarEdges([FieldBlock; 2]),
    /// Volume edges or faces along X, Y and Z.
    Staggered([FieldBlock; 3]),
}

impl FieldBlocks {
    /// All blocks in ascending offset order.
    pub fn as_slice(&self) -> &[FieldBlock] {
        match self {
            Self::Dense(block) => core::slice::from_ref(block),
            Self::PlanarEdges(blocks) => blocks,
            Self::Staggered(blocks) => blocks,
        }
    }
}

impl ViewportScene {
    /// Get upload strides for a lattice channel. Returns `None` for linear data
    /// and absent channels. Use each channel's own strides for aligned reads.
    pub fn field_blocks(&self, channel: u8) -> Option<FieldBlocks> {
        use FieldBlocks::{Dense, PlanarEdges, Staggered};
        use SliceAxis::{X, Y, Z};

        let field = self.frame.channels.get(usize::from(channel))?;
        let (cells, sheet) = match &self.frame.mesh {
            MeshSource::Cubical(grid) => (grid.extents, false),
            MeshSource::Sheet(grid) => ([grid.extents[0], grid.extents[1], 1], true),
            _ => return None,
        };
        let [x, y, z] = cells;
        let [a, b, c] = [x + 1, y + 1, if sheet { 1 } else { z + 1 }];
        let components = if field.kind == FieldKind::Vector3 {
            3
        } else {
            1
        };
        let width = u32::from(components);
        let mut offset = 0;
        let mut block = |extents, axis| {
            let (row, plane, end) =
                scene_budget::block(offset, field.layout.ordered(extents), components)?;
            let strides = match field.layout {
                FieldLayout::XFastest => [width, row, plane],
                FieldLayout::ZFastest => [plane, row, width],
                FieldLayout::Linear => return None,
            };
            let block = FieldBlock {
                offset,
                extents,
                strides,
                components,
                layout: field.layout,
                axis,
            };
            offset = end;
            Some(block)
        };
        Some(match field.site {
            FieldSite::Cell => Dense(block(cells, None)?),
            FieldSite::Vertex => Dense(block([a, b, c], None)?),
            FieldSite::Edge if sheet => {
                PlanarEdges([block([x, b, 1], Some(X))?, block([a, y, 1], Some(Y))?])
            }
            FieldSite::Edge => Staggered([
                block([x, b, c], Some(X))?,
                block([a, y, c], Some(Y))?,
                block([a, b, z], Some(Z))?,
            ]),
            FieldSite::Face if sheet => Dense(block(cells, Some(Z))?),
            FieldSite::Face => Staggered([
                block([a, y, z], Some(X))?,
                block([x, b, z], Some(Y))?,
                block([x, y, c], Some(Z))?,
            ]),
            FieldSite::Uniform => return None,
        })
    }
}
