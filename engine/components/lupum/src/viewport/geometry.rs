//! Ordinary render meshes. Scientific incidence belongs to [`super::SimplicialMesh`].

use super::mesh::{Shape, check_triangle};
use super::{LinearRgba, MAX_EXPLICIT_SIMPLICES, MAX_VERTICES, SceneError, Vec2, Vec3};
use alloc::boxed::Box;

/// Independent primitives, without strips or restart indices.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum PrimitiveTopology {
    /// One vertex per point.
    PointList,
    /// Two vertices per segment.
    LineList,
    /// Three vertices per triangle.
    TriangleList,
}

/// Zero-based vertex references. The original width is retained for upload.
#[derive(PartialEq)]
#[non_exhaustive]
pub enum Indices {
    /// Narrow indices.
    U16(Box<[u16]>),
    /// Wide indices.
    U32(Box<[u32]>),
}

/// A typed set of vertex buffers. Each supplied attribute spans every position.
#[derive(PartialEq)]
pub struct Mesh {
    /// How positions or indices form primitives.
    pub primitive_topology: PrimitiveTopology,
    /// Vertex positions in metres.
    pub positions: Box<[Vec3]>,
    /// Optional unit normals.
    pub normals: Option<Box<[Vec3]>>,
    /// Optional texture coordinates.
    pub uv_0: Option<Box<[Vec2]>>,
    /// Optional normalized linear-light vertex colors.
    pub colors: Option<Box<[LinearRgba]>>,
    /// Omit to use consecutive positions.
    pub indices: Option<Indices>,
}

impl Mesh {
    /// Construct unindexed geometry with positions only.
    pub fn new(primitive_topology: PrimitiveTopology, positions: Box<[Vec3]>) -> Self {
        Self {
            primitive_topology,
            positions,
            normals: None,
            uv_0: None,
            colors: None,
            indices: None,
        }
    }

    pub(super) fn charge(
        &self,
        mut add: impl FnMut(usize, u64) -> Result<(), SceneError>,
    ) -> Result<(), SceneError> {
        add(1, 48)?;
        add(self.positions.len(), 12)?;
        if let Some(values) = &self.normals {
            add(values.len(), 12)?;
        }
        if let Some(values) = &self.uv_0 {
            add(values.len(), 8)?;
        }
        if let Some(values) = &self.colors {
            add(values.len(), 16)?;
        }
        match &self.indices {
            Some(Indices::U16(ids)) => add(ids.len(), 2),
            Some(Indices::U32(ids)) => add(ids.len(), 4),
            None => Ok(()),
        }
    }

    pub(super) fn validate(&self) -> Result<Shape, SceneError> {
        let vertices = self.positions.len();
        let count = match &self.indices {
            Some(Indices::U16(ids)) => ids.len(),
            Some(Indices::U32(ids)) => ids.len(),
            None => vertices,
        };
        let width = match self.primitive_topology {
            PrimitiveTopology::PointList => 1,
            PrimitiveTopology::LineList => 2,
            PrimitiveTopology::TriangleList => 3,
        };
        if !(1..=MAX_VERTICES).contains(&vertices)
            || count == 0
            || count > MAX_EXPLICIT_SIMPLICES * width
            || !count.is_multiple_of(width)
        {
            return Err(SceneError::MeshLimit);
        }
        if self
            .positions
            .iter()
            .any(|p| !p.to_array().into_iter().all(f32::is_finite))
        {
            return Err(SceneError::Vertices);
        }
        if let Some(values) = &self.normals
            && (values.len() != vertices
                || !values.iter().all(|p| {
                    let norm = p
                        .to_array()
                        .map(f64::from)
                        .iter()
                        .map(|v| v * v)
                        .sum::<f64>();
                    (norm - 1.0).abs() <= 1e-5
                }))
        {
            return Err(SceneError::Attribute);
        }
        if let Some(values) = &self.uv_0
            && (values.len() != vertices
                || values.iter().any(|p| !p.x.is_finite() || !p.y.is_finite()))
        {
            return Err(SceneError::Attribute);
        }
        if let Some(values) = &self.colors
            && (values.len() != vertices || !values.iter().all(|c| c.valid()))
        {
            return Err(SceneError::Attribute);
        }

        let index = |i| {
            let id = match &self.indices {
                Some(Indices::U16(ids)) => u32::from(ids[i]),
                Some(Indices::U32(ids)) => ids[i],
                None => i as u32,
            };
            ((id as usize) < vertices)
                .then_some(id)
                .ok_or(SceneError::Index)
        };
        for start in (0..count).step_by(width) {
            let a = index(start)?;
            match self.primitive_topology {
                PrimitiveTopology::PointList => {}
                PrimitiveTopology::LineList => {
                    if self.positions[a as usize] == self.positions[index(start + 1)? as usize] {
                        return Err(SceneError::Simplex);
                    }
                }
                PrimitiveTopology::TriangleList => {
                    check_triangle(&self.positions, [a, index(start + 1)?, index(start + 2)?])?
                }
            }
        }
        Ok(Shape {
            cells: count / width,
            vertices,
            edges: 0,
            faces: 0,
        })
    }
}
