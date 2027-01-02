// Adapted from the MIT OR Apache-2.0 marceline viewport, Will / LupumLabs, 584c89449.
use super::{
    CubicalLattice, MAX_EXPLICIT_SIMPLICES, MAX_VERTICES, MeshSource, SceneError, Simplices,
    SimplicialMesh, Vec3,
};
use alloc::vec::Vec;

pub(super) struct Shape {
    pub cells: usize,
    pub vertices: usize,
    pub edges: usize,
    pub faces: usize,
}

pub(super) fn validate(mesh: &MeshSource, max_cells: usize) -> Result<Shape, SceneError> {
    match mesh {
        MeshSource::Screen => Ok(Shape {
            cells: 0,
            vertices: 0,
            edges: 0,
            faces: 0,
        }),
        MeshSource::Mesh(geometry) => geometry.validate(),
        MeshSource::Cubical(grid) => lattice(grid, max_cells),
        MeshSource::Sheet(grid) => sheet(grid, max_cells),
        MeshSource::Simplicial(complex) => explicit(complex),
    }
}

fn counts<const D: usize>(
    grid: &CubicalLattice<D>,
    max_cells: usize,
) -> Result<(usize, usize), SceneError> {
    let mut cells = 1usize;
    for (count, step) in grid.extents.into_iter().zip(grid.spacing) {
        if count == 0 || step <= 0.0 || !(step * count as f32).is_finite() {
            return Err(SceneError::Axis);
        }
        cells = cells
            .checked_mul(count as usize)
            .filter(|&n| n <= max_cells)
            .ok_or(SceneError::MeshLimit)?;
    }
    if let Some(mask) = &grid.mask
        && (mask.len() != cells || mask.iter().any(|&flag| flag > 1))
    {
        return Err(SceneError::Mask);
    }
    // Each nonempty axis adds at most a factor of two. On a 3D grid
    // corners and each staggered orientation fit in 8 * MAX_LATTICE_CELLS.
    let vertices = grid.extents.into_iter().map(|n| n as usize + 1).product();
    Ok((cells, vertices))
}

fn sheet(grid: &CubicalLattice<2>, max_cells: usize) -> Result<Shape, SceneError> {
    let (cells, vertices) = counts(grid, max_cells)?;
    let [x, y] = grid.extents.map(|n| n as usize);
    Ok(Shape {
        cells,
        vertices,
        edges: x * (y + 1) + (x + 1) * y,
        faces: cells,
    })
}

fn lattice(grid: &CubicalLattice, max_cells: usize) -> Result<Shape, SceneError> {
    let (cells, vertices) = counts(grid, max_cells)?;
    let [x, y, z] = grid.extents.map(|n| n as usize);
    let [a, b, c] = [x + 1, y + 1, z + 1];
    Ok(Shape {
        cells,
        vertices,
        edges: x * b * c + a * y * c + a * b * z,
        faces: a * y * z + x * b * z + x * y * c,
    })
}

fn explicit(mesh: &SimplicialMesh) -> Result<Shape, SceneError> {
    let vertices = mesh.vertices.len();
    let cells = match &mesh.elements {
        Simplices::Triangles(items) => items.len(),
        Simplices::Tetrahedra(items) => items.len(),
    };
    if !(1..=MAX_VERTICES).contains(&vertices) || !(1..=MAX_EXPLICIT_SIMPLICES).contains(&cells) {
        return Err(SceneError::MeshLimit);
    }
    check_vertices(&mesh.vertices)?;
    let points = &mesh.vertices;
    let (edges, faces) = match &mesh.elements {
        Simplices::Triangles(items) => {
            let mut edges = super::storage(3 * cells)?;
            let mut triangles = super::storage(cells)?;
            for t in items.iter() {
                let [a, b, c] = *t;
                check_triangle(points, *t)?;
                triangles.push(sorted([a, b, c]));
                edges.extend([[a, b], [b, c], [c, a]].map(oriented));
            }
            if duplicates(&mut triangles) {
                return Err(SceneError::Simplex);
            }
            (incidences(edges)?, cells)
        }
        Simplices::Tetrahedra(items) => {
            let mut edges = super::storage(6 * cells)?;
            let mut faces = super::storage(4 * cells)?;
            for t in items.iter() {
                let [a, b, c, d] = *t;
                let ([p, q, r, s], odd) = geometry(points, [a, b, c, d])?;
                let (u, v, w) = (offset(p, q), offset(p, r), offset(p, s));
                let scale = norm(u).max(norm(v)).max(norm(w));
                let n = cross(u, v);
                let determinant = n[0] * w[0] + n[1] * w[1] + n[2] * w[2];
                let volume6 = if odd { -determinant } else { determinant };
                if volume6 <= TOLERANCE * scale * scale * scale {
                    return Err(SceneError::Simplex);
                }
                edges.extend([[a, b], [a, c], [a, d], [b, c], [b, d], [c, d]].map(sorted));
                // Alternating boundary signs are encoded by swapping two vertices.
                faces.extend([[b, c, d], [a, d, c], [a, b, d], [a, c, b]].map(oriented));
            }
            edges.sort_unstable();
            edges.dedup();
            (edges.len(), incidences(faces)?)
        }
    };
    Ok(Shape {
        cells,
        vertices,
        edges,
        faces,
    })
}

pub(super) fn check_triangle(points: &[Vec3], ids: [u32; 3]) -> Result<(), SceneError> {
    let ([p, q, r], _) = geometry(points, ids)?;
    let (u, v) = (offset(p, q), offset(p, r));
    let scale = norm(u).max(norm(v));
    if norm(cross(u, v)) <= TOLERANCE * scale * scale {
        return Err(SceneError::Simplex);
    }
    Ok(())
}

fn check_vertices(points: &[Vec3]) -> Result<(), SceneError> {
    let mut keys = super::storage(points.len())?;
    for point in points {
        let xyz = point.to_array();
        if !xyz.into_iter().all(f32::is_finite) {
            return Err(SceneError::Vertices);
        }
        // Signed zero denotes the same position.
        keys.push(xyz.map(|x| if x == 0.0 { 0 } else { x.to_bits() }));
    }
    if duplicates(&mut keys) {
        return Err(SceneError::Vertices);
    }
    Ok(())
}

fn duplicates<T: Ord>(items: &mut [T]) -> bool {
    items.sort_unstable();
    items.windows(2).any(|pair| pair[0] == pair[1])
}

fn sorted<const N: usize>(mut ids: [u32; N]) -> [u32; N] {
    ids.sort_unstable();
    ids
}

fn oriented<T: PartialOrd, const N: usize>(mut values: [T; N]) -> ([T; N], bool) {
    let mut odd = false;
    for i in 0..N {
        for j in i + 1..N {
            if values[i] > values[j] {
                values.swap(i, j);
                odd = !odd;
            }
        }
    }
    (values, odd)
}

// At most two parities exist. A third owner necessarily repeats a parity.
fn incidences<const N: usize>(mut facets: Vec<([u32; N], bool)>) -> Result<usize, SceneError> {
    if duplicates(&mut facets) {
        return Err(SceneError::Incidence);
    }
    facets.dedup_by_key(|(ids, _)| *ids);
    Ok(facets.len())
}

// Binary64 covers products of three finite binary32 differences. Refuse
// orientations within a conservative rounding margin of degeneracy.
const TOLERANCE: f64 = 32.0 * f64::EPSILON;

// Evaluate from the same finite coordinates in the same order even when
// the publisher renumbers the vertex table. Parity recovers its winding.
fn geometry<const N: usize>(
    points: &[Vec3],
    indices: [u32; N],
) -> Result<([[f64; 3]; N], bool), SceneError> {
    let mut coordinates = [[0.0; 3]; N];
    for (target, id) in coordinates.iter_mut().zip(indices) {
        let p = points.get(id as usize).ok_or(SceneError::Index)?;
        *target = p.to_array().map(f64::from);
    }
    Ok(oriented(coordinates))
}

fn offset(a: [f64; 3], b: [f64; 3]) -> [f64; 3] {
    core::array::from_fn(|i| b[i] - a[i])
}

fn norm([x, y, z]: [f64; 3]) -> f64 {
    x.abs().max(y.abs()).max(z.abs())
}

fn cross([a, b, c]: [f64; 3], [x, y, z]: [f64; 3]) -> [f64; 3] {
    [b * z - c * y, c * x - a * z, a * y - b * x]
}
