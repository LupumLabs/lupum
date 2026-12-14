use core::fmt;

/// An endpoint or variable in a Cartesian cube substitution.
///
/// This signature includes weakening, exchange, and contraction. It contains
/// neither interval reversal nor connections (`min`/`max`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coordinate {
    /// An interval endpoint.
    Endpoint(bool),
    /// A source coordinate, checked by [`CubeMap::new`].
    Axis(usize),
}

/// A cube substitution referred to a missing source axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubeError;

impl fmt::Display for CubeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("cube substitution axis is out of bounds")
    }
}

impl core::error::Error for CubeError {}

/// A substitution `I^SOURCE → I^TARGET`, storing one term per target axis.
///
/// Zero-dimensional cubes are admitted. Repeated source axes express a
/// diagonal; unused source axes express weakening. [`Self::apply`] evaluates
/// only on Boolean vertices, not on Agda's path interval or arbitrary values.
/// `affectio` declares a `CubeMap` as the only substitution along which a
/// computation over Boolean vertices is reindexed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubeMap<const SOURCE: usize, const TARGET: usize> {
    coordinates: [Coordinate; TARGET],
}

impl<const SOURCE: usize, const TARGET: usize> CubeMap<SOURCE, TARGET> {
    /// Check that all variable occurrences name source axes.
    pub fn new(coordinates: [Coordinate; TARGET]) -> Result<Self, CubeError> {
        let mut index = 0;
        while index < TARGET {
            let term = coordinates[index];
            if matches!(term, Coordinate::Axis(axis) if axis >= SOURCE) {
                return Err(CubeError);
            }
            index += 1;
        }
        Ok(Self { coordinates })
    }

    /// Read the substitution syntax in target-axis order.
    pub const fn coordinates(&self) -> &[Coordinate; TARGET] {
        &self.coordinates
    }

    /// Evaluate the substitution at a Boolean vertex.
    pub fn apply(&self, source: [bool; SOURCE]) -> [bool; TARGET] {
        let mut output = [false; TARGET];
        let mut index = 0;
        while index < TARGET {
            let term = self.coordinates[index];
            output[index] = match term {
                Coordinate::Endpoint(value) => value,
                Coordinate::Axis(axis) => source[axis],
            };
            index += 1;
        }
        output
    }

    /// Forward composition: `self.then(next)` is `next ∘ self`.
    pub fn then<const END: usize>(self, next: CubeMap<TARGET, END>) -> CubeMap<SOURCE, END> {
        let mut coordinates = [Coordinate::Endpoint(false); END];
        let mut index = 0;
        while index < END {
            let term = next.coordinates[index];
            coordinates[index] = match term {
                Coordinate::Endpoint(value) => Coordinate::Endpoint(value),
                Coordinate::Axis(axis) => self.coordinates[axis],
            };
            index += 1;
        }
        CubeMap { coordinates }
    }
}

impl<const DIMENSIONS: usize> CubeMap<DIMENSIONS, DIMENSIONS> {
    /// The identity substitution, including on the zero-dimensional cube.
    pub fn identity() -> Self {
        let mut coordinates = [Coordinate::Endpoint(false); DIMENSIONS];
        let mut index = 0;
        while index < DIMENSIONS {
            coordinates[index] = Coordinate::Axis(index);
            index += 1;
        }
        Self { coordinates }
    }
}
