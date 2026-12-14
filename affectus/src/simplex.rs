use core::fmt;

/// A refused simplex map.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimplexError {
    /// Δ contains no empty ordinal.
    EmptyOrdinal,
    /// A vertex image or generator index is outside its ordinal.
    OutOfBounds,
    /// Images decrease, so the map does not preserve order.
    NotMonotone,
    /// A coface or codegeneracy was requested at incompatible sizes.
    WrongShape,
}

impl fmt::Display for SimplexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::EmptyOrdinal => "simplex ordinals must be nonempty",
            Self::OutOfBounds => "simplex vertex index is out of bounds",
            Self::NotMonotone => "simplex map must preserve vertex order",
            Self::WrongShape => "simplex generator has incompatible ordinal sizes",
        })
    }
}

impl core::error::Error for SimplexError {}

/// A checked monotone map from `SOURCE` vertices to `TARGET` vertices.
///
/// The private array owns every image. There are no unchecked constructors or
/// mutable views. Zero vertices are refused, including for an identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SimplexMap<const SOURCE: usize, const TARGET: usize> {
    images: [usize; SOURCE],
}

impl<const SOURCE: usize, const TARGET: usize> SimplexMap<SOURCE, TARGET> {
    /// Validate nonempty ordinals, bounds, and monotonicity.
    pub fn new(images: [usize; SOURCE]) -> Result<Self, SimplexError> {
        if SOURCE == 0 || TARGET == 0 {
            return Err(SimplexError::EmptyOrdinal);
        }
        // Bounds precede order checks, including on multiply-invalid inputs.
        Self::validate_bounds(&images)?;
        Self::validate_order(&images)?;
        Ok(Self { images })
    }

    fn validate_bounds(images: &[usize; SOURCE]) -> Result<(), SimplexError> {
        let mut position = 0;
        while position < SOURCE {
            if images[position] >= TARGET {
                return Err(SimplexError::OutOfBounds);
            }
            position += 1;
        }
        Ok(())
    }

    fn validate_order(images: &[usize; SOURCE]) -> Result<(), SimplexError> {
        let mut position = 1;
        while position < SOURCE {
            if images[position - 1] > images[position] {
                return Err(SimplexError::NotMonotone);
            }
            position += 1;
        }
        Ok(())
    }

    /// The injection omitting vertex `skip`; requires `TARGET = SOURCE + 1`.
    pub fn coface(skip: usize) -> Result<Self, SimplexError> {
        if SOURCE.checked_add(1) != Some(TARGET) {
            return Err(SimplexError::WrongShape);
        }
        if skip >= TARGET {
            return Err(SimplexError::OutOfBounds);
        }
        Self::new(core::array::from_fn(|index| {
            index + usize::from(index >= skip)
        }))
    }

    /// Collapse adjacent vertices `repeat` and `repeat + 1` to `repeat`.
    /// Requires `SOURCE = TARGET + 1` and `repeat < TARGET`.
    pub fn codegeneracy(repeat: usize) -> Result<Self, SimplexError> {
        if TARGET.checked_add(1) != Some(SOURCE) {
            return Err(SimplexError::WrongShape);
        }
        if repeat >= TARGET {
            return Err(SimplexError::OutOfBounds);
        }
        Self::new(core::array::from_fn(|index| {
            index - usize::from(index > repeat)
        }))
    }

    /// Read the declaration-ordered vertex images.
    pub const fn images(&self) -> &[usize; SOURCE] {
        &self.images
    }

    /// Forward composition: `self.then(next)` is `next ∘ self`.
    pub fn then<const END: usize>(self, next: SimplexMap<TARGET, END>) -> SimplexMap<SOURCE, END> {
        SimplexMap {
            images: self.images.map(|image| next.images[image]),
        }
    }
}

impl<const VERTICES: usize> SimplexMap<VERTICES, VERTICES> {
    /// The identity on a nonempty ordinal.
    pub fn identity() -> Result<Self, SimplexError> {
        Self::new(core::array::from_fn(|index| index))
    }
}
