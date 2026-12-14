use core::{fmt, ptr};

use crate::{ImageError, MapError, Nerve, Path, PathError, Quiv, WordSubstitution};

/// A refused path-valued map construction or application.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PathMapError {
    /// An object image or exact-carrier check failed.
    Map(MapError),
    /// An image exceeded its selected storage.
    Image(ImageError),
    /// A generator image is not a path from its mapped source.
    ImagePath {
        /// Source generator slot.
        arrow: usize,
        /// Target-path admission refusal.
        source: PathError,
    },
    /// A generator image ends at the wrong mapped object.
    ImageTarget {
        /// Source generator slot.
        arrow: usize,
        /// Image of the source generator's target.
        expected: usize,
        /// Last object of the proposed image path.
        actual: usize,
    },
    /// The input word failed source-path admission.
    SourcePath(PathError),
    /// The substituted word exceeded output capacity or arithmetic bounds.
    Expansion(PathError),
    /// Target-path admission refused. Checked maps preserve incidence.
    TargetPath(PathError),
}
impl fmt::Display for PathMapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Map(error) => error.fmt(f),
            Self::Image(error) => error.fmt(f),
            Self::ImagePath { arrow, source } => write!(f, "generator {arrow} image: {source}"),
            Self::ImageTarget {
                arrow,
                expected,
                actual,
            } => write!(
                f,
                "generator {arrow} image ends at {actual}, expected {expected}"
            ),
            Self::SourcePath(error) => write!(f, "source path: {error}"),
            Self::Expansion(error) => write!(f, "word expansion: {error}"),
            Self::TargetPath(error) => write!(f, "target path: {error}"),
        }
    }
}
impl core::error::Error for PathMapError {}

/// A checked map from generators to finite target paths, including identities.
///
/// It extends to a functor between mathematical free categories. Stored path
/// application remains partial at the selected output capacity. Labels impose
/// no preservation policy. This adds no equations between source paths.
pub struct PathMap<
    'q,
    T,
    U,
    const V: usize,
    const A: usize,
    const W: usize,
    const B: usize,
    const IMAGE: usize,
> {
    source: &'q Quiv<T, V, A>,
    target: &'q Quiv<U, W, B>,
    vertices: [usize; V],
    substitution: WordSubstitution<A, IMAGE>,
}

impl<'q, T, U, const V: usize, const A: usize, const W: usize, const B: usize, const IMAGE: usize>
    PathMap<'q, T, U, V, A, W, B, IMAGE>
{
    /// Bind owned image words to exact carriers and check both endpoints.
    /// Object bounds precede generator checks; generators are checked in order.
    pub fn new(
        source: &'q Quiv<T, V, A>,
        target: &'q Quiv<U, W, B>,
        vertices: [usize; V],
        substitution: WordSubstitution<A, IMAGE>,
    ) -> Result<Self, PathMapError> {
        Self::validate_vertices(&vertices)?;
        Self::validate_images(source, target, &vertices, &substitution)?;
        Ok(Self {
            source,
            target,
            vertices,
            substitution,
        })
    }

    fn validate_vertices(vertices: &[usize; V]) -> Result<(), PathMapError> {
        for (vertex, &image) in vertices.iter().enumerate() {
            if image >= W {
                return Err(PathMapError::Map(MapError::VertexImageOutOfBounds {
                    vertex,
                    image,
                }));
            }
        }
        Ok(())
    }

    fn validate_images(
        source: &Quiv<T, V, A>,
        target: &Quiv<U, W, B>,
        vertices: &[usize; V],
        substitution: &WordSubstitution<A, IMAGE>,
    ) -> Result<(), PathMapError> {
        for (arrow, incidence) in source.incidences().iter().enumerate() {
            let image = match target
                .path::<IMAGE>(vertices[incidence.source()], substitution.image_at(arrow))
            {
                Ok(image) => image,
                Err(source) => return Err(PathMapError::ImagePath { arrow, source }),
            };
            let expected = vertices[incidence.target()];
            if image.target().index() != expected {
                return Err(PathMapError::ImageTarget {
                    arrow,
                    expected,
                    actual: image.target().index(),
                });
            }
        }
        Ok(())
    }

    /// Copy proposed words, then check the resulting map against both carriers.
    pub fn from_words(
        source: &'q Quiv<T, V, A>,
        target: &'q Quiv<U, W, B>,
        vertices: [usize; V],
        images: [&[usize]; A],
    ) -> Result<Self, PathMapError> {
        let substitution = WordSubstitution::from_words(images).map_err(PathMapError::Image)?;
        Self::new(source, target, vertices, substitution)
    }

    /// Exact source carrier.
    pub const fn source(&self) -> &'q Quiv<T, V, A> {
        self.source
    }
    /// Exact target carrier.
    pub const fn target(&self) -> &'q Quiv<U, W, B> {
        self.target
    }
    /// Checked object images.
    pub const fn vertex_images(&self) -> &[usize; V] {
        &self.vertices
    }
    /// Owned word substitution whose images have checked incidence.
    pub const fn substitution(&self) -> &WordSubstitution<A, IMAGE> {
        &self.substitution
    }

    /// A complete checked image path. Unknown generator slots return `None`.
    pub fn image(&self, arrow: usize) -> Option<Path<'q, U, W, B, IMAGE>> {
        let incidence = self.source.incidences().get(arrow)?;
        Some(
            self.target
                .path(
                    self.vertices[incidence.source()],
                    self.substitution.image(arrow)?,
                )
                .expect("checked generator image"),
        )
    }

    /// Admit an input on this receiver, then substitute it into the target.
    ///
    /// Source admission precedes expansion. This construction-bound entry does
    /// not need a pointer comparison; it cannot accept a foreign path witness.
    pub fn map_word<const INPUT: usize, const OUTPUT: usize>(
        &self,
        source: usize,
        word: &[usize],
    ) -> Result<Path<'q, U, W, B, OUTPUT>, PathMapError> {
        let input = match self.source.path::<INPUT>(source, word) {
            Ok(input) => input,
            Err(error) => return Err(PathMapError::SourcePath(error)),
        };
        let expanded = match self.substitution.expand::<OUTPUT>(input.arrow_indices()) {
            Ok(expanded) => expanded,
            Err(error) => return Err(PathMapError::Expansion(error)),
        };
        match self
            .target
            .path(self.vertices[source], expanded.arrow_indices())
        {
            Ok(output) => Ok(output),
            Err(error) => Err(PathMapError::TargetPath(error)),
        }
    }

    /// Map a borrowed path after checking its exact source carrier.
    pub fn map_path<const INPUT: usize, const OUTPUT: usize>(
        &self,
        path: &Path<'_, T, V, A, INPUT>,
    ) -> Result<Path<'q, U, W, B, OUTPUT>, PathMapError> {
        if !ptr::eq(self.source, path.quiv()) {
            return Err(PathMapError::Map(MapError::WrongQuiv));
        }
        self.map_word::<INPUT, OUTPUT>(path.source().index(), path.arrow_indices())
    }

    /// Substitute a nerve's aggregate word and recompute all cut offsets.
    /// Erased generators may introduce repeated cuts. The total output budget
    /// applies to the whole simplex, independently of its number of legs.
    pub fn map_nerve<const POINTS: usize, const INPUT: usize, const OUTPUT: usize>(
        &self,
        nerve: &Nerve<'_, T, V, A, POINTS, INPUT>,
    ) -> Result<Nerve<'q, U, W, B, POINTS, OUTPUT>, PathMapError> {
        self.map_nerve_checked(nerve, ptr::eq(self.source, nerve.path().quiv()))
    }

    // The native entry supplies the exact-carrier check before mapping or cuts.
    fn map_nerve_checked<const POINTS: usize, const INPUT: usize, const OUTPUT: usize>(
        &self,
        input: &Nerve<'_, T, V, A, POINTS, INPUT>,
        same_carrier: bool,
    ) -> Result<Nerve<'q, U, W, B, POINTS, OUTPUT>, PathMapError> {
        if !same_carrier {
            return Err(PathMapError::Map(MapError::WrongQuiv));
        }
        let path = self.map_word::<INPUT, OUTPUT>(
            input.path().source().index(),
            input.path().arrow_indices(),
        )?;
        let cuts = match Self::map_cuts(
            &self.substitution,
            input.path().arrow_indices(),
            input.cuts(),
        ) {
            Ok(cuts) => cuts,
            Err(error) => return Err(PathMapError::Expansion(error)),
        };
        Ok(Nerve { path, cuts })
    }

    // Successful aggregate expansion bounds every admitted prefix.
    fn map_cuts<const POINTS: usize>(
        substitution: &WordSubstitution<A, IMAGE>,
        word: &[usize],
        source_cuts: &[usize; POINTS],
    ) -> Result<[usize; POINTS], PathError> {
        let mut cuts = [0; POINTS];
        let mut position = 0;
        while position < POINTS {
            let source_cut = source_cuts[position];
            cuts[position] = substitution.expanded_len(&word[..source_cut])?;
            position += 1;
        }
        Ok(cuts)
    }

    /// Compose through the exact intermediate carrier, selecting a new image
    /// capacity. All generator images must fit; no intermediate word is lost.
    pub fn then<X, const Z: usize, const C: usize, const NEXT: usize, const OUTPUT: usize>(
        &self,
        next: &PathMap<'q, U, X, W, B, Z, C, NEXT>,
    ) -> Result<PathMap<'q, T, X, V, A, Z, C, OUTPUT>, PathMapError> {
        self.then_checked(next, ptr::eq(self.target, next.source))
    }

    // The native entry supplies the exact-carrier check. Keeping the branch in
    // this value-level helper lets extraction retain its refusal precedence.
    fn then_checked<X, const Z: usize, const C: usize, const NEXT: usize, const OUTPUT: usize>(
        &self,
        next: &PathMap<'q, U, X, W, B, Z, C, NEXT>,
        same_carrier: bool,
    ) -> Result<PathMap<'q, T, X, V, A, Z, C, OUTPUT>, PathMapError> {
        if !same_carrier {
            return Err(PathMapError::Map(MapError::WrongQuiv));
        }
        let substitution = match self.substitution.then(&next.substitution) {
            Ok(substitution) => substitution,
            Err(error) => {
                return Err(PathMapError::ImagePath {
                    arrow: error.arrow,
                    source: error.source,
                });
            }
        };
        let vertices = Self::compose_vertices(&self.vertices, &next.vertices);
        PathMap::new(self.source, next.target, vertices, substitution)
    }

    fn compose_vertices(first: &[usize; V], next: &[usize; W]) -> [usize; V] {
        let mut vertices = [0; V];
        let mut vertex = 0;
        while vertex < V {
            vertices[vertex] = next[first[vertex]];
            vertex += 1;
        }
        vertices
    }
}

impl<'q, T, const V: usize, const A: usize> PathMap<'q, T, T, V, A, V, A, 1> {
    /// The generator-preserving identity map, with one slot per image.
    pub fn identity(quiv: &'q Quiv<T, V, A>) -> Self {
        Self {
            source: quiv,
            target: quiv,
            vertices: core::array::from_fn(|vertex| vertex),
            substitution: WordSubstitution::new(core::array::from_fn(|arrow| [arrow]), [1; A])
                .expect("singleton images fit"),
        }
    }
}
