use affectus::CubeMap;

mod sealed {
    /// Only this crate declares substitutions.
    pub trait Sealed {}
}

/// A checked map of context points that [`Computation::reindex`] pulls back along.
///
/// The trait is sealed. Its implementors are the maps that `affectus` checks
/// at construction, and this crate declares which of them are substitutions:
/// [`CubeMap`], and no other. A closure or a downstream type cannot implement
/// it, so a map outside the declared geometry, such as an interval reversal,
/// has no route into `reindex`:
///
/// ```compile_fail,E0277
/// use affectio::Substitution;
/// struct Reverse;
/// impl Substitution<[bool; 1]> for Reverse {
///     type Target = [bool; 1];
///     fn substitute(&self, [point]: [bool; 1]) -> [bool; 1] {
///         [!point]
///     }
/// }
/// ```
///
/// [`Computation::reindex`]: crate::Computation::reindex
pub trait Substitution<Source>: sealed::Sealed {
    /// The context that receives the substituted point.
    type Target;

    /// Send one point of the source context to the target context.
    fn substitute(&self, point: Source) -> Self::Target;
}

impl<const SOURCE: usize, const TARGET: usize> sealed::Sealed for CubeMap<SOURCE, TARGET> {}

impl<const SOURCE: usize, const TARGET: usize> Substitution<[bool; SOURCE]>
    for CubeMap<SOURCE, TARGET>
{
    type Target = [bool; TARGET];

    fn substitute(&self, point: [bool; SOURCE]) -> [bool; TARGET] {
        self.apply(point)
    }
}
