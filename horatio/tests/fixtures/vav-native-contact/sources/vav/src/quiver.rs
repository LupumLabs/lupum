//! Source-bound interpretation of free paths in Vav's telescope fragment.
//!
//! Vertices name exact admitted [`Context`] owners. Generators borrow complete
//! checked [`Substitution`] values. Interpretation composes those field maps
//! in forward path order; it supplies no path equations or faithfulness claim.
//! The resulting [`View`] can feed [`crate::vector::Program::capture_view`].

use core::ptr;

use potentia::{Arrow, Endpoint, Path, Quiv};

use crate::telescope::{
    Context, Environment,
    substitution::{Substitution, View},
};

mod charging;
mod composition;
mod error;
mod iteration;
pub use error::{BindingError, InterpretError, ViewError};

/// Checked generator meanings for one exact, borrowed context-labelled quiver.
///
/// Context annotations and substitutions are borrowed, never reconstructed from
/// arities or field values. Equal declaration sequences on different context
/// owners do not satisfy this binding boundary. Several vertices may explicitly
/// name the same context, and several arrows may borrow the same substitution.
pub struct Telescope<'q, 'c, const V: usize, const A: usize> {
    quiv: &'q Quiv<&'c Context, V, A>,
    generators: [&'q Substitution<'c, 'c>; A],
}
impl<'q, 'c, const V: usize, const A: usize> Telescope<'q, 'c, V, A> {
    /// Bind every checked substitution to its arrow's exact endpoint owners.
    /// Refusal leaves all borrowed contexts, generators and the quiver intact.
    pub fn new(
        quiv: &'q Quiv<&'c Context, V, A>,
        generators: [&'q Substitution<'c, 'c>; A],
    ) -> Result<Self, BindingError> {
        for (arrow, generator) in generators.iter().enumerate() {
            let incidence = quiv.incidences()[arrow];
            if !ptr::eq(generator.source(), quiv.labels()[incidence.source()]) {
                return Err(BindingError {
                    arrow,
                    endpoint: Endpoint::Source,
                });
            }
            if !ptr::eq(generator.target(), quiv.labels()[incidence.target()]) {
                return Err(BindingError {
                    arrow,
                    endpoint: Endpoint::Target,
                });
            }
        }
        Ok(Self { quiv, generators })
    }

    /// The exact carrier whose generators have been interpreted.
    pub const fn quiv(&self) -> &'q Quiv<&'c Context, V, A> {
        self.quiv
    }

    /// Borrow a checked generator meaning, refusing another carrier instance.
    pub fn generator(
        &self,
        arrow: Arrow<'_, &'c Context, V, A>,
    ) -> Result<&'q Substitution<'c, 'c>, InterpretError> {
        if !ptr::eq(self.quiv, arrow.quiv()) {
            return Err(InterpretError::WrongQuiv);
        }
        Ok(self.generators[arrow.index()])
    }

    /// Interpret a forward word by Vav substitution composition.
    ///
    /// The empty word gives the identity on its exact source context. Each next
    /// generator composes after the accumulated map. Every literal vector entry
    /// copied in each intermediate result consumes the shared `copied_entries`
    /// allowance, including repeated occurrences. It is never reset per arrow.
    /// This bounds copied entries, not scalar fields, allocator behavior or all
    /// work. Syntax allocation follows Vav's existing substitution APIs.
    ///
    /// Wrong carriers are refused before identity construction. Vav preflights
    /// each composition before copying that step's entries; on a later refusal,
    /// earlier temporary maps are dropped and all borrowed inputs remain intact.
    pub fn interpret<const CAP: usize>(
        &self,
        path: &Path<'q, &'c Context, V, A, CAP>,
        copied_entries: usize,
    ) -> Result<Interpreted<'_, 'q, 'c, V, A, CAP>, InterpretError> {
        if !ptr::eq(self.quiv, path.quiv()) {
            return Err(InterpretError::WrongQuiv);
        }
        let mut substitution = Substitution::identity(path.source().label());
        let mut remaining = copied_entries;
        for (position, arrow) in path.arrows().enumerate() {
            let arrow_index = arrow.index();
            let (current, checked) = iteration::advance(
                self.generators[arrow_index],
                substitution,
                remaining,
                position,
                arrow_index,
            );
            // Install the complete helper return before propagating refusal.
            substitution = current;
            remaining = checked?;
        }
        Ok(Interpreted {
            interpretation: self,
            path: *path,
            substitution,
            copied_entries: copied_entries - remaining,
        })
    }
}

/// A composed field map retaining its exact interpretation and free path.
///
/// Equal resulting maps do not identify their paths. This borrow also prevents
/// replacing the registered generator meanings while the result uses them.
///
/// ```compile_fail
/// use potentia::Quiv;
/// use vav::{quiver::Telescope, telescope::Context};
/// let context = Context::new(vec![]).unwrap();
/// let q = Quiv::new([&context], []).unwrap();
/// let identity = q.vertex(0).unwrap().identity::<0>();
/// let result = {
///     let interpretation = Telescope::new(&q, []).unwrap();
///     interpretation.interpret(&identity, 0).unwrap()
/// };
/// let _ = result.substitution();
/// ```
pub struct Interpreted<'i, 'q, 'c, const V: usize, const A: usize, const CAP: usize> {
    interpretation: &'i Telescope<'q, 'c, V, A>,
    path: Path<'q, &'c Context, V, A, CAP>,
    substitution: Substitution<'c, 'c>,
    copied_entries: usize,
}
impl<'i, 'q, 'c, const V: usize, const A: usize, const CAP: usize>
    Interpreted<'i, 'q, 'c, V, A, CAP>
{
    /// The exact owner of the registered generator meanings.
    pub const fn interpretation(&self) -> &'i Telescope<'q, 'c, V, A> {
        self.interpretation
    }

    /// The retained generator word, without a quotient or normalization.
    pub const fn path(&self) -> &Path<'q, &'c Context, V, A, CAP> {
        &self.path
    }

    /// The complete checked Vav field map, with its exact source and target.
    pub const fn substitution(&self) -> &Substitution<'c, 'c> {
        &self.substitution
    }

    /// Total literal vector entries copied across the admitted composition.
    pub const fn copied_entries(&self) -> usize {
        self.copied_entries
    }

    /// Borrow target fields from this result and an exact-source environment.
    ///
    /// This boundary is stricter than standalone Vav substitution, which admits
    /// equal declaration sequences. Neither rule changes the other API's policy.
    /// No field values or vector entries are copied by this operation.
    ///
    /// ```compile_fail
    /// use potentia::Quiv;
    /// use vav::{quiver::Telescope, telescope::{Context, Environment}};
    /// let context = Context::new(vec![]).unwrap();
    /// let q = Quiv::new([&context], []).unwrap();
    /// let interpretation = Telescope::new(&q, []).unwrap();
    /// let identity = q.vertex(0).unwrap().identity::<0>();
    /// let input = Environment::new(&context, vec![]).unwrap();
    /// let view = {
    ///     let result = interpretation.interpret(&identity, 0).unwrap();
    ///     result.view(&input).unwrap()
    /// };
    /// let _ = view.context();
    /// ```
    ///
    /// ```compile_fail
    /// use potentia::Quiv;
    /// use vav::{quiver::Telescope, telescope::{Context, Environment}};
    /// let context = Context::new(vec![]).unwrap();
    /// let q = Quiv::new([&context], []).unwrap();
    /// let interpretation = Telescope::new(&q, []).unwrap();
    /// let identity = q.vertex(0).unwrap().identity::<0>();
    /// let result = interpretation.interpret(&identity, 0).unwrap();
    /// let view = {
    ///     let input = Environment::new(&context, vec![]).unwrap();
    ///     result.view(&input).unwrap()
    /// };
    /// let _ = view.context();
    /// ```
    pub fn view<'a>(&'a self, environment: &'a Environment<'_>) -> Result<View<'a, 'c>, ViewError> {
        if !ptr::eq(self.substitution.source(), environment.context()) {
            return Err(ViewError);
        }
        self.substitution.view(environment).ok_or(ViewError)
    }
}
