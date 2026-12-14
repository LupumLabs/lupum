use alloc::boxed::Box;

use crate::Substitution;

type Action<'a, Context, R, A> = dyn FnOnce(Context, &mut R) -> A + 'a;

/// An affine, suspended computation over a duplicable context.
///
/// `Context` is a point of the pure base. It is `Copy`, so both stages of a
/// `bind` receive the same point and no clone runs. The resource type `R`
/// is constant across reindexing. Results `A` may be move-only. Each operation
/// consumes its input computation; no `Clone`, `Copy`, or shared-reference
/// execution is provided.
///
/// ```
/// use affectio::Computation;
/// use affectus::{Coordinate::Axis, CubeMap};
///
/// let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
/// let plan = Computation::defer(|xy: [bool; 2], count: &mut usize| {
///     *count += 1;
///     xy[0] && xy[1]
/// })
/// .reindex(diagonal);
/// let mut count = 0;
/// assert!(plan.run([true], &mut count));
/// assert_eq!(count, 1);
/// ```
///
/// Even an otherwise duplicable computation cannot be cloned:
///
/// ```compile_fail,E0599
/// use affectio::Computation;
/// let plan = Computation::<(), (), bool>::pure(true);
/// let duplicate = plan.clone();
/// ```
///
/// Executing consumes the computation:
///
/// ```compile_fail,E0382
/// use affectio::Computation;
/// let plan = Computation::<(), (), bool>::pure(true);
/// plan.run((), &mut ());
/// plan.run((), &mut ());
/// ```
///
/// A substitution must land in the computation's context:
///
/// ```compile_fail,E0271
/// use affectio::Computation;
/// use affectus::CubeMap;
/// let plan = Computation::<[bool; 2], (), bool>::pure(true);
/// plan.reindex(CubeMap::<1, 1>::identity());
/// ```
#[must_use = "a suspended computation has no result until run; dropping it drops its captures"]
pub struct Computation<'a, Context, R, A> {
    action: Box<Action<'a, Context, R, A>>,
}

impl<'a, Context: Copy + 'a, R: 'a, A: 'a> Computation<'a, Context, R, A> {
    /// Suspend a callback until execution.
    ///
    /// The callback is unrestricted Rust and is not certified by `cubical`.
    /// Constructing captures has already happened; dropping them can have
    /// effects. This function allocates but does not call the callback.
    pub fn defer(action: impl FnOnce(Context, &mut R) -> A + 'a) -> Self {
        Self {
            action: Box::new(action),
        }
    }

    /// Return an already constructed value without invoking a resource action.
    ///
    /// `pure` names the monadic unit, not a proof that constructing or dropping
    /// the supplied Rust value is effect-free.
    pub fn pure(value: A) -> Self {
        Self::defer(move |_, _| value)
    }

    /// Sequence two computations in the same context using the same resource.
    /// The continuation is invoked only after the first action returns.
    pub fn bind<B: 'a>(
        self,
        next: impl FnOnce(A) -> Computation<'a, Context, R, B> + 'a,
    ) -> Computation<'a, Context, R, B> {
        Computation::defer(move |context, resource| {
            let value = self.run(context, resource);
            next(value).run(context, resource)
        })
    }

    /// Apply a callback to the result during execution.
    /// Like `defer`, this callback is not checked for purity.
    pub fn map<B: 'a>(self, map: impl FnOnce(A) -> B + 'a) -> Computation<'a, Context, R, B> {
        self.bind(move |value| Computation::pure(map(value)))
    }

    /// Pull the computation back along a declared substitution.
    ///
    /// This consumes the original computation and substitutes the context only
    /// when run. It never copies its callback, result, or resource. Both stages
    /// of a reindexed bind see the same substituted context.
    pub fn reindex<Source: Copy + 'a>(
        self,
        substitution: impl Substitution<Source, Target = Context> + 'a,
    ) -> Computation<'a, Source, R, A> {
        Computation::defer(move |point, resource| {
            self.run(substitution.substitute(point), resource)
        })
    }

    /// Cross the execution boundary with one context point and an exclusive
    /// resource borrow. Consumes this computation even if the callback panics.
    ///
    /// There is no rollback, retry, panic capture, or exactly-once I/O guarantee.
    /// Separate computations may use the resource sequentially.
    pub fn run(self, context: Context, resource: &mut R) -> A {
        (self.action)(context, resource)
    }
}
