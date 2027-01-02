//! Pure, independently selectable components for [`lupum`].
//!
//! Features make code available. The host must separately approve each
//! operation and its limits. No component registers itself or performs I/O.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;
#[cfg(all(test, feature = "audit"))]
extern crate std;

pub use lupum;

#[cfg(any(feature = "search", feature = "tabular"))]
mod selection;
#[cfg(any(feature = "search", feature = "tabular"))]
pub use selection::SelectionUpdate;

// One-shot operations have no mutable state, renderer commands
// or domain refusal. Keep their metered measurements strongly typed.
#[cfg(any(
    feature = "attest",
    feature = "audio",
    feature = "audit",
    feature = "finance",
    feature = "media",
    feature = "search"
))]
macro_rules! measurement {
    ($tool:ty, $input:ty, $output:ty, $error:ty) => {
        impl lupum::Environment for $tool {
            type State = ();
            type Scratch = ();
            type Action = $input;
            type Delta = ();
            type Observation = $output;
            type Certificate = ();
            type Refusal = lupum::NoRefusal;
            type Error = $error;

            fn step(
                _: &(),
                action: &Self::Action,
                _: &mut (),
                ctx: &mut lupum::StepContext<'_>,
            ) -> Result<lupum::Proposal<Self>, Self::Error> {
                Self::measure(&action.0, ctx.work())
                    .map(|output| lupum::Proposal::accept((), output, ()))
            }

            fn commit(_: &mut (), _: &mut (), _: ()) {}
        }
    };
}

#[cfg(any(
    feature = "attest",
    feature = "audio",
    feature = "audit",
    feature = "finance",
    feature = "media",
    feature = "search",
    feature = "tabular"
))]
pub mod input;

#[cfg(feature = "attest")]
pub mod attest;
#[cfg(feature = "audio")]
pub mod audio;
#[cfg(feature = "audit")]
pub mod audit;
#[cfg(feature = "finance")]
pub mod finance;
#[cfg(feature = "media")]
pub mod media;
#[cfg(feature = "search")]
pub mod search;
#[cfg(feature = "tabular")]
pub mod tabular;
