//! Admitted finite presentations of independently defined transition models.
//!
//! [`ClosedView`] borrows an immutable [`SurfaceModel`] and owns its admitted
//! states, generator incidences, successor slots, and actions. Equal labels and
//! endpoints retain distinct generator occurrences. Admission inspects every
//! represented row through its first [`Successor::End`], within a per-row budget.
//! Model successors must compute from complete states rather than the proposed
//! presentation being checked.
//!
//! [`ClosedView::root`] separately admits an enumerated initial occurrence.
//! Paths and executions borrow their exact admitted carrier; interpretation
//! rechecks occurrences and retains the actual action word. [`Terminal`]
//! classifies a represented row using the caller's [`Final`] designation.
//! Reachability additionally requires a path from an admitted root.
//!
//! The path types below are the existing Potentia types. A direct Potentia
//! dependency must resolve to the same crate instance as Minerva's dependency.
//! This mechanism requires the model's deterministic enumeration and equality
//! contracts; it supplies no native execution or deadlock guarantee.
//!
//! The explorer stays private. Its operations and verdicts are unavailable here:
//!
//! ```compile_fail,E0432
//! use minerva::presentation::check;
//! ```
//!
//! ```compile_fail,E0432
//! use minerva::presentation::Invariant;
//! ```
//!
//! ```compile_fail,E0432
//! use minerva::presentation::Limits;
//! ```
//!
//! ```compile_fail,E0432
//! use minerva::presentation::Outcome;
//! ```

#[doc(inline)]
pub use crate::kripke::{Final, Model as SurfaceModel, Successor};
#[doc(inline)]
pub use crate::kripke_quiver::{
    AdmissionError, ClosedView, Execution, InterpretationError, InterpretedPath, InterpretedWord,
    RecheckError, RootError, Terminal, WordError,
};
#[doc(inline)]
pub use potentia::{Endpoint, Incidence, Path, PathError, QuivError, Vertex};
