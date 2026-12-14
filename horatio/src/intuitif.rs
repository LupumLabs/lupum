//! Source-specific Intuitif capture preparation and finite operational projection.
//!
//! This module performs no filesystem or process I/O. Source snapshots and
//! invocation contacts are supplied by the command-line boundary. Structural
//! admission and emitted checker data do not establish native execution.

pub use crate::proof_tooling::Error;
pub use crate::proof_tooling::Result;

mod decoder;
mod emitter;
mod helpers;
#[allow(missing_docs)]
mod model;
mod preparation;
mod projection;

pub use emitter::{emit_lean, emit_lean_with_options};
pub use model::*;
pub use preparation::{
    CaptureCheck, PreparationInputs, check_capture, check_inputs, freeze_inputs, prepare,
};
pub use projection::{candidate_is_postfixed, compute_summary, produce};

/// The pinned Charon serialization schema.
pub const CHARON_SCHEMA: &str = "0.1.232";
/// Maximum concrete callable instances admitted by this finite fragment.
pub const MAX_INSTANCES: usize = 4096;
/// Maximum selected statements admitted by this finite fragment.
pub const MAX_STATEMENTS: usize = 250_000;

/// The designated source callable whose entry is conservatively summarized.
pub const SERVICE_NAME: &str = "intuit::evaluate::{impl}::evaluate";

/// Checks the complete pinned envelopes and declaration/type context without
/// selecting or projecting a callable body.
pub fn validate_capture_document(document: &serde_json::Value) -> Result<()> {
    decoder::Decoder::new(document).map(|_| ())
}

/// The unchanged source/compiler pins of this extraction lane.
pub fn pins() -> serde_json::Value {
    serde_json::json!({
        "charon_commit":"340b1af4df92608d0911fc2ba26eef3fd3a30ab4",
        "aeneas_commit":"daa85d7e89400fa978be83fedbc7e475a83f0889",
        "charon_binary_sha256":"01fcfbd1992682f9630481f1197f347c9807dc0793002b6a6506754962ff4803",
        "aeneas_binary_sha256":"7aeaec510f3a5406c75e42433184e14b1c9932332fd93ab58e6263132be5970f",
        "lean_toolchain":"leanprover/lean4:v4.31.0",
        "rust_toolchain":"nightly-2026-06-01"
    })
}
