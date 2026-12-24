//! Private parsers and state, opened to the `fuzz/` targets.
//!
//! Built only under `cfg(fuzzing)`, which cargo-fuzz sets for every crate it compiles, and under
//! `cfg(test)`, for `tests/fuzz_replay.rs`. Neither is a feature, so no dependency edge can enable
//! it, and the library others link never has it. Each submodule re-exports the `fuzz_door` its
//! source file defines under the same cfg, so the targets drive the shipped code rather than a
//! copy.

/// Den accounting (`src/den.rs`).
pub mod den {
    pub use crate::den::fuzz_door::*;
}

/// Firewall census (`src/firewall.rs`).
pub mod firewall {
    pub use crate::firewall::fuzz_door::*;
}

/// Frame lexers (`src/frame.rs`).
pub mod frame {
    pub use crate::frame::fuzz_door::*;
}

/// Payload decoding (`src/inspect.rs`).
pub mod inspect {
    pub use crate::inspect::fuzz_door::*;
}

/// Ledger verification (`src/ledger.rs`).
pub mod ledger {
    pub use crate::ledger::fuzz_door::*;
}

/// Line framing and receipt-log recovery (`src/runtime.rs`).
pub mod runtime {
    pub use crate::runtime::fuzz_door::*;
}
