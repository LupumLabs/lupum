//! The epoch program's deterministic closing measurement.
//!
//! An epochless control and a declaration-cadence arm run the same
//! fixed-live workload. The retention arm drives the shipped
//! declare-confirm-adopt-seal lifecycle, scheduled stratum assembly, shadow,
//! and consignment. Checkpoint rows measure post-seal state; boundary rows
//! account for every retained component immediately before consignment.
mod model;

fn main() -> std::process::ExitCode {
    model::run()
}
