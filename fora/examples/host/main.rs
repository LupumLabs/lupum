//! One way to host a board: a snapshot, a journal, a key ring, and a UDP socket.
//!
//! ```text
//! local write -> append it to the journal -> publish the delta
//! datagram    -> check its number and signature -> decode -> absorb, or answer
//! every beat  -> beacon to each peer; whatever was lost comes back
//! now and then -> fold the journal into a new snapshot
//!              -> drop labels and read marks that nobody needs any more
//! passing by   -> read the journal, then the snapshot -> see what is unread
//! ```
//!
//! `fora` stays a value throughout. Run it with `cargo run --example host`, on Unix. The tests beside
//! it lose datagrams, forge and replay them, fail the disk, cut and damage the journal, lose either file, read
//! both while the station replaces them, and sweep after a restart. Those in `crash.rs` cut the
//! power at every moment of a simulated disk, and start the host on what could be left.

#[cfg(all(test, unix))]
mod crash;
#[cfg(unix)]
mod demo;
#[cfg(unix)]
mod host;
#[cfg(all(test, unix))]
mod sim;
#[cfg(all(test, unix))]
mod tests;

#[cfg(unix)]
fn main() -> host::Outcome<()> {
    demo::run()
}

#[cfg(not(unix))]
fn main() {
    println!("this example syncs a folder to disk, which needs Unix");
}
