//! Check an external packet against the selected Belle definition and emitted Rust.

use std::{env, error::Error, fs, io, io::Read, path::PathBuf};

use belle::{certificate, frontend::Definition};

const SOURCE: &str = include_str!("../../proofs/Issy/emitted/source.issy");

#[allow(unused_variables)]
mod emitted {
    include!("../../proofs/Issy/emitted/subject.rs");

    pub(super) fn run(first: bool, value: bool) -> bool {
        second(first, value)
    }
}

fn invalid(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn main() -> Result<(), Box<dyn Error>> {
    let mut arguments = env::args_os().skip(1);
    let path = arguments.next().map(PathBuf::from);
    let Some(path) = path.filter(|_| arguments.next().is_none()) else {
        return Err(invalid("usage: check_certificate PACKET_FILE").into());
    };
    let mut options = fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;

        // Refuse replacement links and avoid blocking on a replacement FIFO.
        options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
    }
    #[cfg(not(unix))]
    if !fs::symlink_metadata(&path)?.file_type().is_file() {
        return Err(invalid("packet must be a regular file").into());
    }
    let file = options.open(path)?;
    if !file.metadata()?.is_file() {
        return Err(invalid("packet must be a regular file").into());
    }
    let mut bytes = Vec::new();
    file.take(certificate::MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)?;
    let candidate = certificate::decode(&bytes)?;
    let definition = Definition::parse(SOURCE.parse()?)?;
    let lowered = definition.into_program().lower();
    if candidate.arity() != lowered.arity() {
        return Err(invalid("certificate arity differs from the selected subject").into());
    }
    let _quotation = vav::boolean::Quotation::new(lowered, candidate.quotation().to_vec())?;
    for first in [false, true] {
        for second in [false, true] {
            if candidate.outcomes().get(first, second) != emitted::run(first, second) {
                return Err(invalid("certificate outcome differs from the emitted subject").into());
            }
        }
    }
    println!("transport, selected quotation, and all four native outcomes agree");
    Ok(())
}
