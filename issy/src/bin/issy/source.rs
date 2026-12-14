use std::{fs::File, io, path::Path};

#[cfg(unix)]
pub(crate) fn open(path: impl AsRef<Path>) -> io::Result<File> {
    use rustix::fs::{Mode, OFlags};

    // Inspect the opened object, without blocking on a FIFO or following a link.
    let descriptor = rustix::fs::open(
        path.as_ref(),
        OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC | OFlags::NOFOLLOW,
        Mode::empty(),
    )?;
    let file = File::from(descriptor);
    if !file.metadata()?.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "source must be a regular file",
        ));
    }
    Ok(file)
}

#[cfg(not(unix))]
pub(crate) fn open(_: impl AsRef<Path>) -> io::Result<File> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "source admission currently requires Unix",
    ))
}
