# Releasing to PyPI

`wheels.sh` builds the source archive of a commit and, from that archive, one wheel for
each of macOS (arm64, x64), Linux (arm64, x64, glibc 2.28) and Windows (x64).
`check_wheels.py` then refuses a wheel whose tags, processor, entry point, macOS, glibc or
libraries are not those of its target, that differs from the archive in what it copies, that
disagrees with its `RECORD`, or that names a path of the machine that built it. It guards
against mistakes in our own builds, not against a hostile one.

This needs macOS with the Xcode command line tools, `uv` and `rustup`:

```sh
rustup toolchain install 1.98.0
rustup target add --toolchain 1.98.0 aarch64-apple-darwin x86_64-apple-darwin \
  x86_64-unknown-linux-gnu aarch64-unknown-linux-gnu x86_64-pc-windows-gnu
uv venv --python 3.12 /path/to/zig-env
uv pip install --python /path/to/zig-env/bin/python ziglang==0.14.1 cargo-zigbuild==0.24.1
ZIG_ENV=/path/to/zig-env py/release/wheels.sh <commit> /path/to/output
```

Install the wheel for this machine in a fresh environment with
`uv pip install --no-index --find-links /path/to/output/dist --only-binary rhapsode rhapsode`
and run the tests of that commit in `/path/to/output/tree/py/tests` against it, as
`py/README.md` shows. Then upload everything in `/path/to/output/dist`. The other wheels are
inspected, not run.
