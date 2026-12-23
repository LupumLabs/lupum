# Packaging `rhapsode` for Node.js

Run these commands from `rhapsode/ts` with Node.js 20.5 or newer, `npm`, and `rustup`. Both packaging flows use Rust `1.98.0` and embed its standard-library copyright notice. Building requires the dependencies pinned in both lockfiles (`Cargo.lock` and `package-lock.json`). The native addon links `rhapsode` (text) and `rhapsody` (registers and observed sets), and the published npm package has no runtime npm dependencies or install scripts.

## Verify a Local Build

```sh
rustup toolchain install 1.98.0 --component rust-docs
npm ci --ignore-scripts
npm test
npm run test:pack
npm pack
```

`npm pack` builds the current checkout and produces a **private** single-platform tarball containing one native addon for the host, both project licenses, third-party notices, and the Rust copyright record. Install it on a matching machine with:

```sh
npm install --offline --ignore-scripts /path/to/rhapsode-0.2.0.tgz
```

## Build the Five-Target Distribution

Run on a macOS host with Xcode Command Line Tools, Git, and Python 3. Commit all intended changes first: the release script exports the bindings, tests, lockfiles, build scripts, and required Rust crates directly from `HEAD` (ignoring staged, unstaged, and untracked files) and builds inside a temporary directory outside the parent Cargo workspace.

```sh
rustup target add --toolchain 1.98.0 aarch64-apple-darwin x86_64-apple-darwin \
  aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu x86_64-pc-windows-gnu
tools=$(mktemp -d)
python3 -m venv "$tools"
"$tools/bin/python" -m pip install cargo-zigbuild==0.24.1 ziglang==0.14.1
zigdir=$("$tools/bin/python" -c 'from pathlib import Path; import ziglang; print(Path(ziglang.__file__).parent)')
PATH="$tools/bin:$zigdir:$PATH" npm run release
```

This produces `release/rhapsode-0.2.0.tgz` containing five Node-API addons selected automatically at runtime by platform and architecture:

| Operating System | Architectures | Linker |
| --- | --- | --- |
| macOS | `arm64`, `x64` | Apple SDK |
| Linux (glibc 2.28+) | `arm64`, `x64` | Zig |
| Windows | `x64` | Zig with MinGW |

`DurableText` (`FileStore`) is Unix-only; Windows supports in-memory `Text`, `MultiValueRegister`, and `ObservedSet`.

The release script strips dev scripts and devDependencies from the temporary manifest, validates the archive before replacing any existing release tarball, and prints the Git revision and SHA-256 digest (it never publishes to npm). It remaps local Rust paths and stamps the Windows DLL with the commit timestamp; because Cargo can still hash temporary build paths into compiler metadata, independent builds of the same commit may differ slightly, so use the printed SHA-256 digest to verify every test machine checks the exact same tarball.

## Verify the Archive on Each Target

Use the same commit and tarball on every target platform. After installing dev tooling with `npm ci --ignore-scripts`, run:

```sh
npm run test:pack -- /path/to/release/rhapsode-0.2.0.tgz
```

This installs the archive offline with lifecycle scripts disabled into a clean consumer directory, verifies packaged files, notices, target map, binary headers, Node-API entry points, and Linux glibc symbol versions, runs the text, durability, and collection test suites against the host addon, and type-checks both CommonJS and ESM consumers against the bundled TypeScript declarations.
