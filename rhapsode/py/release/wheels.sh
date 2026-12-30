#!/bin/sh
# Usage: wheels.sh <commit> <new output directory> [target]
#
# Builds the source archive of a commit, then one wheel per target from that archive.
# Targets: mac-arm64, mac-x64, linux-x64, linux-arm64, win-x64, or all of them by default.
# Once all have passed, they are in <output directory>/dist. Runs on macOS with rustup, uv,
# git and, in $ZIG_ENV, a Python that has `ziglang` and `cargo-zigbuild`. No two builds
# share a directory, so each compiles everything anew.
set -eu
[ $# -eq 2 ] || [ $# -eq 3 ] || { sed -n '2,8s/^# \{0,1\}//p' "$0"; exit 2; }
only=${3:-all}
case $only in
  all | mac-arm64 | mac-x64 | linux-x64 | linux-arm64 | win-x64) ;;
  *) echo "unknown target $only" >&2; exit 2 ;;
esac
[ ! -e "$2" ] || { echo "$2 already exists" >&2; exit 1; }
here=$(cd "$(dirname "$0")" && pwd)
commit=$(git -C "$here" rev-parse --verify "$1^{commit}")
# The crate may sit below the root of the repository that holds it.
root=$(git -C "$here" rev-parse --show-toplevel)
prefix=$(git -C "$here/../.." rev-parse --show-prefix)
# The commit's notices and checks hold only for the tools that its own script pins.
git -C "$root" show "$commit:${prefix}py/release/wheels.sh" | cmp -s - "$here/wheels.sh" || {
  echo "this is not the wheels.sh of $1" >&2
  exit 1
}

ZIG_ENV=$(cd "${ZIG_ENV:?names no Python environment}" && pwd -P)
zig=$("$ZIG_ENV/bin/python" -c 'from pathlib import Path; import ziglang; print(Path(ziglang.__file__).parent)')
export PATH="$ZIG_ENV/bin:$HOME/.cargo/bin:$PATH" RUSTUP_TOOLCHAIN=1.98.0
# The compiler whose standard library THIRD-PARTY-NOTICES.txt names, whatever RUSTC was.
RUSTC=$(rustup which --toolchain "$RUSTUP_TOOLCHAIN" rustc)
CARGO=$(rustup which --toolchain "$RUSTUP_TOOLCHAIN" cargo)
export RUSTC CARGO PATH="$(dirname "$RUSTC"):$PATH"
# The one Zig that every step uses, whatever else is on PATH.
export CARGO_ZIGBUILD_ZIG_PATH="$zig/zig"
pinned() { # version, command
  wanted=$1 && shift
  found=$("$@") || found=missing
  [ "$found" = "$wanted" ] || { echo "$1 is $found, not $wanted" >&2; exit 1; }
}
# THIRD-PARTY-NOTICES.txt names this Zig, whose runtime is in the Windows wheel.
pinned "0.14.1" "$CARGO_ZIGBUILD_ZIG_PATH" version
pinned "cargo-zigbuild 0.24.1" cargo-zigbuild --version

mkdir -p "$(dirname "$2")"
mkdir "$2"
out=$(cd "$2" && pwd -P)
mkdir "$out/tree" "$out/bin" "$out/logs" "$out/checked" "$out/tmp"
export TMPDIR="$out/tmp"
git -C "$root" archive -o "$out/tree.tar" "$commit:$prefix"
tar -xf "$out/tree.tar" -C "$out/tree"

export PATH="$out/bin:$PATH"
cat > "$out/bin/x86_64-w64-mingw32-dlltool" <<'TOOL'
#!/bin/sh
exec "$CARGO_ZIGBUILD_ZIG_PATH" dlltool "$@"
TOOL
# maturin 1.16.0 asks MinGW to export `PyInit_rhapsode._native`. Python looks for
# `PyInit__native`.
cat > "$out/bin/windows-linker" <<'LINK'
#!/bin/sh
for arg; do
  case $arg in */maturin/rhapsode._native.def)
    sed 's/PyInit_rhapsode\._native/PyInit__native/' "$arg" > "$arg.fixed" && mv "$arg.fixed" "$arg" ;;
  esac
done
exec cargo-zigbuild zig cc -- -g -fno-sanitize=all -target x86_64-windows-gnu "$@"
LINK
chmod +x "$out/bin/x86_64-w64-mingw32-dlltool" "$out/bin/windows-linker"

SOURCE_DATE_EPOCH=$(git -C "$here" show -s --format=%ct "$commit")
# rustc applies the last prefix that matches, so the most specific come last.
separator=$(printf '\037')
CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$HOME=/home/builder$separator--remap-path-prefix=${CARGO_HOME:-$HOME/.cargo}=/cargo$separator--remap-path-prefix=$out=/src"
export SOURCE_DATE_EPOCH CARGO_ENCODED_RUSTFLAGS

# The places of this build, none of which a finished file may name.
LOCAL_PATHS="$HOME:${CARGO_HOME:-}:${RUSTUP_HOME:-}:${UV_CACHE_DIR:-}:$ZIG_ENV:$zig:$out"
export LOCAL_PATHS

# Each job leads a process group, so that stopping this script stops all that it started.
set -m
running=
start() { "$@" & running="$running $!"; }
stop() {
  trap '' HUP INT TERM
  # The shell knows a job before `running` does. Nothing half built is worth a clean end.
  for job in $(jobs -p); do kill -KILL -- "-$job" 2> /dev/null || :; done
  wait
  echo "stopped" >&2
  exit 1
}
trap stop HUP INT TERM

cd "$out/tree/py"
source_archive() { uv --no-config build --sdist --out-dir "$out/sdist" > "$out/logs/sdist.log" 2>&1; }
start source_archive
wait $running || { echo "the source archive failed, see $out/logs/sdist.log" >&2; exit 1; }
archive=$(ls "$out"/sdist/*.tar.gz)

wheel() { # name, maturin arguments
  case $only in all | "$1") ;; *) return 0 ;; esac
  mkdir "$out/$1"
  if CARGO_TARGET_DIR="$out/target/$1" CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-3} \
    uv --no-config build --wheel --python 3.10 --out-dir "$out/$1" \
    -C "maturin.build-args=$2" "$archive" > "$out/logs/$1.log" 2>&1 &&
    uv --no-config run --no-project --python 3.10 "$out/tree/py/release/check_wheels.py" \
      "$1" "$archive" "$out/$1"/*.whl "$out/checked" > "$out/logs/$1.check" 2>&1; then
    echo "$1 built"
  else
    echo "$1 failed, see $out/logs/$1.*" >&2
    return 1
  fi
}
running=
start wheel mac-arm64 "--compatibility pypi --target aarch64-apple-darwin"
start wheel mac-x64 "--compatibility pypi --target x86_64-apple-darwin"
start wheel linux-x64 "--compatibility manylinux_2_28 --zig --target x86_64-unknown-linux-gnu"
start wheel linux-arm64 "--compatibility manylinux_2_28 --zig --target aarch64-unknown-linux-gnu"
export CARGO_TARGET_X86_64_PC_WINDOWS_GNU_LINKER="$out/bin/windows-linker"
start wheel win-x64 "--compatibility pypi --target x86_64-pc-windows-gnu"
status=0
for job in $running; do wait "$job" || status=1; done
[ $status = 0 ] || exit $status
cp "$archive" "$out/checked"
mv "$out/checked" "$out/dist"
ls "$out/dist"
