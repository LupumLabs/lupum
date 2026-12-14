# Vav for Python

Vav parses and evaluates a bounded fragment of pure Boolean Rust functions.
The package supports standard GIL builds of CPython 3.10 and newer and
includes type stubs.

```python
from vav import Program

can_commit = Program.parse("""
fn can_commit(approved: ::core::primitive::bool, cancelled: ::core::primitive::bool)
    -> ::core::primitive::bool { approved && !cancelled }
""")
assert can_commit.arity == 2
assert can_commit(True, False) is True
assert can_commit(True, True) is False
```

Functions take zero to eight `::core::primitive::bool` parameters and return
that same type. Expressions can use Boolean literals, parameters, `!`, `&&`,
`||`, parentheses, expression blocks, and `if` with `else`. The parser allows
up to 16 KiB of UTF-8 source, 64 identifier or keyword tokens including `true`
and `false`, and 32 delimiter groups in total. Each pair of parentheses, braces,
or brackets counts, including groups in the signature, body, and documentation
attributes. Vav's native syntax checks also enforce limits of 1,024 tokens, 32
nested group levels, and 1,024 bytes per literal token. Boolean expressions
have a depth limit of 32 levels including the root.

`Program.parse` raises `ValueError` for invalid or unsupported source and
`OSError` if its parser thread fails to start. Call a parsed program with one
positional `bool` per parameter in declaration order, including unused parameters.
A call with the wrong number or type of arguments raises `TypeError`.

Imports in CPython subinterpreters raise `ImportError`. Once Vav has
initialized, reimports after finalizing and restarting CPython in the same
process also raise `ImportError`.

## Install

Install a built wheel with `python -m pip install /path/to/vav-<version>-<tags>.whl`.
Once the release is on PyPI, install it with `python -m pip install vav`.
Wheels use the `cp310-abi3` tag and require a standard GIL build of CPython 3.10
or newer on the matching operating system and architecture. Installing the
source archive also requires Rust 1.98 or newer and native build tools.

## Build distributions

Use Rust 1.98 or newer, a standard GIL build of CPython 3.10 or newer, and `uv`.
Run these POSIX shell commands from `vav/py`.

```sh
uv build --python 3.10 -C 'maturin.build-args=--compatibility pypi'
uv venv --python 3.10 .venv
uv pip install --python .venv/bin/python --no-index --find-links dist --only-binary vav vav==0.1.0
.venv/bin/python -m unittest discover -s tests
uvx --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

`uv build` puts a source archive and a wheel built from that archive in `dist/`.
The archive carries the local Rust crates needed for the build. The build pins
Maturin and uses the detached Rust workspace's `Cargo.lock`.

Vav's source is available under either the MIT or Apache 2.0 license. The
distributions include both license texts and `THIRD-PARTY-NOTICES.txt` with
the upstream notices for the Rust dependencies and native runtime components.

To build wheels for additional targets, build from the same source archive on
each target or with a supported cross toolchain. On Linux, use a manylinux or
musllinux build environment. The release build enforces PyPI-compatible wheel
tags.

Before distributing a wheel for a different target or build toolchain, compare
`THIRD-PARTY-NOTICES.txt` with `Cargo.lock`, the Rust toolchain's notices, and
the linker's output. Update the notices for the actual dependencies and linked
runtime components.
