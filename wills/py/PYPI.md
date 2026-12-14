# Wills for Python

CPython bindings for the `wills` verification orchestrator: load pinned
projects, evaluate claims and evidence freshness under a target pointer width,
compute pin-move staleness impact, inspect Lean claim dependency cones and
`sorry` blockers, and render shell-escaped `merci check` repair commands.

The package supports standard GIL builds of CPython 3.10 and newer and includes
type stubs.

```python
from wills import Workspace

ws = Workspace.open("/path/to/workspace")
ev = ws.load("marcellus", pointer_width=64)
print(ev.project_id, ev.revision)
for cid in ev.claims:
    claim = ev.claim_status(cid)
    print(cid, claim.status)
```

Imports in CPython subinterpreters raise `ImportError`. Once Wills has
initialized, reimports after finalizing and restarting CPython in the same
process also raise `ImportError`.

## Install

Once published to PyPI, install with:

```sh
python -m pip install wills
```

Wheels use the `cp310-abi3` tag and require a standard GIL build of CPython
3.10 or newer on the matching operating system and architecture. Building from
the source distribution requires Rust 1.98 or newer and native build tools.

## Build distributions

Use Rust 1.98 or newer, a standard GIL build of CPython 3.10 or newer, and
`uv`. Run these POSIX shell commands from `wills/py`:

```sh
uv build --python 3.10 -C 'maturin.build-args=--compatibility pypi'
uv venv --python 3.10 .venv
uv pip install --no-cache --python .venv/bin/python --no-index --find-links dist --only-binary wills wills==0.1.0
.venv/bin/python -m unittest discover -s tests
uvx --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

`uv build` writes a source archive and a wheel built from that archive to
`dist/`. The archive bundles the local `wills` Rust crate needed for standalone
builds and locks dependencies via `Cargo.lock`.

## License

Dual-licensed under the MIT License or the Apache License, Version 2.0.
Distributions include both `LICENSE-APACHE` and `LICENSE-MIT`.
