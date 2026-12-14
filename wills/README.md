# wills

Given a project pinned at one revision, `wills` answers three questions:

- **Which claims does this component rely on?** Claims about the component
  and claims it declares it relies on, closed under premises.
- **What evidence checks each claim?** Each support, as a chain from pinned
  bytes through a checker to its recorded result, with every assumption
  the chain rests on.
- **If a dependency changes, which proofs run again?** Checks whose inputs
  change rerun. Checks that read a regenerated model wait on that
  regeneration and rerun only if the generated files change.

## Install

Add `wills` as a library dependency:

```sh
cargo add wills
```

Install the `wills` CLI binary:

```sh
cargo install wills
```

## Layout

```text
<root>/projects/<id>/project.toml   the project, as declared (authored)
<root>/projects/<id>/pin.json       revision and SHA-256 of every tracked file
<root>/projects/<id>/records/       one result per evidence, without timestamps
<root>/lean/                        generated models and proofs
```

## The manifest

A manifest's `[project]` header names the project, its origin, and its
`visibility`: `public` projects are eligible for static site publishing, and
`private`, the default, never reach the static site. An optional `workspace`,
an `https` URL without a query, is where the project opens in a hosted browser;
the page links the project name to it with `?rev=<pinned revision>`. `checkout`
names the project's clone beside the repository, one plain directory name; it
defaults to the project id.

A manifest declares configurations (pinned tools and target properties),
components (software units, with `uses` edges and `relies` claims), models
(Lean definitions), assumptions, evidence, correspondences, and claims.

Evidence names one of three checkers, and nothing else can run:

| checker | runs | on |
| --- | --- | --- |
| `kani` | one harness | a pinned file, staged from Git objects |
| `translation` | Charon and Aeneas | pinned files under a generated crate root |
| `lean` | Lean, then `#print axioms` | Lean modules, against a host Lean workspace |

Validation refuses a manifest in which:

- an implementation claim stands on Lean evidence directly; it needs a model
  claim and a `correspondence` that links exactly that component to exactly
  that model, and the correspondence's own evidence must hold;
- a model claim stands on anything but a Lean theorem whose check compiles
  the model;
- a component relies on, or a claim rests on, a claim about code the
  component does not use, or on a model claim;
- premises form a cycle, or any reference dangles.

A correspondence is `generated`, when its translation evidence reproduces the
committed model from the pinned source, or `open`, when it only states the
obligation that would link a hand-written model to the code. An open link
never holds, so a claim resting on it reads *model only* while the model
claim holds, and unsupported otherwise.

A theorem passes only with axioms within `propext`, `Classical.choice`, and
`Quot.sound`; `sorryAx` makes it open, and anything else fails it.

## Commands

```sh
wills validate
wills status marcellus
wills relies marcellus audit
wills evidence marcellus BUDGET-TRANSACTIONAL --pointer-width 32
wills stale marcellus --to <rev>
```

`wills` is read-only judgement analysis; pinning revisions (`pin`) and running
checkers (`check`) live in [`merci`](https://github.com/LupumLabs/merci).

Pass `--root DIR` to point `wills` at a workspace directory (default `.`).
A project's checkout defaults to a sibling of the repository named after the
project. `translation` needs `MERCI_AENEAS_ROOT` (the pinned Aeneas checkout);
`lean` uses the workspace at `MERCI_LEAN_HOST` (default `proofs/`); `kani` must
be on `PATH`. Each checker refuses to run when a tool differs from its
configuration. Lean may load only the host's packages, each a clean checkout at
the revision the pinned Aeneas commit names and up to date in Lake's view; the
host's own modules are not importable. Kani and translation evidence cover the
host's pointer width only, and their configurations must say which.

## Declaration-graph tools

`wills::less` (re-exported from `will::less`) joins recorded Lean declaration
graphs with the claim graph. The standalone `merciless` (`cone`, `unreached`,
`sorry`) and `merciful` (`forests`, `bridges`) CLIs live in
[`LupumLabs/merci`](https://github.com/LupumLabs/merci).

## License

Dual-licensed under the MIT License or the Apache License, Version 2.0.
