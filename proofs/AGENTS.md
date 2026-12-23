# Lean module ownership

- Put reusable mathematics that depends only on Lean core and Mathlib under
  its owning `Lupum.*` subject in `Lupum/Lupum/`.
- Put new Minerva mathematics under its owning `Minerva.*` subject in
  `Minerva/Minerva/`. General bisimulation certificates and their native
  correspondence belong under `Issy.Bisimulation`. Do not add new families to
  the flat `MinervaOrder` tree.
- Follow the subject's README and import rules. A new subject needs a concise
  purpose, an explicit dependency boundary, and build coverage for all modules.
- Move definitions when migrating ownership. Do not create import-only facades,
  duplicate carriers, or old-path forwarders to simulate modularity.
- Keep generic transition theory independent of particular process calculi.
  Process syntax and communication belong in `Minerva.Process`.
- Keep extracted models in their generator-owned locations. Correspondence with
  Minerva implementations belongs in `Minerva.Verification`. Comparisons between
  Minerva subjects belong in `Minerva.Integration`.
- Internal imports name specific modules, not broad library umbrellas.
- Build examples without making them part of public umbrella imports by default.
- Preserve theorem statements and axiom guards during mechanical migrations.
  Update all affected imports, namespaces, inventories, and build targets.
- Extend `verify-lean.sh` when introducing a subject boundary. Check permitted
  dependencies too, so an intermediate import cannot conceal a forbidden edge.
- Keep concise challenges in `challenges/`. Place research by its role, not by
  whether its mathematics is original. Foundations cannot import experiments.
- Use `./verify-unit-loss.sh` from `proofs/` for the ten- and eleven-name
  certificate suites. It coordinates memory-heavy replay across local
  checkouts. Ordinary Lean builds and unrelated checks retain their own
  scheduling.

See `README.md` for the reading map and verification commands.
