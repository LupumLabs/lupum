# Finite executions on the actual Aeneas carriers

Core defines explicit complete-body-call traces on Aeneas Result and ControlFlow.
A supplied terminal finite run entails the identical result of any interpretation
satisfying the actual one-step unfolding equation. The generic theorem has no
axioms and imports only Aeneas.Std.Primitives. Failure retains exactly Error;
there is no residual failure state or finite divergence constructor. An inner Rust
Err remains a normal value inside the outer Result.

The theorem does not establish reverse adequacy, universal termination, leastness,
uniqueness or translation correctness. Concrete body equations and finite witnesses
belong to their implementation owners, such as StationAbsorption. Nothing selects
an existential proof witness into the executable implementation.

Examples cover multiple continues, terminal success, exact outer failure, inner
Rust Err and rejection of truncated/divergence evidence. Their seventeen public
value/theorem guards are axiom-free. LegacyAdapter separately names the existing
choice-backed loop; its two exact guards retain propext, Classical.choice and
Quot.sound. Core and Examples do not import that compatibility leaf. These are
named-root checks, not a strict audit of every imported declaration.

The existing Minerva.Verification.* Lake glob enrolls all leaves without adding
examples to a public umbrella. verify-lean.sh checks the exact module inventory
and direct imports; proof_hygiene pins the guard inventory and compatibility
separation. Use the pinned bounded Lean runner for the three explicit leaves,
and run verify-lean.sh --check-imports-only plus the aeneas_finite_run hygiene tests.
