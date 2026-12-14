# dCBPV: model and extension questions

Start with [dCBPV-minus](dCBPVminus/Challenge.lean). It presents the established
model, its contract, and its ordinary Kleisli effect structure. The implementation
of the contract is [DcbpvMinus](../MinervaOrder/MinervaOrder/DcbpvMinus.lean), with
the [complete-profile instance](../MinervaOrder/MinervaOrder/FutureEvidenceDcbpvMinus.lean).
The entry point reuses those proofs and is included in the default Lean build.

Continue with the [dependent-sequencing challenge](dCBPVplus/README.md). Its
specification states the extension problem independently of FutureEvidence;
its existing-model adapter checks the signed construction against that problem.
The README separates the established theorem from the model-wide and execution
questions. [DcbpvPlus](DcbpvPlus.lean) is the supporting inventory; its history
insertion statement is proved by the canonical aggregate construction without
requiring inhabited histories.

[DcbpvTopes](DcbpvTopes.lean) is the geometric companion: worlds, topes, and
ordered computation types. Its additional geometric obligations remain separate
from the ordinary model and the dependent sequencing contract.

From `proofs/`:

```sh
lake build DcbpvMinusChallenge
```

To check the extension specifications, first build their supporting libraries:

```sh
lake build DcbpvPlusChallenge
```

The minus target builds the established entry point and its axiom guards.
The specification checks validate declarations; defining an open goal does not
prove it. The minus build does not depend on either extension specification.

Keep proofs and reusable model structures in `MinervaOrder` or the appropriate
mathematical library. These entry points should expose contracts, point to their
instances, and distinguish proved results from open goals. State a new goal as
a proposition or structure when its type is settled; otherwise record the exact
missing design decision in prose. Promote the implementation to the library when
proved, and replace the obligation with a reference to that proof.

The semantic guide (`docs/dcbpv-semantics.typ`, archived) explains the mathematical
scope, including the specified substitution comparisons. The
source/execution guide (`docs/dcbpv-source-and-execution.typ`, archived) covers the
separate implementation correspondence. This organization presents a categorical
model; it does not assert a separately formalized source calculus or its soundness.
