# Declared response-domain transport

This boundary transports complete declared response domains through dependent
sequencing on the pinned Aeneas outer Result and Rust inner Result carriers.
It consumes `ResultModel.StateRetainedMap`; it does not introduce a replacement
computation carrier or source grammar.

Producer response codes have an explicit equivalence and an exact execution
equation. Child response domains depend on the producer occurrence, its actual
successful value, and its actual returned state. Retaining the occurrence
allows equal value/state returns to have different legal continuations.
Producer refusal, outer failure, and divergence have only a stop marker.
No response is selected for an unreached continuation.

Local producer and child transport laws construct a whole schedule equivalence
and its retained execution equation. Child payload representations may change
through fibrewise equivalences. Producer values, both refusal types, states,
outer failures, and divergence retain their exact meaning. A normal child
refusal keeps its producer and actual poststate in the retained packet.

These are declared functional response domains. Completeness relative to an
external protocol is a separate obligation. A bijection can relate empty
domains; concrete positive examples supply nonvacuity for their instances.
The result does not establish native completion, causal strategies, prefix
traces, custody, charged work, or deadlock preservation.
Outer `div` denotes model nonreturn. Native pending frontiers need their own
protocol state and realization evidence.

`Basic` owns the domains, their transport, and its identity and composition laws.
`Sequencing` evaluates the selected child and derives retained execution
transport from local laws. `Examples` exercises nonconstant dependent sequencing
and rejected transports, and stays outside the public aggregate.

Imports name these specific leaves, `ResultModel.StateRetainedMap`, and the
specific existing Mathlib equivalence support used by the core. Foundations
cannot import this correspondence boundary. `verify-lean.sh` checks every
leaf's exact direct imports and the permitted dependency leaves. The existing
`Minerva.Verification.*` build glob includes every module; the folder guard
inventory and proof-hygiene test enroll every public theorem.

From `proofs/`, run:

```sh
lake build Minerva.Verification.ResultTransport.Sequencing
lake build Minerva.Verification.ResultTransport.Examples
./verify-lean.sh Minerva ResultModel
```

No extraction replay is required for this handwritten adapter. Generated
artifacts and translator pins remain unchanged. Import the narrow leaves when
working alongside extracted models with independent generated global names.
