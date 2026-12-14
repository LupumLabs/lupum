# Atomic coordination

`Gather` isolates a single leader's private requests and singleton output
participants. Derivations assemble one atomic event. Injective role channels
preserve exactly the offered multiset, including repeated roles; permutation
only changes enumeration order.

This is a coordination kernel, not Multi-CCS syntax or its complete operational
semantics. It does not introduce intermediate acquisitions into `Process.Scoped`
or establish its implementation of atomic steps. There is no recursion,
transaction/transaction synchronization, freshness or native authority model.

Dependencies follow the Process boundary: Lean/Mathlib and permitted transition
foundations only. Net interpretations belong in Integration; extracted-source
correspondence belongs in Verification. `MinervaProcess` builds all modules;
`module-guard-counts.tsv` and proof hygiene check exact public theorem coverage.
