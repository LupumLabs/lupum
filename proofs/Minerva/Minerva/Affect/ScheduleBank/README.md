# Finite occurrence banks on the natural-number chain

This subject gives an executable presentation of captured finite occurrences
and proves its exact interpretation in the existing future-evidence profiles.
Release times are absolute mathematical naturals. A bank retains ordered
occurrences, including duplicates and complete values. Queries select released
occurrences; semantic support alone forgets their order and duplication.

`Basic` owns `Event`, `Bank`, queries, time clamping, value maps, flattening and
predicate observations. No equality test on values or finite-carrier assumption
is required by these executable operations. Flattening clamps each actual inner
occurrence to the maximum of its outer and inner release times. Its query law
preserves the complete ordered result list at every natural endpoint.
Query membership persists as the endpoint advances. A later release can insert
before an earlier result in retained source order, so queries need not form an
append-only list prefix.

`Dependent` traverses an actual bank with a supplied child bank for every
retained parent, keeping the dependent pair of positions. Its query law retains
the exact ordered children. Parent and child maps commute with traversal.
The explicit dependent associator compares both three-stage traversals before
erasure, with outer-major, middle-major, inner-major order and maximum release
times. Increasing endpoint queries form an ordered sublist. These operations
use the existing `Bank`; they introduce neither a source grammar nor provenance
synthesis from an erased profile.

`FiniteProfile` decides equality of all Nat query profiles by comparing zero and
the release times retained in both finite banks. Every endpoint has the same
queries as its last available breakpoint; no finite horizon, sorting or finite
value carrier is assumed. `checkOrderedBy` compares encoded answer lists and
`checkSupportBy` compares encoded supports. An injective encoding makes each
check sound and complete for its corresponding observation.

Equal ordered queries retain answer order and multiplicity at each endpoint,
but need not identify the event bank: reordered equal values can hide different
release positions. Support equality additionally forgets order and multiplicity.
Neither observation recovers internal source gates or source occurrence identity.
`FiniteProfileExamples` checks empty and unsorted banks, duplicate support,
late differences, distinct event banks with equal queries at every endpoint,
and a masked gate change accepted by profile comparison but rejected by replay.

`Host` interprets ground banks and captured inner banks in
`FutureEvidence.Behavior` on the unbounded thin natural-number chain. The core is
universe-polymorphic; this host instance uses carriers in `Type`. Restriction,
clamping, value mapping and choice agree with the existing profile operations.
Max-based flattening agrees with the existing current-inner `Behavior.join`.
Predicate observations cover every semantic arrow from any supplied anchor.
Absence of every value is a separate observation from absence of one tag.

`Examples` exercises delay beyond an arbitrary horizon, nonpure inner queries,
ordered duplicate occurrences, false-only evidence, an inhabited empty-vector
carrier, correlated coordinates, and retained actual ordinal-dependent packets.
The examples remain outside the public aggregate.

`Source` admits closed Boolean programs: empty, absolute-time emission, ordered
choice, an absolute-time gate, negation and a finite list of captured source
children. Its query denotation recurses directly on that syntax. It does not
call the compiler or bank query. `Compiler` separately constructs banks and
proves equality of the complete ordered answer at every endpoint.

`Replay` checks the original source, the proposed root bank and a finite tree
certificate. Each node retains its constructor data, every prescribed child and
its complete ordered bank. Local equality checks retain release times, values,
order and duplicates. Gate and captured-child timestamps are checked even when
an enclosing maximum would mask their effect on the final denotation.
The replay soundness proof does not import the compiler. `Certificate` constructs
certificates and proves every admitted source passes that independent checker.
Accepted source coverage transfers exact predicate existence and absence over
all future endpoints from any anchor, then transfers support to the existing
host at each arrow.

`SourceExamples` rejects changed source data, missing and extra children,
removed duplicate occurrences, incorrect max timing, reordered answers and
mismatched constructors. It also covers evidence beyond an arbitrary horizon
and certified gate/choice/negation answers. It remains outside the aggregate.

`Basic` and `Source` import only `Mathlib.Data.List.Basic`. `Host` imports `Basic`, the
existing `FutureEvidenceMonad` and the specific preorder-category provider.
`Compiler` and `Replay` each import `Source` and `Basic`. `Certificate` imports
`Compiler` and `Replay`; `SourceExamples` imports `Certificate` and `Host`.
`Examples` imports only `Host`. Exact ownership, direct imports, dependency
boundaries and axiom guards are enrolled in the verifier and hygiene gates.
All leaves are included by the existing Affect build glob.
`FiniteProfile` imports only `Basic` and `Mathlib.Data.Finset.Basic`; its examples
import only `FiniteProfile` and `Certificate` and remain outside the aggregate.
`Dependent` imports only `Basic` and `Mathlib.Logic.Equiv.Defs`. The ScheduleBank
dependency boundary is transitive: permitted local intermediates remain within
ScheduleBank's nonexample mathematics and nonexample `MinervaOrder` foundations.
It excludes higher dependent-code sources, implementation adapters and examples.

This is an admitted finite presentation, not a recognizer for arbitrary query
programs. There is no finite future horizon. The source grammar has Boolean
literals and named negation; it admits no arbitrary callback or endpoint-driven
generator. Dependent packet decoding, recursively typed higher profiles, signed
dependent extension, and native execution correspondence remain separate
obligations. Certificates cache intermediate banks at each source node; compact
sharing, serialization and native resource limits are separate design work.
The host does not change the calculus's general arrow-sensitive world domain.

Existing extracted `EvidenceQuery.Factory.CheckedSchedule` supplies a useful
whole-return certification pattern. Its relative charged preparation and work
allowances are not these absolute release times. Its completion exhausts an
admitted finite support and request schedule. A bank implementation needs its
own ordered-output representation and complete-future coverage theorems before
that completion can justify a global observation.
Resumable enumeration must retain its query endpoint or prove an explicit
transition when the endpoint changes.

From `proofs/`, run:

```sh
lake build Minerva.Affect.ScheduleBank.Basic
lake build Minerva.Affect.ScheduleBank.Dependent
lake build Minerva.Affect.ScheduleBank.FiniteProfile Minerva.Affect.ScheduleBank.FiniteProfileExamples
lake build Minerva.Affect.ScheduleBank.Host
lake build Minerva.Affect.ScheduleBank.Examples
lake build Minerva.Affect.ScheduleBank.SourceExamples
./verify-lean.sh Minerva
```
