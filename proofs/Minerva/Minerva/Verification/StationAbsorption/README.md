# Bounded absorption executions

These modules model StationDots as of ce8cfe73e, with a BTreeSet of exceptions,
as in minerva 0.3.14. The shipped one holds runs and absorbs whole runs, which
nothing here covers yet.

FiniteExecution proves maintained_finite_normal for the actual generated
StationDots.absorb_loop.body. The premise is the existing Station.Absorbable:
exceptional counters exceed the floor and the entry list is ordered. The theorem
constructs a complete normal FiniteRun, with a canonical final state, identical
Station.denote and a nondecreasing floor. Its length is at most the initial
above.entries.length + 1. maintained_finite_post gives the same contract for
any supplied complete run from an Absorbable input.

The bound counts complete body calls, including the terminal call. It is not
native time, allocation, instruction count or BTreeSet/list-removal traversal
work. The witnesses exist in Prop; the theorem supplies no executable convergence
extractor and chooses no witness into the value-level program. Establishing
Absorbable for arbitrary displaced assembly inputs remains a separate obligation.

Station.Proofs owns the existing removal equation, its strengthened constructive
proof, concrete erase/invariant helpers and absorb_body_normal_cases. No parallel
removal API or handwritten duplicate absorption body is maintained here. The
public original Station statements and predicates remain unchanged. The new
classification covers the actual checked increment, selected concrete borrowed-U64
removal, exact continuation state and normal terminal result, under Absorbable.

The generated owner spells its maximum and one with ScalarLiterals. The dedicated
normalize-station-absorption.awk matches the complete pinned declaration, including
its type, attribute, dictionaries, branches and end boundary, then changes only
those two scalar proof representations. extract.sh applies it to Station and the
shared Scholia declaration before their exact comparison, preserving the earlier
raw Station/DotFun comparison. The same producer emits Compatibility.lean from
the exact pre-normalization body under a renamed declaration. Its scalar and
complete-function equalities are kernel checked and intentionally broader: their
statements retain the original choice-bearing definitions. Those source-bound
controls establish model equality, not translation or native adequacy.

FiniteExecution and StrictRoots name only designated strict roots with propext
and Quot.sound as the allowance; actual body and original removal guards are
stronger, with propext alone. Station.Proofs remains a mixed owner containing
legacy classical mathematics. This is named-root qualification, not a strict
import-closure or raw global axiom audit. Compatibility and LoopCompatibility
are separate leaves, excluded from strict consumer imports. LoopCompatibility
names the existing choice-backed partial loop; loop_from_finite_run,
post_from_finite_run and absorb_from_finite_run retain exactly propext,
Classical.choice and Quot.sound. The loop itself is unchanged.

Examples check empty input, two successive removals followed by the terminal
call, a gap, MAX and a non-Absorbable counterexample. They reject truncating the
trace, changing a continue to done, retaining a removed entry, treating MAX as
outer failure, unconditional canonicality and finite divergence evidence. An
invalid input can terminate normally without being canonical; the premise is
therefore essential. Generic success/failure/inner Rust Err controls belong to
AeneasFiniteRun.Examples on the actual Result and ControlFlow carriers.

The existing Minerva.Verification.* Lake glob builds every leaf. Examples and
compatibility are not public umbrella imports. verify-lean.sh checks this exact
five-module inventory, specific imports and the shared Station dependency owners;
module-guard-counts.tsv, strict-roots.tsv and proof_hygiene pin the named guards.
Focused build targets are Station, Minerva.Verification.AeneasFiniteRun.Core,
Examples and LegacyAdapter, and all five StationAbsorption leaves. Run the
absorption and aeneas_finite_run hygiene tests and verify-lean.sh --check-imports-only.
Use a private output/provider view when accepted build objects must be preserved.

Native collection/scalar adequacy, borrow/resource effects and source-to-binary
preservation remain independent. Acquired pre-micro syntax, raw contexts,
restricted ignored-let admission, trace transport, filtered destructor obligations
and loop/micro-pass correspondence remain sealed evidence outside these modules.
This landing proves neither assembly354 nor the complete assignment transition.
