# Affine caller passage

This boundary relates the generated `hybrid.contact.execute` body to accepted
sequential passage. It reuses the existing `Petri.AffineCaller.Run`, complete
generated owner, normalized replies, and `Minerva.Process.Passage` semantics.
It adds no Rust caller or replacement execution carrier.

`Basic` defines the first invocation, committed-return acceptance, and dependent
tail. The first normal reply determines the accepted retired content and entire
middle owner. Selection reads that owner's local content and uses the actual
generated subtraction and duration-constructor equations. A selected second
invocation consumes the same middle owner. First refusal and cancellation stay
upstream; selection refusal retains the first committed return.

The composed evaluator equals the genuine generated caller on every outer
result channel. A normal caller return is equivalent to a rooted protocol path
whose endpoint exposes that exact whole owner and record. `Prefix` classifies
all six represented prefix forms. The preserved `actualPrefix` invariant binds
the archived sender, accepted payload, selected request, and second reply.
Raw phase constructors remain available; observing a packet-shaped endpoint
without a rooted path or the association invariant establishes no call.

Complete admitted paths recover the canonical `Run`, its final owner and
record, and its physical-history projection. Protocol words have at most four
events and two invocation attempts. Attempt counts, handoff/selection events,
committed labels, and firing allowance are separate quantities. A cancellation
counts as an attempt. For admitted sources and requests, selection refusal is
exactly `Zero`, and a selected second invocation cannot return preparation
refusal. Reached protocol terminality is equivalent to a returned packet under
those same admission hypotheses.

Pending denotes modeled call entry. Invocation edges summarize actual generated
normal-return equations. Outer failure and divergence remain exact evaluator
outcomes, without a fabricated reply or owner; an absence of normal edges is
not a successful completion theorem for arbitrary inputs. The correspondence
establishes no native chronology, communication, custody, cleanup, rollback,
scheduling, allocation bound, or token-net deadlock claim.

`Fixtures` contains example-only owners, admitted requests, actual generated
return equations, and canonical caller witnesses. `Examples` applies the
passage laws to first cancellation/refusal, zero-remainder contact, and selected
second cancellation/commit. Equal physical observations with different scratch
retain distinct complete owners and returns. Example leaves stay out of public
aggregates.

`Scoped` constructs a ranked `CoordinationGraph` and its interpretation directly
from a `Call` and the actual generated results. Emission takes no supplied path
or successful `Run`. Its graph has at most five vertices and four edges. Every
represented vertex retains a rooted `Prefix` and `actualPrefix`; independent
`OutgoingComplete` inversion covers every semantic successor with its exact
event and target.

The existing scoped emitter supplies the raw process. Every raw reduction path
projects to the exact ordered passage word and associated endpoint, preserving
`Available`. Every rooted passage path lifts to its exact graph path and standard
scoped realization. Normal generated caller returns correspond to terminal
realizations exposing the same full owner and record, with at most thirteen
administrative actions. Admitted terminal reductions recover the canonical
`Run` and exact attempt and commit counts from the observed passage word.

Owners and records belong to the call-indexed interpretation. Raw process syntax
alone does not identify them. Arbitrary outer failure or divergence exposes no
packet at any emitted endpoint, even when the raw process terminates.
`ScopedExamples` checks an edge-sound graph that omits a live handoff and fails
completeness, a packet visible before the final terminal rendezvous, exact
13/13/10-action selected and Zero outcomes, actual malformed overflow without a
packet, and distinct scratch owners with equal physical observations and raw
syntax. The claims remain about logical coordination.

Imports name exact leaves. `Basic` imports only `Petri.AffineCaller` and
`Minerva.Process.Passage.Basic`; `Fixtures` imports only `Petri.AffineCaller`;
`Examples` imports the two local leaves. `Scoped` imports `Basic`,
`Minerva.Process.Scoped.CoordinationCompleteness`, and
`Mathlib.Data.Fin.VecNotation`; `ScopedExamples` imports `Scoped` and `Fixtures`.
The local guard inventory, proof-hygiene checks, and verifier rejection fixtures
enroll all five modules with 243 exact guards. Reported
`propext`, `Classical.choice`, and `Quot.sound` footprints are inherited through
the generated and existing proof dependencies; the adapter adds no axiom.

From `proofs/`:

```sh
lake build Minerva.Verification.PetriAffinePassage.Basic
lake build Minerva.Verification.PetriAffinePassage.Examples
lake build Minerva.Verification.PetriAffinePassage.ScopedExamples
./verify-lean.sh Minerva MinervaProcess
```

This handwritten adapter needs no extraction replay. Generated sources,
translator pins, Rust behavior, and public Rust APIs are unchanged.
