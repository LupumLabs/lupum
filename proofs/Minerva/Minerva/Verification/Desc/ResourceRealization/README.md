# Schedule authority realization

`../ResourceRealization.lean` interprets the existing generated store schedule
holdings. It imports only `Desc.FrameSchedule`; it neither replaces the native
`Holding`/`Reply` carriers nor changes the store or its extraction.

`Realizes store holding (.live state) frame` requires the exact current ordinary
claim together with the disjoint frame. The consumed case has no claim for the
holding. It requires the remaining frame and a `Consumed` certificate whose
origin is an actual terminal step from live ownership. Foreign or stale incoming
metadata and startup refusal do not establish that origin. `refused_not_live`
can reject invalid metadata without calling it consumed.

`step_realizes` covers run, close, advance, suspend, force, discard and mismatched
selectors. Under the stated scope and finite-capacity bounds for live execution,
it returns an actual generated step equation, a realized successor status, the
exact appended ordered events, the actual saved suspension on force/discard
refusal, and unchanged store/holding on startup refusal. An accepted domain
refusal instead realizes its actual endpoint and renewed owner. `step_same_resource`
derives resource-identity preservation when the input and output are live.

`step_consumed` proves that every retry of consumed bookkeeping leaves its status
and store unchanged. `consumed_not_live` excludes that holding from live
ownership. `Consumed.transport` only preserves an existing certificate under
the same refused observation; it does not certify store lineage or subsequent
execution. `consumed_frame_step` adds the actual other-key step equation and
reuses schedule locality to preserve the certificate through that execution.
The ordinary disjoint frame is preserved by the existing `Owns` contracts in
each primitive adapter. The slice adds no commutation proof or trace quotient.

`retained_boolean_separates` keeps the same realized nonempty owner while
distinguishing pure Boolean returns. A collapsing abstraction cannot decode the
returned Boolean. This is an observation control, not a new native primitive or
a categorical full-abstraction theorem.

`Examples.lean` checks generated successful renewal, a committed-write fault,
successful close, foreign metadata, exhausted current ownership, exact saved
stale suspension metadata, an actual subsequent other-key step, and the Boolean
separator. It imports the core only and stays outside public umbrella imports.
The existing `Minerva.Verification.*` Lake glob covers the direct leaves outside
public aggregates. No aggregate or Lake target change is needed.
`../resource-realization-guard-counts.tsv` records 139 exact public-root guards
across six leaves: 29 in the core, eight in `Examples`, 12 in `Sequence`, nine in
`SequenceExamples`, 68 in `Forwarding` and 13 in `ForwardingExamples`.
`inherited-modules.txt` lists exactly the 18 local schedule providers.
The shared verifier enumerates all six owners, direct import lists and the
transitive provider boundary. Focused proof-hygiene checks pin all 139 named
roots and exact axiom footprints. Providers cannot import the adapters or their
consumers, and no unused inherited-module grant is admitted. Direction controls
reject every unlisted internal edge, including self, reverse and hidden-control
imports, while preserving the explicit example-sharing edges below.

The actual direct import edges are below. Module names share the prefix
`Minerva.Verification.Desc.`, except the extracted provider `Desc.FrameSchedule`.

| Module | Direct imports |
| --- | --- |
| `ResourceRealization` | `Desc.FrameSchedule` |
| `ResourceRealization.Examples` | `ResourceRealization` |
| `ResourceRealization.Sequence` | `ResourceRealization` |
| `ResourceRealization.SequenceExamples` | `ResourceRealization.Sequence`, `ResourceRealization.Examples` |
| `ResourceRealization.Forwarding` | `ResourceRealization.Sequence` |
| `ResourceRealization.ForwardingExamples` | `ResourceRealization.Forwarding`, `ResourceRealization.SequenceExamples` |

All three example leaves remain opt-in and outside public umbrella imports.
Core leaves never import examples. Forwarding adds no new extracted provider,
external dependency, aggregate import or Lake target.

## Finite one-owner execution

`Sequence` reuses the existing `FrameSchedule.exec` on `Schedule 1`.
`ReadyAlong` checks structural admission at every actual returned successor.
Together with initial realization it derives a finite execution and `Along`
evidence, retaining each invocation's own store baseline, complete reply,
ordered event block, saved suspension, startup-refusal identity and realized
successor status/frame. An observed execution receives the same facts by the
runner's determinism. Outer `ok` does not exclude domain refusal or committed
faults in the replies, and status is folded from those complete replies.

`exec_selected_tail` supplies a pure selector with the actual prefix result,
holding, status and store, then runs the admitted selected schedule at that
endpoint. This selector may inspect Lean-level ghost/private data; native
implementability is separate. `other_advance_realizes` uses an actual different-key
advance and its renewed frame for both live and consumed holdings. The consumed
case reuses the actual-step certificate-preservation law.

`SequenceExamples` checks exact saved exhaustion retries, committed fault and
stale retries, separate raw admission denials, close/retry, actual successful
other-key renewal, prefix-spent exhaustion, entered domain refusal with its
renewed owner, and a tail selected from that actual reply. These are finite
model executions. The slice supplies no unrestricted retry progress, recursive
client/divergence theorem or suspension eta law.

## Finite neutral forwarding

`Forwarding` gives proof-only unary descriptors with exactly one native
`Once` leaf. Its explicit `Step` relation descends through neutral shells,
invokes the actual generated force or discard selector once, then restores a
refused leaf or cleans up accepted shells. A natural-number receipt retains
only the shell count. Restoration uses the actual saved backend leaf together
with that receipt; `rebuild_original` and the live native refusal contract then
prove equality with the original outer descriptor. Administrative steps preserve
the whole store and reserved descriptor.

`normalize_of_call` constructs the reference run from an actual native equation.
`correspondence_of_call` and the completed-run corollaries retain the exact
selector-specific payload and whole endpoint store. Rank decreases at every
reference transition: every completed attempt at depth `d` has one native invocation,
`2*d+1` administrative steps and `2*d+2` total reference steps. These are not physical
stack, work or generation-capacity bounds. `forwarding_of_call` and
`cancel_forward_result` derive forwarding and cancellation from actual runs and
terminal uniqueness, rather than defining operational equivalence by erasure.

`EntryOrigin` retains live ownership, admission and an actual accepted selector
equation. `EntryOrigin.old_refused` proves that both selectors on the original
leaf return Stale with that same leaf and unchanged endpoint store. An accepted
force may nevertheless return a live public owner. Spending that private entry
is separate from terminal public `Consumed` status; stale metadata alone supplies
neither accepted-entry origin nor a terminal certificate.

Finite `History` retries only from an actual refusal's saved descriptor and
store. Acceptance terminates the old offer, including accepted domain refusal.
`Follows` prevents skipping requested attempts while an offer remains available,
and `finite_client` constructs a history for finite selector choices under the
live/admitted premises. `History.native_along` and `History.native_run` transport
complete replies, actual holdings, status, frame, store and ordered trace through
the existing Sequence/FrameSchedule runner. A live owner actually returned after
acceptance can be used by a subsequent Sequence continuation.

`ForwardingExamples` checks actual one-time suspension construction, arbitrary
finite shell depth without extra native renewal, successful force with a live
returned owner, exact close-discard, entered domain refusal followed by actual
returned-owner renewal, committed write/Fault/no owner, exhausted force then
discard with the same outer offer and unchanged full store, exact native retry
replies, raw foreign/stale admission negatives, the nonempty-owner Boolean
separator and exact invocation counts. An explicit silent self-loop added to a
weakened machine obstructs any strictly decreasing natural rank; it is not a
timeout or native divergence result. The 68+13 exact guards and focused strict
Lean checks pass. Focused ownership, guard, import and hygiene controls cover
both leaves within the existing six-leaf family.

These are correspondence theorems over the generated Lean functions. The live
predicate is the existing `Owns` assertion, not a native custody, unforgeability
or Rust translation theorem. The finite-capacity hypotheses remain explicit.
Native selectors remain atomic; neutral shells do not refine pre-body private
custody, allocate public wrappers or add post-capture request input. Finite
normalization supplies no recursive-client, unbounded retry-progress, divergence
adequacy or contextual eta theorem.
General source typing, nested private-cell suspension eta, frozen lending,
arbitrary indexed resource-model closure, and profile/classifier comparisons
remain outside this subject. New implementation correspondence belongs here;
generic mathematical resource models must remain independent of extracted code.
