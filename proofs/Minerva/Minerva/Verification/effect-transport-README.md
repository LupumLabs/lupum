# Offline retention and effect transport

The two boundaries can lose information independently. A writer can owe a
receipt for a no-op. A receiver can owe suppression of a delayed birth even
after all retry questions about the removal have expired.

## What distinguishes two heads?

[OfflineRetention](../Experiments/OfflineRetention.lean) models one dense log
of successful commits. The authenticated scope and zero-based index are
implicit. The request type includes everything compared at that slot.
The receipt type includes everything the client can distinguish.

* Online eviction at fixed width agrees with compacting after every finite
  continuation. Absence starts at the spent count. If callers may query every
  request at every index, the answer table determines the entire window.
* A total conversion from the old window alone exists for all binary logs
  exactly when the horizon shrinks or stays fixed. The proof hides one rival
  choice immediately before a common suffix.
* In a product family, choose one of two gaps for each of n eligible no-ops
  and independently choose which of m delayed instances an origin selected.
  A left-gap query per slot and a stale offer per instance force at least
  n + m fixed bits. The second observation is an abstract removal mask.
  Independence, common legal probes and a fixed free projection are premises.
  This is not an additive cost claim for correlated workloads.

The [controls](../Experiments/OfflineRetentionExamples.lean) include an empty
allocation at different cursors. Reconstructing an equal receipt may require
the cursor at the cut even when no dot is returned. The experiment assumes
serialized, complete commits. It supplies no authority, checkpoint codec,
rollback protection or authorization to expire requests.

## What can the successor reconstruct?

[OfflineHandoff](../Experiments/OfflineHandoff.lean) splits an accepted
decision into the retry pair and the publication body. Applying every removal
in one atomic cut requires only their union for the unrestricted singleton
offer language. The image also preserves the retry window under arbitrary
further commits. The model fixes a sealed log when transferring the image.
It assumes that every relevant writer really is sealed.

A delta omits removals known to a shared base. For this particular sender,
recovery is exact relative to full transfer if and only if the recovered
context covers the intersection of that base and the sender's removals.
A decoder working for every sender from the packet alone needs the whole
base covered. The [controls](../Experiments/OfflineHandoffExamples.lean)
include equal-size replacement of the base and loss of an irrelevant fact.

Requiring an exact answer about each delayed publication changes the bound.
The complete membership oracle determines the list of requests and resolved
targets. In the sweep family, test each of n independent old tags once,
then remove everything remaining. Every history has an identical one-slot
retry window, spent count and final removal set. Answering which singleton
tests selected their target still needs n additional fixed bits. Slot and
scope are implicit, commands are prescribed by slot and receipts are empty.
This bound allows arbitrary membership probes. It does not apply when a
trusted source supplies the answer or the protocol excludes those probes.

## When can a successor take custody?

[OfflineCustody](../Experiments/OfflineCustody.lean) implements one writer's
handoff as a state machine. Its archive preserves the bounded retry window
and all publication bodies. The latter can still retain sensitive requests
after receipt expiry. An install compares the entire durable candidate
against the sealed archive. On encoded histories this is necessary and
sufficient for retry answers, visible cuts and body membership to agree.
The predecessor remains authoritative during staging and copying. A crash
discards staged bytes. A mismatched durable copy can be replaced.

Every finite prefix refines a full log with a permanent seal. From any
closed cut there is a finite recovery schedule if the current owner can be
read and its exact contents made durable. Admission, authentic scope,
atomic publication and a nonforking store are premises. The model has no
other revision-changing operations, so ordinal equality alone here cannot
justify changing the native writer's complete-head comparison.

For two ordered cuts of one execution, the spent count plus a role offset
(0 for writing, 1 for sealed, 2 for installed) detects precisely a change
in authoritative archive or role. Every monotone natural-valued counter
that detects those changes grows at least as much along that run. A trusted
external witness would have to advance with the durable changes. The
theorem neither implements that witness nor detects forks. The
[controls](../Experiments/OfflineCustodyExamples.lean) include an equal-mark
fork, revival of an unsealed checkpoint, a lost staged copy, repair after
a swapped manifest and a receipt-only mismatch at two retry horizons.

## Which projections commute with delivery?

[EffectTransport](EffectTransport.lean) composes the captured in-place
`DotFun` and `DotSet` calls in the order used by Rust's `Dotted::merge_from`.
`trace_square` constructs normal returns on both sides for every finite
schedule of covered canonical frames. Mapping each value as a function of
its immutable dot and value, retaining dots and contexts, gives the same
complete frames at every cut. Both clone operations must return their input.
Even left-biased conflicting bindings obey this ordered computation law.
Convergence still needs immutable binding agreement.

`remove_instances` and `trace_reads` apply to arbitrary target frames,
including values with no source preimage. For equal initial visibility and a
common language of valid deliveries, `retirement_iff` identifies the seen bits
that must agree for all visible-dot reads. A dot matters when some schedule
offers it before any cover. A cover first neutralizes the distinction on that
schedule. This uses the [peer-relative semantics](peer-relative-admission-README.md).
The [controls](EffectTransportExamples.lean) refute both final-display
equivalence and recovering an erased predicate from a projected snapshot.

## Which migrations can the Rust caller implement?

[CapturedDelivery](CapturedDelivery.lean) binds the two concrete
`Dotted::merge_from` callers to that model. For both `DotFun<u8>` and
`DotFun<bool>` the entire generated result equals the paired computation
after packing the receiver. This includes modeled failure and divergence
on arbitrary inputs. For valid inputs the two generated calls commute with
any pointwise byte-to-flag projection at every cut of every finite schedule.

[DeliveryProjection](DeliveryProjection.lean) proves the converse. Suppose a
migration preserves validity, the live dots and the complete context. Then
the following tests are equivalent.

* Every ordered merge commutes with the migration.
* For every valid frame and each live binding, both orders commute against
  the singleton frame for that binding. Its context comes from the captured
  `DotFun::observed` loop.
* On every valid frame the migration maps each binding to the flag read
  from its singleton image.

The singleton tests use compatible assignments only. The two byte results
are equal. In each flag merge a shared dot keeps the receiver's value.
For both orders to agree the flags must coincide. Thus a contextual rule
has a local witness whenever it breaks this law. For a fixed frame with n
live entries the family has at most 2n ordered pairs. The theorem quantifies
over all valid frames. It gives no bound on the cost of running each pair.

The [negative control](DeliveryProjectionExamples.lean) keeps every binding
and context while setting each flag from an unrelated seen bit. A tombstone
changes the flag of an unchanged dot. The [native tests](../../../../minerva/tests/effect_transport.rs)
compare every delivery to a per-dot oracle and exercise delayed removals.

## Can lossy checks detect disagreements?

[DeliveryAudit](DeliveryAudit.lean) fixes two valid byte frames. A check
maps each binding to a Boolean determined by its dot and byte, then asks
whether both orders of the generated flag merge return the same complete
frame. The byte orders agree exactly when all shared live dots have equal
values. Distinct dots cannot cancel a disagreement. Across all valid pairs,
a family of checks decides this question exactly when its retained flags
distinguish all 256 bytes at each dot. A missed distinction already fails
on two singletons. The full vector of flags at a known dot therefore
determines its byte, even though a report of failed checks need not.

[DeliveryAuditCost](DeliveryAuditCost.lean) fixes the first flag. With n
additional checks, at most 2^n bytes may give the same first flag at any
dot. This condition is also sufficient. Losing any one known check costs
exactly one more. Compute parity on each binding before delivery. The
native controls exhibit identical bit verdicts with different parity
verdicts when two differences are concentrated on one dot or spread over
two.

| Fixed first flag | Exact checks including the first | With one known erasure |
| --- | ---: | ---: |
| Low bit | 8 | 9 |
| Is zero | 9 | 10 |

[DeliveryAuditReports](DeliveryAuditReports.lean) allows up to `m` missed
failures and `a` false alarms per report. For a fixed finite family, a
decoder seeing only the reported index set exists exactly when every two
distinct bytes at every dot differ on more than `m + a` checks. Accepting
at most `a` reported failures suffices. Below this distance a clean pair
and a conflict can give the very same report.

With one miss and one false alarm, [DeliveryAuditDistance](DeliveryAuditDistance.lean)
proves **12 checks are necessary and sufficient**. The 256 words of
length n need disjoint radius-one balls, so 256(n + 1) ≤ 2^n. Eight
data bits and four parity bits attain the bound. The native tests try
all byte pairs and error positions and compare actual merges with the
union of the per-dot disagreement sets.

Every check must refer to the same two inputs. In the
[mixed-source control](DeliveryAuditExamples.lean) the conflicts 0 versus 1
and 0 versus 128 fail on disjoint sets of indices. Choosing a passing
result at each index yields twelve truthful successes and hides both
conflicts. Any use as evidence needs to bind the source pair, projection
family and index. These proofs supply no authentication or history-wide
convergence guarantee.

## Can independent batches be combined?

Observe the original live stores with [`DotAgreement`](../../../../minerva/src/metis/agreement.rs).
An intervening deletion can make both delivery orders end empty even when
the two original live assignments disagree. Checking only adjacent frames
misses this case. Likewise, two batches can each pass while disagreeing
with each other.

[DotAgreement](DotAgreement.lean) keeps the least conflicting dot, if any,
and one agreed value per observed dot strictly before it. In the absence
of a conflict all observed assignments remain. Later evidence can only
move the first conflict earlier. The reduction is associative, commutative
and idempotent on trimmed summaries. Rust borrows its payloads and assumes
stable equality. Its references can keep the input stores borrowed even
when many entries have been discarded.

[DotAgreementDelivery](DotAgreementDelivery.lean) ties a clean summary of
valid byte frames to equal successful generated results in both orders for
every pair. The summary also characterizes exactly which batches have the
same first conflict after all valid continuations. Two different summaries
already differ now or after adding a single binding. This concerns the
least conflict only. A smaller summary could answer a yes/no question
once a conflict is known.

[DotAgreementScan](DotAgreementScan.lean) proves the sorted walk against
this reduction. A peer's own conflict caps the walk, yet an earlier
cross-batch conflict still wins. [DotAgreementExtract](DotAgreementExtract.lean)
proves that the generated constructor, observations, combinations and
first-conflict reads implement that walk. Both loops are captured. They
stop at the bound or a new disagreement. The proof follows entry
writeback and shows that splitting the map retains exactly the strict
prefix, even when the peer supplies a bound absent from the local map.

The generic theorem assumes canonical stores and terminating equality
that reflects the model's equality. `audit_exact` discharges equality
for bytes. `byte_delivery` relates a clean state to both generated byte
delivery orders on every pair of valid frames. Native tests compare
extensions against an independent all-pairs oracle. See the
[capture boundary](dot-fun-causal-merge-README.md) for primitive contracts.
Attribution, store completeness and identity remain caller obligations.

## Which probes and reports can be restricted?

[DotAgreementPermissions](DotAgreementPermissions.lean) separates two
questions about the generated byte audit.

* If submissions are restricted by dot and value, matching the current
  answer and the permitted single-binding tests suffices for equality
  under every legal extension. Allowing 255 bytes per dot still forces
  the full trimmed summary. Omit two at one dot and singleton stores
  holding those two values become indistinguishable (`recovery_iff`).
* If a reader may see only selected dots, computing the global minimum
  and hiding forbidden answers is safe exactly for downward-closed sets
  (`redaction_iff`). For example, a visible conflict at dot 7 disappears
  from the report when a hidden conflict at dot 3 arrives. The visible
  evidence stayed the same. Project the live rows before scanning to
  report the first visible conflict for any set (`project_iff`,
  `project_safe`). This projection is local to the audit. Replicating
  its unchanged context with missing entries could communicate removals.

These are observation laws. No runtime permissions are imposed. The
[destructive display model](permitted-observation-README.md) asks what
happens when each observation changes the state available to later queries.

## What if a report names the wrong dot?

Each fixed Boolean projection now returns its least conflicting dot or
no dot for the same batch. [DotAgreementReports](DotAgreementReports.lean)
proves exact recovery with up to k arbitrary wrong reports if and only if
all distinct byte pairs differ at more than 2k indices at each dot. At most
k answers can precede the true conflict. At least k + 1 must report a
conflict by that point. Return the (k + 1)st smallest present dot, counting
ties across indices, or none if fewer are present.

With one arbitrary faulty index, **twelve checks are optimal**. Take the
second-smallest answer. A missing, fabricated or moved dot at that index
is harmless. The bound assumes each honest index checks the complete
batch, including comparisons across partitions. It gives no protection
against mixing batches or relabeling unbounded numbers of indices.

## How much does admission matter?

For a restricted language containing a clean pair, `restricted_iff` counts
the **union** of failed checks on each permitted conflict. The singleton
lower bound can disappear. [DeliveryAuditCopies](DeliveryAuditCopies.lean)
requires two fixed dots to carry equal copies of one byte. Four checks
are then optimal without report errors. Each check reads one low bit from
the first copy and one high bit from the second. Four pairs of bits
encode exactly 256 rows. Admitting even one mismatched row to the same
set of pairwise comparisons defeats every four-check solution.

The [map results](dot-map-rekey-README.md) study a different restriction,
agreement on the key and value assigned to each shared dot. A next
question is whether a particular admission rule preserves these
correlations through partial delivery, removals and replay. The smaller
bound requires the invariant at every cut where checks are used.

## Capture and trust boundary

Run `MinervaExtract/extract-causal-merge.sh` from `proofs/` with the pinned
toolchain. Both private selectors take a receiver by value and borrow the
message. Charon monomorphizes each on the same readonly source snapshot
as the payload proof. This resolves trait dispatch without translating
the opaque iterator returned by `DotStore::dots`. DotFun and DotSet stay
opaque in these two caller captures. The Lean aliases reuse the existing
owners for Dotted, both merges and the standard clone instances.

Aeneas derives a temporary name from the last identifier of its type.
For the two pinned captures Horatio removes only the trailing
`Instantiated` component of the DotFun type declaration's display name.
The replay checks both identities and the exact generated files. The
capture tests compare the entire repaired tree to the original minus that
component and reject cross-wired scalar types and a missing caller body.
The method and selector in each `Funs.lean` are unedited generator output.

The map and schedule remain Lean definitions. The results cover these
two generated specializations. Translation, collection and loan adequacy,
allocation, panic behavior, origin selection, provenance, sequence ordering
and durable installation remain independent obligations.

Build the proofs and controls from `proofs/`.

```sh
lake build Minerva.Experiments.OfflineRetentionExamples \
  Minerva.Experiments.OfflineHandoffExamples Minerva.Experiments.OfflineCustodyExamples \
  Minerva.Verification.EffectTransportExamples Minerva.Verification.DeliveryProjectionExamples \
  Minerva.Verification.DeliveryAuditExamples Minerva.Verification.DeliveryAuditCopies \
  Minerva.Verification.DotAgreementPermissions Minerva.Verification.DotAgreementReports
```
