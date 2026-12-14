# Intuitif: example walkthroughs and evidence

This is repository documentation for the `intuitif` crate. It holds the
material that the crate README carried before the 0.2.0 release: the detailed
search and reservation contract, and walkthroughs of the packaged examples
with the proof boundary of each. The correspondence proofs are described in
[`proofs/Minerva/Minerva/Verification/Intuitif/README.md`](../proofs/Minerva/Minerva/Verification/Intuitif/README.md).

## Admission

`Catalog::new` binds a checked `FrontierQuery` and immutable `Probe` entries.
Admission bounds the entry count and the complete header scan before validating
every source and complete positional profile range. Each `Probe` supplies an
offset into independent immutable Boolean storage; the subject supplies the
vocabulary width. Admission costs one unit per header. Ranges may overlap.
Compatibility and classical truth are checked later by Intuit.

## Search and reservations

`Catalog::search` creates a private-field `Search` with one total work allowance
and fixed per-check `intuit::Limits`. `Search::step` consumes it and checks at most
one entry. A no-witness result returns `StepOutcome::Continue` with the next
entry and cumulative reservations, or terminal `NoMatch` immediately after the
last entry. An empty search is terminal without reserving any work. The search
cannot be copied or cloned; callers explicitly start a fresh run for retry.

Every attempted step reserves `check_limits.work + 1` before the checker: one
step unit plus the entire checker allowance. Intuit does not report work
for rejected profiles, so reservations are deliberately conservative. No-match
attempts and checker errors keep the entire reservation. `SearchUsage` reports
reserved work; the selected witness separately reports its actual Intuit work.
An overflowing reservation or insufficient total allowance returns
`SelectionError::Refused` before that attempt. An Intuit error returns
`SelectionError::Checker`, including its reservation.

`Catalog::full_scan_reservation(check_limits)` computes the maximum conservative
aggregate reservation for attempting every offered entry: zero for an empty
catalog, otherwise checked `(check_limits.work + 1) * catalog.probes().len()`.
Either arithmetic overflow returns `intuit::Refusal::Overflow`. Using this
result as the total search allowance prevents aggregate reservation refusal;
each Intuit checker still has its own limits and can return an error. The helper
does not predict actual evaluator work, promise a witness or `NoMatch`, or
include admission work. Early selection can leave some reservation unused.

`StepOutcome::NoMatch` means every offered entry was checked without a
witness. It proves no universal negation or external observation exhaustion.
A witness retains the exact observation, formula, root, source, and proposed
profile. It establishes compatible future truth, not forcing at the observed
root or a Belle derivation. A proposal supplies neither execution authority nor
an actual runtime receipt.

Intuit owns scratch writes. Work refusal may leave partial active scratch; excess
scratch is untouched. A retry may intentionally reuse the same dirty buffers
under a fresh allowance. Returned evidence does not borrow scratch. Admission
and search are separate operations with separate allowances.

## Examples

The examples ship with the crate; run them from its directory. Run
`cargo run --example refusal_retry` for a concrete owner that
offers two observations, handles search and runtime capacity refusals, retries
with the same returned owner and buffers, and checks evidence at the actual
successor state.

Run `cargo run --example actual_observation` for a reusable concrete
continuation shared verbatim with the pinned extraction harness. It observes
Primary then Replica, offering only coordinates not yet recorded by a successful
observation. The separate owner's primitive still permits repeated observations.
Preparation, one search step, and the selected runtime observation are consuming
operations that retain the actual owner on every returned outcome.

The caller keeps an immutable `Snapshot` and closure storage for each retained
subject. An ordinary fresh preparation first checks its full `Option<bool>` observation record
against the actual retained owner, evaluates that exact snapshot, and admits a
fresh remaining catalog. `None` and `Some(false)` have equal Boolean valuations
but different policy eligibility: an old snapshot is refused after a false read.
Record agreement establishes presentation agreement, not physical owner identity
or authentication. No preparation accepts a historical witness as current
evidence. Retaining separate snapshot and closure storage preserves old and new
query bindings together, while evaluator scratch can be reused.

A true actual primary result can finish before another runtime call. An
unexpected false primary result requires a fresh check of the replica offer from
the returned owner's actual state. When both observed values are false,
`NoOffers` stops locally unresolved. Its retained `NegationForced` judgement
concerns the finite model containing the observed root; the unexhausted row still
admits future extensions. Local policy exhaustion does not establish open-world
negation or seal that row.

Output-capacity refusal returns the same selected pending phase before writing,
so retry consumes its owner, action, and witness. Preparation and checker failures
preserve their phase, exact cause, actual buffers, and usage. `PreparationUsage`
reports the number and per-call allowance of construction attempts, plus the full
allowance of invoked evaluation and admission calls. Every fresh search reports
its separate conservative reservations. The example accumulates those reports
with checked arithmetic across refusals and explicit retries, and counts runtime
calls separately; repeating a runtime attempt does not re-charge its retained
search report. Two successful observations exhaust this fixed policy, without
bounding an unbounded caller retry loop or guaranteeing useful external progress.

`Prepared::into_continuation` and `Pending::into_continuation` support a caller
stop or alternate continuation. They return the actual owner wrapper together
with paid preparation/search reports or the historical selected proposal. Work
is not refunded, and recovery establishes no local no-match conclusion. The
recovered continuation can return its owner for a separate runtime action.

Run `cargo run --example applicable_observation` for the opt-in native
route in that same concrete adapter. `Pending::observe_settled` packages the
actual successful returned owner, original history and receipt in a private,
non-Copy/non-Clone `Settled`. The package licenses reuse only after actual false
Primary from the initial `(None,None)` record. A true result, Replica result or
later settled record returns `NotLicensed`; consuming `into_continuation`
recovers the actual endpoint for ordinary fresh preparation.

`Settled::prepare_applicable` checks the complete current record before current
construction. It retains separate origin and current snapshot/closure lifetimes,
then invokes all four bounded constructors plus query binding. Seven separately
bounded transport groups check the license, full record, complete query metadata,
accessibility, valuation, program and row metadata. Fresh current admission uses
the remaining Replica entry and its current profile; `ApplicablePrepared::step`
performs an actual checker call and `ApplicablePending::observe` reads the owned
Replica. The origin judgement and its actual evaluation work remain historical;
`origin_judgement`, `current_query` and transported `truth` expose their distinct
bindings. Ordinary `Prepared::judgement` keeps its meaning.

Current applicable preparation reports `PreparationUsage::evaluation_work() == None`,
meaning no current-query classification evaluator invocation during preparation.
Subsequent witness checking retains its own internal evaluator work. It can succeed
with current evaluation allowance zero;
ordinary fresh preparation retains its evaluation refusal under that allowance.
The origin's invoked allowance remains paid. The source/generated call graph confirms
classification evaluator absence during preparation. Correspondence theorems pin
the returned phase/call-result equations, `None` report and absence of evaluator
refusal, without an operational invocation trace. `TransportUsage` reports its own
allowance and performed group count, separately from construction/admission
allowances and checker reservations. A transport refusal returns its actual
phase and buffers; retry is explicit and never conceals the refusal with a fresh
evaluation. The consuming prepared and pending recoveries return the same settled
package and all reached-phase reports, supplying no observation receipt or refund.

The example compares equal actual observation/checking services: reuse avoids
the seven current-query classification-evaluation work units during preparation,
adds seven transport groups, and retains
two subjects and their live closure storage. These different units and storage
costs establish no runtime speedup. All eight owned Boolean assignments, stale
equal-valuation records, resource/capacity refusals and dirty checker scratch
retry are exercised. This route lives in the opt-in example adapter; public
library `Catalog` and `Search` behavior is unchanged. Extracted value/effect
correspondence assumes translation adequacy and does not prove Rust compiler,
borrow, aliasing or external-state adequacy.

Run `cargo run --example recorded_rows` for a second concrete owner:
an admitted immutable three-vertex source with at most two slots per row, whose
targets and persistent valuation are checked at construction. A private,
non-Clone owner records actual `Disabled`, `Step { target }`, and `End` results.
Each offer binds exactly one reachable open row and its next unread slot. A
successful slot read advances that cursor; only an actual `End` seals a row.
These reads grow the explorer's knowledge of a fixed source. They do not change
the modeled vertex state or realize an optimistic proposed profile by assumption.

The consuming phases are preparation, one proposal check, and actual inspection.
Each outcome retains the live owner. Preparation compares the full current record,
source, policy and all derived snapshot fields, including inactive source tails.
The root-row reachability projection is checked against the actual constructed
canonical accessibility before terminal evidence or a fresh search is returned;
disagreement is an explicit `Projection` failure.
Historical selection evidence retains its original subject; a successful receipt
records the actual action, before/after record and source. Equality checks pin
logical inputs and eligibility, without authenticating physical owner identity.
Recovery retains paid usage and supplies no receipt or no-match conclusion.

`Reached` retains the current forcing judgement at an actually recorded reachable
`p=true` vertex, with the same model's root accessibility. The original root can
still have `p=false`. `CompleteAbsent` retains the actual root negation judgement
and a current `ClosedCone`; every reachable row must have a recorded `End`.
This conclusion is relative to the admitted finite table. False profiles can
yield local `NoMatch`, and a disabled policy can yield `NoOffers`, while rows
remain open. Neither outcome fabricates source exhaustion.

Construction, evaluation, closure, catalog admission, checking and inspection
have separate allowances and reports. Runtime refusal occurs before output
writes, while logical refusal can leave actual dirty closure or scratch for an
explicit same-buffer retry. Each successful read decreases the finite remaining
slot-plus-End count by one (at most nine initially); arbitrary refused retries
are not bounded by that productive count. Exhaustive two-slot source/valuation
tests compare admission, recorded reachability and conclusions with an independent
queue oracle. The shared example source is lowered through the existing pinned
capture; the public selector and earlier concrete owner remain unchanged.
