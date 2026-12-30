# Vave

`vave` executes Vav's admitted two-invocation owned-source fragment against
the Affectio store. The name echoes Tokelauan *vave*: speed or quickness,
and the near-future sense of *soon*.

```text
vave ──→ vav
     └─→ affectio ──→ affectus
                  └─→ issy ──→ belle ──→ vav  (optional frontend)
```

This integration boundary keeps source admission independent of execution and
preserves Affect's role as a façade. Runtime dependencies remain local;
allocation instrumentation and property generation are test-only.

The [diagonal example](examples/diagonal.rs) runs two admitted write orders
through the actual store and compares them under pure coordinate substitution.
Its [Rzk companion](../issy/tests/rzk/README.md#owned-effects-on-the-diagonal)
checks a finite write/stop projection and an explicit extension on the diagonal.
The example distinguishes cursor equality, retained observations, and authority;
[the extracted Lean proof](../proofs/MinervaExtract/Desc/Vave/FiniteObservation.lean)
now classifies generated executions by the matching write/stop schema, including
private writes retained after fault. It also proves full execution equality on
the diagonal and unequal exhausted receipts behind equal projections. The Lean
and Rzk schemas still require a separate cross-checker interpretation. [The frame
proof](../proofs/MinervaExtract/Desc/Vave/Frame.lean) shows that runs on owners
with distinct slots commute, with the same executions and final stores that
differ only in the order of the two trace blocks; this is a Lean theorem over
the generated definitions, and native adequacy is not claimed.

```sh
cargo +1.98.0 run -p vave --example diagonal --locked
cargo +1.98.0 test -p vave --example diagonal --locked
```

## Execute an admitted program

```rust
use vave::{Execution, Prepared, desc::Store, owned::*};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let source = Source {
        arity: 1,
        first: Invocation {
            owner: Owner::Input,
            operation: Operation::Append,
            argument: Argument::Parameter(0),
        },
        then: Invocation {
            owner: Owner::AfterFirst,
            operation: Operation::Append,
            argument: Argument::CursorParity(Owner::AfterFirst),
        },
        result: Owner::AfterSecond,
        cursor: Owner::AfterSecond,
    };
    let prepared = Prepared::new(Program::admit(source)?, &[false])?;
    let mut store = Store::new()?;
    let owner = store.allocate(2);
    let Execution::Returned(endpoint) = prepared.run(&mut store, owner) else {
        panic!("the fresh resource has room for both appends");
    };
    assert_eq!(endpoint.state().prefix, [false, true]);
    assert_eq!(endpoint.cursor(), 2);
    assert_eq!(store.view(endpoint.owner())?, endpoint.state());
    Ok(())
}
```

Preparation checks the exact input count and constructs each possible primitive
program. It contains no store token and can be reused. The continuation's parity
choice reads the producer's actual returned prefix. An endpoint retains that
immutable state, the renewed token, and the invocation's observation; its cursor
is derived from the state. The store checks token identity and generation on use.

`Endpoint::bind_cursor_record` binds that same endpoint as a Vav record's
witness and derives its Boolean readout with `Endpoint::cursor_is_odd`.
The record borrows the endpoint, admitted template, and immutable captures;
an incorrect capture count returns `record::Error::Captures`. Binding allocates
no represented vector and remains valid when later operations make the handle
stale. Its readout describes the returned snapshot, not the current store.

The extracted `Desc.Vave.Record` bridge applies the finite record consumer and
uses its result as the argument to an existing primitive invocation. Its Lean
result retains the producer binding beside every continuation outcome.
Ownership and capacity premises authorize that invocation separately from
record binding. Native record correspondence uses a constant endpoint carrier:
world transport preserves the entire immutable snapshot, so cursor parity is
natural there. Execution that grows the prefix produces a different snapshot.
The [source plan](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/dcbpv-status.typ) records this restricted model
and its complete capture-substitution law.

## Retain a producer record

`owned::continuation::Program` owns a canonical record template, its closed
consumer, a Cartesian producer argument, and a fixed tail operation. The
producer argument shares the template's capture context. `Program::capture`
consumes and validates the exact input vector before execution; the resulting
`Captured` owner cannot replace its source or captures independently.
The record reserves one of its eight Boolean slots for the observed readout,
leaving at most seven immutable captures.

`continuation::Prepared::new` compiles the producer and both possible tail
arguments from that owner. `run` reads the actual producer endpoint, binds its
record, and supplies the consumer's Boolean to the tail. Selection evaluates
at most two entries, even when a represented length is `usize::MAX`.

The returned `continuation::Execution` owns every returned endpoint and borrows
the prepared source. `retained()` yields a view exactly when the producer
succeeded. Its `record()` borrows that execution and the immutable source;
`outcome()` reports the terminal invocation, and `stage()` identifies it.
The producer record survives tail return, refusal, fault, and startup rejection.
Results cannot outlive the prepared plan, and record views cannot outlive their
execution. Moving an execution requires no self-reference, pinning, or shared
ownership. Retaining the producer snapshot never renews its old handle.

The extracted `Desc.Vave.Continuation` modules connect actual preparation,
dispatch, and retained views to the complete record interpretation and the
existing dependent computation. Their resource and trace laws cover stops.
An exhausted lease regression proves that the producer can commit its write
and retain its record when the tail cannot start. Whole-source substitution
uses `vav::owned::continuation::Program::substitute` to transform the producer
and record through the same capture map. Its extracted correspondence preserves
complete retained data, resource preconditions, and the full execution state
and store across producer and tail stops. The selected producer replacement
must remain a literal or coordinate. The earlier prepared-producer theorem
also remains available for general Boolean record-capture maps.

## Protect the receipt handoff

`continuation::Prepared::run_protected` runs the same checked source through
fallible single-step preparation and commit. It accepts explicit prefix and
cumulative trace entry limits. Preparation errors leave that invocation's store
unchanged; a successful producer remains committed when preparing its tail fails.

The returned `continuation::protected::Execution` owns the complete committed
receipts, including displaced state and trace buffers. The `Continued` state
always retains the actual producer beside its tail result. `retained`, `outcome`,
and `stage` return borrowed observations without releasing those owners. The
returned record borrows the actual producer endpoint, source, and captures.

| Stopping point | Retained result and authority |
| --- | --- |
| Producer preparation error | Error and attempted handle; no call committed. An already invalid handle remains invalid. |
| Producer refusal or fault | Complete receipt; refusal returns its renewed handle, fault returns none. |
| Tail preparation error | Successful producer receipt and its still-current handle; the tail did not commit. |
| Tail return or refusal | Both receipts; the tail supplies the current handle. |
| Tail fault | Both receipts and the committed fault trace; no current handle. |

Commit and moving or inspecting a completed execution require no heap activity.
The receipts stay inline so the result wrapper introduces no further allocation.
Preparing either invocation can allocate; denial can release partially prepared
buffers. Dropping an execution releases its receipts. Entry limits do not bound
total retained storage, allocator work, stack use, or a caller's diagnostics.
Allocator nonreturn is outside returning-error guarantees. Running the plan again
replays the producer; this API does not supply a resumption capability.

Native differential, property, denial, ownership-lifetime, and allocation tests
cover this path. The shared dispatcher and borrowed result views are extracted
through a private invocation capability. Its Lean instance composes the generated
reservation factory, commit, and store-borrow writeback. Assuming successful
owned source construction, the contents law, and existing source readiness
premises, every returning execution reaches the corresponding source cut with
its actual authority and ordered trace. A successfully returned producer remains
complete across every tail outcome. Preparation denial remains at entry or the
selected tail's ready cut.
The native invocation adapter and heap provider remain outside this extraction;
physical backing, cleanup cost, and eventual return remain separate obligations.

The extracted reservation profile counts provider calls, including zero-length
requests and the denied request. A committed nonfault invocation makes six calls;
a committed fault makes three. A first fault therefore needs three calls, a tail
fault nine, and any returning protected run at most twelve. These counts include
all earlier successful requests when the tail stops. They do not count heap
allocations: zero-length requests can allocate nothing, and requested lengths
need not equal native capacities. The profile separates Boolean, event, and
packet entries and identifies the successful request prefix whose buffers are
released on preparation denial. Physical peaks and cleanup/reporting work need
a provider and lifecycle contract beyond this request transcript.

## Run a sequence written as text

[`vav::surface::Sequence::parse`](../vav/ASSURANCE.md#sequence-syntax) elaborates
a function with named owners into the finite sequence source this crate
prepares. The [surface example](examples/surface.rs) parses four invocations,
admits and captures them, runs them on a fresh resource, and names the owner at
which the sequence refused. The [store test](tests/surface.rs) compares the
written prefix with the text's meaning for generated programs, on resources
with zero to two earlier writes.

```rust,ignore
let sequence = Sequence::parse(text.parse()?)?;
let stopped_at = sequence.bound(2).map(|owner| owner.as_str().to_owned());
let plan = Prepared::new(sequence.admit(4)?.capture(inputs)?)?;
```

```sh
cargo +1.98.0 run -p vave --example surface --locked
cargo +1.98.0 test -p vave --test surface --locked
```

### Run two named phases

Parse and admit the phases independently, then join them under one invocation
bound and capture their common Boolean declarations once.

```rust,ignore
let first = Sequence::parse(first_text.parse()?)?.admit_named(2)?;
let second = Sequence::parse(second_text.parse()?)?.admit_named(2)?;
let joined = first.then(second, 4)?.capture(inputs)?;
let plan = vave::continuation::two_phase::Prepared::new(joined)?;
```

`start` uses one finite sequence journal and threads the same store owner
through both phases. `Residual::stage()` reports the pending invocation's
phase position, function name and local owner name. `Execution::stage()` reports
the last entered invocation. Both results borrow the same prepared plan.
At a join pause, the first phase's receipts and the exact pending primitive and
attempted handle remain available through the underlying driver report.
Resumption retries that invocation and rechecks the attempted handle against
the store. An entered refusal or fault skips all later invocations.

The [two-phase example](examples/two_phase.rs) forces a prefix-limit pause at
the join, then compares the resumed receipts, stop, trace and returned state
with an independently written single sequence.

```sh
cargo +1.98.0 run -p vave --example two_phase --locked
cargo +1.98.0 test -p vave --test two_phase --locked
```

## Normalize at a finite sequence's successful producer

`continuation::sequence::Prepared` runs an admitted finite sequence and retains
its committed receipts across pauses and entered stops. On either its `Residual`
or `Execution`, `successful_for_tail(i)` borrows the successful producer of tail
`i`: invocation `i` in that sequence's journal. The final invocation has no
following tail and is outside this getter's domain. An absent tail, an uncommitted
producer, a non-Ok receipt, and an Ok receipt missing its resource have distinct
errors.

```rust,ignore
let stage = execution.successful_for_tail(0)?;
let family = stage.family(even_code, odd_code, max_profile_entries)?;
let normal = family.normalize(&supplied_payload)?;
assert_eq!(normal.decode()?, supplied_payload);
```

The family constructs both complete selector rows from that stage's exact source
and captures, including tails execution never reached. Construction refusals
retain both submitted codes. Normalization derives its count from that producer's
retained resource prefix, then uses the existing finite code's shape and index
checks. Neither a caller-supplied count nor another source or family can be paired
with this stage. The concrete result borrows its family and journal occurrence;
it grants no current authority, and later store changes leave its snapshot intact.
The [sequence-family example](examples/sequence_family.rs) exercises pauses,
resumption, completion, refusal and fault with this API. Generic
`vav::sequence_family::Family::normalize` remains available for supplied witnesses
and counts.

The original `Prepared` and `Execution` API below retains its existing behavior.

## Bind a displayed result to a paused receipt

`continuation::sequence::receipt_bind::admit(source)` checks a bounded two-world
table before execution. All five continuation rows must have at most one result,
and each early row must agree with its gate row, even for unused producer
alternatives. Left and right coalesce at the short gate input, and other maps
to the long input. A bad row returns `AdmissionError::Continuation` before
`AdmissionError::Producer` can report two distinct gate inputs.

```rust,ignore
use vave::continuation::sequence::receipt_bind;

let admitted = receipt_bind::admit(source).expect("valid two-world source");
let bound = admitted
    .bind_at_cut(&residual, 0, receipt_bind::Kind::Short)
    .expect("matching producer receipt at tail 0");
let record = bound.record();
```

`bind_at_cut` borrows a sequence `Residual` supplied independently of the checked
table. It requires the requested kind to be the sole displayed result, then
reads `bit` from the successful producer's singleton retained prefix at the
specified tail. It checks the record length and every ordered entry against
`[bit, !bit]` for `Short` or `[!bit, bit, bit]` for `Long`. The first failing
check returns `BindError::Display`, `Receipt`, `Length`, or `Entry`, respectively.
Success retains the admitted source, display, tail index, and original borrowed
record with its exact journal receipt as witness. The comparison uses only
retained data. Invocation and resumption still use the sequence driver and its
existing store authority checks.

The [receipt-bind example](examples/receipt_bind.rs) pauses a separately prepared
two-append sequence at a prefix limit after the first commit. It checks the
coalesced short display against the actual record, including pointer identity
with the first journal receipt. It then resumes the sequence with a higher
limit and checks that the second receipt commits and the final prefix is
`[bit, bit]`. The example tests also exercise the long display and both
admission and binding errors.

The last-field test runs both input bits. The closed short consumer selects
`!bit` before the pause. Two retries at the same ceiling leave its pending
append and the first receipt in place. After the ceiling increases, the final
prefix is `[bit, !bit]` and the first receipt still carries `[bit]`.

```sh
cargo run -p vave --example receipt_bind --locked
cargo test -p vave --example receipt_bind --locked
```

## Outcomes

| Result of `Prepared::run` | Retained information |
| --- | --- |
| `NotStarted` | Startup reason and original attempted token; the store is unchanged. |
| `Interrupted` | Second-call startup reason and the successful producer's complete endpoint. |
| `Returned` | Successful continuation endpoint. |
| `Refused` | First/second stage and the refusing primitive's actual endpoint. |
| `Faulted` | First/second stage and the faulting observation; no token is returned. |

Refusal and fault stop sequencing. Writes already performed remain in the store.
An observation contains the history and trace of one invocation; `Store::trace`
retains the full ordered sequence. Retaining an endpoint does not reserve its
generation against later calls. Running the prepared plan again executes the
producer again; an interrupted result is not an instruction to retry the whole
plan automatically.

The source grammar has at most eight Boolean inputs and two invocations.
Preparation allocates at most three one-step programs. Store execution retains
its existing allocation behavior and capacity requirements. This crate adds no
general Klei elaborator, native effect equality, or normalization policy.

## Certified island execution over `Bank` and `hce`

`vave::island` executes an admitted `vav::owned::sequence::Captured` program
through `affectio::desc::prepared::bank::Bank` (`IslandBank`) and `hce`. Stages
poll `hce::CancellationToken` before prepare and commit (recovering unwinding
callback panics via `catch_unwind` while restoring `Bank` and preserving
`Residual`; aborting panics cannot be caught), meter history-scaled
`hce::WorkUsage`, and perform no runner heap allocation when given preallocated
`IslandBank` / `SummaryBuffer` storage and a non-allocating token. Outcomes map
onto `hce::Checked`; only `Publication` can issue a `PassageWitness` or publish
its retry-invariant `hce::CanonicalId` into the add-only, non-`Clone`
`PublicationSea`.

## Verification

```sh
cargo test -p vave --locked
cargo clippy -p vave --all-targets --locked -- -D warnings
merci verify run hygiene
```

The extraction lane translates the production functions. Canonical Desc and Vav
imports supply the external calls; strict declaration comparison shares their
type identity, and generated function bodies are retained unchanged.
