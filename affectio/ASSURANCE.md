# Affectio: notes and evidence

This is repository documentation for the `affectio` crate. It holds the
material that the crate README carried before the 0.2.0 release: the detailed
contracts of the execution boundary and the description interpreter, the
constant-state Agda model, the Lean proof lane for `desc`, and the commands that
rerun the checks from a checkout.

## Execution boundary

```rust
use affectio::Computation;
use affectus::{Coordinate::Axis, CubeMap};

let diagonal = CubeMap::<1, 2>::new([Axis(0), Axis(0)]).unwrap();
let plan = Computation::defer(|xy: [bool; 2], writes: &mut Vec<bool>| {
    let value = xy[0] && xy[1];
    writes.push(value);
    value
})
.reindex(diagonal);

let mut writes = Vec::new();
assert!(plan.run([true], &mut writes));
assert_eq!(writes, [true]);
```

1. Suspend a callback with `Computation::defer`. The body does not run at
   construction.
2. Compose with `bind`/`map` and pull back with `reindex`. These consume their
   input computations and do not invoke callbacks or continuations.
3. `run` selects one context point and supplies `&mut R`. It consumes the
   computation. The same exclusive resource borrow passes sequentially through
   the actions.

`Context: Copy` records at the type level that points of the base are
duplicable: a diagonal copies a point, and `bind` hands the same point to both
stages without any clone.
`Computation` has no `Clone` or `Copy`, even when its result and callback
would otherwise be duplicable. Results and resources need not implement either
trait. Callbacks may borrow captures; no `Send` or `'static` bound is imposed.
`R` is fixed across reindexing, and `A` is a constant Rust result type.

`Substitution<Source>` names a checked map of points with an associated
`Target`. It is sealed: this crate implements it for `CubeMap<S, T>`, the
substitution from `[bool; S]` to `[bool; T]`, and for nothing else. A closure
or a downstream type cannot implement it, so a reversal has no route into
`reindex`. A new geometry enters by extending `affectus` and this crate
together. The context type parameter replaces the former const dimension, so
write `Computation<'a, [bool; N], R, A>`.

This is an **affine** barrier: a computation may be dropped. Rust destructors
still run when captures are dropped. Allocation, capture construction, globals,
interior mutability, panics, and callback behavior remain ordinary Rust. The
API controls invocation of its stored callbacks, not every host effect. `pure`
names the monadic unit for an already constructed value, not a purity checker.
`run` provides no rollback or exactly-once I/O guarantee. Each combinator boxes
a callback; long nested compositions also nest calls during execution.

## Prepared description transition

`desc::prepared::Prepared` accepts one admitted description step and borrows its
store exclusively. It constructs the complete outcome, final private state,
and cumulative trace with fallible vector reservations before consuming the
handle. Preparation failure or cancellation leaves the store unchanged.

```rust
use affectio::desc::{Program, Step, Store, Term};
use affectio::desc::prepared::{Limits, Prepared};

let mut store = Store::new().unwrap();
let handle = store.allocate(2);
let source = Program::new(0, vec![Step::append(Term::Constant(true))]).unwrap();
let prepared = Prepared::new(&mut store, &source, handle, &[],
    Limits { prefix: 1, trace: 1 }).unwrap();
let receipt = prepared.commit();
assert_eq!(receipt.outcome().resource.as_ref().unwrap().prefix, [true]);
assert!(store.view(receipt.owner().unwrap()).is_ok());
```

Commit consumes the generation and moves the prepared buffers into the store
and a `Receipt`, without allocation or deallocation. The receipt privately owns
the displaced state and trace as well as the complete outcome. Retain it through
the reporting route; dropping it or calling `into_parts` releases storage.
Refusal returns renewed authority; fault retains private writes and returns no
handle. Historical receipt data grants no authority after a later invocation.

Limits bound resulting prefix entries and cumulative trace entries. They are not
a total heap budget. Preparation may request up to three prefix copies, one
packet, two local events, and the cumulative trace. Existing storage and retained
receipts remain live. The single-step protocol has no external I/O, which is what
permits constructing its transition before committing it. This does not prepare
arbitrary effects, nested continuations, or an entire reporting engine.

The existing `Store::run` is unchanged. Allocators may abort during preparation;
recoverable reservation errors are distinct from protocol refusal. The canonical
extraction includes commit and both borrowed receipt getters. Its proof relates
the exact store update and retained fields to `Store::run` under explicit logical
materialization obligations. Native preparation has not been proved to establish
those obligations. The pinned extractor has no verified `try_reserve_exact` or
explicit destructor model; allocation, receipt release, and physical backing
remain outside this proof boundary. Differential and property tests compare
complete outcomes and stores, inject each reservation failure, and measure zero
commit heap activity. `allocation-counter` is a test-only dependency; production
remains `no_std` with `alloc` and forbids unsafe code.

## Reindexing and effect laws

For a pure context map `σ : Δ → Γ`, a fibred monad requires compatible
comparisons between `σ* T_Γ` and `T_Δ σ*`, including unit and multiplication.
This initial model uses a **constant state object** and pointwise reindexing
of families. Its comparison is definitional:

```text
T_Γ A(γ) = S → (A(γ) × S)
σ*(T_Γ A)(δ) = T_Δ(σ*A)(δ)
```

The state object is passed through sequencing; it is not a coordinate in the
base. [Affectio.State](agda/Affectio/State.agda) checks monadic left/right unit
and associativity, functor identity/composition, reindexing identity and
composition along arbitrary maps `σ`, and preservation of unit, bind, map, and
multiplication (`join`). It also defines tensorial strength and checks its unit
and reindexing equations. It does not package a general strong fibred monad
interface or prove every strength coherence equation. For bind, the central
equation is:

```text
σ*(m >>= k) = (σ*m) >>= (λ a. σ*(k a))
```

Both stages must see the same substituted context. Reindexing only the first
action is incorrect.

The reference model allows result families depending on the **pure context**.
It does not supply unrestricted result-dependent Kleisli extension or a model
of resources whose types change with context. Agda's total functions also do
not model affine native closures, panics, destructors, or external I/O. There
is no mechanized correspondence from this Agda model to native Rust. Runtime
law tests compare controlled callbacks through results and ordered resource
traces. They do not certify arbitrary callbacks or plan factories; effectful
construction of `k(a)` already defeats an unconditional Rust left-unit
rewriting rule.

The separation of pure values and computations follows the direction of
[Levy's CBPV adjunction models](https://www.tac.mta.ca/tac/volumes/14/5/14-05abs.html)
and [Ahman's fibred effects](https://arxiv.org/abs/1710.02594). Ownership adds
an independent constraint: monad laws alone do not make execution Cartesian
or authorize duplication of capabilities.

The repository's [dependent-effect boundary](https://github.com/almanaculum/wills/blob/62a98688d75da9784de74eeb8cd9ef3b08da6e9b/docs/metis-dependent-effect-boundary.adoc)
continues to apply. Reindexing laws do not establish quotient descent,
idempotent evidence compression, commutativity of effects, or dependent
extension through arbitrary nondeterminism.

## Verification

```sh
cargo +1.98.0 test -p affectio --locked
cargo +1.98.0 test -p affectio --all-features --locked
cargo +1.98.0 clippy -p affectio --all-targets --all-features --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo +1.98.0 doc -p affectio --no-deps --document-private-items --locked
python3 affectio/verify.py
```

Rust tests cover monad laws with ordered effect traces, cube reindexing with
its unit, bind, identity, and composition laws, move-only payloads, delayed
callbacks, dropping, and unwinding. Compile-fail doctests reject cloning,
reuse after execution, a substitution into the wrong context, and a downstream
`Substitution` implementation. Ordinary Cargo tests require no Agda.

The explicit replay pins Agda 2.8.0.2, copies the model, tests, and existing
`Cubical.Transport` module to a temporary tree, and denies warnings under
`--safe --cubical`. Two negative controls reject reordered writes and a changed
diagonal coordinate. It uses installed Agda builtins and is not a frozen
toolchain receipt or a native proof capability.

## Description interpreter

`affectio::desc` is the first-order counterpart of `Computation`. A `Program`
is inert syntax over Boolean coordinates: constants, axes, and reads of the
previous returned packet (its bit, its witness parity, the allowance parity).
`evaluate` is the reference semantics over a fixed protocol: a resource with
an identity, an epoch, a written prefix, a logical allowance, and a live flag.
Each step appends one bit, then returns, refuses with the written state, or
faults without returning the resource; an exhausted allowance or epoch is a
refusal that witnesses no transition. The outcome keeps every returned packet
(each with its complete view, a cost quadratic in successful appends) and the
ordered event trace, whatever stops the run. The evaluator fails only
before the first step runs.

A `Store` owns the resources and hands out one-generation `Handle`s bound to
that store. Store identities come from a checked process-wide mint that never
wraps. Running a program consumes the handle; the renewed handle owns the
actual endpoint, and a fault returns none. A foreign handle or a wrong
environment is refused and consumes nothing, and neither a store nor a
suspension is `Clone`. `Once` suspends a program over a
captured handle after validating the environment: `force` and `discard`
consume it, so entering twice or entering after a discard does not compile,
and a refused entry or discard hands the suspension back with the refusal. `Program::reindex` pulls syntax
back along a coordinate substitution and copies no handle.

The same example is the module's doctest:

```rust
use affectio::desc::{Program, Step, Store, Term};

let description =
    Program::new(1, vec![Step::append(Term::Axis(0)), Step::append(Term::Witness)]).unwrap();
let mut store = Store::new().unwrap();
let handle = store.allocate(3);
let (outcome, renewed) = store.run(&description, handle, &[true]).unwrap();
assert_eq!(outcome.history.len(), 2);
// Tag `false` and a prefix of length one read `true` at the actual endpoint.
assert_eq!(store.view(renewed.unwrap()).unwrap().prefix, [true, true]);
// The consumed generation is refused.
assert!(store.run(&description, handle, &[true]).is_err());
```

The extraction roots avoid trait objects, early returns inside loops, and
enum matches behind borrows, which the pinned translators cannot lower.
The atomic identity mint stays outside those roots. The extraction lane
qualifies generated Lean discriminant instances under their owning types,
so independently named Rust APIs can coexist in imported proof models. The
[description proof lane](../proofs/MinervaExtract/Desc/README.md) contains
reproducible generated output and guarded store/suspension contracts.
Generated admission supplies scoped reads, and evaluator totality holds under
explicit vector-capacity bounds. Pure-coordinate substitution preserves
admission and the complete generated evaluator/store result for fitting source
environments, including refusals, faults, traces, and lease changes. Generated
allocation preserves existing slots and yields a current handle. Store and
force totality now follow from input bounds on prefix and aggregate trace
capacity, including exact private-state replay after a fault. The store invariant
also ties each state's key to its slot, including closed resources, and is
preserved across extracted allocation, advance, run, close, suspend, force, and
discard under their stated premises. Evaluation and private replay preserve
key and live status; a renewed handle views its actual returned state. These
are properties of the extracted model. A concrete ownership relation now binds
selected handles to exact live states and forbids duplicate resource claims,
using `(store identity, slot)` footprints independently of lease generation.
Allocation and lifecycle calls preserve the supplied disjoint frame, including
after a recorded fault. Domain refusal retains the actual renewed resource;
close/discard success removes its claim, while refused force/discard returns
the original suspension. Pure-coordinate substitution preserves these caller
contracts. An ordered source-prefix relation now ties actual reads, receipts,
state transitions, and trace events together through evaluation and owned
run/force. Domain refusal retains its receipt; the faulting step retains its
write without a receipt. The relation excludes implicit close and preserves
provenance under pure substitution. The terminal-state relation ties those
transitions to the actual store commitment, including private fault replay.
It uses the generated pure term reader;
source ownership typing, native adequacy, physical allocation, and the atomic
identity mint remain outside these proofs.
The tests replay the
discriminating examples: separately supplied capabilities, a moved capture,
witness-dependent writes at the actual endpoint, refusal after a write, fault
after a write, discard without entry, the diagonal substitution, one logical
result with two histories, and a stale view; they also reject a foreign
handle and keep the earlier write when the epoch is exhausted. Reindexing
commutes with evaluation over every `CubeMap<1, 2>`.
